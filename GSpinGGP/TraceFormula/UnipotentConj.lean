/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.RegularCentralizer
import GSpinGGP.TraceFormula.UnipotentExp
import GSpinGGP.TraceFormula.StronglyCuspidal
import GSpinGGP.Foundations.FiltrationLinearPart
import GSpinGGP.Foundations.DescentJacobianDet
import GSpinGGP.Foundations.InvariantCutoff
import GSpinGGP.Foundations.TwistedHaar
import GSpinGGP.GGP.ParIndStages

/-!
# The map `u ↦ x⁻¹ u⁻¹ x u` on the unipotent radical, for `x` regular

Let `P = MU` be a flag parabolic of `G`, `x ∈ P(F)` regular, and `τ(u) = x⁻¹ u⁻¹ x u`, so that
`u⁻¹ x u = x τ(u)`.  This file proves the change of variables `u ↦ τ(u)` on `U(F)` and the vanishing
of the inner integral in Waldspurger's proof that weighted orbital integrals of strongly cuspidal
functions do not depend on `K` (Compositio Math. 146 (2010), §5.1 and Lemme 5.2, pp. 1195–1196).
`F` is `p`-adic.

* `centG_inf_whittU`: `G_x ∩ U = 1`.
* `exists_conj_eq_mul_of_mem_whittU`, `exists_homeomorph_twistedConj`: `τ` is onto `U(F)`, and a
  homeomorphism of `U(F)`.
* `isMulRightInvariant_haar_whittU`: `U(F)` is unimodular.
* `integral_conj_eq_zero_of_isStronglyCuspidalInline`: conjugates of strongly cuspidal functions are
  strongly cuspidal.
* `integral_whittU_conj_eq_zero`: `∫_{U(F)} f((u g)⁻¹ x (u g)) du = 0` for `f` strongly cuspidal and
  `P` proper.
* `exists_isCompact_of_mul_mem`: the product map `U(F) × G_x(F) → G(F)` is proper when `G_x ⊆ P`.
* `exists_whittU_invariant_cutoff`: a continuous left `U(F)`-invariant `α`, of compact support
  modulo `U(F)`, with `∫_{G_x(F)} α(c g) dc = 1` where `f(g⁻¹ x g) ≠ 0`.
* `integral_conj_mul_eq_zero_of_invariant`: `∫_{G(F)} f(g⁻¹ x g) ψ(g) dg = 0` for `ψ` left
  `U(F)`-invariant with support compact modulo `U(F)`.
-/

noncomputable section

open MeasureTheory Topology IsNilpotent Module

open scoped Pointwise

set_option linter.style.numericProjections false

namespace GSpinGGP

/-! ## 1. The weight filtration is stable under the parabolic subgroup -/

/-- **`Ad(g)` preserves the weight filtration of `C(V)`** attached to an isotropic flag, for `g` in
the stabilizer of the flag: `g ι(v) g⁻¹ = ι(P(g) v)`, and `P(g)` preserves the steps of the
filtration of `V`. -/
theorem gConj_mem_wtFil {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} {Fl : IsotropicFlag Q} {g : GSpin Q}
    (hg : g ∈ flagStab Fl) {j : ℤ} {X : CliffordAlgebra Q} (hX : X ∈ wtFil Q (flagWt Fl) j) :
    gConj g X ∈ wtFil Q (flagWt Fl) j := by
  induction hX using Submodule.span_induction with
  | zero => rw [gConj_zero]; exact zero_mem _
  | add X Y _ _ hX hY => rw [gConj_add]; exact add_mem hX hY
  | smul r X _ hX => rw [gConj_smul]; exact Submodule.smul_mem _ r hX
  | mem X hX =>
    obtain ⟨l, hl, hj, rfl⟩ := hX
    have h : ∀ l : List (ℤ × V), (∀ p ∈ l, p.2 ∈ flagWt Fl p.1) →
        gConj g (l.map fun p => CliffordAlgebra.ι Q p.2).prod ∈
          wtFil Q (flagWt Fl) (l.map Prod.fst).sum := by
      intro l hl
      induction l with
      | nil => simpa [gConj_one] using algebraMap_mem_wtFil (Q := Q) (1 : K) le_rfl
      | cons p l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, gConj_mul, gConj_ι]
        exact ι_mul_mem_wtFil (flagStab_mapsTo_flagWt hg _ (hl p (by simp)))
          (ih fun q hq => hl q (by simp [hq]))
    exact wtFil_anti hj (h l hl)

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable {d : GGPData F} {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} {x : ↥d.G}

/-- **`Ad(p)` preserves the weight filtration of `C(W) × C(V)`** for `p ∈ P(F)`. -/
theorem conjAd_mem_wtFilAmb {p : ↥d.G} (hp : p ∈ d.whittB FW FV) {k : ℤ} {X : d.ambient}
    (hX : X ∈ d.wtFilAmb FW FV k) : conjAd F (p : d.ambientˣ) X ∈ d.wtFilAmb FW FV k :=
  ⟨gConj_mem_wtFil hp.1 hX.1, gConj_mem_wtFil hp.2 hX.2⟩

/-- **`Ad(p)` preserves `𝔲`** for `p ∈ P(F)` (`conj_mem_unipLie`, for `lieUnip`). -/
theorem conjAd_mem_lieUnip {p : ↥d.G} (hp : p ∈ d.whittB FW FV) {X : d.ambient}
    (hX : X ∈ d.lieUnip FW FV) : conjAd F (p : d.ambientˣ) X ∈ d.lieUnip FW FV := by
  rw [← unipLie_toSubmodule] at hX ⊢
  exact conj_mem_unipLie hp hX

/-! ## 2. `G_x ∩ U = 1` and the surjectivity of `u ↦ x⁻¹ u⁻¹ x u` -/

/-- `Ad(x⁻¹)` has no nonzero fixed vector in `𝔲` for `x` regular. -/
private theorem eq_zero_of_conjAd_inv_eq (hx : x ∈ regularSet d.G d.lie) {N : d.ambient}
    (hN : N ∈ d.lieUnip FW FV) (h : conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) N = N) : N = 0 := by
  refine eq_zero_of_isNilpotent_of_regular hx (mem_lieCentralizer.2
    ⟨d.lie0_le_lie (d.lieUnip_le_lie0 FW FV hN), ?_⟩) (d.isNilpotent_of_mem_lieUnip hN)
  rw [conjAd_apply] at h
  conv_lhs => rw [← h]
  simp [mul_assoc]

/-- **`G_x(F) ∩ U(F) = 1` for `x` regular** and `U` the unipotent radical of any flag parabolic:
the logarithm of an element of the intersection is a nilpotent element of `𝔤_x(F)`, so it is `0`
(`eq_zero_of_isNilpotent_of_regular`). -/
theorem centG_inf_whittU (hx : x ∈ regularSet d.G d.lie) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) : d.centG x ⊓ d.whittU FW FV = ⊥ := by
  refine eq_bot_iff.2 fun u hu => ?_
  set v : ↥(d.parabolicU FW FV) := ⟨u, hu.2⟩
  have hnil := d.isNilpotent_unipIncl_sub_one v
  have hfix : conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) (d.unipIncl FW FV v : d.ambient) =
      (d.unipIncl FW FV v : d.ambient) := by
    have h : x⁻¹ * u * x⁻¹⁻¹ = u := by
      rw [inv_inv, mul_assoc, (Subgroup.mem_centralizer_singleton_iff.1 hu.1).eq,
        inv_mul_cancel_left]
    exact congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) h
  have h0 : log (d.unipIncl FW FV v : d.ambient) = 0 :=
    eq_zero_of_conjAd_inv_eq hx (d.log_mem_lieUnip v) (by rw [map_log hnil, hfix])
  have h1 : (d.unipIncl FW FV v : d.ambient) = 1 := by
    rw [← exp_log hnil, h0, exp_zero]
  exact Subgroup.mem_bot.2 (Subtype.ext (Units.ext h1))

/-- `x⁻¹ u x ∈ U(F)` for `x ∈ P(F)`, `u ∈ U(F)`. -/
theorem inv_mul_mul_mem_whittU (hxP : x ∈ d.whittB FW FV) {u : ↥d.G}
    (hu : u ∈ d.whittU FW FV) : x⁻¹ * u * x ∈ d.whittU FW FV := by
  have h := (Subgroup.normal_subgroupOf_iff (d.whittU_le_whittB FW FV)).1
    (d.whittU_normal FW FV) u x⁻¹ hu ((d.whittB FW FV).inv_mem hxP)
  rwa [inv_inv] at h

/-- The automorphism `u ↦ x⁻¹ u x` of `U(F)`, as an endomorphism, for `x ∈ P(F)`. -/
private def conjInvU (hxP : x ∈ d.whittB FW FV) : ↥(d.whittU FW FV) →* ↥(d.whittU FW FV) where
  toFun u := ⟨x⁻¹ * u * x, inv_mul_mul_mem_whittU hxP u.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp [mul_assoc])

/-- The value of `x⁻¹ e^{-N} x e^N` in `C(W) × C(V)`. -/
private theorem coe_conjInvU_inv_mul (hxP : x ∈ d.whittB FW FV) {u : ↥(d.whittU FW FV)}
    {N : d.ambient} (hN : N ∈ d.lieUnip FW FV) (hu : (d.unipIncl FW FV u : d.ambient) = exp N) :
    (d.unipIncl FW FV ((conjInvU hxP u)⁻¹ * u) : d.ambient) =
      exp (-conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) N) * exp N := by
  have hnil := d.isNilpotent_of_mem_lieUnip hN
  have h1 : (d.unipIncl FW FV (conjInvU hxP u) : d.ambient) =
      exp (conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) N) := by
    rw [← map_exp hnil, ← hu, conjAd_apply]
    simp [conjInvU]
  rw [map_mul, map_inv, Units.val_mul, hu,
    val_inv_eq_exp_neg_of_val_eq_exp (hnil.map (conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ))) h1]

/-- `M ↦ M − x⁻¹ M x` is onto on each step `𝔲 ∩ {weight ≥ k}` of the weight filtration of `𝔲`, for
`x ∈ P(F)` regular: it preserves the step, and it is injective by `eq_zero_of_conjAd_inv_eq`. -/
private theorem exists_sub_conjAd_inv_eq (hx : x ∈ regularSet d.G d.lie)
    (hxP : x ∈ d.whittB FW FV) {k : ℤ} {r : d.ambient} (hr : r ∈ d.lieUnip FW FV)
    (hrk : r ∈ d.wtFilAmb FW FV k) :
    ∃ M ∈ d.lieUnip FW FV, M ∈ d.wtFilAmb FW FV k ∧
      M - conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) M = r := by
  have hxP' : x⁻¹ ∈ d.whittB FW FV := (d.whittB FW FV).inv_mem hxP
  set S : Submodule F d.ambient := d.lieUnip FW FV ⊓ d.wtFilAmb FW FV k
  let ℓ : d.ambient →ₗ[F] d.ambient :=
    LinearMap.id - (conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ)).toLinearMap
  have hℓ : ∀ M, ℓ M = M - conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) M := fun _ => rfl
  have hS : ∀ M ∈ S, ℓ M ∈ S := fun M hM =>
    sub_mem hM ⟨conjAd_mem_lieUnip hxP' hM.1, conjAd_mem_wtFilAmb hxP' hM.2⟩
  have hinj : Function.Injective (ℓ.restrict hS) :=
    (injective_iff_map_eq_zero (ℓ.restrict hS)).2 fun M hM => Subtype.ext <|
      eq_zero_of_conjAd_inv_eq hx M.2.1 (sub_eq_zero.1 (congrArg Subtype.val hM)).symm
  obtain ⟨M, hM⟩ := LinearMap.surjective_of_injective hinj ⟨r, hr, hrk⟩
  exact ⟨M, M.2.1, M.2.2, congrArg Subtype.val hM⟩

/-- The increments of `T(N) = log(e^{−x⁻¹Nx} e^N)` on `𝔲`: for `M ∈ 𝔲` of weight `≥ k ≥ 1`,
`T(N + M) − T(N) ≡ M − x⁻¹Mx` modulo weight `≥ k + 1`. -/
private theorem log_exp_neg_conjAd_mul_exp_add_sub_mem (hxP : x ∈ d.whittB FW FV) {k : ℤ}
    (hk : 1 ≤ k) {N M : d.ambient} (hN : N ∈ d.lieUnip FW FV) (hM : M ∈ d.lieUnip FW FV)
    (hMk : M ∈ d.wtFilAmb FW FV k) :
    log (exp (-conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) (N + M)) * exp (N + M)) -
        log (exp (-conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) N) * exp N) -
        (M - conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) M) ∈ d.wtFilAmb FW FV (k + 1) := by
  have hxP' : x⁻¹ ∈ d.whittB FW FV := (d.whittB FW FV).inv_mem hxP
  obtain ⟨e, he, -⟩ := d.exists_homeomorph_lieUnip_parabolicU FW FV
  -- `e^{−x⁻¹Yx} e^Y` is the value of an element of `U(F)`, hence unipotent
  have hunip : ∀ Y ∈ d.lieUnip FW FV, IsNilpotent
      (exp (-conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) Y) * exp Y - 1) := fun Y hY => by
    rw [← coe_conjInvU_inv_mul hxP hY (u := e ⟨Y, hY⟩)
      (by rw [he, d.expA_eq_exp_of_mem_lieUnip hY])]
    exact d.isNilpotent_unipIncl_sub_one _
  have hneg : ∀ Y ∈ d.lieUnip FW FV,
      -conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) Y ∈ d.lieUnip FW FV := fun Y hY =>
    neg_mem (conjAd_mem_lieUnip hxP' hY)
  have hwt1 : ∀ Y ∈ d.lieUnip FW FV, Y ∈ d.wtFilAmb FW FV 1 := fun Y hY =>
    d.fst_mem_wtFil_one_of_mem_lieUnip hY
  have hNM := add_mem hN hM
  have hadd : -conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) (N + M) =
      -conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) N + -conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) M := by
    rw [map_add, neg_add]
  have h1 := d.isNilpotent_of_mem_lieUnip (hneg _ hNM)
  have h2 := hunip _ hNM
  rw [hadd] at h1 h2 ⊢
  have h := log_exp_add_mul_exp_add_sub_mem_of_filtration (d.wtFilAmb FW FV)
    (d.wtFilAmb_anti FW FV) (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV) hk
    (hwt1 _ (hneg N hN)) (neg_mem (conjAd_mem_wtFilAmb hxP' hMk)) (hwt1 N hN) hMk
    (d.isNilpotent_of_mem_lieUnip (hneg N hN)) h1 (d.isNilpotent_of_mem_lieUnip hN)
    (d.isNilpotent_of_mem_lieUnip hNM) (hunip N hN) h2
  rwa [neg_add_eq_sub (conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) M)] at h

/-- **`τ(u) = x⁻¹ u⁻¹ x u` is onto `U(F)`** for `x ∈ P(F)` regular.  In the coordinate
`N = log u ∈ 𝔲` it is `T(N) = log(e^{−x⁻¹Nx} e^N)`, whose increments are `M − x⁻¹Mx` to first order
in the weight filtration (`log_exp_neg_conjAd_mul_exp_add_sub_mem`), and `M ↦ M − x⁻¹Mx` is onto on
each step (`exists_sub_conjAd_inv_eq`); successive approximation
(`Submodule.exists_eq_of_antitone_of_linear_approx`) gives the surjectivity. -/
private theorem surjective_conjInvU_inv_mul (hx : x ∈ regularSet d.G d.lie)
    (hxP : x ∈ d.whittB FW FV) :
    Function.Surjective fun u : ↥(d.whittU FW FV) => (conjInvU hxP u)⁻¹ * u := by
  have hxP' : x⁻¹ ∈ d.whittB FW FV := (d.whittB FW FV).inv_mem hxP
  obtain ⟨e, he, he'⟩ := d.exists_homeomorph_lieUnip_parabolicU FW FV
  set T : ↥(d.lieUnip FW FV) → ↥(d.lieUnip FW FV) := fun N =>
    e.symm ((conjInvU hxP (e N))⁻¹ * e N)
  have hTc : ∀ N, ((T N : ↥(d.lieUnip FW FV)) : d.ambient) =
      log (exp (-conjAd F ((x⁻¹ : ↥d.G) : d.ambientˣ) (N : d.ambient)) * exp (N : d.ambient)) :=
    fun N => by
      rw [← coe_conjInvU_inv_mul hxP N.2 (u := e N)
        (by rw [he, d.expA_eq_exp_of_mem_lieUnip N.2])]
      exact he' _
  -- the weight filtration of `𝔲` and the linear part of `T`
  set Fil : ℕ → Submodule F ↥(d.lieUnip FW FV) := fun k =>
    (d.wtFilAmb FW FV ((k : ℤ) + 1)).comap (d.lieUnip FW FV).subtype
  have hanti : Antitone Fil := fun a b hab =>
    Submodule.comap_mono (d.wtFilAmb_anti FW FV (by omega))
  obtain ⟨m, hm⟩ := d.exists_wtFilAmb_eq_bot FW FV
  have hn : Fil m = ⊥ := eq_bot_iff.2 fun N hN => by
    have h := d.wtFilAmb_anti FW FV (by omega : (m : ℤ) ≤ m + 1) hN
    rw [hm] at h
    exact (Submodule.mem_bot F).2 (Subtype.ext ((Submodule.mem_bot F).1 h))
  set ℓ : ↥(d.lieUnip FW FV) →ₗ[F] ↥(d.lieUnip FW FV) :=
    LinearMap.id - conjAdOn (d.lieUnip FW FV) ((x⁻¹ : ↥d.G) : d.ambientˣ)
      fun X hX => conjAd_mem_lieUnip hxP' hX
  have hℓ : ∀ k, ∀ r ∈ Fil k, ∃ M ∈ Fil k, ℓ M = r := fun k r hr => by
    obtain ⟨M, hM, hMk, hMr⟩ := exists_sub_conjAd_inv_eq hx hxP r.2 hr
    exact ⟨⟨M, hM⟩, hMk, Subtype.ext hMr⟩
  have hT0 : T 0 = 0 := Subtype.ext (by rw [hTc]; simp)
  have hincr : ∀ k, ∀ N, ∀ M ∈ Fil k, T (N + M) - T N - ℓ M ∈ Fil (k + 1) := fun k N M hM => by
    have h := log_exp_neg_conjAd_mul_exp_add_sub_mem hxP (by omega : (1 : ℤ) ≤ (k : ℤ) + 1)
      N.2 M.2 hM
    rw [← Submodule.coe_add, ← hTc, ← hTc] at h
    change _ ∈ d.wtFilAmb FW FV (((k + 1 : ℕ) : ℤ) + 1)
    push_cast
    exact h
  intro w
  have h0 : e.symm w ∈ Fil 0 := by
    change _ ∈ d.wtFilAmb FW FV (((0 : ℕ) : ℤ) + 1)
    rw [Nat.cast_zero, zero_add]
    exact d.fst_mem_wtFil_one_of_mem_lieUnip (e.symm w).2
  obtain ⟨N, -, hN⟩ := Submodule.exists_eq_of_antitone_of_linear_approx hanti hn hT0
    (fun j _ => hℓ j) (fun j _ N M hM => hincr j N M hM) h0
  exact ⟨e N, e.symm.injective hN⟩

/-- **Every `x w`, `w ∈ U(F)`, is conjugate to `x` under `U(F)`**, for `x ∈ P(F)` regular:
`u ↦ x⁻¹ u⁻¹ x u` is onto `U(F)`. -/
theorem exists_conj_eq_mul_of_mem_whittU (hx : x ∈ regularSet d.G d.lie)
    (hxP : x ∈ d.whittB FW FV) {w : ↥d.G} (hw : w ∈ d.whittU FW FV) :
    ∃ u ∈ d.whittU FW FV, u⁻¹ * x * u = x * w := by
  obtain ⟨u, hu⟩ := surjective_conjInvU_inv_mul hx hxP ⟨w, hw⟩
  refine ⟨u, u.2, ?_⟩
  have h : (x⁻¹ * (u : ↥d.G) * x)⁻¹ * u = w := congrArg Subtype.val hu
  rw [← h]
  group

/-! ## 3. `τ(u) = x⁻¹ u⁻¹ x u` is a homeomorphism of `U(F)` -/

/-- `U(F)` is second countable, as a subspace of `G(F)`. -/
instance secondCountableTopology_whittU (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    SecondCountableTopology ↥(d.whittU FW FV) :=
  IsEmbedding.subtypeVal.secondCountableTopology

/-- **`U(F)` is unimodular**: all powers of an element of `U(F)` lie in one compact set
(`exists_isCompact_zpow_of_mem_whittU`), so the modular character is trivial. -/
theorem isMulRightInvariant_haar_whittU (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    (Measure.haar : Measure ↥(d.whittU FW FV)).IsMulRightInvariant := ⟨fun u => by
  obtain ⟨C, hC, hCu⟩ := exists_isCompact_zpow_of_mem_whittU u.2
  exact map_mul_right_haar_of_zpow_mem_compact
    ((d.isClosed_whittU FW FV).isClosedEmbedding_subtypeVal.isCompact_preimage hC)
    fun k => by simpa using hCu k⟩

/-- `τ` is injective: if `τ(u) = τ(v)`, then `v u⁻¹ ∈ G_x ∩ U = 1`. -/
private theorem injective_conjInvU_inv_mul (hx : x ∈ regularSet d.G d.lie)
    (hxP : x ∈ d.whittB FW FV) :
    Function.Injective fun u : ↥(d.whittU FW FV) => (conjInvU hxP u)⁻¹ * u := by
  intro u v huv
  have h : (x⁻¹ * (u : ↥d.G) * x)⁻¹ * u = (x⁻¹ * (v : ↥d.G) * x)⁻¹ * v := congrArg Subtype.val huv
  have hmem : (v : ↥d.G) * (u : ↥d.G)⁻¹ ∈ d.centG x ⊓ d.whittU FW FV := by
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_,
      (d.whittU FW FV).mul_mem v.2 ((d.whittU FW FV).inv_mem u.2)⟩
    have h1 : (u : ↥d.G)⁻¹ * x * u = (v : ↥d.G)⁻¹ * x * v := by
      have h2 := congrArg (x * ·) h
      simpa [mul_assoc] using h2
    calc (v : ↥d.G) * (u : ↥d.G)⁻¹ * x = v * ((u : ↥d.G)⁻¹ * x * u) * (u : ↥d.G)⁻¹ := by group
      _ = x * (v * (u : ↥d.G)⁻¹) := by rw [h1]; group
  rw [centG_inf_whittU hx, Subgroup.mem_bot] at hmem
  exact Subtype.ext (mul_inv_eq_one.1 hmem).symm

/-- **`u ↦ x⁻¹ u⁻¹ x u` is a homeomorphism of `U(F)`** for `x ∈ P(F)` regular: it is continuous,
injective as `G_x ∩ U = 1`, onto (`exists_conj_eq_mul_of_mem_whittU`), and open as an orbit map
(`exists_homeomorph_twistedConj_of_bijective`).  This is the change of variables in Waldspurger
2010, §5.1, p. 1195, which compares `∫_U f(u⁻¹ x u) du` with `∫_U f(x u) du`. -/
theorem exists_homeomorph_twistedConj (hx : x ∈ regularSet d.G d.lie)
    (hxP : x ∈ d.whittB FW FV) :
    ∃ τ : ↥(d.whittU FW FV) ≃ₜ ↥(d.whittU FW FV),
      ∀ u, ((τ u : ↥(d.whittU FW FV)) : ↥d.G) = x⁻¹ * (u : ↥d.G)⁻¹ * x * u := by
  have hα : Continuous (conjInvU hxP) :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  obtain ⟨τ, hτ⟩ := exists_homeomorph_twistedConj_of_bijective hα
    ⟨injective_conjInvU_inv_mul hx hxP, surjective_conjInvU_inv_mul hx hxP⟩
  refine ⟨τ, fun u => ?_⟩
  rw [hτ]
  change (x⁻¹ * (u : ↥d.G) * x)⁻¹ * u = _
  group

/-! ## 4. The inner integral -/

/-- A conjugate of a proper parabolic subgroup is proper. -/
theorem IsProperFlagPair.conj (hP : d.IsProperFlagPair FW FV) (g : ↥d.G) :
    d.IsProperFlagPair (FW.conj (d.fst g)) (FV.conj (d.snd g)) := fun h => hP <| by
  rw [whittB_conj] at h
  refine Subgroup.map_injective (MulAut.conj g).injective (h.trans ?_)
  exact (Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective).symm

/-- **Conjugates of a strongly cuspidal function are strongly cuspidal** (Waldspurger 2010, §5.1,
p. 1195, "Si `f` est très cuspidale, `^g f` l'est pour tout `g ∈ G(F)`"), in the form
`∫_{U(F)} f(g⁻¹ p u g) du = 0` for `p ∈ P(F)`: conjugation by `g⁻¹` carries `P`, `U` and a Haar
measure of `U(F)` to `g⁻¹Pg`, `g⁻¹Ug` and a Haar measure of its points. -/
theorem integral_conj_eq_zero_of_isStronglyCuspidalInline {f : ↥d.G → ℂ}
    (hcusp : IsStronglyCuspidalInline d f) (hP : d.IsProperFlagPair FW FV) {p : ↥d.G}
    (hp : p ∈ d.whittB FW FV) (g : ↥d.G) :
    ∫ u : ↥(d.whittU FW FV), f (g⁻¹ * (p * u) * g) ∂Measure.haar = 0 := by
  let e : ↥(d.whittU FW FV) ≃ₜ* ↥(d.whittU (FW.conj (d.fst g⁻¹)) (FV.conj (d.snd g⁻¹))) :=
    ((TauCeti.ContinuousAut.conj g⁻¹).subgroupMap (d.whittU FW FV)).trans
      (subgroupEquivOfEqCME (d.whittU_conj FW FV g⁻¹).symm)
  have he : ∀ u, ((e u : ↥(d.whittU (FW.conj (d.fst g⁻¹)) (FV.conj (d.snd g⁻¹)))) : ↥d.G) =
      g⁻¹ * u * g⁻¹⁻¹ := fun _ => rfl
  have hp' : g⁻¹ * p * g⁻¹⁻¹ ∈ d.whittB (FW.conj (d.fst g⁻¹)) (FV.conj (d.snd g⁻¹)) := by
    rw [whittB_conj]; exact ⟨p, hp, rfl⟩
  have hH : ((Measure.haar : Measure ↥(d.whittU FW FV)).map e).IsHaarMeasure :=
    e.toMulEquiv.isHaarMeasure_map _ e.continuous e.symm.continuous
  have h0 := hcusp _ _ (hP.conj g⁻¹) _ hp'
  calc ∫ u : ↥(d.whittU FW FV), f (g⁻¹ * (p * u) * g) ∂Measure.haar
      = ∫ u, f (g⁻¹ * p * g⁻¹⁻¹ * (e u : ↥d.G)) ∂Measure.haar := by
        refine integral_congr_ae (.of_forall fun u => congrArg f ?_)
        rw [he]; group
    _ = ∫ v, f (g⁻¹ * p * g⁻¹⁻¹ * (v : ↥d.G)) ∂(Measure.haar.map e) :=
        (e.toHomeomorph.measurableEmbedding.integral_map
          fun v : ↥(d.whittU (FW.conj (d.fst g⁻¹)) (FV.conj (d.snd g⁻¹))) =>
            f (g⁻¹ * p * g⁻¹⁻¹ * (v : ↥d.G))).symm
    _ = 0 := by
        rw [Measure.isMulLeftInvariant_eq_smul (Measure.haar.map e) Measure.haar,
          integral_smul_nnreal_measure, h0, smul_zero]

/-- **The inner integral over `U(F)` vanishes** (Waldspurger 2010, proof of Lemme 5.2, p. 1196,
"l'intégrale intérieure sur `U(F)` est nulle puisque `f` est très cuspidale"): for `f` strongly
cuspidal, `P = MU` proper, `x ∈ P(F)` regular and `g ∈ G(F)`,
`∫_{U(F)} f((u g)⁻¹ x (u g)) du = 0`.  The homeomorphism `τ(u) = x⁻¹ u⁻¹ x u` carries Haar measure
to a multiple of itself (`exists_map_haar_eq_smul_of_twisted`), so this is a multiple of
`∫_{U(F)} f(g⁻¹ x u g) du`. -/
theorem integral_whittU_conj_eq_zero {f : ↥d.G → ℂ} (hcusp : IsStronglyCuspidalInline d f)
    (hx : x ∈ regularSet d.G d.lie) (hP : d.IsProperFlagPair FW FV) (hxP : x ∈ d.whittB FW FV)
    (g : ↥d.G) :
    ∫ u : ↥(d.whittU FW FV), f (((u : ↥d.G) * g)⁻¹ * x * (u * g)) ∂Measure.haar = 0 := by
  have := isMulRightInvariant_haar_whittU FW FV
  obtain ⟨τ, hτ⟩ := exists_homeomorph_twistedConj hx hxP
  obtain ⟨c, -, -, hc⟩ := exists_map_haar_eq_smul_of_twisted (conjInvU hxP) τ fun u v =>
    Subtype.ext <| by
      change ((τ (u * v) : ↥(d.whittU FW FV)) : ↥d.G) =
        (x⁻¹ * (v : ↥d.G) * x)⁻¹ * (τ u : ↥d.G) * v
      rw [hτ, hτ, Subgroup.coe_mul]
      group
  calc ∫ u : ↥(d.whittU FW FV), f (((u : ↥d.G) * g)⁻¹ * x * (u * g)) ∂Measure.haar
      = ∫ u, f (g⁻¹ * (x * (τ u : ↥d.G)) * g) ∂Measure.haar := by
        refine integral_congr_ae (.of_forall fun u => congrArg f ?_)
        rw [hτ]; group
    _ = ∫ w, f (g⁻¹ * (x * (w : ↥d.G)) * g) ∂(Measure.haar.map τ) :=
        (τ.measurableEmbedding.integral_map
          fun w : ↥(d.whittU FW FV) => f (g⁻¹ * (x * (w : ↥d.G)) * g)).symm
    _ = 0 := by
        rw [hc, integral_smul_measure,
          integral_conj_eq_zero_of_isStronglyCuspidalInline hcusp hP hxP g, smul_zero]

/-! ## 5. Compactness, and the integral over `G(F)` -/

/-- **`u` stays in a compact set when `u⁻¹ x u` does**, for `x ∈ P(F)` regular and `u ∈ U(F)`. -/
theorem exists_isCompact_of_conj_mem_of_mem_whittU (hx : x ∈ regularSet d.G d.lie)
    (hxP : x ∈ d.whittB FW FV) {C : Set ↥d.G} (hC : IsCompact C) :
    ∃ C₁ : Set ↥d.G, IsCompact C₁ ∧ ∀ u ∈ d.whittU FW FV, u⁻¹ * x * u ∈ C → u ∈ C₁ := by
  obtain ⟨τ, hτ⟩ := exists_homeomorph_twistedConj hx hxP
  have hpre : IsCompact ((Subtype.val : ↥(d.whittU FW FV) → ↥d.G) ⁻¹' ((x⁻¹ * ·) '' C)) :=
    (d.isClosed_whittU FW FV).isClosedEmbedding_subtypeVal.isCompact_preimage
      (hC.image (by fun_prop))
  refine ⟨Subtype.val '' (τ.symm '' ((Subtype.val : ↥(d.whittU FW FV) → ↥d.G) ⁻¹'
    ((x⁻¹ * ·) '' C))), (hpre.image τ.symm.continuous).image continuous_subtypeVal,
    fun u hu huC => ⟨⟨u, hu⟩, ⟨τ ⟨u, hu⟩, ⟨_, huC, ?_⟩, τ.symm_apply_apply _⟩, rfl⟩⟩
  rw [hτ]
  simp only [mul_assoc]

/-- **The product map `U(F) × G_x(F) → G(F)` is proper** for `x` regular with `G_x ⊆ P`: if `u c`
lies in a compact set, then so do `c ∈ G_x(F)` and `u ∈ U(F)`.  With `u c = c u'`, the element
`u'⁻¹ x u' = (u c)⁻¹ x (u c)` lies in a compact set, hence so does `u'`. -/
theorem exists_isCompact_of_mul_mem (hx : x ∈ regularSet d.G d.lie)
    (hc : d.centG x ≤ d.whittB FW FV) {C : Set ↥d.G} (hC : IsCompact C) :
    ∃ C₁ : Set ↥d.G, IsCompact C₁ ∧ ∀ c ∈ d.centG x, ∀ u ∈ d.whittU FW FV, u * c ∈ C →
      c ∈ C₁ ∧ u ∈ C₁ := by
  have hxP : x ∈ d.whittB FW FV := hc (Subgroup.mem_centralizer_singleton_iff.2 rfl)
  obtain ⟨D, hD, hDu⟩ := exists_isCompact_of_conj_mem_of_mem_whittU hx hxP
    (hC.image (f := fun g => g⁻¹ * x * g) (by fun_prop))
  have hE : IsCompact (C * D⁻¹) := hC.mul hD.inv
  refine ⟨C * D⁻¹ ∪ C * (C * D⁻¹)⁻¹, hE.union (hC.mul hE.inv), fun c hcx u hu huc => ?_⟩
  have hu' : c⁻¹ * u * c ∈ D := by
    refine hDu _ (inv_mul_mul_mem_whittU (hc hcx) hu) ⟨u * c, huc, ?_⟩
    have e : c⁻¹ * u * c = c⁻¹ * (u * c) := by group
    change (u * c)⁻¹ * x * (u * c) = _
    rw [e, d.conj_mul_of_mem_centG x ((d.centG x).inv_mem hcx)]
  have hcE : c ∈ C * D⁻¹ := ⟨u * c, huc, _, Set.inv_mem_inv.2 hu', by group⟩
  exact ⟨.inl hcE, .inr ⟨u * c, huc, c⁻¹, Set.inv_mem_inv.2 hcE, by group⟩⟩

/-- **A left `U(F)`-invariant cutoff for the orbital integral at `x`**: for `x` regular with
`G_x ⊆ P = MU` and `f` of compact support there is a continuous left `U(F)`-invariant `α`,
supported in `U(F) K` for a compact `K`, with `∫_{G_x(F)} α(c g) dc = 1` whenever
`f(g⁻¹ x g) ≠ 0`. -/
theorem exists_whittU_invariant_cutoff (hx : x ∈ regularSet d.G d.lie)
    (hc : d.centG x ≤ d.whittB FW FV) {f : ↥d.G → ℂ} (hf : HasCompactSupport f)
    (μ : Measure ↥(d.centG x)) [μ.IsHaarMeasure] :
    ∃ α : ↥d.G → ℝ, Continuous α ∧ (∀ u ∈ d.whittU FW FV, ∀ g, α (u * g) = α g) ∧
      (∃ K : Set ↥d.G, IsCompact K ∧ ∀ g, α g ≠ 0 → ∃ u ∈ d.whittU FW FV, ∃ k ∈ K, g = u * k) ∧
      ∀ g, f (g⁻¹ * x * g) ≠ 0 → ∫ c : ↥(d.centG x), α ((c : ↥d.G) * g) ∂μ = 1 := by
  have := isMulRightInvariant_of_mem_regularSet hx μ
  have := isMulRightInvariant_haar_whittU FW FV
  obtain ⟨X, hX, hXs⟩ := exists_isCompact_conj_mem hx.1 hf
  obtain ⟨α, hαc, -, hαU, hαK, hα1⟩ := exists_continuous_invariant_cutoff
    (d.isClosed_centG x) (d.isClosed_whittU FW FV)
    (fun c hcx u hu => by
      simpa using inv_mul_mul_mem_whittU ((d.whittB FW FV).inv_mem (hc hcx)) hu)
    μ Measure.haar
    (fun C hC => by
      obtain ⟨D, hD, hDs⟩ := exists_isCompact_of_mul_mem hx hc hC
      exact ⟨D, hD, fun c hcx u hu h => (hDs c hcx u hu h).1⟩) hX
  refine ⟨α, hαc, hαU, hαK, fun g hg => ?_⟩
  obtain ⟨c₀, hc₀, k, hk, rfl⟩ := hXs g (subset_tsupport f hg)
  rw [← hα1 k hk]
  simpa [mul_assoc] using
    integral_mul_right_eq_self (μ := μ) (fun c : ↥(d.centG x) => α (c * k)) ⟨c₀, hc₀⟩

/-- **`∫_{G(F)} f(g⁻¹ x g) ψ(g) dg = 0`** for `f ∈ C_c^∞(G(F))` strongly cuspidal, `P = MU` proper,
`x ∈ P(F)` regular, and `ψ` continuous, left `U(F)`-invariant and supported in `U(F) K` for a
compact `K`; the integrand has compact support.  By Weil's formula for `U(F)\G(F)` the integral
contains `∫_{U(F)} f((u g)⁻¹ x (u g)) du = 0` (`integral_whittU_conj_eq_zero`). -/
theorem integral_conj_mul_eq_zero_of_invariant {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G)
    (hcusp : IsStronglyCuspidalInline d f) (hx : x ∈ regularSet d.G d.lie)
    (hP : d.IsProperFlagPair FW FV) (hxP : x ∈ d.whittB FW FV) {ψ : ↥d.G → ℂ}
    (hψ : Continuous ψ) (hψU : ∀ u ∈ d.whittU FW FV, ∀ g, ψ (u * g) = ψ g) {K : Set ↥d.G}
    (hK : IsCompact K) (hψK : ∀ g, ψ g ≠ 0 → ∃ u ∈ d.whittU FW FV, ∃ k ∈ K, g = u * k) :
    HasCompactSupport (fun g => f (g⁻¹ * x * g) * ψ g) ∧
      ∫ g, f (g⁻¹ * x * g) * ψ g ∂Measure.haar = 0 := by
  have := isMulRightInvariant_haar_whittU FW FV
  have hfc : Continuous f := hf.1.continuous
  set Φ : ↥d.G → ℂ := fun g => f (g⁻¹ * x * g) * ψ g with hΦ
  have hΦc : Continuous Φ := (hfc.comp (by fun_prop)).mul hψ
  -- compact support: `g = u k` and `u⁻¹ x u ∈ K (supp f) K⁻¹`
  have hsupp : HasCompactSupport Φ := by
    obtain ⟨D, hD, hDu⟩ := exists_isCompact_of_conj_mem_of_mem_whittU hx hxP
      ((hK.mul hf.2).mul hK.inv)
    refine HasCompactSupport.intro (hD.mul hK) fun g hg => ?_
    by_contra hne
    obtain ⟨u, hu, k, hk, rfl⟩ := hψK g (right_ne_zero_of_mul hne)
    refine hg ⟨u, hDu u hu ⟨k * ((u * k)⁻¹ * x * (u * k)), ⟨k, hk, _, subset_tsupport f
      (left_ne_zero_of_mul hne), rfl⟩, k⁻¹, Set.inv_mem_inv.2 hk, ?_⟩, k, hk, rfl⟩
    group
  have hemb : ∀ g : ↥d.G, IsClosedEmbedding fun u : ↥(d.whittU FW FV) => (u : ↥d.G) * g :=
    fun g => (Homeomorph.mulRight g).isClosedEmbedding.comp
      (d.isClosed_whittU FW FV).isClosedEmbedding_subtypeVal
  have hfib : ∀ g, ∫ u : ↥(d.whittU FW FV), Φ ((u : ↥d.G) * g) ∂Measure.haar = 0 := fun g => by
    simp only [hΦ, hψU _ (Subtype.prop _)]
    rw [integral_mul_const, integral_whittU_conj_eq_zero hcusp hx hP hxP g, zero_mul]
  refine ⟨hsupp, ?_⟩
  have hW := (d.quotMeasureOn_spec (d.whittU FW FV) (d.isClosed_whittU FW FV)
    Measure.haar).integral_complex Φ hΦc hsupp
    (fun q => (hΦc.comp (hemb _).continuous).integrable_of_hasCompactSupport
      (hsupp.comp_isClosedEmbedding (hemb _)))
    (by simp only [Subgroup.coe_subtype, hfib]; exact integrable_zero _ _ _)
  rw [hW]
  simp only [Subgroup.coe_subtype, hfib, integral_zero]

end GGPData

end GSpinGGP
