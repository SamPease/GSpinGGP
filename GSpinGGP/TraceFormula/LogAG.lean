/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ExpConjSmall

/-!
# The logarithm of `A_G(F)·H(F)` on conjugates of small elements

For triples without a hyperbolic-plane factor, `A_G(F)` is the group of pairs of scalars
`(c₁, c₂)`, so `A_G(F)·H(F)` has Lie algebra `𝔷 ⊕ 𝔥⁰` near `1` (`𝔷 = F(1,0) ⊕ F(0,1)`):

* `eventually_exists_sub_mem_lieH0_of_mul_AG`: for `W` near `0` with `e^W ∈ A_G(F)·H(F)`,
  `W − (t₁, t₂) ∈ 𝔥⁰` for scalars `t₁, t₂`;
* `exists_nhds_mem_lieH0_of_mul_AG_of_conj`: for `X ∈ 𝔤⁰` conjugate to a small element with
  `e^X ∈ A_G(F)·H(F)`, `X ∈ 𝔥⁰` (powers `e^{m^k X}` with `‖m‖ < 1`, and `𝔤⁰ ∩ 𝔷 = 0`);
* `exists_nhds_mem_H_of_mul_AG_of_conj`: then `e^X ∈ H(F)` and the `A_G(F)`-factor lies in
  `A_G(F) ∩ H(F) = A_{G,H}(F)`, so `H(F) ∩ A_G(F)·exp(ω) = A_{G,H}(F)·exp(ω ∩ 𝔥⁰(F))` on such sets.

These are the steps of `K(f, x) = K^Lie(f_ω, x)` (Thesis Prop 12.4.1(i), BP (3.3.2) on `H`)
identifying the support of the integrand of `K(f, x)` with the image of `ω ∩ 𝔥⁰(F)`.
-/

noncomputable section

open Topology Filter CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- Without hyperbolic planes, the elements of `A_G(F)` act trivially on `V` through both
`g ↦ P(g_V)` and `g ↦ P(φ(g_W))`. -/
theorem specP_snd_eq_one_and_specP_incl_fst_eq_one_of_mem_AG (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {a : ↥d.G} (ha : a ∈ d.AG) :
    specP d.QV (d.snd a) = 1 ∧ specP d.QV (d.incl (d.fst a)) = 1 := by
  classical
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := ha
  have hW' : splitCentralGSpin d.QW = (scalarGSpin d.QW).range := by
    simp [splitCentralGSpin, hW]
  have hV' : splitCentralGSpin d.QV = (scalarGSpin d.QV).range := by
    simp [splitCentralGSpin, hV]
  rw [hW'] at hp1
  rw [hV'] at hp2
  obtain ⟨c₁, hc₁⟩ := hp1
  obtain ⟨c₂, hc₂⟩ := hp2
  refine ⟨?_, ?_⟩
  · rw [snd_pair, ← hc₂, specP_scalarGSpin_eq_one]
  · rw [fst_pair, ← hc₁, incl_scalarGSpin, specP_scalarGSpin_eq_one]

/-- **`Lie(A_G·H) = 𝔷 ⊕ 𝔥⁰` near `0`, the logarithm direction** (Thesis §5.2; without hyperbolic
planes, `A_G(F)` is the pairs of scalars): for `W` near `0` with `e^W = a h`, `a ∈ A_G(F)`,
`h ∈ H(F)`, `W − (t₁, t₂) ∈ 𝔥⁰` for scalars `t₁, t₂`.  As in
`eventually_exists_sub_algebraMap_mem_lieH0`, write `W = (a₁ + S₁, a₂ + S₂)` with `aᵢ` scalars and
`Sᵢ ∈ so`; in `End V × End V`, the pairs `(A, B)` stabilizing the flag and `Z_rᗮ` with `B − A`
flag-raising form a subalgebra containing `(P(φ(g_W)), P(g_V)) = (e^{ad φ W₁}, e^{ad W₂})` for
`g = a h` (scalars act trivially on `V`), hence `(ad φ W₁, ad W₂)`, so `S₂ − φ S₁ ∈ 𝔫`. -/
theorem eventually_exists_sub_mem_lieH0_of_mul_AG (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) :
    ∀ᶠ W in 𝓝 (0 : d.ambient), ∀ a ∈ d.AG, ∀ h ∈ d.H,
      (((a * h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F W →
      ∃ t₁ t₂ : F, W - (algebraMap F (CliffordAlgebra d.QW) t₁,
        algebraMap F (CliffordAlgebra d.QV) t₂) ∈ d.lieH0 := by
  haveI : IsModuleTopology F (Module.End F d.V) := ⟨rfl⟩
  haveI := isTopologicalRing_of_moduleTopology F (Module.End F d.V)
  haveI : Module.Finite F (Module.End F d.V × Module.End F d.V) := inferInstance
  haveI : IsModuleTopology F (Module.End F d.V × Module.End F d.V) := inferInstance
  obtain ⟨U₂, hU₂, hR⟩ :=
    exists_nhds_mem_of_expA_mem F (A := Module.End F d.V × Module.End F d.V)
  have hp1 := eventually_map_expA (F := F) (A := Module.End F d.V × Module.End F d.V)
    (LinearMap.fst F (Module.End F d.V) (Module.End F d.V)) (fun X n => Prod.pow_fst X n)
  have hp2 := eventually_map_expA (F := F) (A := Module.End F d.V × Module.End F d.V)
    (LinearMap.snd F (Module.End F d.V) (Module.End F d.V)) (fun X n => Prod.pow_snd X n)
  let φ := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  -- the subalgebra `R ⊆ End V × End V`
  let S := flagStabEnd d.flag
  let R : Subalgebra F (Module.End F d.V × Module.End F d.V) :=
    { carrier := {p | p ∈ S.prod S ∧ p.2 - p.1 ∈ flagRaising d.flag}
      mul_mem' := by
        rintro p q ⟨hp, hp3⟩ ⟨hq, hq3⟩
        refine ⟨(S.prod S).mul_mem hp hq, ?_⟩
        have e : (p * q).2 - (p * q).1 = (p.2 - p.1) * q.2 + p.1 * (q.2 - q.1) := by
          simp only [Prod.snd_mul, Prod.fst_mul]; rw [sub_mul, mul_sub]; abel
        rw [e]
        exact add_mem (mul_mem_flagRaising_of_mem_flagRaising hp3 hq.2)
          (mul_mem_flagRaising_of_mem_flagStabEnd hp.1 hq3)
      add_mem' := by
        rintro p q ⟨hp, hp3⟩ ⟨hq, hq3⟩
        refine ⟨(S.prod S).add_mem hp hq, ?_⟩
        have e : (p + q).2 - (p + q).1 = (p.2 - p.1) + (q.2 - q.1) := by
          simp only [Prod.snd_add, Prod.fst_add]; abel
        rw [e]; exact add_mem hp3 hq3
      algebraMap_mem' := fun c => by
        refine ⟨(S.prod S).algebraMap_mem c, ?_⟩
        rw [Prod.algebraMap_apply, sub_self]; exact zero_mem _ }
  -- the continuous linear maps `W ↦ (ad φ W₁, ad W₂)` and `W ↦ φ W₁`
  let ψl : d.ambient →ₗ[F] Module.End F d.V × Module.End F d.V :=
    ((adV d.QV) ∘ₗ φ.toLinearMap ∘ₗ LinearMap.fst F _ _).prod
      ((adV d.QV) ∘ₗ LinearMap.snd F _ _)
  have hψc : Continuous ψl := IsModuleTopology.continuous_of_linearMap _
  let M : d.ambient →ₗ[F] CliffordAlgebra d.QV := φ.toLinearMap ∘ₗ LinearMap.fst F _ _
  have hMc : Continuous M := IsModuleTopology.continuous_of_linearMap _
  have e1 := (hψc.tendsto' 0 0 (map_zero _)).eventually
    ((hp1.and hp2).and (show ∀ᶠ p in 𝓝 (0 : Module.End F d.V × Module.End F d.V), p ∈ U₂ from hU₂))
  have hmap := eventually_map_expA (F := F) (A := CliffordAlgebra d.QW)
    (B := CliffordAlgebra d.QV) φ.toLinearMap (fun X n => map_pow φ X n)
  have e2 := (_root_.continuous_fst.tendsto (0 : d.ambient)).eventually hmap
  have e3 := (hMc.tendsto' 0 0 (map_zero M)).eventually
    (eventually_specP_eq_expA_adV (F := F) d.QV)
  have e4 := (_root_.continuous_snd.tendsto (0 : d.ambient)).eventually
    (eventually_specP_eq_expA_adV (F := F) d.QV)
  filter_upwards [e1, e2, e3, e4, eventually_expA_ambient d, eventually_mem_lie_of_expA_mem d]
    with W h1 h2 h3 h4 h0 hlie a ha h hH hh
  set g : ↥d.G := a * h with hgdef
  obtain ⟨hAs, hAi⟩ := d.specP_snd_eq_one_and_specP_incl_fst_eq_one_of_mem_AG hW hV ha
  have hfst : (((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      expA F W.1 := by rw [← h0.1, ← hh]; rfl
  have hsnd : (((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
      expA F W.2 := by rw [← h0.2, ← hh]; rfl
  have hincl : (((d.incl (d.fst g) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) = φ (((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) := by
    rw [incl, GSpin.coe_map]
  -- split `Wᵢ = aᵢ + Sᵢ`
  have hW1 : W.1 ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔ (soSub d.QW).toSubmodule := by
    rw [← gspin_eq_span_one_sup_soSub]; exact (hlie g hh).1
  have hW2 : W.2 ∈ Submodule.span F {(1 : CliffordAlgebra d.QV)} ⊔ (soSub d.QV).toSubmodule := by
    rw [← gspin_eq_span_one_sup_soSub]; exact (hlie g hh).2
  obtain ⟨a₁, ha₁, S₁, hS₁, hW1e⟩ := Submodule.mem_sup.mp hW1
  obtain ⟨a₂, ha₂, S₂, hS₂, hW2e⟩ := Submodule.mem_sup.mp hW2
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp ha₂
  rw [← hc₁, ← Algebra.algebraMap_eq_smul_one] at hW1e
  rw [← hc₂, ← Algebra.algebraMap_eq_smul_one] at hW2e
  have hS₁' : S₁ ∈ soSub d.QW := hS₁
  have hS₂' : S₂ ∈ soSub d.QV := hS₂
  have hφS₁ : φ S₁ ∈ soSub d.QV := map_mem_soSub d.nondeg _ hS₁'
  have hφW1 : φ W.1 = algebraMap F _ c₁ + φ S₁ := by
    rw [← hW1e, map_add, AlgHom.commutes]
  have hone : ∀ c : F, algebraMap F (CliffordAlgebra d.QV) c ∈ gspin d.QV := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]; exact (gspin d.QV).smul_mem c (one_mem_gspin d.QV)
  -- `P(φ(g_W)) = P(φ(h_W))` and `P(g_V) = P(h_V)`
  have hPi : specP d.QV (d.incl (d.fst g)) = specP d.QV (d.incl (d.fst h)) := by
    rw [hgdef, map_mul, map_mul, map_mul, hAi, one_mul]
  have hPs : specP d.QV (d.snd g) = specP d.QV (d.snd h) := by
    rw [hgdef, map_mul, map_mul, hAs, one_mul]
  have hPa : ((specP d.QV (d.incl (d.fst g)) : d.V ≃ₗ[F] d.V) : Module.End F d.V) =
      expA F (adV d.QV (φ W.1)) := by
    refine h3 (show φ W.1 ∈ gspin d.QV by rw [hφW1]; exact add_mem (hone c₁) hφS₁.1) _ ?_
    rw [hincl, hfst]; exact h2
  have hPb : ((specP d.QV (d.snd g) : d.V ≃ₗ[F] d.V) : Module.End F d.V) =
      expA F (adV d.QV W.2) :=
    h4 (by rw [← hW2e]; exact add_mem (hone c₂) hS₂'.1) _ hsnd
  have hψW : ψl W = (adV d.QV (φ W.1), adV d.QV W.2) := rfl
  have hRexp : expA F (ψl W) ∈ R := by
    rw [show expA F (ψl W) = (expA F (ψl W).1, expA F (ψl W).2) from Prod.ext h1.1.1 h1.1.2,
      hψW]
    dsimp only
    rw [← hPa, ← hPb, hPi, hPs]
    exact ⟨⟨specP_mem_flagStabEnd (d.incl_mem_flagStab _),
      specP_mem_flagStabEnd (d.snd_mem_flagStab hH)⟩,
      d.specP_snd_sub_specP_incl_fst_mem_flagRaising hH⟩
  have hI : adV d.QV W.2 - adV d.QV (φ W.1) ∈ flagRaising d.flag := by
    have := (hR _ h1.2 R hRexp).2; rwa [hψW] at this
  have had : adV d.QV (S₂ - φ S₁) = adV d.QV W.2 - adV d.QV (φ W.1) := by
    rw [hφW1, ← hW2e, map_add, map_add, adV_algebraMap, adV_algebraMap, map_sub]; abel
  refine ⟨c₁, c₂, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change W.1 - algebraMap F _ c₁ ∈ soSub d.QW
    rw [← hW1e, add_sub_cancel_left]; exact hS₁'
  · change W.2 - algebraMap F _ c₂ ∈ soSub d.QV
    rw [← hW2e, add_sub_cancel_left]; exact hS₂'
  · change (W.2 - algebraMap F _ c₂) - φ (W.1 - algebraMap F _ c₁) ∈ lieFlagUnip d.flag
    rw [← hW2e, ← hW1e, add_sub_cancel_left, add_sub_cancel_left]
    refine ⟨sub_mem hS₂' hφS₁, fun i v hv => ?_, fun v hv => ?_⟩
    · rw [had]; exact (mem_flagRaising.1 hI).1 i v hv
    · rw [had]; exact (mem_flagRaising.1 hI).2 v hv

/-- **`e^X ∈ A_G(F)·H(F)` forces `X ∈ 𝔥⁰` for `X ∈ 𝔤⁰` conjugate to a small element** (no
hyperbolic planes).  With `‖m‖ < 1` and `n = m^k`,
`e^{nX} = (e^X)^n = a^{-n} (a e^X)^n ∈ A_G(F)·H(F)` (`exists_nhds_expA_nsmul_conj`; `a` is
central) and `nX → 0`, so
`nX ∈ 𝔥⁰ ⊕ 𝔷` (`eventually_exists_sub_mem_lieH0_of_mul_AG`); as `nX ∈ 𝔤⁰` and `𝔤⁰ ∩ 𝔷 = 0`,
`nX ∈ 𝔥⁰`. -/
theorem exists_nhds_mem_lieH0_of_mul_AG_of_conj (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (g₀ : ↥d.G), ∀ Y ∈ ω₀,
      ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lie0 →
      ∀ a ∈ d.AG, ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) =
        expA F (((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)) →
      a * g ∈ d.H →
      ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lieH0 := by
  obtain ⟨U, hU, hpow⟩ := exists_nhds_expA_nsmul_conj F (A := d.ambient)
  obtain ⟨U₁, hU₁, hlog⟩ := (d.eventually_exists_sub_mem_lieH0_of_mul_AG hW hV).exists_mem
  refine ⟨U, hU, fun g₀ Y hY hX0 a ha g hg hag => ?_⟩
  set X := ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)
  obtain ⟨m, hm0, hm1⟩ := exists_natCast_norm_lt_one F
  have ht : Tendsto (fun k : ℕ => ((m : F) ^ k) • X) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm1).smul_const X
    rwa [zero_smul] at this
  obtain ⟨k, hk⟩ := (ht.eventually_mem hU₁).exists
  have hn : ((m : F) ^ k) • X = (m ^ k : ℕ) • X := by
    rw [← Nat.cast_smul_eq_nsmul F, Nat.cast_pow]
  rw [hn] at hk
  -- `g^n = a^{-n} (a g)^n`
  have hcomm : Commute a g := Subgroup.mem_center_iff.mp (d.AG_le_center ha) g |>.symm
  have hgn : g ^ (m ^ k) = (a⁻¹) ^ (m ^ k) * (a * g) ^ (m ^ k) := by
    rw [hcomm.mul_pow, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
  have hval : ((((a⁻¹) ^ (m ^ k) * (a * g) ^ (m ^ k) : ↥d.G)) : d.ambientˣ) =
      expA F ((m ^ k : ℕ) • X) := by
    rw [← hgn, hpow (g₀ : d.ambientˣ) Y hY, ← hg]
    simp
  obtain ⟨t₁, t₂, ht'⟩ := hlog _ hk _ (d.AG.pow_mem (d.AG.inv_mem ha) _) _
    (d.H.pow_mem hag _) hval
  -- the scalars vanish: `nX ∈ 𝔤⁰`
  have hnX : (m ^ k : ℕ) • X ∈ d.lie0 := d.lie0.smul_of_tower_mem _ hX0
  have hz : (algebraMap F (CliffordAlgebra d.QW) t₁, algebraMap F (CliffordAlgebra d.QV) t₂) ∈
      d.lie0 := by
    have e : (algebraMap F (CliffordAlgebra d.QW) t₁, algebraMap F (CliffordAlgebra d.QV) t₂) =
        (m ^ k : ℕ) • X - ((m ^ k : ℕ) • X - (algebraMap F (CliffordAlgebra d.QW) t₁,
          algebraMap F (CliffordAlgebra d.QV) t₂)) := by abel
    rw [e]; exact sub_mem hnX (d.lieH0_le_lie0 ht')
  have h1 : t₁ = 0 := eq_zero_of_algebraMap_mem_soSub hz.1
  have h2 : t₂ = 0 := eq_zero_of_algebraMap_mem_soSub hz.2
  rw [h1, h2, map_zero, map_zero, Prod.mk_zero_zero, sub_zero, ← hn] at ht'
  have hne : ((m : F) ^ k) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hm0)
  have e : X = ((m : F) ^ k)⁻¹ • (((m : F) ^ k) • X) := by
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [e]
  exact d.lieH0.smul_mem _ ht'

/-- **`H(F) ∩ A_G(F)·exp(ω) = A_{G,H}(F)·exp(ω ∩ 𝔥⁰)` on conjugates of small elements** (no
hyperbolic planes): if `a e^X ∈ H(F)` with `a ∈ A_G(F)` and `X ∈ 𝔤⁰` conjugate to a small element,
then `X ∈ 𝔥⁰`, `e^X ∈ H(F)` (`mem_H_of_expA`) and `a ∈ A_G(F) ∩ H(F) = A_{G,H}(F)` (`AG_inf_H`). -/
theorem exists_nhds_mem_H_of_mul_AG_of_conj (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ X ∈ d.lie0,
      (∃ (g₀ : ↥d.G), ∃ Y ∈ ω₀,
        X = ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ a ∈ d.AG, ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F X → a * g ∈ d.H →
      X ∈ d.lieH0 ∧ g ∈ d.H ∧ a ∈ d.AGH := by
  obtain ⟨U, hU, hmem⟩ := d.exists_nhds_mem_lieH0_of_mul_AG_of_conj hW hV
  refine ⟨U, hU, fun X hX ⟨g₀, Y, hY, hXY⟩ a ha g hg hag => ?_⟩
  subst hXY
  have hXh := hmem g₀ Y hY hX a ha g hg hag
  have hgH : g ∈ d.H := d.mem_H_of_expA hXh hg
  refine ⟨hXh, hgH, ?_⟩
  rw [← d.AG_inf_H]
  refine ⟨ha, ?_⟩
  have e : a = (a * g) * g⁻¹ := by group
  rw [e]
  exact d.H.mul_mem hag (d.H.inv_mem hgH)

end GGPData

end GSpinGGP
