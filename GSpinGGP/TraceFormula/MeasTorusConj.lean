/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ExpCompatT
import GSpinGGP.TraceFormula.ExpConjSmall
import GSpinGGP.TraceFormula.LuoTorus

/-!
# `dX` on `𝔱⁰(F)` and the probability measure of `T(F)/A_{G,H}(F)` on conjugates of a small ball

For a torus `T = T_x` of `Γ(G,H)` the measure `measLieTorus T` on `𝔱⁰(F)` is defined by
`dX(S) = vol(e^S A_{G,H}(F))` for `S` in some neighbourhood of `0` (`IsExpCompatT`, BP §1.6,
§11.1). This file extends the identity to every measurable `S ⊆ 𝔱⁰(F)` whose elements are
`GSpin(W)(F)`-conjugate into a fixed neighbourhood `ω₀` of `0`, with `ω₀` independent of the torus
(the torus analogue of `TraceFormula/MeasH0Conj.lean`):

* `mem_torusOf_of_expA`: `e^X ∈ T_x` as soon as `e^X ∈ GSpin(W)(F)`, for `X ∈ 𝔱⁰`;
* `exists_nhds_exists_mem_torusOf_eq_expA_conj`, `exists_nhds_exists_conj_sub_mem_lieTorus`:
  the `exp` and `log` directions between `g⁻¹ 𝔱⁰ g` and `g⁻¹ T g` near `0`, uniformly in `g` and
  in the torus;
* `exists_nhds_eq_of_expA_eq_mul_scalarsIn`: `X ↦ e^X A_{G,H}(F)` is injective on the elements of
  `𝔱⁰(F)` conjugate into a fixed neighbourhood of `0`;
* `exists_nhds_measLieTorus_eq_probHaar_image_of_conj_mem`: the identity on sets conjugate into
  the ball by one `g` (the explicit-radius chart `exists_expA_chart_of_dual` for `T(F)` embedded
  by `t ↦ g⁻¹ t g`, and uniqueness of Haar measures);
* `measurableSet_image_and_measLieTorus_eq_probHaar_image_of_conj_small`: the identity for every
  `S` conjugate into the ball element by element (countable gluing);
* `measurableSet_image_and_measLieTorus_eq_probHaar_image_of_diagLie_conj_small`: the same for
  `S` whose elements `X` have `(X, X) ∈ 𝔤⁰(F)` conjugate into a small ball by `G(F)` (the
  smallness condition of the descent neighbourhoods of `TraceFormula/DescentNbhd.lean`).
-/

noncomputable section

open MeasureTheory Topology Filter CliffordAlgebra

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`e^X ∈ T_x` for `X ∈ 𝔱⁰` with `e^X ∈ GSpin(W)(F)`** (no smallness): `e^X` commutes with
`x`, as `X` does, and fixes `W'_x`, as `X` kills it. -/
theorem mem_torusOf_of_expA {x : ↥(GSpin d.QW)} {X : CliffordAlgebra d.QW}
    (hX : X ∈ d.lieTorus (d.torusOf x)) {g : ↥(GSpin d.QW)}
    (hg : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X) :
    g ∈ d.torusOf x := by
  set T := d.torusOf x with hT
  have hxT : x ∈ T := d.self_mem_torusOf x
  have hcomm : ∀ y : CliffordAlgebra d.QW, Commute y X → Commute y (expA F X) :=
    fun y h => commute_expA_of_commute (F := F) h
  refine ⟨Subgroup.mem_centralizer_iff.mpr fun h hh => ?_, fun w hw => ?_⟩
  · rw [Set.mem_singleton_iff] at hh
    subst hh
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [hg]
    exact (hcomm _ (hX.2.1 h hxT)).eq
  · have hwc : w ∈ commonFixed T := by
      refine (Submodule.mem_iInf _).mpr fun t => ?_
      have := t.2.2 w hw
      exact LinearMap.mem_ker.mpr (by simp [this])
    have had := hX.2.2 w hwc
    have hc : Commute (CliffordAlgebra.ι d.QW w) X := by
      have := ι_adV hX.1.1 w
      rw [had, map_zero] at this
      exact (sub_eq_zero.mp this.symm).symm
    apply CliffordAlgebra.ι_injective d.QW
    have e : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * CliffordAlgebra.ι d.QW w =
        CliffordAlgebra.ι d.QW w * ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [hg]; exact (hcomm _ hc).eq.symm
    rw [ι_specP, e, mul_assoc, Units.mul_inv, mul_one]

/-- **`e^X ∈ T_x` for `X ∈ 𝔱⁰` conjugate to a small element**, uniformly in `x`: if
`X = g Y g⁻¹` with `g ∈ GSpin(W)(F)` and `Y` near `0`, then `Y ∈ so_Cliff(W)`, `e^Y ∈ GSpin(W)(F)`
(`MovedPart.exists_nhds_expA_mem_GSpin`), `e^X = g e^Y g⁻¹` (`expA_units_conj`), and
`mem_torusOf_of_expA` applies. -/
theorem exists_nhds_exists_mem_torusOf_eq_expA_conj :
    ∃ U ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (x g : ↥(GSpin d.QW)), ∀ Y ∈ U,
      ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        d.lieTorus (d.torusOf x) →
      ∃ t : ↥(d.torusOf x), (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        expA F (((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) := by
  obtain ⟨U, hU, hG⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) d.QW
  refine ⟨U, hU, fun x g Y hY hX => ?_⟩
  have hYso : Y ∈ soSub d.QW := by
    have := conj_mem_soSub g⁻¹ hX.1
    simpa [mul_assoc] using this
  obtain ⟨g₀, hg₀⟩ := hG Y hY hYso.1
  have hval : (((g * g₀ * g⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      expA F (((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
        (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
    rw [expA_units_conj, ← hg₀]
    simp
  exact ⟨⟨_, d.mem_torusOf_of_expA hX hval⟩, hval⟩

/-- `Commute a (u b u⁻¹)` from `Commute (u⁻¹ a u) b`. -/
private theorem commute_conj_of_commute {A : Type*} [Monoid A] (u : Aˣ) {a b : A}
    (h : Commute (((u⁻¹ : Aˣ) : A) * a * u) b) :
    Commute a ((u : A) * b * ((u⁻¹ : Aˣ) : A)) := by
  have e := h.eq
  have e' : (u : A) * ((((u⁻¹ : Aˣ) : A) * a * u) * b) * ((u⁻¹ : Aˣ) : A) =
      (u : A) * (b * (((u⁻¹ : Aˣ) : A) * a * u)) * ((u⁻¹ : Aˣ) : A) := by rw [e]
  simp only [mul_assoc, Units.mul_inv_cancel_left] at e'
  simp only [← mul_assoc, Units.mul_inv] at e'
  show a * ((u : A) * b * ((u⁻¹ : Aˣ) : A)) = (u : A) * b * ((u⁻¹ : Aˣ) : A) * a
  simpa [mul_assoc] using e'

/-- **The logarithm of `g⁻¹ T_x g` near `1`**, uniformly in `x` and `g`: for `W` near `0`, if
`g⁻¹ t g = e^W` with `t ∈ T_x` (`x ∈ Γ(G,H)`, so `T_x` is commutative), then `g (W − c) g⁻¹ ∈ 𝔱⁰`
for a scalar `c`: `W ∈ gspin(W) = F ⊕ so_Cliff(W)` (`eventually_mem_gspin_of_expA_mem`), and an
element commuting with `e^W` commutes with `W` (`exists_nhds_commute_of_commute_expA`), which gives
commutation with `T_x` and `ad = 0` on `W'_x`. -/
theorem exists_nhds_exists_conj_sub_mem_lieTorus :
    ∃ U ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (x : ↥(GSpin d.QW)), d.IsGammaElt x →
      ∀ (g : ↥(GSpin d.QW)), ∀ W ∈ U, ∀ t : ↥(d.torusOf x),
      (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F W →
      ∃ c : F, ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          (W - algebraMap F (CliffordAlgebra d.QW) c) *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        d.lieTorus (d.torusOf x) := by
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_commute_of_commute_expA F (A := CliffordAlgebra d.QW)
  obtain ⟨U₁, hU₁, h₁⟩ := (eventually_mem_gspin_of_expA_mem (F := F) d.QW).exists_mem
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun x hx g W hW t ht => ?_⟩
  set u : (CliffordAlgebra d.QW)ˣ := (g : (CliffordAlgebra d.QW)ˣ) with hu
  have hWg : W ∈ (gspin d.QW).toSubmodule := by
    refine h₁ W hW.1 (g⁻¹ * (t : GSpin d.QW) * g) ?_
    rw [← ht]; rfl
  rw [gspin_eq_span_one_sup_soSub] at hWg
  obtain ⟨a, ha, S, hS, hWS⟩ := Submodule.mem_sup.mp hWg
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  refine ⟨c, ?_⟩
  have hWS' : W - algebraMap F (CliffordAlgebra d.QW) c = S := by
    rw [← hWS, Algebra.algebraMap_eq_smul_one]; abel
  rw [hWS']
  -- anything commuting with `e^W` commutes with `S`
  have hcS : ∀ y : CliffordAlgebra d.QW, Commute y (expA F W) → Commute y S := by
    intro y hy
    rw [← hWS']
    exact (h₂ W hW.2 y hy).sub_right (Algebra.commutes c y).symm
  have hconj : ∀ y : CliffordAlgebra d.QW,
      Commute y (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      Commute y ((u : CliffordAlgebra d.QW) * S * ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW)) := by
    intro y hy
    refine commute_conj_of_commute u (hcS _ ?_)
    rw [← ht]
    show Commute (((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * y * u)
      (((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * u)
    have e := hy.eq
    show _ = _
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc y, e, mul_assoc]
  refine ⟨conj_mem_soSub g hS, fun t' ht' => ?_, fun w hw => ?_⟩
  · have h1 : Commute ((((t' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)
        (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      have := hx.2.1 t' ht' (t : GSpin d.QW) t.2
      exact congrArg (fun g : GSpin d.QW => ((g : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW)) this.eq
    exact (hconj _ h1).eq
  · have hfix : specP d.QW (t : GSpin d.QW) w = w := by
      have h0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw t)
      simpa [sub_eq_zero] using h0
    have h1 : Commute (CliffordAlgebra.ι d.QW w)
        (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      have e := congrArg (CliffordAlgebra.ι d.QW) hfix
      rw [ι_specP] at e
      show CliffordAlgebra.ι d.QW w * (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) =
        (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          CliffordAlgebra.ι d.QW w
      conv_lhs => rw [← e]
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hc := hconj _ h1
    have e2 := ι_adV (conj_mem_soSub g hS).1 w
    rw [hc.eq, sub_self] at e2
    exact CliffordAlgebra.ι_injective d.QW (by rw [e2, map_zero])

/-- **`X ↦ e^X A_{G,H}(F)` is injective on elements of `so_Cliff(W)` conjugate to small
elements**, uniformly in the subgroup `T ∋ e^X`: if `t, t' ∈ T` have values `e^X`, `e^{X'}` and the
same image in `T/A_{G,H}(F)`, then `t⁻¹ t'` is a scalar `c`, so `e^{X'} = c e^X`; and
`e^{nX} = (e^X)^n` for conjugates of small elements (`exists_nhds_expA_nsmul_conj`), so
`eq_of_expA_eq_algebraMap_mul_of_nsmul` concludes (`so_Cliff(W)` contains no nonzero scalar). -/
theorem exists_nhds_eq_of_expA_eq_mul_scalarsIn :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (T : Subgroup ↥(GSpin d.QW))
      (X X' : CliffordAlgebra d.QW), X ∈ soSub d.QW → X' ∈ soSub d.QW →
      (∃ g : ↥(GSpin d.QW), ∃ Y ∈ ω₀,
        X = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) →
      (∃ g : ↥(GSpin d.QW), ∃ Y ∈ ω₀,
        X' = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) →
      ∀ t t' : ↥T, (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          expA F X →
        (((t' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X' →
        (t : d.TorusQuot T) = (t' : d.TorusQuot T) → X = X' := by
  obtain ⟨U, hU, hpow⟩ := exists_nhds_expA_nsmul_conj F (A := CliffordAlgebra d.QW)
  refine ⟨U, hU, fun T X X' hX hX' ⟨g, Y, hY, hXY⟩ ⟨g', Y', hY', hXY'⟩ t t' ht ht' hq => ?_⟩
  have hpX : ∀ n : ℕ, expA F (n • X) = expA F X ^ n := by
    rw [hXY]; exact hpow (g : (CliffordAlgebra d.QW)ˣ) Y hY
  have hpX' : ∀ n : ℕ, expA F (n • X') = expA F X' ^ n := by
    rw [hXY']; exact hpow (g' : (CliffordAlgebra d.QW)ˣ) Y' hY'
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
  have hval : (((t' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        algebraMap F (CliffordAlgebra d.QW) (c : F) := by
    have e : (((((t⁻¹ * t' : ↥T) : GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) = algebraMap F (CliffordAlgebra d.QW) (c : F) := by
      rw [← hc]; rfl
    rw [← e]
    simp
  have hX'X : expA F X' = algebraMap F (CliffordAlgebra d.QW) (c : F) * expA F X := by
    rw [← ht, ← ht', hval, Algebra.commutes]
  exact (eq_of_expA_eq_algebraMap_mul_of_nsmul F (soSub d.QW)
    (fun s hs => eq_zero_of_algebraMap_mem_soSub hs) hX' hX hpX' hpX hX'X).symm

/-- **`dX(S) = vol(e^S A_{G,H}(F))` on conjugates of a small ball** (BP §1.6, §11.1): there is a
neighbourhood `ω₀` of `0`, independent of the torus, such that for every torus `T` of `Γ(G,H)`,
every `g ∈ GSpin(W)(F)` and every measurable `S ⊆ 𝔱⁰(F)` with `g⁻¹ X g ∈ ω₀` for all `X ∈ S`,
the image `{e^X A_{G,H}(F) : X ∈ S}` is measurable and `measLieTorus T S` is its probability Haar
measure.

Proof: the explicit-radius chart `exists_expA_chart_of_dual` for `T(F)` embedded by
`t ↦ g⁻¹ t g`, with Lie algebra `g⁻¹ 𝔱⁰ g` and a linear form `p` vanishing on `so_Cliff(W)`, gives
an additive Haar measure `ν_g` on `𝔱⁰(F)` with the identity on the conjugate ball; it meets the
neighbourhood of `0` on which `measLieTorus T` has the identity (`exists_isExpCompatT`) in an open
set of positive finite measure, so `ν_g = measLieTorus T`. -/
theorem exists_nhds_measLieTorus_eq_probHaar_image_of_conj_mem :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (T : d.GammaTorus),
      letI : MeasurableSpace (d.TorusQuot T.1) := borel _
      haveI : BorelSpace (d.TorusQuot T.1) := ⟨rfl⟩
      ∀ (g : ↥(GSpin d.QW)) (S : Set ↥(d.lieTorus T.1)), MeasurableSet S →
      (∀ X ∈ S, (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) * (X : CliffordAlgebra d.QW) *
          ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈ ω₀) →
      MeasurableSet {q : d.TorusQuot T.1 | ∃ X ∈ S, ∃ t : ↥T.1,
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} ∧
      d.measLieTorus T.1 S = probHaar (d.TorusQuot T.1)
        {q | ∃ X ∈ S, ∃ t : ↥T.1,
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} := by
  classical
  letI := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  haveI := t2Space_of_moduleTopology F (CliffordAlgebra d.QW)
  -- the linear form `p` with `p(t·1) = t` vanishing on `so_Cliff(W)`
  have hA1 : (1 : CliffordAlgebra d.QW) ∉ (soSub d.QW).toSubmodule := fun h =>
    one_ne_zero (eq_zero_of_algebraMap_mem_soSub (a := (1 : F))
      (by rw [RingHom.map_one]; exact h))
  obtain ⟨f, hf1, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hA1 inferInstance
  set p : CliffordAlgebra d.QW →ₗ[F] F := (f 1)⁻¹ • f with hpdef
  have hp0 : ∀ X ∈ soSub d.QW, p X = 0 := by
    intro X hX
    have : f X ∈ (soSub d.QW).toSubmodule.map f := Submodule.mem_map_of_mem hX
    rw [hf0, Submodule.mem_bot] at this
    simp [hpdef, this]
  have hpt : ∀ t : F, p (algebraMap F (CliffordAlgebra d.QW) t) = t := by
    intro t
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
    simp [hpdef, hf1]
  -- the uniform neighbourhoods and the radius
  obtain ⟨Ue, hUe, hexpT⟩ := d.exists_nhds_exists_mem_torusOf_eq_expA_conj
  obtain ⟨Ul, hUl, hlogT⟩ := d.exists_nhds_exists_conj_sub_mem_lieTorus
  obtain ⟨r, hr0, -, hchart⟩ := exists_expA_chart_of_dual p hpt (inter_mem hUe hUl)
  refine ⟨{Y | ‖lmulPi F Y‖ ≤ r}, lmulPi_ball_mem_nhds F hr0, ?_⟩
  rintro ⟨_, x, hx, rfl⟩
  letI : MeasurableSpace (d.TorusQuot (d.torusOf x)) := borel _
  haveI : BorelSpace (d.TorusQuot (d.torusOf x)) := ⟨rfl⟩
  intro g S hS hSr
  set T := d.torusOf x with hT
  haveI := submodule_isTopologicalAddGroup (d.lieTorus T)
  haveI := submodule_isModuleTopology (F := F) (d.lieTorus T)
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (d.lieTorus T)
  obtain ⟨hμ, U, hU, hUS⟩ : d.IsExpCompatT T (d.measLieTorus T) := by
    obtain ⟨μ, hμ⟩ := d.exists_isExpCompatT ⟨T, x, hx, rfl⟩
    rwa [d.measLieTorus_eq hμ]
  -- conjugation by `u = g⁻¹`
  set u : (CliffordAlgebra d.QW)ˣ := (g : (CliffordAlgebra d.QW)ˣ)⁻¹ with hudef
  have hu2 : ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    rw [hudef, inv_inv]
  let c : CliffordAlgebra d.QW ≃L[F] CliffordAlgebra d.QW :=
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (LinearMap.mulRight F ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∘ₗ
          LinearMap.mulLeft F (u : CliffordAlgebra d.QW))
        (LinearMap.mulRight F (u : CliffordAlgebra d.QW) ∘ₗ
          LinearMap.mulLeft F ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
        (LinearMap.ext fun a => by simp [mul_assoc]) (LinearMap.ext fun a => by simp [mul_assoc])
      continuous_toFun := IsModuleTopology.continuous_of_linearMap _
      continuous_invFun := IsModuleTopology.continuous_of_linearMap _ }
  have hc : ∀ a, c a = (u : CliffordAlgebra d.QW) * a *
      ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := fun a => rfl
  have hcs : ∀ a, c.symm a = ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * a *
      (u : CliffordAlgebra d.QW) := fun a => rfl
  set 𝔤g : Submodule F (CliffordAlgebra d.QW) :=
    (d.lieTorus T).map (c.toLinearEquiv : CliffordAlgebra d.QW →ₗ[F] CliffordAlgebra d.QW)
    with h𝔤g
  haveI := submodule_isTopologicalAddGroup 𝔤g
  haveI := submodule_isModuleTopology (F := F) 𝔤g
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔤g
  letI : MeasurableSpace ↥𝔤g := borel _
  haveI : BorelSpace ↥𝔤g := ⟨rfl⟩
  -- `e : 𝔱⁰ ≃ g⁻¹ 𝔱⁰ g`
  let e : ↥(d.lieTorus T) ≃L[F] ↥𝔤g :=
    { toLinearEquiv := c.toLinearEquiv.submoduleMap (d.lieTorus T)
      continuous_toFun := IsModuleTopology.continuous_of_linearMap
        ((c.toLinearEquiv.submoduleMap (d.lieTorus T) : ↥(d.lieTorus T) ≃ₗ[F] ↥𝔤g) :
          ↥(d.lieTorus T) →ₗ[F] ↥𝔤g)
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        ((c.toLinearEquiv.submoduleMap (d.lieTorus T)).symm : ↥𝔤g →ₗ[F] ↥(d.lieTorus T)) }
  have he : ∀ X : ↥(d.lieTorus T), ((e X : ↥𝔤g) : CliffordAlgebra d.QW) = c X := fun X => rfl
  have hes : ∀ X' : ↥𝔤g, ((e.symm X' : ↥(d.lieTorus T)) : CliffordAlgebra d.QW) = c.symm X' := by
    intro X'
    have h := he (e.symm X')
    rw [e.apply_symm_apply] at h
    rw [h, c.symm_apply_apply]
  -- the conjugated embedding of `T(F)`
  let j : ↥T →* (CliffordAlgebra d.QW)ˣ := (GSpin d.QW).subtype.comp T.subtype
  have hj : Topology.IsEmbedding
      fun t : ↥T => ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    (isEmbedding_units_val F).comp
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  let jg : ↥T →* (CliffordAlgebra d.QW)ˣ := (MulAut.conj u).toMonoidHom.comp j
  have hjg : ∀ t, ((jg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      c ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    intro t
    rw [hc]
    rfl
  have hjgE : Topology.IsEmbedding
      fun t : ↥T => ((jg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    have : (fun t : ↥T => ((jg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
        c ∘ fun t : ↥T => ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := funext hjg
    rw [this]
    exact c.toHomeomorph.isEmbedding.comp hj
  have hcalg : ∀ s : F, c (algebraMap F (CliffordAlgebra d.QW) s) =
      algebraMap F (CliffordAlgebra d.QW) s := by
    intro s
    rw [hc, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  have hZ0 : ∀ t : ↥T, t ∈ d.scalarsIn T ↔
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        Set.range (algebraMap F (CliffordAlgebra d.QW)) := by
    intro t
    rw [scalarsIn, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨(a : F), by
        change _ = (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
        rw [← ha]; rfl⟩
    · rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero] at ha
        exact Units.ne_zero _ ha.symm
      exact ⟨Units.mk0 a ha0, Subtype.ext (Units.ext ha)⟩
  have hZ : ∀ t : ↥T, t ∈ d.scalarsIn T ↔
      ((jg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        Set.range (algebraMap F (CliffordAlgebra d.QW)) := by
    intro t
    rw [hZ0, hjg]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [← ha, hcalg]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, c.injective (by rw [hcalg]; exact ha)⟩
  have hscal : ∀ s : F, s ≠ 0 → ∃ t : ↥T,
      ((jg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        algebraMap F (CliffordAlgebra d.QW) s := by
    intro s hs
    refine ⟨⟨scalarGSpin d.QW (Units.mk0 s hs), d.scalar_mem_torusOf x _⟩, ?_⟩
    rw [hjg, ← hcalg s]
    rfl
  -- `p` vanishes on `g⁻¹ 𝔱⁰ g ⊆ so_Cliff(W)`
  have hp𝔤 : ∀ X ∈ 𝔤g, p X = 0 := by
    rintro _ ⟨X, hX, rfl⟩
    apply hp0
    have := conj_mem_soSub g⁻¹ hX.1
    convert this using 1
    exact hc X
  -- `exp` and `log` on `g⁻¹ 𝔱⁰ g` near `0`
  have hexp : ∀ X ∈ Ue ∩ Ul, X ∈ 𝔤g →
      ∃ t : ↥T, ((jg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X := by
    rintro _ ⟨hXe, -⟩ ⟨X₁, hX₁, rfl⟩
    have hX₁' : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * (c X₁) *
        (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          X₁ := by
      rw [hc, hudef]; simp [mul_assoc]
    obtain ⟨t, ht⟩ := hexpT x g (c X₁) hXe (by rw [hX₁']; exact hX₁)
    rw [hX₁'] at ht
    refine ⟨t, ?_⟩
    rw [hjg]
    show c (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F (c X₁)
    rw [ht, hc, hc]
    exact (expA_units_conj F u X₁).symm
  have hlog : ∀ W ∈ Ue ∩ Ul, ∀ t : ↥T,
      ((jg t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F W →
      ∃ s : F, W - algebraMap F (CliffordAlgebra d.QW) s ∈ 𝔤g := by
    rintro W ⟨-, hWl⟩ t ht
    obtain ⟨s, hs⟩ := hlogT x hx g W hWl t (by rw [← ht, hjg, hc, hu2]; rfl)
    refine ⟨s, ⟨_, hs, ?_⟩⟩
    change c _ = _
    rw [hc, hudef]
    simp [mul_assoc]
  have hexpc : ∀ a, expA F (c a) = c (expA F a) := by
    intro a; rw [hc, hc]; exact expA_units_conj F u a
  have hexpcs : ∀ a, expA F (c.symm a) = c.symm (expA F a) := by
    intro a
    conv_rhs => rw [← c.apply_symm_apply a, hexpc, c.symm_apply_apply]
  -- the quotient is Hausdorff and compact
  haveI : CompactSpace (d.TorusQuot T) := hx.2.2
  haveI : IsClosed (d.scalarsIn T : Set ↥T) := by
    have hcl : IsClosed (Set.range (algebraMap F (CliffordAlgebra d.QW))) := by
      have := Submodule.isClosed_of_finiteDimensional
        (Subalgebra.toSubmodule (⊥ : Subalgebra F (CliffordAlgebra d.QW)))
      simpa [Algebra.coe_bot] using this
    have e' : (d.scalarsIn T : Set ↥T) = (fun t : ↥T =>
        ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ⁻¹'
          Set.range (algebraMap F (CliffordAlgebra d.QW)) := by
      ext t; exact hZ0 t
    rw [e']; exact hcl.preimage hj.continuous
  -- the chart for `t ↦ g⁻¹ t g`
  letI : MeasurableSpace (d.TorusQuot T) := borel _
  haveI : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
  obtain ⟨μ', hμ', Φ, -, -, hΦX, -, hΦS⟩ := hchart jg hjgE (d.scalarsIn T) hZ hscal 𝔤g hp𝔤
    hexp hlog (probHaar (d.TorusQuot T))
  set img : Set ↥(d.lieTorus T) → Set (d.TorusQuot T) := fun S => {q | ∃ X ∈ S, ∃ t : ↥T,
      (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T)} with himgdef
  have hsubT : ∀ S' : Set ↥(d.lieTorus T),
      (∀ X ∈ S', ‖lmulPi F (c (X : CliffordAlgebra d.QW))‖ ≤ r) →
      e.symm ⁻¹' S' ⊆ (scalarBall 𝔤g hr0.le : Set ↥𝔤g) := by
    intro S' hS' X' hX'
    refine ⟨0, ?_⟩
    have := hS' _ hX'
    rw [map_zero, add_zero]
    rwa [← he, e.apply_symm_apply] at this
  have himg : ∀ S' : Set ↥(d.lieTorus T),
      (∀ X ∈ S', ‖lmulPi F (c (X : CliffordAlgebra d.QW))‖ ≤ r) →
      Φ '' (e.symm ⁻¹' S') = img S' := by
    intro S' hS'
    rw [← setOf_expA_eq_image jg hjgE.injective (d.scalarsIn T) (fun X hX => (hΦX X hX).2)
      (hsubT S' hS')]
    ext q
    constructor
    · rintro ⟨X', hX', t, ht, rfl⟩
      refine ⟨e.symm X', hX', t, ?_, rfl⟩
      rw [hes, hexpcs, ← ht, hjg, c.symm_apply_apply]
      rfl
    · rintro ⟨X, hX, t, ht, rfl⟩
      refine ⟨e X, by simpa using hX, t, ?_, rfl⟩
      rw [hjg, he]
      show c (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        expA F (c X)
      rw [ht, hexpc]
  -- the transported measure `ν` on `𝔱⁰`
  set ν : Measure ↥(d.lieTorus T) := μ'.map e.symm with hνdef
  haveI : ν.IsAddHaarMeasure := by rw [hνdef]; infer_instance
  have hνT : ∀ S' : Set ↥(d.lieTorus T), MeasurableSet S' →
      (∀ X ∈ S', ‖lmulPi F (c (X : CliffordAlgebra d.QW))‖ ≤ r) →
      MeasurableSet (img S') ∧ ν S' = probHaar (d.TorusQuot T) (img S') := by
    intro S' hS' hS'r
    have hm : MeasurableSet (e.symm ⁻¹' S') := e.symm.continuous.measurable hS'
    obtain ⟨h1, h2⟩ := hΦS _ (hsubT S' hS'r) hm
    rw [himg S' hS'r] at h1 h2
    refine ⟨h1, ?_⟩
    rw [hνdef, Measure.map_apply e.symm.continuous.measurable hS', h2]
  -- `ν = measLieTorus T`, compared on a neighbourhood of `0`
  haveI := hμ
  have hκ := Measure.isAddLeftInvariant_eq_smul ν (d.measLieTorus T)
  have hB : (fun X : ↥(d.lieTorus T) => c (X : CliffordAlgebra d.QW)) ⁻¹'
      {Y | ‖lmulPi F Y‖ ≤ r} ∈ 𝓝 (0 : ↥(d.lieTorus T)) :=
    (c.continuous.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds
      (by simpa using lmulPi_ball_mem_nhds F (A := CliffordAlgebra d.QW) hr0)
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : ↥(d.lieTorus T))
  set V := interior (U ∩ (fun X : ↥(d.lieTorus T) => c (X : CliffordAlgebra d.QW)) ⁻¹'
    {Y | ‖lmulPi F Y‖ ≤ r} ∩ K) with hVdef
  have hV0 : (0 : ↥(d.lieTorus T)) ∈ V :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem hU hB) hK0)
  have hVo : IsOpen V := isOpen_interior
  have hVpos : d.measLieTorus T V ≠ 0 := (hVo.measure_pos _ ⟨0, hV0⟩).ne'
  have hVfin : d.measLieTorus T V ≠ ⊤ :=
    ((measure_mono (interior_subset.trans Set.inter_subset_right)).trans_lt
      hK.measure_lt_top).ne
  have hVeq : ν V = d.measLieTorus T V := by
    rw [(hνT V hVo.measurableSet fun X hX => (interior_subset hX).1.2).2,
      hUS V hVo.measurableSet fun X hX => (interior_subset hX).1.1]
  have hfac : Measure.addHaarScalarFactor ν (d.measLieTorus T) = 1 := by
    have h := hVeq
    rw [hκ, smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    have h' : ((Measure.addHaarScalarFactor ν (d.measLieTorus T) : ENNReal)) *
        d.measLieTorus T V = 1 * d.measLieTorus T V := by
      rw [one_mul]; exact h
    exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj hVpos hVfin).mp h')
  have hνeq : ν = d.measLieTorus T := by rw [hκ, hfac, one_smul]
  obtain ⟨h1, h2⟩ := hνT S hS (fun X hX => by rw [hc, hudef]; exact hSr X hX)
  exact ⟨h1, hνeq ▸ h2⟩

/-- **`dX(S) = vol(e^S A_{G,H}(F))` on sets conjugate into a small ball element by element**
(BP §1.6, §11.1; the torus analogue of
`measurableSet_image_and_measH0_eq_haar_image_of_conj_small`):
there is a neighbourhood `ω₀` of `0`, independent of the torus, such that for every torus `T` of
`Γ(G,H)` and every measurable `S ⊆ 𝔱⁰(F)` whose elements are each `GSpin(W)(F)`-conjugate into
`ω₀`, the image `{e^X A_{G,H}(F) : X ∈ S}` is measurable and `measLieTorus T S` is its probability
Haar measure.

Proof: `S` is covered by countably many of the open sets `{X : g⁻¹ X g ∈ ω₀}` (`𝔱⁰(F)` is second
countable); on each piece `exists_nhds_measLieTorus_eq_probHaar_image_of_conj_mem` applies, and
the images of disjoint pieces are disjoint by `exists_nhds_eq_of_expA_eq_mul_scalarsIn`. -/
theorem measurableSet_image_and_measLieTorus_eq_probHaar_image_of_conj_small :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (T : d.GammaTorus),
      letI : MeasurableSpace (d.TorusQuot T.1) := borel _
      haveI : BorelSpace (d.TorusQuot T.1) := ⟨rfl⟩
      ∀ S : Set ↥(d.lieTorus T.1), MeasurableSet S →
      (∀ X ∈ S, ∃ g : ↥(GSpin d.QW), ∃ Y ∈ ω₀,
        (X : CliffordAlgebra d.QW) = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) →
      MeasurableSet {q : d.TorusQuot T.1 | ∃ X ∈ S, ∃ t : ↥T.1,
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} ∧
      d.measLieTorus T.1 S = probHaar (d.TorusQuot T.1)
        {q | ∃ X ∈ S, ∃ t : ↥T.1,
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} := by
  classical
  obtain ⟨ω₁, hω₁, hmeas⟩ := d.exists_nhds_measLieTorus_eq_probHaar_image_of_conj_mem
  obtain ⟨ω₂, hω₂, hinj⟩ := d.exists_nhds_eq_of_expA_eq_mul_scalarsIn
  letI := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  refine ⟨interior (ω₁ ∩ ω₂), interior_mem_nhds.mpr (inter_mem hω₁ hω₂), fun T => ?_⟩
  letI : MeasurableSpace (d.TorusQuot T.1) := borel _
  haveI : BorelSpace (d.TorusQuot T.1) := ⟨rfl⟩
  intro S hS hSc
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (d.lieTorus T.1)
  set ω := interior (ω₁ ∩ ω₂) with hωdef
  set img : Set ↥(d.lieTorus T.1) → Set (d.TorusQuot T.1) := fun S => {q | ∃ X ∈ S, ∃ t : ↥T.1,
      (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} with himgdef
  change MeasurableSet (img S) ∧ d.measLieTorus T.1 S = probHaar (d.TorusQuot T.1) (img S)
  -- the open pieces `O g = {X : g⁻¹ X g ∈ ω}`
  let O : ↥(GSpin d.QW) → Set ↥(d.lieTorus T.1) := fun g =>
    {X | (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
      (X : CliffordAlgebra d.QW) * ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈ ω}
  have hO : ∀ g, IsOpen (O g) := fun g =>
    isOpen_interior.preimage
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  have hSO : S ⊆ ⋃ g, O g := by
    intro X hX
    obtain ⟨g, Y, hY, hXY⟩ := hSc X hX
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    show (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
      (X : CliffordAlgebra d.QW) * ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈ ω
    rw [hXY]
    simpa [mul_assoc] using hY
  rcases S.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
  · have : img ∅ = ∅ := by
      ext q; simp [himgdef]
    rw [this, measure_empty, measure_empty]
    exact ⟨MeasurableSet.empty, rfl⟩
  obtain ⟨Tc, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hTne : Tc.Nonempty := by
    have := hSO hX₀
    rw [← hTU] at this
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp this
    exact ⟨g, (Set.mem_iUnion.mp hg).1⟩
  obtain ⟨gs, rfl⟩ := hTc.exists_eq_range hTne
  have hSO' : S ⊆ ⋃ n, O (gs n) := by
    intro X hX
    have := hSO hX
    rw [← hTU] at this
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp this
    obtain ⟨⟨n, rfl⟩, hX'⟩ := Set.mem_iUnion.mp hg
    exact Set.mem_iUnion.mpr ⟨n, hX'⟩
  -- disjoint measurable pieces
  set D := disjointed fun n => O (gs n) with hDdef
  have hDm : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n => (hO (gs n)).measurableSet
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  set P : ℕ → Set ↥(d.lieTorus T.1) := fun n => S ∩ D n with hPdef
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hS.inter (hDm n)
  have hPd : Pairwise (Function.onFun Disjoint P) := fun m n hmn =>
    (hDd hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hSP : S = ⋃ n, P n := by
    rw [← Set.inter_iUnion, hDdef, iUnion_disjointed, Set.inter_eq_left.mpr hSO']
  have hPω : ∀ n, ∀ X ∈ P n,
      (((gs n : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        (X : CliffordAlgebra d.QW) * ((gs n : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        ω₁ := fun n X hX =>
    (interior_subset (disjointed_subset _ n hX.2)).1
  have hPimg : ∀ n, MeasurableSet (img (P n)) ∧ d.measLieTorus T.1 (P n) =
      probHaar (d.TorusQuot T.1) (img (P n)) := fun n => hmeas T (gs n) _ (hPm n) (hPω n)
  -- the images of the pieces are disjoint
  have hImgd : Pairwise (Function.onFun Disjoint fun n => img (P n)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro q ⟨X, hX, t, ht, rfl⟩ ⟨X', hX', t', ht', hq⟩
    have hsmall : ∀ Z ∈ S, ∃ g : ↥(GSpin d.QW), ∃ Y ∈ ω₂,
        (Z : CliffordAlgebra d.QW) = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      intro Z hZ
      obtain ⟨g, Y, hY, hZY⟩ := hSc Z hZ
      exact ⟨g, Y, (interior_subset hY).2, hZY⟩
    have hXX := hinj T.1 X X' X.2.1 X'.2.1 (hsmall X hX.1) (hsmall X' hX'.1) t t' ht ht' hq
    exact Set.disjoint_left.mp (hPd hmn) hX (by rw [Subtype.ext hXX]; exact hX')
  have hImgU : img S = ⋃ n, img (P n) := by
    ext q
    simp only [himgdef, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, t, ht, rfl⟩
      rw [hSP] at hX
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hX
      exact ⟨n, X, hn, t, ht, rfl⟩
    · rintro ⟨n, X, hX, t, ht, rfl⟩
      exact ⟨X, hX.1, t, ht, rfl⟩
  rw [hImgU]
  refine ⟨MeasurableSet.iUnion fun n => (hPimg n).1, ?_⟩
  rw [measure_iUnion hImgd fun n => (hPimg n).1]
  conv_lhs => rw [hSP]
  rw [measure_iUnion hPd hPm]
  exact tsum_congr fun n => (hPimg n).2

/-- **The same identity for sets of `X ∈ 𝔱⁰(F)` with `(X, X) ∈ 𝔤⁰(F)` conjugate into a small
ball by `G(F)`**: the `W`-component of `g Y g⁻¹` is `g_W Y_W g_W⁻¹`, so
`measurableSet_image_and_measLieTorus_eq_probHaar_image_of_conj_small` applies with the
neighbourhood `{Y : Y_W ∈ ω₀}` of `0` in `C(W) × C(V)`. -/
theorem measurableSet_image_and_measLieTorus_eq_probHaar_image_of_diagLie_conj_small :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (T : d.GammaTorus),
      letI : MeasurableSpace (d.TorusQuot T.1) := borel _
      haveI : BorelSpace (d.TorusQuot T.1) := ⟨rfl⟩
      ∀ S : Set ↥(d.lieTorus T.1), MeasurableSet S →
      (∀ X ∈ S, ∃ g : ↥d.G, ∃ Y ∈ ω₀,
        d.diagLie (X : CliffordAlgebra d.QW) =
          ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      MeasurableSet {q : d.TorusQuot T.1 | ∃ X ∈ S, ∃ t : ↥T.1,
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} ∧
      d.measLieTorus T.1 S = probHaar (d.TorusQuot T.1)
        {q | ∃ X ∈ S, ∃ t : ↥T.1,
          (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
            expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} := by
  obtain ⟨ω₁, hω₁, h⟩ := d.measurableSet_image_and_measLieTorus_eq_probHaar_image_of_conj_small
  have hfst : Continuous (Prod.fst : d.ambient → CliffordAlgebra d.QW) :=
    IsModuleTopology.continuous_of_linearMap
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
  refine ⟨Prod.fst ⁻¹' ω₁, hfst.continuousAt.preimage_mem_nhds (by simpa using hω₁),
    fun T S hS hSc => h T S hS fun X hX => ?_⟩
  obtain ⟨g, Y, hY, hXY⟩ := hSc X hX
  refine ⟨d.fst g, Y.1, hY, ?_⟩
  have e := congrArg Prod.fst hXY
  rw [show (d.diagLie (X : CliffordAlgebra d.QW)).1 = (X : CliffordAlgebra d.QW) from rfl] at e
  rw [e, Prod.fst_mul, Prod.fst_mul, val_fst]
  congr 1

end GGPData

end GSpinGGP
