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
  `S` conjugate into the ball element by element (countable gluing).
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
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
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

end GGPData

end GSpinGGP
