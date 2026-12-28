/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Translates of compact sets along a closed subgroup

Let `ι : S → X` be a closed embedding of topological groups and `C ⊆ X` compact.

* `exists_measure_mul_mem_le`: for a right invariant measure `μ` on `S`, finite on compact sets,
  `μ {s | ι s x ∈ C}` is bounded in `x ∈ X`;
* `exists_setLIntegral_lintegral_subgroup_le`: `∫_C ∫_S Ψ(ι s x) ds dx ≤ C' ∫_X Ψ(x) dx` for
  `Ψ ≥ 0` measurable and left invariant measures `ds`, `dx`. So if `∫_X Ψ < ∞`, then
  `∫_S Ψ(ι s x) ds < ∞` for almost every `x`.
-/

open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal Pointwise

noncomputable section

namespace GSpinGGP

section Translate

variable {S X : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [MeasurableSpace S]
  [BorelSpace S] [Group X] [TopologicalSpace X] [IsTopologicalGroup X]

/-- For a closed embedding `ι : S → X` of groups, a right invariant measure `μ` on `S` and a compact
set `C ⊆ X`, the measure of `{s | ι s x ∈ C}` is bounded in `x`: if `ι t x ∈ C`, this set is a
right translate of a subset of `ι⁻¹(C C⁻¹)`. -/
theorem exists_measure_mul_mem_le {ι : S →* X} (hι : IsClosedEmbedding ι) (μ : Measure S)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] {C : Set X} (hC : IsCompact C) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ x, μ {s | ι s * x ∈ C} ≤ B := by
  refine ⟨μ (ι ⁻¹' (C * C⁻¹)),
    (hι.isCompact_preimage (hC.mul hC.inv)).measure_ne_top, fun x => ?_⟩
  rcases eq_empty_or_nonempty {s | ι s * x ∈ C} with h | ⟨t, ht⟩
  · rw [h, measure_empty]; exact zero_le
  · rw [← measure_preimage_mul_right μ t⁻¹ (ι ⁻¹' (C * C⁻¹))]
    refine measure_mono fun s hs => ⟨ι s * x, hs, (ι t * x)⁻¹, inv_mem_inv.2 ht, ?_⟩
    simp [mul_assoc]

/-- For a closed subgroup `S` of `X` (`ι : S → X`) with left Haar measures, and `C ⊆ X` compact,
`∫_C ∫_S Ψ(s x) ds dx ≤ C' ∫_X Ψ(x) dx` for all measurable `Ψ ≥ 0`: by Tonelli the left side is
`∫_X Ψ(x) vol{s | s⁻¹ x ∈ C} dx`. -/
theorem exists_setLIntegral_lintegral_subgroup_le [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {ι : S →* X} (hι : IsClosedEmbedding ι)
    {C : Set X} (hC : IsCompact C) (μ : Measure S) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (ν : Measure X) [ν.IsMulLeftInvariant] [SFinite ν] :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ Ψ : X → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x in C, ∫⁻ s, Ψ (ι s * x) ∂μ ∂ν ≤ B * ∫⁻ x, Ψ x ∂ν := by
  have : SecondCountableTopology S := hι.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace S := hι.locallyCompactSpace
  obtain ⟨B, hB, hle⟩ := exists_measure_mul_mem_le hι μ.inv hC
  refine ⟨B, hB, fun Ψ hΨ => ?_⟩
  have hm : Measurable fun p : X × S => ι p.2 * p.1 :=
    ((hι.continuous.comp continuous_snd).mul continuous_fst).measurable
  have hm' : Measurable fun p : X × S => (ι p.2)⁻¹ * p.1 :=
    ((hι.continuous.comp continuous_snd).inv.mul continuous_fst).measurable
  have hCm : Measurable (C.indicator (1 : X → ℝ≥0∞)) :=
    measurable_one.indicator hC.measurableSet
  calc ∫⁻ x in C, ∫⁻ s, Ψ (ι s * x) ∂μ ∂ν
      = ∫⁻ x, ∫⁻ s, C.indicator 1 x * Ψ (ι s * x) ∂μ ∂ν := by
        rw [← lintegral_indicator hC.measurableSet]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ C <;> simp [hx]
    _ = ∫⁻ s, ∫⁻ x, C.indicator 1 x * Ψ (ι s * x) ∂ν ∂μ :=
        lintegral_lintegral_swap ((hCm.comp measurable_fst).mul (hΨ.comp hm)).aemeasurable
    _ = ∫⁻ s, ∫⁻ x, C.indicator 1 ((ι s)⁻¹ * x) * Ψ x ∂ν ∂μ := by
        refine lintegral_congr fun s => ?_
        rw [← lintegral_mul_left_eq_self (fun x => C.indicator 1 ((ι s)⁻¹ * x) * Ψ x) (ι s)]
        simp only [inv_mul_cancel_left]
    _ = ∫⁻ x, ∫⁻ s, C.indicator 1 ((ι s)⁻¹ * x) * Ψ x ∂μ ∂ν :=
        (lintegral_lintegral_swap ((hCm.comp hm').mul (hΨ.comp measurable_fst)).aemeasurable).symm
    _ ≤ ∫⁻ x, B * Ψ x ∂ν := by
        refine lintegral_mono fun x => ?_
        rw [lintegral_mul_const (Ψ x) (f := fun s : S => C.indicator 1 ((ι s)⁻¹ * x))
          (hCm.comp (hm'.comp measurable_prodMk_left))]
        gcongr
        refine le_trans (le_of_eq ?_) (hle x)
        have hS : MeasurableSet {s : S | ι s * x ∈ C} :=
          (hC.isClosed.preimage (hι.continuous.mul continuous_const)).measurableSet
        rw [Measure.inv_apply, ← lintegral_indicator_one hS.inv]
        exact lintegral_congr fun s =>
          (congrArg (fun y => C.indicator (1 : X → ℝ≥0∞) (y * x)) (map_inv ι s)).symm
    _ = B * ∫⁻ x, Ψ x ∂ν := lintegral_const_mul _ hΨ

end Translate

end GSpinGGP
