/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceMeasurable
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Translates of compact sets along a closed subgroup

Let `ι : S → X` be a closed embedding of topological groups and `C ⊆ X` compact.

* `exists_measure_mul_mem_le`: for a right invariant measure `μ` on `S`, finite on compact sets,
  `μ {s | ι s x ∈ C}` is bounded in `x ∈ X`;
* `exists_setLIntegral_lintegral_subgroup_le`: `∫_C ∫_S Ψ(ι s x) ds dx ≤ C' ∫_X Ψ(x) dx` for
  `Ψ ≥ 0` measurable and left invariant measures `ds`, `dx`. So if `∫_X Ψ < ∞`, then
  `∫_S Ψ(ι s x) ds < ∞` for almost every `x`;
* `exists_lintegral_subgroup_mul_lt_top`: if `∫_{X/A} Ψ < ∞`, then `∫_{S/A} Ψ(ι s y) ds < ∞` for
  some `y ∈ X`, for `A ⊆ S` closed and normal in `X`.

The closed embeddings used are `IsClosed.isClosedEmbedding_inclusion` (`A → B` for subgroups
`A ⊆ B`, `A` closed) and `QuotientGroup.isClosedEmbedding_map` (`S/A → X/A`).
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

section Quotient

/-- If `A ⊆ B` are subgroups and `A` is closed, then the inclusion `A → B` is a closed embedding. -/
theorem _root_.IsClosed.isClosedEmbedding_inclusion {G : Type*} [Group G] [TopologicalSpace G]
    {A B : Subgroup G} (hA : IsClosed (A : Set G)) (h : A ≤ B) :
    IsClosedEmbedding (Subgroup.inclusion h) :=
  .inclusion h (hA.preimage continuous_subtypeVal)

/-- If `ι : S → X` is a closed embedding of groups and `A ⊆ ι(S)` is normal in `X`, then
`S/ι⁻¹(A) → X/A` is a closed embedding. For a subgroup `S` of a locally compact, second countable
group with `S A` closed, not necessarily containing `A`, see
`QuotientGroup.isClosedEmbedding_map_of_isClosed_mul`. -/
theorem _root_.QuotientGroup.isClosedEmbedding_map {S X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] {ι : S →* X} (hι : IsClosedEmbedding ι) (B : Subgroup S) [B.Normal]
    (A : Subgroup X) [A.Normal] (hB : B = A.comap ι) (hA : A ≤ ι.range) :
    IsClosedEmbedding (QuotientGroup.map B A ι hB.le) := by
  refine .of_continuous_injective_isClosedMap ?_ ?_ fun Z hZ => ?_
  · exact QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
      (QuotientGroup.continuous_mk.comp hι.continuous)
  · rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq
    exact (QuotientGroup.eq_one_iff s).2 (hB ▸ hq)
  · rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage]
    convert hι.isClosedMap _ (hZ.preimage (QuotientGroup.continuous_mk (N := B))) using 1
    ext x
    constructor
    · rintro ⟨q, hq, hqx⟩
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.map_mk, QuotientGroup.eq] at hqx
      obtain ⟨t, ht⟩ := hA hqx
      refine ⟨s * t, ?_, by rw [map_mul, ht, mul_inv_cancel_left]⟩
      have ht' : t ∈ B := by rw [hB, Subgroup.mem_comap, ht]; exact hqx
      change (QuotientGroup.mk (s * t) : S ⧸ B) ∈ Z
      rwa [QuotientGroup.mk_mul_of_mem s ht']
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, hs, rfl⟩

/-- Let `S → X` be a closed embedding of groups, `A ⊆ S` closed and normal in `X`, and `Ψ ≥ 0`
measurable on `X`, right invariant under `A`, with `∫_{X/A} Ψ < ∞`. Then `∫_{S/A} Ψ(s y) ds < ∞`
for some `y ∈ X`. -/
theorem exists_lintegral_subgroup_mul_lt_top {S X : Type*} [Group X]
    [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (A : Subgroup X)
    [IsClosed (A : Set X)] [A.Normal] [MeasurableSpace (X ⧸ A)] [BorelSpace (X ⧸ A)]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] {ι : S →* X}
    (hι : IsClosedEmbedding ι) (B : Subgroup S) [B.Normal]
    (hB : B = A.comap ι) (hA : A ≤ ι.range) [MeasurableSpace (S ⧸ B)] [BorelSpace (S ⧸ B)]
    [LocallyCompactSpace (S ⧸ B)] (μ : Measure (S ⧸ B)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {Ψ : X → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hΨA : ∀ x, ∀ a ∈ A, Ψ (x * a) = Ψ x)
    (hfin : ∫⁻ q : X ⧸ A, Ψ (Quotient.out q) ∂haar < ⊤) :
    ∃ y : X, ∫⁻ q : S ⧸ B, Ψ (ι (Quotient.out q) * y) ∂μ < ⊤ := by
  have hemb := QuotientGroup.isClosedEmbedding_map hι B A hB hA
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : X ⧸ A)
  obtain ⟨M, hM, hle⟩ := exists_setLIntegral_lintegral_subgroup_le hemb hC μ
    (haar : Measure (X ⧸ A))
  have h4 := (hle _ (measurable_comp_out_of_invariant A hΨ hΨA)).trans_lt
    (ENNReal.mul_lt_top hM.lt_top hfin)
  obtain ⟨y', hy'⟩ : ∃ y' : X ⧸ A, ∫⁻ q : S ⧸ B,
      Ψ (Quotient.out (QuotientGroup.map B A ι hB.le q * y')) ∂μ < ⊤ := by
    by_contra! h
    simp only [top_le_iff] at h
    simp only [h, setLIntegral_const] at h4
    rw [ENNReal.top_mul (measure_pos_of_mem_nhds _ hC1).ne'] at h4
    exact lt_irrefl _ h4
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y'
  refine ⟨y, lt_of_le_of_lt (le_of_eq (lintegral_congr fun q => ?_)) hy'⟩
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [QuotientGroup.map_mk, ← QuotientGroup.mk_mul, comp_out_mk_of_invariant A hΨA]

end Quotient

end GSpinGGP
