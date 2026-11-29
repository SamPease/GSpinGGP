/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Change of variables along a measurable embedding of a subset

If `e : S → β` is a measurable embedding of a measurable set `S ⊆ α` with `ν(e(T)) = μ(T)` for every
measurable `T ⊆ S`, then `e` carries `μ` restricted to `S` to `ν` restricted to `e(S)`, and
`∫_β g dν = ∫_α φ dμ` whenever `g` vanishes off `e(S)`, `φ` vanishes off `S` and `g ∘ e = φ` on `S`.
No integrability or measurability of `g` or `φ` is needed: both sides are integrals of the same
function along a measure-preserving measurable embedding.
-/

open MeasureTheory Set

namespace GSpinGGP

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {S : Set α}

/-- A measurable embedding `e : S → β` with `ν(e(T)) = μ(T)` for measurable `T ⊆ S` carries
`μ|_S` (as a measure on the subtype) to `ν|_{e(S)}`. -/
theorem measurePreserving_of_measure_image_eq (hS : MeasurableSet S) {e : S → β}
    (he : MeasurableEmbedding e)
    (hμ : ∀ T : Set S, MeasurableSet T → ν (e '' T) = μ (Subtype.val '' T)) :
    MeasurePreserving e (μ.comap Subtype.val) (ν.restrict (range e)) := by
  refine ⟨he.measurable, Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply he.measurable hT, Measure.restrict_apply hT,
    (MeasurableEmbedding.subtypeVal hS).comap_apply, ← image_preimage_eq_inter_range,
    hμ _ (he.measurable hT)]

/-- **Change of variables along a measurable embedding of a subset**: if `e : S → β` is a
measurable embedding with `ν(e(T)) = μ(T)` for measurable `T ⊆ S`, `g` vanishes off `e(S)`, `φ`
vanishes off `S` and `g(e(x)) = φ(x)` on `S`, then `∫ g dν = ∫ φ dμ`. -/
theorem integral_eq_integral_of_measure_image_eq (hS : MeasurableSet S) {e : S → β}
    (he : MeasurableEmbedding e)
    (hμ : ∀ T : Set S, MeasurableSet T → ν (e '' T) = μ (Subtype.val '' T))
    {g : β → E} {φ : α → E} (hg : ∀ q ∉ range e, g q = 0) (hφ : ∀ x ∉ S, φ x = 0)
    (hgφ : ∀ x : S, g (e x) = φ x) :
    ∫ q, g q ∂ν = ∫ x, φ x ∂μ := by
  calc ∫ q, g q ∂ν = ∫ q in range e, g q ∂ν :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ x : S, g (e x) ∂(μ.comap Subtype.val) :=
        ((measurePreserving_of_measure_image_eq hS he hμ).integral_comp he g).symm
    _ = ∫ x : S, φ x ∂(μ.comap Subtype.val) := by simp_rw [hgφ]
    _ = ∫ x in S, φ x ∂μ := integral_subtype_comap hS _
    _ = ∫ x, φ x ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hφ

end GSpinGGP
