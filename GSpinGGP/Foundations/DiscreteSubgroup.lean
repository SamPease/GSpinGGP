/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Discrete subgroups of vector spaces

* `AddSubgroup.discreteTopology_of_forall_mem_zmultiples`: a subgroup on which finitely many
  continuous additive functions take values in `ℤ c` and have no common zero but `0` is discrete.
* `AddSubgroup.exists_contDiff_eq_one_eq_zero`: a smooth function of compact support that is `1` at
  `0` and `0` at the other points of a discrete subgroup.
* `AddSubgroup.locallyFinite_support_sub`: for `c` of compact support and `P` continuous, the
  supports of the functions `x ↦ c (P x - l)`, `l` in a discrete subgroup, are locally finite.
-/

open Topology
open scoped ContDiff Pointwise

namespace AddSubgroup

/-- A subgroup is discrete if finitely many continuous additive functions take values in `ℤ c` on it
and have no common zero there but `0`. -/
theorem discreteTopology_of_forall_mem_zmultiples {E ι : Type*} [AddCommGroup E]
    [TopologicalSpace E] [Finite ι] (Λ : AddSubgroup E) {c : ℝ} (f : ι → E →+ ℝ)
    (hf : ∀ i, Continuous (f i)) (hΛ : ∀ i, ∀ x ∈ Λ, f i x ∈ zmultiples c)
    (h0 : ∀ x ∈ Λ, (∀ i, f i x = 0) → x = 0) : DiscreteTopology ↥Λ := by
  let φ : ↥Λ → (ι → ↥(zmultiples c)) := fun x i => ⟨f i x, hΛ i x x.2⟩
  have hφ : Continuous φ :=
    continuous_pi fun i => ((hf i).comp continuous_subtypeVal).subtype_mk _
  refine DiscreteTopology.of_continuous_injective hφ fun x y h => Subtype.ext (sub_eq_zero.1 ?_)
  refine h0 _ (Λ.sub_mem x.2 y.2) fun i => ?_
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (congrFun h i)

/-- A smooth function of compact support that is `1` at `0` and `0` at the other points of a
discrete subgroup. -/
theorem exists_contDiff_eq_one_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : AddSubgroup E) [DiscreteTopology ↥Λ] :
    ∃ c : E → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ c 0 = 1 ∧ ∀ l ∈ Λ, l ≠ 0 → c l = 0 := by
  obtain ⟨U, hU, h⟩ := isOpen_induced_iff.1 (isOpen_discrete ({0} : Set ↥Λ))
  have h0 : (0 : ↥Λ) ∈ Subtype.val ⁻¹' U := h ▸ rfl
  obtain ⟨c, hcU, hcs, hc, -, hc1⟩ := exists_contDiff_tsupport_subset (hU.mem_nhds h0)
  refine ⟨c, hc, hcs, hc1, fun l hl hl0 => ?_⟩
  by_contra hne
  have h1 : (⟨l, hl⟩ : ↥Λ) ∈ Subtype.val ⁻¹' U := hcU (subset_tsupport c hne)
  rw [h] at h1
  exact hl0 (congrArg Subtype.val h1)

/-- For `c` of compact support and `P` continuous, the supports of the functions `x ↦ c (P x - l)`,
`l` in a discrete subgroup, are locally finite. -/
theorem locallyFinite_support_sub {E X Y : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [TopologicalSpace X] [Zero Y] (Λ : AddSubgroup E) [DiscreteTopology ↥Λ] {c : E → Y}
    (hc : HasCompactSupport c) {P : X → E} (hP : Continuous P) :
    LocallyFinite fun l : ↥Λ => Function.support fun x => c (P x - l) := by
  intro x₀
  refine ⟨P ⁻¹' Metric.ball (P x₀) 1,
    (Metric.isOpen_ball.preimage hP).mem_nhds (Metric.mem_ball_self zero_lt_one), ?_⟩
  have hfin : ((Metric.closedBall (P x₀) 1 - tsupport c) ∩ (Λ : Set E)).Finite :=
    Λ.finite_inter (Metric.isBounded_closedBall.sub hc.isBounded)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨l, hl⟩ ⟨x, hx, hxU⟩
  exact ⟨Set.mem_sub.mpr ⟨P x, Metric.ball_subset_closedBall hxU, P x - l,
    subset_tsupport c hx, sub_sub_cancel _ _⟩, hl⟩

end AddSubgroup
