/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous partition-of-unity approximation on compact support

For a locally compact Hausdorff space `X`, a nonnegative compactly supported continuous function
`β : X → ℝ`, a continuous function `F : X → E` into a complex normed space, a dense subset
`D ⊆ E`, and `δ > 0`, `exists_approx_of_dense` approximates `β • F` by a finite sum
`∑ i, αᵢ • hᵢ` with `hᵢ ∈ D`, `αᵢ` continuous with `tsupport αᵢ ⊆ tsupport β`, and pointwise
error at most `β x * δ`.
-/

noncomputable section

open Topology

namespace GSpinGGP

/-- Finite bump-function cover of a compact set `S`: for each point `x ∈ S`, a vector `hᵢ ∈ D`
within `δ` of `F` on the support of a `[0, 1]`-valued bump `ψᵢ`, such that `∑ ψᵢ > 0` on `S`. -/
private theorem exists_bump_cover_of_dense {X E : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [NormedAddCommGroup E]
    {S : Set X} (hSc : IsCompact S) {F : X → E} (hFc : Continuous F)
    {D : Set E} (hD : Dense D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (ψ : Fin n → C(X, ℝ)) (h : Fin n → E),
      (∀ i, h i ∈ D ∧ (∀ y, ψ i y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ y, 0 < ψ i y → ‖h i - F y‖ < δ)) ∧
      ∀ y ∈ S, 0 < ∑ i : Fin n, ψ i y := by
  classical
  have hpt : ∀ x ∈ S, ∃ (hx : E) (ψ : C(X, ℝ)), hx ∈ D ∧
      (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) ∧ ψ x = 1 ∧
      (∀ y, 0 < ψ y → ‖hx - F y‖ < δ) := fun x _ => by
    obtain ⟨hx, hxD, hdist⟩ := Metric.mem_closure_iff.1 (hD (F x)) δ hδ
    have hUo : IsOpen {y | ‖hx - F y‖ < δ} :=
      isOpen_lt (continuous_const.sub hFc).norm continuous_const
    have hxU : x ∈ {y | ‖hx - F y‖ < δ} := by
      change ‖hx - F x‖ < δ; rw [← dist_eq_norm, dist_comm]; exact hdist
    obtain ⟨ψ, hψ0, hψ1, hψ01⟩ := exists_continuous_zero_one_of_isCompact'
      (isCompact_singleton (x := x)) hUo.isClosed_compl (Set.disjoint_singleton_left.2 (by simpa))
    refine ⟨hx, ψ, hxD, hψ01, hψ1 rfl, fun y hy => ?_⟩
    by_contra hnot
    have := hψ0 hnot
    simp only [Pi.zero_apply] at this
    linarith
  choose h_fn ψ_fn hhD hψ01 hψ1 hψU using hpt
  have hcov : S ⊆ ⋃ (x : S), {y : X | 0 < ψ_fn x.val x.property y} := fun x hx =>
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, by change 0 < ψ_fn x hx x; rw [hψ1 x hx]; exact zero_lt_one⟩
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun x : S => {y : X | 0 < ψ_fn x.val x.property y})
    (fun x => isOpen_lt continuous_const (ψ_fn x.val x.property).continuous) hcov
  let e : Fin (Fintype.card ↥t) ≃ ↥t := (Fintype.equivFin ↥t).symm
  refine ⟨Fintype.card ↥t, fun i => ψ_fn (e i).val.val (e i).val.property,
    fun i => h_fn (e i).val.val (e i).val.property,
    fun i => ⟨hhD _ _, hψ01 _ _, hψU _ _⟩, fun y hy => ?_⟩
  obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.1 (ht hy)
  refine Finset.sum_pos' (fun i _ => (hψ01 _ _ y).1) ⟨e.symm ⟨x, hxt⟩, Finset.mem_univ _, ?_⟩
  simpa [e] using hxy

/-- **Continuous partition-of-unity approximation**: given a nonnegative compactly supported
continuous `β : X → ℝ`, continuous `F : X → E` into a complex normed space, a dense subset
`D ⊆ E`, and `δ > 0`, there exist finitely many continuous `αᵢ : X → ℂ` with
`tsupport αᵢ ⊆ tsupport β` and `hᵢ ∈ D` such that
`‖∑ i, αᵢ x • hᵢ - (β x : ℂ) • F x‖ ≤ β x * δ` for all `x`. -/
theorem exists_approx_of_dense {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : X → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β) (hβ0 : ∀ x, 0 ≤ β x)
    {F : X → E} (hFc : Continuous F) {D : Set E} (hD : Dense D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (α : Fin n → X → ℂ) (h : Fin n → E),
      (∀ i, Continuous (α i) ∧ tsupport (α i) ⊆ tsupport β ∧ h i ∈ D) ∧
      ∀ x : X, ‖(∑ i, α i x • h i) - (β x : ℂ) • F x‖ ≤ β x * δ := by
  set S : Set X := tsupport β
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => ?_⟩
    have hx : β x = 0 := by
      by_contra hne; exact hSe.subset (subset_tsupport β hne)
    simp [hx]
  obtain ⟨n, ψ, h, hψ, hs_pos⟩ := exists_bump_cover_of_dense hβs hFc hD hδ
  let s : X → ℝ := fun y => ∑ i : Fin n, ψ i y
  have hsc : Continuous s := by fun_prop
  obtain ⟨y₀, hy₀S, hy₀min⟩ := hβs.exists_isMinOn hSne hsc.continuousOn
  set m : ℝ := s y₀
  have hm : 0 < m := hs_pos y₀ hy₀S
  let ρ : Fin n → X → ℝ := fun i y => ψ i y / max (s y) m
  let α : Fin n → X → ℂ := fun i y => ((β y * ρ i y : ℝ) : ℂ)
  refine ⟨n, α, h, fun i => ⟨?_, ?_, (hψ i).1⟩, fun y => ?_⟩
  · exact Complex.continuous_ofReal.comp
      (hβc.mul ((ψ i).continuous.div (hsc.max continuous_const) fun y =>
        (lt_of_lt_of_le hm (le_max_right _ _)).ne'))
  · refine closure_minimal (fun y hy => subset_tsupport β fun hβy => hy ?_) isClosed_closure
    simp [α, hβy]
  · by_cases hyS : y ∈ S
    · have hle : m ≤ s y := hy₀min hyS
      have hsumρ : ∑ i : Fin n, ρ i y = 1 := by
        simp only [ρ, max_eq_left hle, ← Finset.sum_div]
        exact div_self (hs_pos y hyS).ne'
      have hdiff : (∑ i, α i y • h i) - (β y : ℂ) • F y = ∑ i, α i y • (h i - F y) := by
        have hsumα : ∑ i, α i y = (β y : ℂ) := by
          simp only [α, ← Complex.ofReal_sum, ← Finset.mul_sum, hsumρ, mul_one]
        rw [← hsumα, Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
      rw [hdiff]
      calc ‖∑ i, α i y • (h i - F y)‖
          ≤ ∑ i, ‖α i y • (h i - F y)‖ := norm_sum_le _ _
        _ ≤ ∑ i, β y * ρ i y * δ := Finset.sum_le_sum fun i _ => by
            have hρ0 : 0 ≤ ρ i y := div_nonneg ((hψ i).2.1 y).1 (hm.le.trans (le_max_right _ _))
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hβ0 y) hρ0)]
            by_cases hψp : 0 < ψ i y
            · exact mul_le_mul_of_nonneg_left ((hψ i).2.2 y hψp).le (mul_nonneg (hβ0 y) hρ0)
            · simp [ρ, le_antisymm (not_lt.1 hψp) ((hψ i).2.1 y).1]
        _ = β y * δ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hsumρ, mul_one]
    · have hβy : β y = 0 := by by_contra hne; exact hyS (subset_tsupport β hne)
      simp [α, hβy]

end GSpinGGP
