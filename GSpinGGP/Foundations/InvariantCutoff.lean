/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Cutoff functions for a subgroup `C` that are invariant under a normalized subgroup `U`

Let `C` and `U` be closed unimodular subgroups of a locally compact Hausdorff group `G`, with `C`
normalizing `U`, such that `{c ∈ C | U c ∩ K ≠ ∅}` is relatively compact for every compact `K`.
For a compact `X ⊆ G` there is a continuous `α : G → ℝ`, left `U`-invariant and supported in `U K`
for a compact `K`, with `∫_C α(c x) dc = 1` for `x ∈ X` (`exists_continuous_invariant_cutoff`).

It is the usual construction of a cutoff function for `C` on the quotient `U\G`: average a bump
function over `U`, then divide by the integral over `C`.  Both steps use the same lemma
(`continuous_integral_subgroup_mul`, `integral_subgroup_mul_pos`) on `g ↦ ∫_S f(s g) ds`.
-/

open MeasureTheory Topology

open scoped Pointwise

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Average

variable {S : Subgroup G} [MeasurableSpace ↥S] [BorelSpace ↥S] {μ : Measure ↥S} {f : G → ℝ}

/-- **Continuity of `g ↦ ∫_S f(s g) ds`** for a closed subgroup `S` of a locally compact group and
`f` continuous, when for `g` in a compact set only `s` in a compact set contribute. -/
theorem continuous_integral_subgroup_mul [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
    (hS : IsClosed (S : Set G)) (hf : Continuous f)
    (hprop : ∀ N : Set G, IsCompact N →
      ∃ D : Set G, IsCompact D ∧ ∀ s ∈ S, ∀ g ∈ N, f (s * g) ≠ 0 → s ∈ D) :
    Continuous fun g => ∫ s : ↥S, f (s * g) ∂μ := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨N, hN, hg₀⟩ := exists_compact_mem_nhds g₀
  obtain ⟨D, hD, hDs⟩ := hprop N hN
  refine ContinuousOn.continuousAt (s := N) ?_ hg₀
  refine continuousOn_integral_of_compact_support (f := fun g (s : ↥S) => f (s * g))
    (hS.isClosedEmbedding_subtypeVal.isCompact_preimage hD)
    (Continuous.continuousOn (by fun_prop)) fun g s hg hs => ?_
  by_contra hne
  exact hs (hDs s s.2 g hg hne)

/-- **Positivity of `∫_S f(s g) ds`** for `f ≥ 0` continuous with `f(g) ≠ 0`, when only `s` in a
compact set contribute. -/
theorem integral_subgroup_mul_pos [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hS : IsClosed (S : Set G)) (hf : Continuous f) (hf0 : ∀ g, 0 ≤ f g) {g : G} (hg : f g ≠ 0)
    {D : Set G} (hD : IsCompact D) (hDs : ∀ s ∈ S, f (s * g) ≠ 0 → s ∈ D) :
    0 < ∫ s : ↥S, f (s * g) ∂μ := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) (by fun_prop)
    (HasCompactSupport.intro (hS.isClosedEmbedding_subtypeVal.isCompact_preimage hD)
      fun s hs => ?_)
    (fun s => hf0 _) (by simpa using hg)
  by_contra hne
  exact hs (hDs s s.2 hne)

end Average

/-- **A `U`-invariant cutoff function for `C`.**  Let `C`, `U` be closed subgroups of a locally
compact Hausdorff group `G` with right invariant Haar measures `μC`, `μU`, `C` normalizing `U`, and
suppose that for every compact `K` the `c ∈ C` with `u c ∈ K` for some `u ∈ U` lie in a compact
set.  Then for every compact `X ⊆ G` there is a continuous `α ≥ 0` on `G`, left `U`-invariant and
supported in `U K` for a compact `K`, with `∫_C α(c x) dμC(c) = 1` for `x ∈ X`. -/
theorem exists_continuous_invariant_cutoff [LocallyCompactSpace G] [T2Space G]
    {C U : Subgroup G}
    (hC : IsClosed (C : Set G)) (hU : IsClosed (U : Set G))
    (hCU : ∀ c ∈ C, ∀ u ∈ U, c * u * c⁻¹ ∈ U) [MeasurableSpace ↥C] [BorelSpace ↥C]
    [MeasurableSpace ↥U] [BorelSpace ↥U] (μC : Measure ↥C) [μC.IsHaarMeasure]
    [μC.IsMulRightInvariant] (μU : Measure ↥U) [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
    (hprop : ∀ K : Set G, IsCompact K →
      ∃ D : Set G, IsCompact D ∧ ∀ c ∈ C, ∀ u ∈ U, u * c ∈ K → c ∈ D)
    {X : Set G} (hX : IsCompact X) :
    ∃ α : G → ℝ, Continuous α ∧ (∀ g, 0 ≤ α g) ∧ (∀ u ∈ U, ∀ g, α (u * g) = α g) ∧
      (∃ K : Set G, IsCompact K ∧ ∀ g, α g ≠ 0 → ∃ u ∈ U, ∃ k ∈ K, g = u * k) ∧
      ∀ x ∈ X, ∫ c : ↥C, α (c * x) ∂μC = 1 := by
  obtain ⟨β, hβX, -, hβs, hβ01⟩ :=
    exists_continuous_one_zero_of_isCompact hX isClosed_empty (Set.disjoint_empty X)
  -- `α₀(g) = ∫_U β(u g) du`
  set α₀ : G → ℝ := fun g => ∫ u : ↥U, β (u * g) ∂μU with hα₀
  have hU1 : ∀ N : Set G, IsCompact N →
      ∃ D : Set G, IsCompact D ∧ ∀ u ∈ U, ∀ g ∈ N, β (u * g) ≠ 0 → u ∈ D := fun N hN =>
    ⟨tsupport β * N⁻¹, hβs.mul hN.inv, fun u _ g hg hne =>
      ⟨_, subset_tsupport _ hne, g⁻¹, Set.inv_mem_inv.2 hg, by group⟩⟩
  have hα₀c : Continuous α₀ := continuous_integral_subgroup_mul hU β.continuous hU1
  have hα₀0 : ∀ g, 0 ≤ α₀ g := fun g => integral_nonneg fun u => (hβ01 _).1
  have hα₀U : ∀ u ∈ U, ∀ g, α₀ (u * g) = α₀ g := fun u hu g => by
    simpa [hα₀, mul_assoc] using
      integral_mul_right_eq_self (μ := μU) (fun v : ↥U => β (v * g)) ⟨u, hu⟩
  have hα₀s : ∀ g, α₀ g ≠ 0 → ∃ u ∈ U, u * g ∈ tsupport β := fun g hg => by
    by_contra! h
    refine hg (integral_eq_zero_of_ae (.of_forall fun u => ?_))
    exact image_eq_zero_of_notMem_tsupport (h u u.2)
  have hα₀X : ∀ x ∈ X, α₀ x ≠ 0 := fun x hx => by
    obtain ⟨D, hD, hDs⟩ := hU1 {x} isCompact_singleton
    exact (integral_subgroup_mul_pos hU β.continuous (fun g => (hβ01 g).1)
      (by rw [hβX hx]; exact one_ne_zero) hD fun u hu => hDs u hu x rfl).ne'
  -- `A(g) = ∫_C α₀(c g) dc`
  set A : G → ℝ := fun g => ∫ c : ↥C, α₀ (c * g) ∂μC with hA
  have hC1 : ∀ N : Set G, IsCompact N →
      ∃ D : Set G, IsCompact D ∧ ∀ c ∈ C, ∀ g ∈ N, α₀ (c * g) ≠ 0 → c ∈ D := fun N hN => by
    obtain ⟨D, hD, hDs⟩ := hprop (tsupport β * N⁻¹) (hβs.mul hN.inv)
    refine ⟨D, hD, fun c hc g hg hne => ?_⟩
    obtain ⟨u, hu, hmem⟩ := hα₀s _ hne
    exact hDs c hc u hu ⟨_, hmem, g⁻¹, Set.inv_mem_inv.2 hg, by group⟩
  have hAc : Continuous A := continuous_integral_subgroup_mul hC hα₀c hC1
  have hAC : ∀ c ∈ C, ∀ g, A (c * g) = A g := fun c hc g => by
    simpa [hA, mul_assoc] using
      integral_mul_right_eq_self (μ := μC) (fun b : ↥C => α₀ (b * g)) ⟨c, hc⟩
  have hAU : ∀ u ∈ U, ∀ g, A (u * g) = A g := fun u hu g => by
    refine integral_congr_ae (.of_forall fun c => ?_)
    have e : (c : G) * (u * g) = (c * u * (c : G)⁻¹) * (c * g) := by group
    change α₀ (c * (u * g)) = α₀ (c * g)
    rw [e, hα₀U _ (hCU c c.2 u hu)]
  have hApos : ∀ x ∈ X, 0 < A x := fun x hx => by
    obtain ⟨D, hD, hDs⟩ := hC1 {x} isCompact_singleton
    exact integral_subgroup_mul_pos hC hα₀c hα₀0 (hα₀X x hx) hD fun c hc => hDs c hc x rfl
  -- divide by `A`, cut off below by its minimum `δ > 0` on `X`
  obtain ⟨δ, hδ, hδA⟩ := hX.exists_forall_le' hAc.continuousOn hApos
  have hmax : ∀ g, 0 < max (A g) δ := fun g => lt_max_of_lt_right hδ
  refine ⟨fun g => α₀ g * (max (A g) δ)⁻¹,
    hα₀c.mul ((hAc.max continuous_const).inv₀ fun g => (hmax g).ne'),
    fun g => mul_nonneg (hα₀0 g) (inv_nonneg.2 (hmax g).le),
    fun u hu g => by simp only [hα₀U u hu, hAU u hu],
    ⟨tsupport β, hβs, fun g hg => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨u, hu, hmem⟩ := hα₀s g (left_ne_zero_of_mul hg)
    exact ⟨u⁻¹, U.inv_mem hu, _, hmem, by group⟩
  · simp only [hAC _ (Subtype.prop _), max_eq_left (hδA x hx)]
    rw [integral_mul_const]
    exact mul_inv_cancel₀ (hApos x hx).ne'

end GSpinGGP
