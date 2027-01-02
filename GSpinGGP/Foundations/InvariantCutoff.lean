/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Cutoff functions for a subgroup `C` that are invariant under a normalized subgroup `U`

Let `C` and `U` be closed subgroups of a locally compact group `G`, with `C` normalizing `U`, such
that `{c ∈ C | U c ∩ K ≠ ∅}` is relatively compact for every compact `K`.  For a right Haar measure
on `C` and a compact `X ⊆ G` there is a continuous `α : G → ℝ`, left `U`-invariant and supported in
`U K` for a compact `K`, with `∫_C α(c x) dc = 1` for `x ∈ X`
(`exists_continuous_invariant_cutoff`).

It is the usual construction of a cutoff function for `C` on the quotient `U\G`:
* `exists_continuous_invariant_bump`: average a bump function over `U`;
* `exists_continuous_normalized_cutoff`: divide by the integral over `C`.  This is stated for a
  continuous homomorphism `ι : H → G` in place of the inclusion of `C`.

Both steps use the same two lemmas (`continuous_integral_hom_mul`, `integral_hom_mul_pos`) on
`g ↦ ∫_H f(ι(h) g) dh`.
-/

open MeasureTheory Topology

open scoped Pointwise

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Hom

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  {ι : H →* G} {μ : Measure H} {f : G → ℝ}

/-- **Continuity of `g ↦ ∫_H f(ι(h) g) dh`** for `f` continuous and `ι : H → G` a continuous
homomorphism to a locally compact group, when for `g` in a compact set only `h` in a compact set
contribute. -/
theorem continuous_integral_hom_mul [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
    (hι : Continuous ι) (hf : Continuous f)
    (hprop : ∀ N : Set G, IsCompact N →
      ∃ D : Set H, IsCompact D ∧ ∀ h, ∀ g ∈ N, f (ι h * g) ≠ 0 → h ∈ D) :
    Continuous fun g => ∫ h, f (ι h * g) ∂μ := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨N, hN, hg₀⟩ := exists_compact_mem_nhds g₀
  obtain ⟨D, hD, hDs⟩ := hprop N hN
  refine ContinuousOn.continuousAt (s := N) ?_ hg₀
  refine continuousOn_integral_of_compact_support (f := fun g h => f (ι h * g)) hD
    (Continuous.continuousOn (by fun_prop)) fun g h hg hh => ?_
  by_contra hne
  exact hh (hDs h g hg hne)

/-- **Positivity of `∫_H f(ι(h) g) dh`** for `f ≥ 0` continuous with `f(g) ≠ 0`, when only `h` in a
compact set contribute. -/
theorem integral_hom_mul_pos [R1Space H] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hι : Continuous ι) (hf : Continuous f) (hf0 : ∀ g, 0 ≤ f g) {g : G} (hg : f g ≠ 0)
    {D : Set H} (hD : IsCompact D) (hDs : ∀ h, f (ι h * g) ≠ 0 → h ∈ D) :
    0 < ∫ h, f (ι h * g) ∂μ := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) (by fun_prop)
    (HasCompactSupport.intro hD fun h hh => ?_) (fun h => hf0 _) (by simpa using hg)
  by_contra hne
  exact hh (hDs h hne)

/-- **Normalizing a cutoff function.**  Let `ι : H → G` be a continuous homomorphism to a locally
compact group, `μ` a right Haar measure on `H`, and `α₀ ≥ 0` continuous on `G` such that for `g` in
a compact set `α₀(ι(h) g) ≠ 0` only for `h` in a compact set.  If `α₀` has no zero on the compact
set `X`, then there is a continuous `α ≥ 0`, zero where `α₀` is, with `∫_H α(ι(h) x) dμ(h) = 1` for
`x ∈ X`.  If `α₀` is left invariant under a subgroup `U` normalized by `ι(H)`, then so is `α`. -/
theorem exists_continuous_normalized_cutoff [LocallyCompactSpace G] [IsTopologicalGroup H]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]
    {U : Subgroup G} (hι : Continuous ι) {α₀ : G → ℝ} (hα₀ : Continuous α₀)
    (hα₀0 : ∀ g, 0 ≤ α₀ g)
    (hprop : ∀ N : Set G, IsCompact N →
      ∃ D : Set H, IsCompact D ∧ ∀ h, ∀ g ∈ N, α₀ (ι h * g) ≠ 0 → h ∈ D)
    (hα₀U : ∀ u ∈ U, ∀ g, α₀ (u * g) = α₀ g) (hιU : ∀ h, ∀ u ∈ U, ι h * u * (ι h)⁻¹ ∈ U)
    {X : Set G} (hX : IsCompact X) (hα₀X : ∀ x ∈ X, α₀ x ≠ 0) :
    ∃ α : G → ℝ, Continuous α ∧ (∀ g, 0 ≤ α g) ∧ (∀ u ∈ U, ∀ g, α (u * g) = α g) ∧
      (∀ g, α g ≠ 0 → α₀ g ≠ 0) ∧ ∀ x ∈ X, ∫ h, α (ι h * x) ∂μ = 1 := by
  -- `A(g) = ∫_H α₀(ι(h) g) dh`
  set A : G → ℝ := fun g => ∫ h, α₀ (ι h * g) ∂μ with hA
  have hAc : Continuous A := continuous_integral_hom_mul hι hα₀ hprop
  have hAι : ∀ h g, A (ι h * g) = A g := fun h g => by
    simpa [hA, mul_assoc] using integral_mul_right_eq_self (μ := μ) (fun b => α₀ (ι b * g)) h
  have hAU : ∀ u ∈ U, ∀ g, A (u * g) = A g := fun u hu g => by
    refine integral_congr_ae (.of_forall fun h => ?_)
    have e : ι h * (u * g) = (ι h * u * (ι h)⁻¹) * (ι h * g) := by group
    change α₀ (ι h * (u * g)) = α₀ (ι h * g)
    rw [e, hα₀U _ (hιU h u hu)]
  have hApos : ∀ x ∈ X, 0 < A x := fun x hx => by
    obtain ⟨D, hD, hDs⟩ := hprop {x} isCompact_singleton
    exact integral_hom_mul_pos hι hα₀ hα₀0 (hα₀X x hx) hD fun h => hDs h x rfl
  -- divide by `A`, cut off below by its minimum `δ > 0` on `X`
  obtain ⟨δ, hδ, hδA⟩ := hX.exists_forall_le' hAc.continuousOn hApos
  have hmax : ∀ g, 0 < max (A g) δ := fun g => lt_max_of_lt_right hδ
  refine ⟨fun g => α₀ g * (max (A g) δ)⁻¹,
    hα₀.mul ((hAc.max continuous_const).inv₀ fun g => (hmax g).ne'),
    fun g => mul_nonneg (hα₀0 g) (inv_nonneg.2 (hmax g).le),
    fun u hu g => by simp only [hα₀U u hu, hAU u hu],
    fun g hg => left_ne_zero_of_mul hg, fun x hx => ?_⟩
  simp only [hAι, max_eq_left (hδA x hx)]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ (hApos x hx).ne'

end Hom

variable [LocallyCompactSpace G]

/-- **A `U`-invariant bump function**: for a closed subgroup `U` of a locally compact group `G` and
`X ⊆ G` compact there is a continuous `α ≥ 0`, left `U`-invariant, supported in `U K` for a compact
`K`, without zeros on `X`: the average over `U` of a bump function. -/
theorem exists_continuous_invariant_bump {U : Subgroup G} (hU : IsClosed (U : Set G)) {X : Set G}
    (hX : IsCompact X) :
    ∃ α : G → ℝ, Continuous α ∧ (∀ g, 0 ≤ α g) ∧ (∀ u ∈ U, ∀ g, α (u * g) = α g) ∧
      (∃ K : Set G, IsCompact K ∧ ∀ g, α g ≠ 0 → ∃ u ∈ U, ∃ k ∈ K, g = u * k) ∧
      ∀ x ∈ X, α x ≠ 0 := by
  borelize ↥U
  have : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  set μ : Measure ↥U := (Measure.haar : Measure ↥U).inv
  obtain ⟨β, hβX, -, hβs, hβ01⟩ :=
    exists_continuous_one_zero_of_isCompact hX isClosed_empty (Set.disjoint_empty X)
  have hprop : ∀ N : Set G, IsCompact N →
      ∃ D : Set ↥U, IsCompact D ∧ ∀ u, ∀ g ∈ N, β (U.subtype u * g) ≠ 0 → u ∈ D := fun N hN =>
    ⟨_, hU.isClosedEmbedding_subtypeVal.isCompact_preimage (hβs.mul hN.inv), fun u g hg hne =>
      ⟨_, subset_tsupport _ hne, g⁻¹, Set.inv_mem_inv.2 hg, by simp⟩⟩
  refine ⟨fun g => ∫ u : ↥U, β (U.subtype u * g) ∂μ,
    continuous_integral_hom_mul continuous_subtypeVal β.continuous hprop,
    fun g => integral_nonneg fun u => (hβ01 _).1, fun u hu g => ?_,
    ⟨tsupport β, hβs, fun g hg => ?_⟩, fun x hx => ?_⟩
  · simpa [mul_assoc] using
      integral_mul_right_eq_self (μ := μ) (fun v : ↥U => β (v * g)) ⟨u, hu⟩
  · by_contra! h
    refine hg (integral_eq_zero_of_ae (.of_forall fun u => ?_))
    by_contra hne
    exact h _ (U.inv_mem u.property) _ (subset_tsupport _ hne) (by simp)
  · obtain ⟨D, hD, hDs⟩ := hprop {x} isCompact_singleton
    exact (integral_hom_mul_pos continuous_subtypeVal β.continuous (fun g => (hβ01 g).1)
      (by rw [hβX hx]; exact one_ne_zero) hD fun u => hDs u x rfl).ne'

/-- **A `U`-invariant cutoff function for `C`.**  Let `C`, `U` be closed subgroups of a locally
compact group `G`, `C` normalizing `U`, `μ` a right Haar measure on `C`, and suppose that for every
compact `K` the `c ∈ C` with `u c ∈ K` for some `u ∈ U` lie in a compact set.  Then for every
compact `X ⊆ G` there is a continuous `α ≥ 0` on `G`, left `U`-invariant and supported in `U K` for
a compact `K`, with `∫_C α(c x) dμ(c) = 1` for `x ∈ X`. -/
theorem exists_continuous_invariant_cutoff {C U : Subgroup G} (hC : IsClosed (C : Set G))
    (hU : IsClosed (U : Set G)) (hCU : ∀ c ∈ C, ∀ u ∈ U, c * u * c⁻¹ ∈ U)
    [MeasurableSpace ↥C] [BorelSpace ↥C] (μ : Measure ↥C) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]
    (hprop : ∀ K : Set G, IsCompact K →
      ∃ D : Set G, IsCompact D ∧ ∀ c ∈ C, ∀ u ∈ U, u * c ∈ K → c ∈ D)
    {X : Set G} (hX : IsCompact X) :
    ∃ α : G → ℝ, Continuous α ∧ (∀ g, 0 ≤ α g) ∧ (∀ u ∈ U, ∀ g, α (u * g) = α g) ∧
      (∃ K : Set G, IsCompact K ∧ ∀ g, α g ≠ 0 → ∃ u ∈ U, ∃ k ∈ K, g = u * k) ∧
      ∀ x ∈ X, ∫ c : ↥C, α (c * x) ∂μ = 1 := by
  obtain ⟨α₀, hα₀, hα₀0, hα₀U, ⟨K, hK, hα₀K⟩, hα₀X⟩ := exists_continuous_invariant_bump hU hX
  have hprop₀ : ∀ N : Set G, IsCompact N →
      ∃ D : Set ↥C, IsCompact D ∧ ∀ c, ∀ g ∈ N, α₀ (C.subtype c * g) ≠ 0 → c ∈ D := fun N hN => by
    obtain ⟨D, hD, hDs⟩ := hprop (K * N⁻¹) (hK.mul hN.inv)
    refine ⟨_, hC.isClosedEmbedding_subtypeVal.isCompact_preimage hD, fun c g hg hne => ?_⟩
    obtain ⟨u, hu, k, hk, he⟩ := hα₀K _ hne
    refine hDs c c.property u⁻¹ (U.inv_mem hu) ⟨k, hk, g⁻¹, Set.inv_mem_inv.2 hg, ?_⟩
    change k * g⁻¹ = u⁻¹ * C.subtype c
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← he, mul_inv_cancel_right]
  obtain ⟨α, hα, hα0, hαU, hαα₀, hα1⟩ := exists_continuous_normalized_cutoff (ι := C.subtype)
    (μ := μ) continuous_subtypeVal hα₀ hα₀0 hprop₀ hα₀U (fun c => hCU c c.property) hX hα₀X
  exact ⟨α, hα, hα0, hαU, ⟨K, hK, fun g hg => hα₀K g (hαα₀ g hg)⟩, hα1⟩

end GSpinGGP
