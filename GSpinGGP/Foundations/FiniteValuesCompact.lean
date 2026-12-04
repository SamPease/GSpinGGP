/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Invariant locally constant functions take finitely many values on sets compact modulo an action

A function that is locally constant at every point of a compact set `K` takes finitely many values
on `K` (`IsCompact.finite_image_of_eventually_eq`; Mathlib's `IsLocallyConstant.range_finite` is the
case of a compact space and a function that is locally constant everywhere).  If moreover `f` is
invariant under a group action, it takes finitely many values on every set contained in the
saturation `⋃ g, g • K` (`IsCompact.finite_image_of_subset_iUnion_smul`).  The form used for
`p`-adic groups: a function invariant under conjugation and under translation by a set `A`
(the split centre), locally constant at the points of a compact `K`, takes finitely many values on
a set of elements of the form `a · x k x⁻¹`, `a ∈ A`, `k ∈ K`, i.e. a set compact modulo
conjugation and `A` (`IsCompact.finite_image_of_subset_mul_conj`).

This is meant to replace, for `p`-adic `F`, the topological arguments of Beuzart-Plessis
(Astérisque 418, proof of Prop. 11.2.1, pp. 242–244) by finite decompositions.
-/

open Topology Filter
open scoped Pointwise

namespace GSpinGGP

variable {X β : Type*} [TopologicalSpace X]

/-- A function that is locally constant at every point of a compact set `K` takes finitely many
values on `K` (Tau Ceti's `IsLocallyConstant.finite_image_of_isCompact` is the case of a function
that is locally constant everywhere). -/
theorem _root_.IsCompact.finite_image_of_eventually_eq {f : X → β} {K : Set X} (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = f x) : (f '' K).Finite := by
  have := isCompact_iff_compactSpace.1 hK
  have hlc : IsLocallyConstant (fun x : K => f x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact (continuous_subtypeVal.tendsto x).eventually (hloc x x.property)
  rw [Set.image_eq_range]
  exact hlc.range_finite

/-- **An invariant function, locally constant at the points of a compact `K`, takes finitely many
values on every subset of `⋃ g, g • K`** (a set "compact modulo the action"). -/
theorem _root_.IsCompact.finite_image_of_subset_iUnion_smul {G : Type*} [Group G] [MulAction G X]
    {f : X → β} {K S : Set X} (hK : IsCompact K) (hloc : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = f x)
    (hS : S ⊆ ⋃ g : G, g • K) (hinv : ∀ (g : G) (x : X), x ∈ K → f (g • x) = f x) :
    (f '' S).Finite := by
  refine (hK.finite_image_of_eventually_eq hloc).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨g, x, hx, rfl⟩ := Set.mem_iUnion.1 (hS hy)
  exact ⟨x, hx, (hinv g x hx).symm⟩

/-- **Compact modulo conjugation and translation by `A`**: if `f : G → β` is locally constant at
the points of a compact `K ⊆ G` and `f (a · x k x⁻¹) = f k` for `a ∈ A`, `k ∈ K`, then `f` takes
finitely many values on every set of elements of the form `a · x k x⁻¹` with `a ∈ A`, `k ∈ K`. -/
theorem _root_.IsCompact.finite_image_of_subset_mul_conj {G : Type*} [Group G] [TopologicalSpace G]
    (A : Set G) {f : G → β} {K S : Set G} (hK : IsCompact K)
    (hloc : ∀ k ∈ K, ∀ᶠ y in 𝓝 k, f y = f k)
    (hS : ∀ g ∈ S, ∃ a ∈ A, ∃ x : G, ∃ k ∈ K, g = a * (x * k * x⁻¹))
    (hinv : ∀ a ∈ A, ∀ (x k : G), k ∈ K → f (a * (x * k * x⁻¹)) = f k) :
    (f '' S).Finite := by
  refine (hK.finite_image_of_eventually_eq hloc).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨a, ha, x, k, hk, rfl⟩ := hS g hg
  exact ⟨k, hk, (hinv a ha x k hk).symm⟩

end GSpinGGP
