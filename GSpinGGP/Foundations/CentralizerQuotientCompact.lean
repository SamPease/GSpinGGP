/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Compactness of a centralizer modulo a central subgroup

* `isCompact_image_mk_centralizer_of_forall_eq_mul`: in a Hausdorff topological group `H`, if every
  element of the centralizer of `t` is `k n` with `k` in a fixed compact set and `n` a central
  element of `N`, then the image of the centralizer in `H ⧸ N` is compact.
-/

/-- **A centralizer contained in `K · N` is compact modulo `N`**: let `H` be a Hausdorff
topological group, `N` a subgroup, `t ∈ H` and `K` compact such that every `s` commuting with `t`
is `k n` with `k ∈ K` and `n ∈ N` central.  Then the image of `Z_H(t)` in `H ⧸ N` is compact: it
is the image of the compact set `K ∩ Z_H(t)` (`k = s n⁻¹` commutes with `t`). -/
theorem isCompact_image_mk_centralizer_of_forall_eq_mul {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (N : Subgroup H) (t : H)
    {K : Set H} (hK : IsCompact K)
    (h : ∀ s : H, Commute s t → ∃ k ∈ K, ∃ n ∈ N, (∀ r : H, Commute n r) ∧ s = k * n) :
    IsCompact (QuotientGroup.mk '' (Subgroup.centralizer ({t} : Set H) : Set H) :
      Set (H ⧸ N)) := by
  have hcl : IsClosed (Subgroup.centralizer ({t} : Set H) : Set H) := Set.isClosed_centralizer _
  convert (hK.inter_right hcl).image QuotientGroup.continuous_mk using 1
  refine le_antisymm ?_ (Set.image_mono Set.inter_subset_right)
  rintro _ ⟨s, hs, rfl⟩
  have hst : Commute s t := Subgroup.mem_centralizer_singleton_iff.1 hs
  obtain ⟨k, hk, n, hn, hnc, rfl⟩ := h s hst
  have hkt : Commute k t := by
    have : k = k * n * n⁻¹ := (mul_inv_cancel_right k n).symm
    rw [this]
    exact hst.mul_left (hnc t).inv_left
  refine ⟨k, ⟨hk, Subgroup.mem_centralizer_singleton_iff.2 hkt⟩, ?_⟩
  exact QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact hn)
