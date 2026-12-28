/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Conjugacy of subgroups under a subgroup

For a family `v : α → Subgroup G` and `K ≤ G`, the relation "`v b = k (v a) k⁻¹` for some `k ∈ K`"
is an equivalence relation on `α` (`equivalence_exists_map_conj`).
-/

namespace GSpinGGP

open scoped Pointwise

/-- Conjugacy under a subgroup `K ≤ G` of the members of a family of subgroups of `G` is an
equivalence relation. -/
theorem equivalence_exists_map_conj {G α : Type*} [Group G] (K : Subgroup G)
    (v : α → Subgroup G) :
    Equivalence fun a b => ∃ k : ↥K, v b = (v a).map (MulAut.conj (k : G)).toMonoidHom where
  refl a := ⟨1, by ext z; simp⟩
  symm := by
    rintro a b ⟨k, hk⟩
    have h : v b = MulAut.conj (k : G) • v a := hk
    refine ⟨k⁻¹, ?_⟩
    change v a = MulAut.conj ((k : G)⁻¹) • v b
    rw [h, map_inv, inv_smul_smul]
  trans := by
    rintro a b c ⟨k, hk⟩ ⟨l, hl⟩
    have h : v b = MulAut.conj (k : G) • v a := hk
    have h' : v c = MulAut.conj (l : G) • v b := hl
    refine ⟨l * k, ?_⟩
    change v c = MulAut.conj ((l : G) * k) • v a
    rw [h', h, map_mul, mul_smul]

end GSpinGGP
