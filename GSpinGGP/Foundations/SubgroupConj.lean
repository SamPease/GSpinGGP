/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Conjugacy of subgroups through a homomorphism

For a family `v : α → Subgroup G` and a homomorphism `φ : H →* G`, the relation
"`v b = φ(k) (v a) φ(k)⁻¹` for some `k ∈ H`" is an equivalence relation on `α`
(`equivalence_exists_map_conj`).  For a subgroup `K ≤ G` take `φ = K.subtype`.
-/

namespace GSpinGGP

/-- Conjugacy by the image of a homomorphism `φ : H →* G` of the members of a family of subgroups
of `G` is an equivalence relation. -/
theorem equivalence_exists_map_conj {G H α : Type*} [Group G] [Group H] (φ : H →* G)
    (v : α → Subgroup G) :
    Equivalence fun a b => ∃ k : H, v b = (v a).map (MulAut.conj (φ k)).toMonoidHom where
  refl a := ⟨1, by ext z; simp⟩
  symm := fun ⟨k, hk⟩ => ⟨k⁻¹, by rw [hk, Subgroup.map_map]; ext; simp [mul_assoc]⟩
  trans := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l * k, by
    rw [hl, hk, Subgroup.map_map, map_mul, map_mul]; rfl⟩

end GSpinGGP
