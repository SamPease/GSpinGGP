/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.Algebra.Module.ZLattice.AddChar
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Unitary characters of a discrete subgroup of a real vector space

Every unitary character of a discrete subgroup `Λ` of a finite-dimensional real vector space `E`
(of any rank) is the restriction of a character `x ↦ e^{i ℓ(x)}` of `E`, `ℓ` a linear form
(`AddSubgroup.exists_circleExp_eq`).  So for a homomorphism `H : A → E` with discrete image, every
unitary character of `A` that is trivial on `ker H` is `a ↦ e^{i ℓ(H a)}`
(`AddMonoidHom.exists_circleExp_eq`).

The case of a full lattice is Tau Ceti's
`AddChar.exists_continuousLinearMap_forall_apply_eq_circleExp`; a discrete subgroup is a full
lattice in its span.
-/

open Submodule

/-- **Unitary characters of a discrete subgroup extend**: for a discrete subgroup `Λ` of a
finite-dimensional real vector space `E` and a character `φ` of `Λ` with values in the circle, there
is a linear form `ℓ` on `E` with `e^{i ℓ(x)} = φ(x)` for all `x ∈ Λ`. -/
theorem AddSubgroup.exists_circleExp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : AddSubgroup E) [DiscreteTopology Λ] (φ : AddChar Λ Circle) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ x : Λ, Circle.exp (ℓ x) = φ x := by
  -- `Λ` is a lattice of full rank in its span `E'`
  let E' : Submodule ℝ E := span ℝ (Λ : Set E)
  let L := ZLattice.comap ℝ Λ.toIntSubmodule E'.subtype
  let j : L →+ Λ := AddMonoidHom.mk' (fun y => ⟨((y : E') : E), y.property⟩) fun _ _ => rfl
  have : DiscreteTopology Λ.toIntSubmodule := ‹DiscreteTopology Λ›
  have : IsZLattice ℝ L := ZLattice.instIsZLatticeComapSpanSubtype Λ.toIntSubmodule
  obtain ⟨ℓ', hℓ'⟩ :=
    (φ.compAddMonoidHom j).exists_continuousLinearMap_forall_apply_eq_circleExp
  obtain ⟨ℓ, hℓ⟩ := ℓ'.toLinearMap.exists_extend
  refine ⟨ℓ, fun x => ?_⟩
  have h1 : ℓ x = ℓ' ⟨x, subset_span x.property⟩ :=
    DFunLike.congr_fun hℓ ⟨x, subset_span x.property⟩
  rw [h1]
  exact (hℓ' ⟨⟨x, subset_span x.property⟩, x.property⟩).symm

/-- For a homomorphism `H : A → E` with discrete image, a unitary character `θ` of `A` that is
trivial on the kernel of `H` is `a ↦ e^{i ℓ(H a)}` for a linear form `ℓ` on `E`. -/
theorem AddMonoidHom.exists_circleExp_eq {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddGroup A] (H : A →+ E) [DiscreteTopology H.range]
    (θ : AddChar A Circle) (hθ : ∀ a, H a = 0 → θ a = 1) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ a, Circle.exp (ℓ (H a)) = θ a := by
  have h (a b : A) (hab : H a = H b) : θ a = θ b := by
    rw [← sub_add_cancel a b, θ.map_add_eq_mul, hθ _ (by rw [map_sub, hab, sub_self]), one_mul]
  choose s hs using fun x : H.range => x.property
  obtain ⟨ℓ, hℓ⟩ := H.range.exists_circleExp_eq
    { toFun := fun x => θ (s x)
      map_zero_eq_one' := hθ _ (hs 0)
      map_add_eq_mul' := fun x y => (h _ (s x + s y) (by rw [map_add, hs, hs, hs]; rfl)).trans
        (θ.map_add_eq_mul _ _) }
  exact ⟨ℓ, fun a => (hℓ ⟨H a, a, rfl⟩).trans (h _ _ (hs _))⟩
