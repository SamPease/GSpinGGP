/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OuterTensorRep
import GSpinGGP.Sanity.AxiomRedTeam.Common

/-!
# A check of `IsOuterTensor`

For characters, `χ ⊠ χ'` is the character `(a, c) ↦ χ(a) χ'(c)`, with the multiplication of `ℂ` as
the tensor map (`isOuterTensor_charRep`).
-/

noncomputable section

open GSpinGGP.AxiomRedTeam

open scoped InnerProductSpace

namespace GSpinGGP.Sanity

/-- The multiplication of `ℂ` is compatible with the scalar products, and its values have dense
span. -/
theorem inner_mul_and_dense : (∀ w w' v v' : ℂ, ⟪w * v, w' * v'⟫_ℂ = ⟪w, w'⟫_ℂ * ⟪v, v'⟫_ℂ) ∧
    Dense (Submodule.span ℂ {x | ∃ w v : ℂ, x = LinearMap.mul ℂ ℂ w v} : Set ℂ) := by
  refine ⟨fun w w' v v' => ?_, dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun x =>
    subset_closure (Submodule.subset_span ⟨x, 1, (mul_one x).symm⟩))⟩
  simp only [RCLike.inner_apply, map_mul]
  ring

/-- **Characters**: `χ ⊠ χ'` is the character `(a, c) ↦ χ(a) χ'(c)`. -/
theorem isOuterTensor_charRep {A C : Type} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] (χ : A →ₜ* Circle) (χ' : C →ₜ* Circle) (τ : A × C →ₜ* Circle)
    (hτ : ∀ a c, τ (a, c) = χ a * χ' c) :
    ∃ B : (charRep χ).H →ₗ[ℂ] (charRep χ').H →ₗ[ℂ] (charRep τ).H,
      IsOuterTensor (MonoidHom.id (A × C)) (charRep χ) (charRep χ') (charRep τ) B := by
  refine ⟨LinearMap.mul ℂ ℂ, inner_mul_and_dense.1, inner_mul_and_dense.2,
    fun a c (w v : ℂ) => ?_⟩
  change (τ (a, c) : ℂ) * (w * v) = ((χ a : ℂ) * w) * ((χ' c : ℂ) * v)
  rw [hτ, Circle.coe_mul]
  ring

end GSpinGGP.Sanity
