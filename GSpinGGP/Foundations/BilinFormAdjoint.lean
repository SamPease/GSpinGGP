/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Skew-adjoint and orthogonal endomorphisms: unfolding and extension of scalars

* `LinearMap.isSkewAdjoint_iff`: `B.IsSkewAdjoint f ↔ ∀ u v, B (f u) v = -B u (f v)`.
* `LinearMap.IsOrthogonal.isAdjointPair`, `LinearMap.IsOrthogonal.isAdjointPair_inv`,
  `LinearMap.IsSkewAdjoint.conj_units`: an orthogonal unit is adjoint to its inverse, and
  conjugation by it preserves skew-adjointness.
* `LinearMap.IsSkewAdjoint.baseChange`, `LinearMap.IsOrthogonal.baseChange`: these notions survive
  extension of scalars to any commutative algebra (using Tau Ceti's
  `LinearMap.IsAdjointPair.baseChange` and `TauCeti.BilinForm.IsIsometry.baseChange`).
-/

namespace LinearMap

section Unfold

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {B : M →ₗ[R] M →ₗ[R] N} {f : Module.End R M}

/-- Skew-adjointness, unfolded: `B (f u) v = - B u (f v)`. -/
theorem isSkewAdjoint_iff : B.IsSkewAdjoint f ↔ ∀ u v, B (f u) v = -B u (f v) := by
  simp only [IsSkewAdjoint, IsAdjointPair, Pi.neg_apply, map_neg]

theorem IsSkewAdjoint.eq (h : B.IsSkewAdjoint f) (u v : M) : B (f u) v = -B u (f v) :=
  isSkewAdjoint_iff.1 h u v

end Unfold

section BaseChange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}

/-- A skew-adjoint endomorphism stays skew-adjoint after extension of scalars. -/
theorem IsSkewAdjoint.baseChange (A : Type*) [CommRing A] [Algebra R A] {f : M →ₗ[R] M}
    (h : B.IsSkewAdjoint f) : (B.baseChange A).IsSkewAdjoint (f.baseChange A) := by
  have := IsAdjointPair.baseChange (A := A) (f := f) (g := -f) h
  rw [LinearMap.baseChange_neg] at this
  exact this

/-- An orthogonal endomorphism stays orthogonal after extension of scalars. -/
theorem IsOrthogonal.baseChange (A : Type*) [CommRing A] [Algebra R A] {f : M →ₗ[R] M}
    (h : B.IsOrthogonal f) : (B.baseChange A).IsOrthogonal (f.baseChange A) :=
  TauCeti.BilinForm.IsIsometry.baseChange A h

end BaseChange


section Units

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  {u : (Module.End R M)ˣ}

/-- The inverse of an orthogonal unit is its adjoint: `B (u⁻¹ x) y = B x (u y)`. -/
theorem IsOrthogonal.isAdjointPair_inv (h : B.IsOrthogonal (u : Module.End R M)) :
    IsAdjointPair B B ((u⁻¹ : (Module.End R M)ˣ) : Module.End R M) (u : Module.End R M) :=
  fun x y => by
    rw [← h, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]

/-- An orthogonal unit is adjoint to its inverse: `B (u x) y = B x (u⁻¹ y)`. -/
theorem IsOrthogonal.isAdjointPair (h : B.IsOrthogonal (u : Module.End R M)) :
    IsAdjointPair B B (u : Module.End R M) ((u⁻¹ : (Module.End R M)ˣ) : Module.End R M) :=
  fun x y => by
    rw [← h x, ← mul_apply_eq_comp (u : Module.End R M), Units.mul_inv, one_apply_eq_self]

/-- Conjugation by an orthogonal unit preserves skew-adjointness. -/
theorem IsSkewAdjoint.conj_units (h : B.IsOrthogonal (u : Module.End R M)) {f : Module.End R M}
    (hf : B.IsSkewAdjoint f) :
    B.IsSkewAdjoint (((u⁻¹ : (Module.End R M)ˣ) : Module.End R M) * f * (u : Module.End R M)) := by
  have := (h.isAdjointPair.comp hf).comp h.isAdjointPair_inv
  intro x y
  simpa using this x y

end Units

end LinearMap
