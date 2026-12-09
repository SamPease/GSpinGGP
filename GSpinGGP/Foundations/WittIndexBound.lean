/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The Witt index is at most half the dimension

A totally isotropic subspace of a nondegenerate quadratic space lies in its own orthogonal, so
`2 · wittIndex Q ≤ dim V` (`two_mul_wittIndex_le_finrank`, from Tau Ceti's
`LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal`).
-/

open Module

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A totally isotropic subspace lies in its own orthogonal. -/
theorem IsTotallyIsotropic.le_orthogonal {Q : QuadraticForm K V} {U : Submodule K V}
    (hU : IsTotallyIsotropic Q U) : U ≤ (bform Q).orthogonal U :=
  fun _ hv _ hu => bform_eq_zero_of_isTotallyIsotropic hU hu hv

/-- **`2 · wittIndex Q ≤ dim V`** for nondegenerate `Q`. -/
theorem two_mul_wittIndex_le_finrank [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : IsNondeg Q) :
    2 * wittIndex Q ≤ finrank K V := by
  obtain ⟨U, hU, hw⟩ := exists_wittIndex Q
  rw [← hw]
  exact LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal hQ hU.le_orthogonal

end GSpinGGP
