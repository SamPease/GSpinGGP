/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The characteristic polynomial of a scalar multiple

For an endomorphism `f` of an `n`-dimensional space and `c ≠ 0`, `χ_{cf}(T) = c^n χ_f(T/c)`
(`LinearMap.charpoly_units_smul`, Tau Ceti), so the trailing coefficient of `χ_{cf}` is
`c^{n−k}` times that of `χ_f`, `k` the trailing degree (`LinearMap.trailingCoeff_charpoly_smul`).  This is the scaling of
the Weyl discriminant `D(cX) = |c|^{dim 𝔤 − dim 𝔤_X} D(X)` (`k = dim 𝔤_X` for `X` semisimple).
-/

open Polynomial

namespace GSpinGGP

variable {K : Type*} [Field K]

/-- The trailing coefficient of `p(aT)` is `a^k` times that of `p`, `k` the trailing degree. -/
theorem trailingCoeff_comp_C_mul_X {p : K[X]} {a : K} (ha : a ≠ 0) :
    (p.comp (C a * X)).trailingCoeff = a ^ p.natTrailingDegree * p.trailingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  have hcoeff : ∀ n, (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := fun n => comp_C_mul_X_coeff
  have hne : p.comp (C a * X) ≠ 0 := by
    intro h
    apply hp
    ext n
    have := hcoeff n
    rw [h, coeff_zero] at this
    simpa [pow_ne_zero n ha] using this.symm
  have hdeg : (p.comp (C a * X)).natTrailingDegree = p.natTrailingDegree := by
    refine le_antisymm (natTrailingDegree_le_of_ne_zero ?_)
      (le_natTrailingDegree hne fun m hm => ?_)
    · rw [hcoeff]
      exact mul_ne_zero (trailingCoeff_ne_zero.mpr hp) (pow_ne_zero _ ha)
    · rw [hcoeff, coeff_eq_zero_of_lt_natTrailingDegree hm, zero_mul]
  rw [trailingCoeff, hdeg, hcoeff, mul_comm]
  rfl

/-- **The trailing coefficient of `χ_{cf}`**: `c^{n−k}` times that of `χ_f`, with `n = dim V` and
`k` the trailing degree of `χ_f`, for `c ≠ 0`. -/
theorem LinearMap.trailingCoeff_charpoly_smul {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) {c : K} (hc : c ≠ 0) :
    (c • f).charpoly.trailingCoeff =
      c ^ (Module.finrank K V - f.charpoly.natTrailingDegree) * f.charpoly.trailingCoeff := by
  have hC : ∀ x : K, (C x).trailingCoeff = x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · rw [trailingCoeff, natTrailingDegree_C, coeff_C_zero]
  have h := LinearMap.charpoly_units_smul f (Units.mk0 c hc)
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val] at h
  rw [h, trailingCoeff_mul, hC, trailingCoeff_comp_C_mul_X (inv_ne_zero hc), ← mul_assoc, inv_pow,
    ← div_eq_mul_inv]
  have : f.charpoly.natTrailingDegree ≤ Module.finrank K V := by
    have h := natTrailingDegree_le_natDegree f.charpoly
    rwa [LinearMap.charpoly_natDegree] at h
  rw [pow_sub₀ _ hc this, div_eq_mul_inv]

end GSpinGGP
