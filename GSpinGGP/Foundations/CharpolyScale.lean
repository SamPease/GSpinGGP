/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The characteristic polynomial of a scalar multiple

For an `n × n` matrix `M` over a field and `c ≠ 0`, `χ_{cM}(T) = c^n χ_M(T/c)`
(`matrix_charpoly_smul_eq`), so the trailing coefficient of `χ_{cM}` is `c^{n−k}` times that of
`χ_M`, `k` the trailing degree (`LinearMap.trailingCoeff_charpoly_smul`).  This is the scaling of
the Weyl discriminant `D(cX) = |c|^{dim 𝔤 − dim 𝔤_X} D(X)` (`k = dim 𝔤_X` for `X` semisimple).
-/

open Polynomial

namespace GSpinGGP

variable {K : Type*} [Field K]

/-- **`χ_{cM}(T) = c^n χ_M(c⁻¹T)`** for `c ≠ 0`. -/
theorem matrix_charpoly_smul_eq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    {c : K} (hc : c ≠ 0) :
    (c • M).charpoly = C (c ^ Fintype.card n) * M.charpoly.comp (C c⁻¹ * X) := by
  have hmap : (compRingHom (C c⁻¹ * X)).mapMatrix (Matrix.charmatrix M) =
      C c⁻¹ • Matrix.charmatrix (c • M) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
        coe_compRingHom_apply, sub_comp, X_comp, C_comp, Matrix.smul_apply, smul_eq_mul,
        mul_sub, ← C_mul, inv_mul_cancel_left₀ hc]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ h,
        coe_compRingHom_apply, neg_comp, C_comp, Matrix.smul_apply, smul_eq_mul, mul_neg,
        ← C_mul, inv_mul_cancel_left₀ hc]
  have h1 : M.charpoly.comp (C c⁻¹ * X) = C (c⁻¹ ^ Fintype.card n) * (c • M).charpoly := by
    rw [Matrix.charpoly, ← coe_compRingHom_apply, RingHom.map_det, hmap, Matrix.det_smul,
      Matrix.charpoly, C_pow]
  rw [h1, ← mul_assoc, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, C_1, one_mul]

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
  classical
  let b := Module.finBasis K V
  have hM : LinearMap.toMatrix b b (c • f) = c • LinearMap.toMatrix b b f := map_smul _ _ _
  have hC : ∀ x : K, (C x).trailingCoeff = x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · rw [trailingCoeff, natTrailingDegree_C, coeff_C_zero]
  rw [← LinearMap.charpoly_toMatrix (c • f) b, ← LinearMap.charpoly_toMatrix f b, hM,
    matrix_charpoly_smul_eq _ hc, trailingCoeff_mul, hC,
    trailingCoeff_comp_C_mul_X (inv_ne_zero hc), Fintype.card_fin, ← mul_assoc, inv_pow,
    ← div_eq_mul_inv]
  have : (LinearMap.toMatrix b b f).charpoly.natTrailingDegree ≤ Module.finrank K V := by
    have h := natTrailingDegree_le_natDegree (LinearMap.toMatrix b b f).charpoly
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  rw [pow_sub₀ _ hc this, div_eq_mul_inv]

end GSpinGGP
