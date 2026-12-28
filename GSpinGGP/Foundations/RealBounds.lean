/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Two elementary bounds with inverse powers

* `exists_exp_neg_le_inv_pow`: `e^{-εx} ≤ C x^{-D}` for `x > 0`.
* `inv_pow_le_of_le_mul`: `y ≤ C x` implies `x^{-D} ≤ C^D y^{-D}`.
-/

namespace GSpinGGP

/-- An exponential decays faster than any power. -/
theorem exists_exp_neg_le_inv_pow {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → Real.exp (-(ε * x)) ≤ C * (x ^ D)⁻¹ := by
  refine ⟨D.factorial / ε ^ D, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (ε * x) (by positivity) D
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_of_eq_of_le ?_ h
  rw [mul_pow]; field_simp

/-- An upper bound `y ≤ C x` gives an upper bound for `x^{-D}`. -/
theorem inv_pow_le_of_le_mul {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ C * x) (D : ℕ) :
    (x ^ D)⁻¹ ≤ C ^ D * (y ^ D)⁻¹ := by
  rw [← inv_pow, ← inv_pow, ← mul_pow]
  gcongr
  rwa [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hx, div_mul_eq_mul_div, one_le_div hy]

end GSpinGGP
