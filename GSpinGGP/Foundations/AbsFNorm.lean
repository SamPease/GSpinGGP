/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.Foundations.ValueGroup

/-!
# The normalized absolute value is a power of the norm

`exists_absF_eq_rpow`: for a non-archimedean local field there is `κ > 0` with `|a|_F = ‖a‖^κ` for
all `a ≠ 0`.  Both sides are homomorphisms on `F^×` that depend only on `‖a‖ ∈ ‖ϖ‖^ℤ`.
Non-archimedean by its proof; over `ℝ` and `ℂ` the exponents for the usual norms are `1` and `2`.
-/

noncomputable section

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

theorem exists_absF_eq_rpow : ∃ κ : ℝ, 0 < κ ∧ ∀ a : F, a ≠ 0 → absF a = ‖a‖ ^ κ := by
  obtain ⟨ϖ, h0, h1, hmax⟩ := exists_norm_lt_one_isGreatest (F := F)
  have hϖ : ϖ ≠ 0 := norm_pos_iff.1 h0
  have hl : Real.log ‖ϖ‖ < 0 := Real.log_neg h0 h1
  have hl' : Real.log (absF ϖ) < 0 := Real.log_neg (absF_pos hϖ) (absF_lt_one_of_norm_lt_one h1)
  refine ⟨Real.log (absF ϖ) / Real.log ‖ϖ‖, div_pos_of_neg_of_neg hl' hl, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := exists_norm_eq_zpow h0 h1 hmax ha
  have h2 : absF a = absF ϖ ^ n := by
    rw [← absF_zpow]
    exact absF_eq_of_norm_eq (zpow_ne_zero n hϖ) (by rw [hn, norm_zpow])
  rw [h2, hn, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul h0.le, mul_comm,
    Real.rpow_mul h0.le]
  congr 1
  rw [Real.rpow_def_of_pos h0, mul_div_cancel₀ _ hl.ne, Real.exp_log (absF_pos hϖ)]

end GSpinGGP
