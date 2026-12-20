/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.TestFnProd
import GSpinGGP.Foundations.TestFnTensor

/-!
# Fibre integrals of test functions

For a test function `f` on `X × Y` (locally compact, zero-dimensional spaces), a continuous
function `c` on `Y` and a measure `ν` on `Y` finite on compact sets, the fibre integral
`x ↦ ∫ f(x, y) c(y) dν(y)` is a test function on `X` (`IsTestFn.integral_mul_right`): `f` is a
finite sum of tensors of test functions (`IsTestFn.exists_eq_sum_mul`), so the fibre integral is
a finite linear combination of test functions on `X`.
-/

open MeasureTheory

namespace GSpinGGP

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace X] [ZeroDimensionalSpace X] [LocallyCompactSpace Y] [ZeroDimensionalSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- **The fibre integral of a test function is a test function**: for a test function `f` on
`X × Y`, a continuous `c` on `Y` and `ν` finite on compact sets, `x ↦ ∫ f(x, y) c(y) dν(y)` is a
test function on `X`. -/
theorem IsTestFn.integral_mul_right {f : X × Y → ℂ} (hf : IsTestFn f) {c : Y → ℂ}
    (hc : Continuous c) (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] :
    IsTestFn fun x => ∫ y, f (x, y) * c y ∂ν := by
  obtain ⟨n, f₁, f₂, h₁, h₂, -, -, -, hsum⟩ := hf.exists_eq_sum_mul
  have hint : ∀ i, Integrable (fun y => f₂ i y * c y) ν := fun i =>
    ((h₂ i).1.continuous.mul hc).integrable_of_hasCompactSupport (h₂ i).2.mul_right
  have e : (fun x => ∫ y, f (x, y) * c y ∂ν) = ∑ i, (∫ y, f₂ i y * c y ∂ν) • f₁ i := by
    funext x
    rw [Finset.sum_apply]
    simp_rw [hsum, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => ((hint i).const_mul (f₁ i x)).congr
      (Filter.Eventually.of_forall fun y => by simp only [mul_assoc])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← integral_const_mul]
    congr 1
    funext y
    ring
  rw [e]
  exact (testFnSubmodule X).sum_mem fun i _ => (testFnSubmodule X).smul_mem _ (h₁ i)

end GSpinGGP
