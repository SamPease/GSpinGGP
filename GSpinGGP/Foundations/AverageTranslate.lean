/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging an integral over left translations

For a left-invariant measure `m` on a group `Γ` and a finite measure `ν ≠ 0` on a space `K` with a
measurable map `j : K → Γ`, `∫ φ dm = ∫ (⨍_K φ(j(k) x) dν(k)) dm(x)` for every `φ ∈ L¹(m)`.

Scope: measure theory only, valid for every locally compact group.
-/

open MeasureTheory

namespace GSpinGGP

/-- `∫ φ dm = ∫ (⨍_K φ(j(k) x) dν(k)) dm(x)` for `m` left invariant and `φ` integrable. -/
theorem integral_eq_integral_average_mul_left {K Γ E : Type*} [MeasurableSpace K] [Group Γ]
    [MeasurableSpace Γ] [MeasurableMul₂ Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (ν : Measure K) [IsFiniteMeasure ν] [NeZero ν] (m : Measure Γ) [SFinite m]
    [m.IsMulLeftInvariant] {j : K → Γ} (hj : Measurable j) {φ : Γ → E} (hφ : Integrable φ m) :
    ∫ x, φ x ∂m = ∫ x, ⨍ k, φ (j k * x) ∂ν ∂m := by
  have hmp : MeasurePreserving (fun p : K × Γ => (p.1, j p.1 * p.2)) (ν.prod m) (ν.prod m) :=
    (MeasurePreserving.id ν).skew_product (g := fun k x => j k * x)
      ((hj.comp measurable_fst).mul measurable_snd)
      (.of_forall fun k => map_mul_left_eq_self m (j k))
  have hint : Integrable (Function.uncurry fun (k : K) (x : Γ) => φ (j k * x)) (ν.prod m) :=
    hmp.integrable_comp_of_integrable (hφ.comp_snd ν)
  simp only [average_eq]
  rw [integral_smul, ← integral_integral_swap hint]
  simp only [integral_mul_left_eq_self φ, integral_const, smul_smul]
  rw [inv_mul_cancel₀ ((measureReal_ne_zero_iff).2 (by simpa using NeZero.ne ν)), one_smul]

end GSpinGGP
