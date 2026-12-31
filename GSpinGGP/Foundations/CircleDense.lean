/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Perfect

/-!
# Open density of `{x | Circle.exp (ℓ x) ≠ z}` on a real normed space

For any nonzero continuous real linear functional `ℓ : E →L[ℝ] ℝ` on a real normed space `E` and
any `z : ℂ`, the set `{x : E | (Circle.exp (ℓ x) : ℂ) ≠ z}` is open and dense
(`isOpen_and_dense_circleExp_ne`).

Unified: no local field is involved; applies to any real normed space `E`.
-/

open Topology

namespace GSpinGGP

/-- For any nonzero continuous linear functional `ℓ : E →L[ℝ] ℝ` and any `z : ℂ`, the set
`{x : E | (Circle.exp (ℓ x) : ℂ) ≠ z}` is open and dense in `E`. -/
theorem isOpen_and_dense_circleExp_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (z : ℂ) :
    IsOpen {x : E | (Circle.exp (ℓ x) : ℂ) ≠ z} ∧ Dense {x : E | (Circle.exp (ℓ x) : ℂ) ≠ z} := by
  refine ⟨isOpen_ne_fun (by fun_prop) continuous_const, ?_⟩
  by_cases hz : ∃ w : Circle, (w : ℂ) = z
  · obtain ⟨w, rfl⟩ := hz
    have : Nontrivial Circle := ⟨⟨1, -1, by rw [ne_eq, Circle.ext_iff]; norm_num⟩⟩
    have h := ((dense_compl_singleton w).preimage Circle.isCoveringMap_exp.isOpenMap).preimage
      (ℓ.isOpenMap_of_ne_zero hℓ)
    simpa [Set.preimage, Circle.ext_iff, Set.compl_def] using h
  · exact dense_univ.mono fun x _ => (fun h => hz ⟨_, h⟩ : (Circle.exp (ℓ x) : ℂ) ≠ z)

end GSpinGGP
