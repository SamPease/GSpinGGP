/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# Conjugations of `GSpin(V)` that fix `P(y)`

If `g y g⁻¹ = c y` with `c ∈ K^×` a scalar, then `P(g y g⁻¹) = P(y)`, so `P(g)` commutes with
`P(y)`: it preserves the fixed space `V'_y = ker(P(y) − 1)`, and, being an isometry, every
subspace orthogonal to a `P(g)`-stable subspace.

* `specP_conj_eq_of_eq_scalarGSpin_mul`, `specP_inv_conj_eq_of_specP_conj`;
* `specP_mem_fixedSub_of_specP_conj`: `P(g) V'_y ⊆ V'_y`;
* `polar_specP`, `polar_specP_eq_zero_of_forall`: `P(g)` preserves the polar form, hence
  orthogonality to a `P(g⁻¹)`-stable set.
-/

namespace GSpinGGP

section Conj

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- A conjugation that multiplies `y` by a scalar does not change `P(y)`. -/
theorem specP_conj_eq_of_eq_scalarGSpin_mul {g y : GSpin Q} {c : Kˣ}
    (h : g * y * g⁻¹ = scalarGSpin Q c * y) : specP Q (g * y * g⁻¹) = specP Q y := by
  rw [h, map_mul, specP_scalarGSpin_eq_one, one_mul]

/-- If `P(g y g⁻¹) = P(y)` then also `P(g⁻¹ y g) = P(y)`. -/
theorem specP_inv_conj_eq_of_specP_conj {g y : GSpin Q} (h : specP Q (g * y * g⁻¹) = specP Q y) :
    specP Q (g⁻¹ * y * g⁻¹⁻¹) = specP Q y := by
  calc specP Q (g⁻¹ * y * g⁻¹⁻¹) = specP Q g⁻¹ * specP Q y * specP Q g := by
        rw [inv_inv, map_mul, map_mul]
    _ = specP Q g⁻¹ * specP Q (g * y * g⁻¹) * specP Q g := by rw [h]
    _ = specP Q (g⁻¹ * (g * y * g⁻¹) * g) := by simp only [map_mul]
    _ = specP Q y := by congr 1; group

/-- **`P(g)` preserves `V'_y`** when `P(g y g⁻¹) = P(y)`. -/
theorem specP_mem_fixedSub_of_specP_conj {g y : GSpin Q}
    (h : specP Q (g * y * g⁻¹) = specP Q y) {v : V} (hv : v ∈ fixedSub y) :
    specP Q g v ∈ fixedSub y := by
  rw [mem_fixedSub_iff] at hv ⊢
  have hv' : specP Q y v = v := hv
  have e : specP Q (g * y * g⁻¹) (specP Q g v) = specP Q g (specP Q y v) := by
    rw [specP_mul_apply, specP_mul_apply, ← specP_mul_apply g⁻¹ g, inv_mul_cancel, map_one]
    rfl
  rw [h, hv'] at e
  exact e

/-- `P(g)` preserves the polar form of `Q`. -/
theorem polar_specP (g : GSpin Q) (u v : V) :
    QuadraticMap.polar Q (specP Q g u) (specP Q g v) = QuadraticMap.polar Q u v := by
  simp only [QuadraticMap.polar, ← map_add, specP_isometry]

/-- If `P(g⁻¹)` maps a set `S` into the vectors orthogonal to `u`, then `P(g) u` is orthogonal
to `S`. -/
theorem polar_specP_eq_zero_of_forall (g : GSpin Q) {S : Set V} {u : V}
    (hu : ∀ w ∈ S, QuadraticMap.polar Q (specP Q g⁻¹ w) u = 0) :
    ∀ w ∈ S, QuadraticMap.polar Q w (specP Q g u) = 0 := by
  intro w hw
  calc QuadraticMap.polar Q w (specP Q g u) =
      QuadraticMap.polar Q (specP Q g (specP Q g⁻¹ w)) (specP Q g u) := by
        rw [specP_inv_apply_apply]
    _ = 0 := (polar_specP g _ _).trans (hu w hw)

end Conj

end GSpinGGP
