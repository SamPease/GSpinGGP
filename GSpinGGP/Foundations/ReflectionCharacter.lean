/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal
import Mathlib.Basic.NNReal.Defs

/-!
# Positive characters of `SO(Q)` invariant under reflections

A homomorphism `χ : SO(Q) → ℝ_{≥0}` with `χ(r_v r_w) = χ(r_w r_v)` for all anisotropic `v`, `w`
is trivial: `r_w r_v = (r_v r_w)⁻¹`, so `χ(r_v r_w)² = 1`, and the products `r_v r_w` generate
`SO(Q)` (Cartan–Dieudonné, Tau Ceti's `closure_reflection_mul_eq_specialOrthogonalGroup`).
The hypothesis holds when `χ` is invariant under conjugation by reflections, since
`r_v (r_v r_w) r_v⁻¹ = r_w r_v`.  This is how modular characters and the scaling factors of
Haar measures under conjugation are shown to be trivial on special orthogonal groups.
-/

open scoped NNReal
open TauCeti.QuadraticMap QuadraticMap

namespace GSpinGGP

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [NeZero (2 : K)]

/-- **A positive character of `SO(Q)` taking equal values on `r_v r_w` and `r_w r_v` is
trivial** (`Q` nondegenerate). -/
theorem eq_one_of_map_reflectionPair_comm (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (χ : specialOrthogonalGroup Q →* ℝ≥0)
    (h : ∀ (v w : V) [Invertible (Q v)] [Invertible (Q w)],
      χ (reflectionPairSpecialOrthogonal Q v w) =
        χ (reflectionPairSpecialOrthogonal Q w v)) :
    χ = 1 := by
  have hcl := TauCeti.QuadraticMap.closure_reflection_mul_eq_specialOrthogonalGroup Q hQ
  refine MonoidHom.ext fun ⟨g, hg⟩ => ?_
  change χ ⟨g, hg⟩ = 1
  have hg' : g ∈ Submonoid.closure {g : V ≃ₗ[K] V |
      ∃ (v w : V) (_ : Invertible (Q v)) (_ : Invertible (Q w)),
        reflection Q v * reflection Q w = g} := by
    rw [hcl]; exact hg
  revert hg
  induction hg' using Submonoid.closure_induction with
  | mem x hx =>
    intro hg
    obtain ⟨v, w, hv, hw, rfl⟩ := hx
    set a := reflectionPairSpecialOrthogonal Q v w
    have ha : (⟨_, hg⟩ : specialOrthogonalGroup Q) = a := rfl
    have hinv : reflectionPairSpecialOrthogonal Q w v = a⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      apply Subtype.ext
      change reflection Q w * reflection Q v *
        (reflection Q v * reflection Q w) = 1
      rw [mul_assoc, ← mul_assoc (reflection Q v),
        reflection_mul_self, one_mul, reflection_mul_self]
    have h1 := h v w
    rw [hinv] at h1
    have h2 : χ a * χ a = 1 := by
      conv_lhs => arg 1; rw [h1]
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [ha]
    exact (pow_eq_one_iff_of_nonneg bot_le two_ne_zero).mp (by rw [_root_.sq]; exact h2)
  | one => intro hg; exact map_one χ
  | mul x y hx hy ihx ihy =>
    intro hg
    have hx' : x ∈ specialOrthogonalGroup Q := by
      have := hx; rw [hcl] at this; exact this
    have hy' : y ∈ specialOrthogonalGroup Q := by
      have := hy; rw [hcl] at this; exact this
    have e : (⟨x * y, hg⟩ : specialOrthogonalGroup Q) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [e, map_mul, ihx hx', ihy hy', one_mul]

end GSpinGGP
