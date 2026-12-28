/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HypFrame
import GSpinGGP.Foundations.QuadraticForms

/-!
# The basis of a hyperbolic frame

For a hyperbolic frame `e, f : Fin n → V` of `(V, Q)` with orthogonal complement `W`:

* `IsHypFrame.frameBasis`: the basis of `V` made of a basis of `W` and the frame;
* `IsHypFrame.frameWts k a`: the weights `0` on `W`, `a i` at `eᵢ` and `-a i` at `fᵢ`;
* `IsHypFrame.bform_frameBasis`: vectors of the basis whose weights do not add up to `0` are
  orthogonal.

Any field; characteristic `≠ 2` for the last item.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

namespace IsHypFrame

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
  {W : Submodule K V} {n : ℕ} {e f : Fin n → V}

/-- The basis of `V` made of a basis of `W` and the frame. -/
def frameBasis (hF : IsHypFrame Q W e f) :
    Basis (Fin (finrank K W) ⊕ (Fin n ⊕ Fin n)) K V :=
  ((finBasis K W).prod (Basis.span hF.linearIndependent)).map
    (Submodule.prodEquivOfIsCompl _ _ hF.isCompl)

theorem frameBasis_inl (hF : IsHypFrame Q W e f) (i) :
    hF.frameBasis (Sum.inl i) = finBasis K W i := by simp [frameBasis]

theorem frameBasis_inr (hF : IsHypFrame Q W e f) (i) :
    hF.frameBasis (Sum.inr i) = Sum.elim e f i := by simp [frameBasis, Basis.span_apply]

/-- The weights `0` on `W`, `a i` at `eᵢ`, `-a i` at `fᵢ`. -/
def frameWts (k : ℕ) (a : Fin n → ℤ) : Fin k ⊕ (Fin n ⊕ Fin n) → ℤ :=
  Sum.elim 0 (Sum.elim a (-a))

/-- Vectors of `frameBasis` whose weights do not add up to `0` are orthogonal. -/
theorem bform_frameBasis [Invertible (2 : K)] (hF : IsHypFrame Q W e f) (a : Fin n → ℤ) (i j)
    (h : frameWts (finrank K W) a i + frameWts _ a j ≠ 0) :
    bform Q (hF.frameBasis i) (hF.frameBasis j) = 0 := by
  have hW := fun k => (hF.mem_iff _).1 (finBasis K W k).2
  suffices polar Q (hF.frameBasis i) (hF.frameBasis j) = 0 by
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left (Invertible.ne_zero 2)
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [frameBasis_inl, frameBasis_inr, Sum.elim_inl, Sum.elim_inr, hF.polar_ee, hF.polar_ff,
      hF.polar_ef, hF.polar_fe, hW, polar_comm Q (e _) (finBasis K W _ : V),
      polar_comm Q (f _) (finBasis K W _ : V)] <;>
    first
    | (rw [ite_eq_right]; rintro rfl
       exact h (by simp only [frameWts, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]; ring))
    | exact absurd (by simp [frameWts]) h

end IsHypFrame

end GSpinGGP
