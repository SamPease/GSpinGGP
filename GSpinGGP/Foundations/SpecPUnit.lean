/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# The spectral map `P` as a unit of the endomorphism algebra

For `g ∈ GSpin(Q)`, `P(g) : V ≃ V` viewed as a unit of `Module.End K V` (`specPUnit`), with the
elementary identities used when conjugating by `P(k)` inside `Module.End K V`, and two facts on
conjugation: a polynomial killing `u X u⁻¹` kills `X` (`aeval_eq_zero_of_aeval_conj`), and an
element commuting with `x` preserves `ker(P(x) − 1)` (`specP_mem_fixedSub_of_commute`).
-/

namespace GSpinGGP

section Algebra

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- A polynomial vanishing at a conjugate `u X u⁻¹` vanishes at `X`. -/
theorem aeval_eq_zero_of_aeval_conj (u : Aˣ) {X : A} {q : Polynomial K}
    (h : Polynomial.aeval ((u : A) * X * ((u⁻¹ : Aˣ) : A)) q = 0) :
    Polynomial.aeval X q = 0 := by
  let c : A ≃ₐ[K] A := MulSemiringAction.toAlgEquiv K A (ConjAct.toConjAct u)
  have e := Polynomial.aeval_algHom_apply c.toAlgHom X q
  have e' : c.toAlgHom X = (u : A) * X * ((u⁻¹ : Aˣ) : A) := rfl
  rw [e', h] at e
  exact c.injective (by rw [map_zero]; exact e.symm)

end Algebra

section SpecPUnit

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]

/-- `P(g)` as an element of the endomorphism algebra, a unit with inverse `P(g⁻¹)`. -/
def specPUnit (Q : QuadraticForm K V) (g : GSpin Q) : (Module.End K V)ˣ where
  val := (specP Q g : V →ₗ[K] V)
  inv := (specP Q g⁻¹ : V →ₗ[K] V)
  val_inv := by ext v; simp
  inv_val := by ext v; simp

theorem coe_specP_mul (Q : QuadraticForm K V) (g h : GSpin Q) :
    ((specP Q (g * h) : V ≃ₗ[K] V) : Module.End K V) =
      (specP Q g : Module.End K V) * (specP Q h : Module.End K V) := by
  ext v; simp

/-- `P(g)⁻¹ (P(g) v) = v` for the unit `specPUnit`. -/
theorem specPUnit_inv_apply (Q : QuadraticForm K V) (g : GSpin Q) (v : V) :
    (((specPUnit Q g)⁻¹ : (Module.End K V)ˣ) : Module.End K V) (specP Q g v) = v := by
  have h : (((specPUnit Q g)⁻¹ : (Module.End K V)ˣ) : Module.End K V) *
      ((specPUnit Q g : (Module.End K V)ˣ) : Module.End K V) = 1 := Units.inv_mul _
  exact LinearMap.congr_fun h v

/-- An element commuting with `x` preserves the fixed space `ker(P(x) − 1)`. -/
theorem specP_mem_fixedSub_of_commute {Q : QuadraticForm K V} {x y : GSpin Q}
    (hxy : y * x = x * y) {u : V} (hu : u ∈ fixedSub x) : specP Q y u ∈ fixedSub x := by
  simp only [fixedSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at hu ⊢
  change specP Q x (specP Q y u) = specP Q y u
  rw [← mul_apply_eq_comp, ← map_mul, ← hxy, map_mul, mul_apply_eq_comp]
  rw [show specP Q x u = u from hu]

end SpecPUnit

end GSpinGGP
