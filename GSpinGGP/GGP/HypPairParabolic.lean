/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GLLift
import GSpinGGP.Foundations.GSpinLipschitz
import GSpinGGP.GGP.GSpinRegular

/-!
# The parabolic element moving one isotropic line of a hyperbolic pair

Let `e, f ∈ V` be isotropic with `b(e, f) ≠ 0`. For an isotropic `y` with `b(e, y) ≠ 0` there is a
unique isometry fixing the line `⟨e⟩`, acting trivially on `e^⊥/⟨e⟩`, and sending `f` to `y`. It is
a torus element times an Eichler transvection, and its entries are rational functions of `y` with
denominator `b(e, y)` (`pairMove`). It lifts to `GSpin(V)` (`exists_specP_eq_pairMove`), and a
regular family of vectors `y` gives a regular family of lifts (`exists_isRegularFam_pairMove`).

This is the elementary step of the factorizations of `GSpin(V)` relative to isotropic flags.
Everything holds over any field with `2` invertible.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {e f y : V}

theorem quad_eq_bform (Q : QuadraticForm K V) (v : V) : Q v = bform Q v v :=
  (QuadraticMap.associated_eq_self_apply K Q v).symm

/-- The isometry fixing `⟨e⟩`, trivial on `e^⊥/⟨e⟩`, with `f ↦ y`. With `β = b(e, f)`,
`γ = b(e, y)` and `v = (b(v,f)/β) e + (b(v,e)/β) f + v'`, it is
`v ↦ (b(v,f)/γ) e + (b(v,e)/β) y + v' - (b(v',y)/γ) e`. -/
def pairMove (Q : QuadraticForm K V) (e f y v : V) : V :=
  let v' := v - (bform Q v f / bform Q e f) • e - (bform Q v e / bform Q e f) • f
  (bform Q v f / bform Q e y) • e + (bform Q v e / bform Q e f) • y + v' -
    (bform Q v' y / bform Q e y) • e

theorem pairMove_left (he : Q e = 0) (hef : bform Q e f ≠ 0) :
    pairMove Q e f y e = (bform Q e f / bform Q e y) • e := by
  rw [quad_eq_bform] at he
  simp [pairMove, he, hef]

theorem pairMove_right (hf : Q f = 0) (hef : bform Q e f ≠ 0) : pairMove Q e f y f = y := by
  rw [quad_eq_bform] at hf
  simp [pairMove, hf, bform_comm Q f e, hef]

theorem pairMove_of_orth {v : V} (he : bform Q v e = 0) (hf : bform Q v f = 0) :
    pairMove Q e f y v = v - (bform Q v y / bform Q e y) • e := by
  simp [pairMove, he, hf]

/-- On `e^⊥` the isometry `pairMove` differs from the identity by multiples of `e`. -/
theorem exists_pairMove_eq_add_smul {v : V} (he : bform Q v e = 0) :
    ∃ c : K, pairMove Q e f y v = v + c • e := by
  refine ⟨bform Q v f / bform Q e y - bform Q v f / bform Q e f -
    bform Q (v - (bform Q v f / bform Q e f) • e) y / bform Q e y, ?_⟩
  simp only [pairMove, he, zero_div, zero_smul, sub_zero, add_zero]
  module

/-- `pairMove` with `y = f` is the identity. -/
theorem pairMove_self (hf : Q f = 0) (v : V) (hef : bform Q e f ≠ 0) :
    pairMove Q e f f v = v := by
  rw [quad_eq_bform] at hf
  simp [pairMove, hf, hef]

/-- **The lift of `pairMove` to `GSpin(V)`**: a torus element of the hyperbolic plane `⟨e, f⟩`
(`glLift`) followed by an Eichler transvection along `e` (`gspinTransvection`). -/
theorem exists_specP_eq_pairMove [FiniteDimensional K V] (hQ : IsNondeg Q) (he : Q e = 0)
    (hf : Q f = 0) (hef : bform Q e f ≠ 0) (hy : Q y = 0) (hey : bform Q e y ≠ 0) :
    ∃ p : GSpin Q, ∀ v, specP Q p v = pairMove Q e f y v := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have bee : bform Q e e = 0 := by rw [← quad_eq_bform, he]
  have bff : bform Q f f = 0 := by rw [← quad_eq_bform, hf]
  have byy : bform Q y y = 0 := by rw [← quad_eq_bform, hy]
  have bfe := bform_comm Q f e
  have bye := bform_comm Q y e
  have bfy := bform_comm Q f y
  set β := bform Q e f with hβ
  set γ := bform Q e y with hγ
  -- the hyperbolic frame `(e, (2β)⁻¹ f)` and the torus element `e ↦ (β/γ) e`, `f ↦ (γ/β) f`
  let e₁ : Fin 1 → V := fun _ => e
  let f₁ : Fin 1 → V := fun _ => (2 * β)⁻¹ • f
  have hF : IsHypFrame Q (orthFrame Q e₁ f₁) e₁ f₁ := by
    refine isHypFrame_orthFrame (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    · simp only [e₁, polar_eq_two_mul_bform, bee, mul_zero]
    · simp only [f₁, polar_eq_two_mul_bform, map_smul, LinearMap.smul_apply, bff, smul_zero,
        mul_zero]
    · rw [ite_eq_left (Subsingleton.elim i j)]
      simp only [e₁, f₁, polar_eq_two_mul_bform, map_smul, smul_eq_mul, ← hβ]
      field_simp
  let c : Kˣ := Units.mk0 (β / γ) (div_ne_zero hef hey)
  let D : GL (Fin 1) K := Matrix.GeneralLinearGroup.scalar (Fin 1) c
  let t := glLift hQ hF D
  have te : specP Q t e = (β / γ) • e := by
    have := specP_glLift_e hQ hF D 0
    simpa [e₁, D, c] using this
  have tf : specP Q t f = (γ / β) • f := by
    have := specP_glLift_f hQ hF D 0
    simp only [f₁, map_smul, Finset.univ_unique, Finset.sum_singleton] at this
    have h1 : ((D⁻¹ : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0 = γ / β := by
      have : D⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 1) c⁻¹ := (map_inv _ c).symm
      rw [this]
      simp [c]
    have h3 := congrArg (fun x => (2 * β) • x) this
    simp only [smul_smul] at h3
    rw [mul_inv_cancel₀ (mul_ne_zero h2 hef), one_smul] at h3
    rw [h3]
    congr 1
    rw [show (default : Fin 1) = 0 from rfl, h1]
    field_simp
  have tv : ∀ v, bform Q v e = 0 → bform Q v f = 0 → specP Q t v = v := fun v h h' =>
    specP_glLift_of_mem hQ hF D fun i => by
      simp [e₁, f₁, polar_eq_two_mul_bform, h, h']
  -- the transvection along `e` sending `(γ/β) f` to `y`
  let z : V := (2 * γ)⁻¹ • (y - (bform Q y f / β) • e - (γ / β) • f)
  have hez : bform Q e z = 0 := by
    simp only [z, map_smul, map_sub, smul_eq_mul, bee, ← hβ, ← hγ]
    field_simp
    ring
  have hzf : bform Q z f = 0 := by
    simp only [z, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, bff,
      ← hβ]
    field_simp
    ring
  have hQz : Q z = -(bform Q y f) / (2 * γ * β) := by
    rw [quad_eq_bform]
    simp only [z, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, bff,
      bee, byy, bye, bfe, bfy, ← hβ, ← hγ]
    field_simp
    ring
  let u := gspinTransvection hQ he hez
  have hu : ∀ w, specP Q u w = w + (2 * bform Q e w) • z - (2 * bform Q z w) • e -
      (2 * Q z * bform Q e w) • e := specP_gspinTransvection hQ he hez
  have pe : specP Q (u * t) e = (β / γ) • e := by
    rw [specP_mul_apply, te, map_smul, hu, bee, bform_comm Q z e, hez]
    simp
  have pf : specP Q (u * t) f = y := by
    rw [specP_mul_apply, tf, map_smul, hu, hzf, hQz, ← hβ]
    simp only [z]
    match_scalars <;> field_simp <;> ring
  have pv : ∀ v, bform Q v e = 0 → bform Q v f = 0 →
      specP Q (u * t) v = v - (bform Q v y / γ) • e := fun v h h' => by
    have hzv : bform Q z v = (2 * γ)⁻¹ * bform Q v y := by
      rw [bform_comm]
      simp only [z, map_smul, map_sub, smul_eq_mul, h, h']
      ring
    rw [specP_mul_apply, tv v h h', hu, hzv, bform_comm Q e v, h]
    match_scalars <;> field_simp <;> ring
  -- assemble along `v = (b(v,f)/β) e + (b(v,e)/β) f + v'`
  refine ⟨u * t, fun v => ?_⟩
  set v' := v - (bform Q v f / β) • e - (bform Q v e / β) • f with hv'
  have h1 : bform Q v' e = 0 := by
    simp only [hv', map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, bee,
      bfe]
    field_simp
    ring
  have h2 : bform Q v' f = 0 := by
    simp only [hv', map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, bff,
      ← hβ]
    field_simp
    ring
  have hv : v = (bform Q v f / β) • e + (bform Q v e / β) • f + v' := by rw [hv']; abel
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, pe, pf, pv v' h1 h2]
  simp only [pairMove, ← hβ, ← hγ, ← hv']
  match_scalars <;> field_simp
  ring

section Family

variable {X : Type*} {A : Subalgebra K (X → K)} {x₀ : X}

theorem IsRegularVecAt.pairMove {y : X → V} (hy : IsRegularVecAt A x₀ y)
    (hey : bform Q e (y x₀) ≠ 0) (v : V) :
    IsRegularVecAt A x₀ fun x => pairMove Q e f (y x) v := by
  have hγ : IsRegularAt A x₀ fun x => bform Q e (y x) := hy (bform Q e)
  have h1 : ∀ w, IsRegularVecAt A x₀ fun x =>
      (bform Q w (y x) / bform Q e (y x)) • e := fun w => by
    simp only [div_eq_mul_inv]
    exact .smul ((hy (bform Q w)).mul (hγ.inv hey)) (.const e)
  have h2 : IsRegularVecAt A x₀ fun x => (bform Q v f / bform Q e (y x)) • e := by
    simp only [div_eq_mul_inv]
    exact .smul ((IsRegularAt.const _).mul (hγ.inv hey)) (.const e)
  exact ((h2.add (.smul (.const _) hy)).add (.const _)).sub (h1 _)

/-- **A regular family of vectors gives a regular family of parabolic elements.** -/
theorem exists_isRegularFam_pairMove [FiniteDimensional K V] (hQ : IsNondeg Q) (he : Q e = 0)
    (hf : Q f = 0) (hef : bform Q e f ≠ 0) {y : X → V} (hy : IsRegularVecAt A x₀ y)
    (hyQ : ∀ᶠ x in genericAt A x₀, Q (y x) = 0) (hey : bform Q e (y x₀) ≠ 0) :
    ∃ p : X → GSpin Q, IsRegularFam A x₀ p ∧
      ∀ᶠ x in genericAt A x₀, bform Q e (y x) ≠ 0 ∧
        ∀ v, specP Q (p x) v = pairMove Q e f (y x) v := by
  classical
  have key : ∀ x, ∃ p : GSpin Q, (Q (y x) = 0 ∧ bform Q e (y x) ≠ 0) →
      ∀ v, specP Q p v = pairMove Q e f (y x) v := fun x => by
    by_cases h : Q (y x) = 0 ∧ bform Q e (y x) ≠ 0
    · obtain ⟨p, hp⟩ := exists_specP_eq_pairMove hQ he hf hef h.1 h.2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose p hp using key
  have hev : ∀ᶠ x in genericAt A x₀, bform Q e (y x) ≠ 0 ∧
      ∀ v, specP Q (p x) v = pairMove Q e f (y x) v := by
    filter_upwards [hyQ, IsRegularAt.eventually_ne_zero (hy (bform Q e)) hey] with x h1 h2
    exact ⟨h2, hp x ⟨h1, h2⟩⟩
  exact ⟨p, fun v => (hy.pairMove hey v).congr' (hev.mono fun x hx => (hx.2 v).symm), hev⟩

end Family

end GSpinGGP
