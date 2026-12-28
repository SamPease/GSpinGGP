/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpinLipschitz
import GSpinGGP.GGP.GSpinRegular
import GSpinGGP.Literature.GSpin
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair

/-!
# The parabolic element moving one isotropic line of a hyperbolic pair

Let `e, f ∈ V` be isotropic with `b(e, f) ≠ 0`. For an isotropic `y` with `b(e, y) ≠ 0` there is a
unique isometry fixing the line `⟨e⟩`, acting trivially on `e^⊥/⟨e⟩`, and sending `f` to `y`. It is
a torus element times an Eichler transvection (only the transvection if `b(e, y) = b(e, f)`,
`exists_specP_gspinTransvection_eq_pairMove`), and its entries are rational functions of `y` with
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

/-- For `b(e, y) = b(e, f)`, `pairMove` is the Eichler transvection `E(e, z)`. -/
theorem exists_specP_gspinTransvection_eq_pairMove (hQ : IsNondeg Q) (he : Q e = 0)
    (hf : Q f = 0) (hef : bform Q e f ≠ 0) (hy : Q y = 0) (hey : bform Q e y = bform Q e f) :
    ∃ (z : V) (hz : bform Q e z = 0),
      z = (2 * bform Q e f)⁻¹ • (y - (bform Q y f / bform Q e f) • e - f) ∧
      ∀ v, specP Q (gspinTransvection hQ he hz) v = pairMove Q e f y v := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have bee : bform Q e e = 0 := by rw [← quad_eq_bform, he]
  have bff : bform Q f f = 0 := by rw [← quad_eq_bform, hf]
  have byy : bform Q y y = 0 := by rw [← quad_eq_bform, hy]
  have bfe := bform_comm Q f e
  have bye := bform_comm Q y e
  have bfy := bform_comm Q f y
  have hz : bform Q e ((2 * bform Q e f)⁻¹ • (y - (bform Q y f / bform Q e f) • e - f)) = 0 := by
    simp only [map_smul, map_sub, smul_eq_mul, bee, hey]
    ring
  refine ⟨_, hz, rfl, fun v => ?_⟩
  have bev := bform_comm Q e v
  have byv := bform_comm Q y v
  have bfv := bform_comm Q f v
  rw [specP_gspinTransvection, quad_eq_bform]
  simp only [pairMove, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    bee, bff, byy, bfe, bye, bfy, hey, bev, byv, bfv]
  match_scalars <;> field_simp
  ring

/-- **The lift of `pairMove` to `GSpin(V)`**: Tau Ceti's torus of the hyperbolic pair `(e, f)`
followed by an Eichler transvection along `e`. -/
theorem exists_specP_eq_pairMove [FiniteDimensional K V] (hQ : IsNondeg Q) (he : Q e = 0)
    (hf : Q f = 0) (hef : bform Q e f ≠ 0) (hy : Q y = 0) (hey : bform Q e y ≠ 0) :
    ∃ p : GSpin Q, ∀ v, specP Q p v = pairMove Q e f y v := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h0 : 2 * bform Q e f ≠ 0 := mul_ne_zero h2 hef
  -- the torus element `e ↦ (β/γ) e`, `f ↦ (γ/β) f`
  have hf' : Q ((2 * bform Q e f)⁻¹ • f) = 0 := by rw [QuadraticMap.map_smul, hf, smul_zero]
  have hp : polar Q e ((2 * bform Q e f)⁻¹ • f) = 1 := by
    rw [polar_smul_right, polar_eq_two_mul_bform, smul_eq_mul, inv_mul_cancel₀ h0]
  let c : Kˣ := Units.mk0 (bform Q e f / bform Q e y) (div_ne_zero hef hey)
  have hS := TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.1
    (TauCeti.QuadraticMap.hyperbolicPairTorus_mem_specialOrthogonalGroup he hf' hp c)
  obtain ⟨t, ht⟩ := gspin_specP_surjective_SO Q hQ _ hS.1
    (by simpa [LinearEquiv.coe_det] using congrArg Units.val hS.2)
  -- the transvection sending `(γ/β) f` to `y`
  have hb : bform Q e ((bform Q e y / bform Q e f) • f) = bform Q e y := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hef]
  obtain ⟨z, hz, -, hE⟩ := exists_specP_gspinTransvection_eq_pairMove hQ he
    (f := (bform Q e y / bform Q e f) • f) (by rw [QuadraticMap.map_smul, hf, smul_zero])
    (by rwa [hb]) hy hb.symm
  refine ⟨gspinTransvection hQ he hz * t, fun v => ?_⟩
  have bee : bform Q e e = 0 := by rw [← quad_eq_bform, he]
  have bff : bform Q f f = 0 := by rw [← quad_eq_bform, hf]
  have bfe := bform_comm Q f e
  rw [specP_mul_apply, hE, ht, TauCeti.QuadraticMap.hyperbolicPairTorus_apply]
  simp only [pairMove, polar_eq_two_mul_bform, map_smul, map_sub, map_add, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul, bee, bff, bfe, c, Units.val_mk0,
    Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp <;> ring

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
