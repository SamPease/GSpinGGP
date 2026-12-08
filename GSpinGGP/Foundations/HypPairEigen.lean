/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.QuadraticForms

/-!
# Hyperbolic pairs as eigenvectors of isometries

For a hyperbolic pair `f, f'` (`Q f = Q f' = 0`, `polar f f' = 1`) spanning a plane `U₀`:

* `exists_hypPair_of_isHypPlane`: a hyperbolic plane has a hyperbolic pair;
* `apply_smul_add_smul_hypPair`: `Q(a f + b f') = a b`, so the isotropic vectors of `U₀` lie on the
  two lines `K f` and `K f'`;
* `exists_smul_of_isometry_of_not_mem_span`: an isometry `R` preserving `U₀` with `R f ∉ K f'` and
  `R f' ∉ K f` scales `f` and `f'` by inverse scalars.
-/

open QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- A hyperbolic plane has a hyperbolic pair (an isotropic line from the Witt index, then
`exists_hyperbolicPair_of_isotropic`). -/
theorem exists_hypPair_of_isHypPlane [Invertible (2 : K)] [FiniteDimensional K V]
    (hQ : IsHypPlane Q) : ∃ f f' : V, Q f = 0 ∧ Q f' = 0 ∧ polar Q f f' = 1 := by
  obtain ⟨U, hU, hdim⟩ := exists_wittIndex Q
  rw [hQ.2.2] at hdim
  obtain ⟨f, hfU, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) fun h => by
    rw [h, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨f', hf', hp⟩ := exists_hyperbolicPair_of_isotropic hQ.2.1 hf0 (hU f hfU)
  exact ⟨f, f', hU f hfU, hf', hp⟩

variable {f f' : V}

/-- `Q(a f + b f') = a b` for a hyperbolic pair `f, f'`. -/
theorem apply_smul_add_smul_hypPair (hf : Q f = 0) (hf' : Q f' = 0) (hp : polar Q f f' = 1)
    (a b : K) : Q (a • f + b • f') = a * b := by
  have hpol : polar Q (a • f) (b • f') = Q (a • f + b • f') - Q (a • f) - Q (b • f') := rfl
  rw [polar_smul_left, polar_smul_right, hp, QuadraticMap.map_smul,
    QuadraticMap.map_smul, hf, hf'] at hpol
  simp only [smul_eq_mul, mul_one, mul_zero, sub_zero] at hpol
  linear_combination -hpol

/-- An isometry preserves the polar form. -/
theorem polar_apply_of_isometry (R : V →ₗ[K] V) (hR : ∀ v, Q (R v) = Q v) (u v : V) :
    polar Q (R u) (R v) = polar Q u v := by
  simp only [polar, ← map_add, hR]

/-- **An isometry preserving the plane of a hyperbolic pair, and moving neither `f` onto the line
of `f'` nor `f'` onto the line of `f`, is diagonal in `f, f'`**: `R f = a f`, `R f' = a⁻¹ f'`. -/
theorem exists_smul_of_isometry_of_not_mem_span [Invertible (2 : K)] {U₀ : Submodule K V}
    (hU₀ : Module.finrank K U₀ = 2) (hfU : f ∈ U₀) (hf'U : f' ∈ U₀) (hf : Q f = 0)
    (hf' : Q f' = 0) (hp : polar Q f f' = 1) (R : V →ₗ[K] V) (hR : ∀ v, Q (R v) = Q v)
    (hRU : ∀ u ∈ U₀, R u ∈ U₀) (h1 : R f ∉ K ∙ f') (h2 : R f' ∉ K ∙ f) :
    ∃ a : Kˣ, R f = (a : K) • f ∧ R f' = ((a⁻¹ : Kˣ) : K) • f' := by
  obtain ⟨a, b, hab⟩ := exists_eq_smul_add_smul_of_hypPair hU₀ hfU hf'U hf hf' hp (hRU f hfU)
  obtain ⟨a', b', hab'⟩ := exists_eq_smul_add_smul_of_hypPair hU₀ hfU hf'U hf hf' hp (hRU f' hf'U)
  have e1 : a * b = 0 := by rw [← apply_smul_add_smul_hypPair hf hf' hp, ← hab, hR, hf]
  have e2 : a' * b' = 0 := by rw [← apply_smul_add_smul_hypPair hf hf' hp, ← hab', hR, hf']
  have ha : a ≠ 0 := by
    rintro rfl
    apply h1
    rw [hab, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f')
  have hb' : b' ≠ 0 := by
    rintro rfl
    apply h2
    rw [hab', zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
  have hb : b = 0 := (mul_eq_zero.1 e1).resolve_left ha
  have ha' : a' = 0 := (mul_eq_zero.1 e2).resolve_right hb'
  have hRf : R f = a • f := by rw [hab, hb, zero_smul, add_zero]
  have hRf' : R f' = b' • f' := by rw [hab', ha', zero_smul, zero_add]
  have hab1 : a * b' = 1 := by
    have h := polar_apply_of_isometry R hR f f'
    rw [hRf, hRf', polar_smul_left, polar_smul_right, hp, smul_eq_mul, smul_eq_mul,
      mul_one] at h
    exact h
  refine ⟨Units.mk0 a ha, hRf, ?_⟩
  rw [hRf', Units.val_inv_eq_inv_val, Units.val_mk0, eq_inv_of_mul_eq_one_right hab1]

end GSpinGGP
