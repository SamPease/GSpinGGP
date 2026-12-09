/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SemisimpleSup
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Left multiplication by a pair of semisimple elements

In a product `A₁ × A₂` of finite-dimensional algebras over a field, left multiplication by
`(a, b)` is semisimple when left multiplication by `a` and by `b` are: it preserves `A₁ × 0` and
`0 × A₂`, which together span, and restricts there to left multiplication by `a` and by `b`.
-/

namespace Module.End

variable {K : Type*} [Field K] {A₁ A₂ : Type*} [Ring A₁] [Algebra K A₁] [FiniteDimensional K A₁]
  [Ring A₂] [Algebra K A₂] [FiniteDimensional K A₂]

/-- **Left multiplication by a pair of semisimple elements is semisimple** in a product of
finite-dimensional algebras. -/
theorem isSemisimple_mulLeft_prodMk {a : A₁} {b : A₂}
    (ha : IsSemisimple (LinearMap.mulLeft K a)) (hb : IsSemisimple (LinearMap.mulLeft K b)) :
    IsSemisimple (LinearMap.mulLeft K ((a, b) : A₁ × A₂)) := by
  refine isSemisimple_of_sup_eq_top (P := LinearMap.range (LinearMap.inl K A₁ A₂))
    (P' := LinearMap.range (LinearMap.inr K A₁ A₂)) ?_ ?_ LinearMap.sup_range_inl_inr ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨a * u, by simp⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨b * u, by simp⟩
  · refine isSemisimple_of_comp_eq
      (φ := (LinearMap.fst K A₁ A₂).comp (LinearMap.range (LinearMap.inl K A₁ A₂)).subtype)
      ?_ ?_ ha
    · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ h
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.fst_apply, LinearMap.inl_apply] at h
      subst h
      rfl
    · ext ⟨_, u, rfl⟩
      simp
  · refine isSemisimple_of_comp_eq
      (φ := (LinearMap.snd K A₁ A₂).comp (LinearMap.range (LinearMap.inr K A₁ A₂)).subtype)
      ?_ ?_ hb
    · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ h
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.snd_apply, LinearMap.inr_apply] at h
      subst h
      rfl
    · ext ⟨_, u, rfl⟩
      simp

end Module.End
