/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import Mathlib.Algebra.Module.CharacterModule

/-!
# Existence of a nontrivial additive character of an ultrametric field
-/

noncomputable section

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

/-- **A nontrivially normed ultrametric field, in particular a `p`-adic field, has a nontrivial
continuous additive character** (Thesis §2.4 fixes one for `F` `p`-adic; here it is constructed, so
that the quasi-character conditions `∀ ψ, IsQuasiCharacter … ψ θ` are not vacuous).
`O = {‖x‖ < 1}` is an open subgroup (ultrametric), `F/O` is a nonzero discrete abelian group
(`‖a‖ > 1` for some `a`), a character `F/O → ℚ/ℤ` nonzero at `a` exists (`ℚ/ℤ` is divisible,
`CharacterModule.exists_character_apply_ne_zero_of_ne_zero`), and `q ↦ e^{2πiq}` embeds `ℚ/ℤ` in
the circle. -/
theorem nonempty_nontrivialAddChar : Nonempty (NontrivialAddChar F) := by
  classical
  let O : OpenAddSubgroup F := IsUltrametricDist.ball_openAddSubgroup F (r := 1) one_pos
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm F 1
  have haO : (QuotientAddGroup.mk a : F ⧸ O.toAddSubgroup) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]
    intro h
    have h' : a ∈ Metric.ball (0 : F) 1 := h
    rw [mem_ball_zero_iff] at h'
    linarith
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero haO
  let φ : ℚ →+ Additive Circle :=
    { toFun := fun q => Additive.ofMul (Circle.exp (2 * Real.pi * q))
      map_zero' := by simp
      map_add' := fun q r => by
        rw [← ofMul_mul, ← Circle.exp_add]
        push_cast; ring_nf }
  have hφ : ∀ q ∈ AddSubgroup.zmultiples (1 : ℚ), φ q = 0 := by
    rintro q ⟨n, rfl⟩
    change Additive.ofMul (Circle.exp (2 * Real.pi * ((n • (1 : ℚ) : ℚ) : ℝ))) = 0
    simp only [zsmul_eq_mul, mul_one, Rat.cast_intCast]
    rw [Circle.exp_two_pi_mul_int]; rfl
  let e : AddCircle (1 : ℚ) →+ Additive Circle := QuotientAddGroup.lift _ φ hφ
  let f : F → Circle := fun x => Additive.toMul (e (c (QuotientAddGroup.mk x)))
  have hcont : Continuous f := by
    have : Continuous (fun y : F ⧸ O.toAddSubgroup => Additive.toMul (e (c y))) :=
      continuous_of_discreteTopology
    exact this.comp QuotientAddGroup.continuous_mk
  refine ⟨⟨{ toFun := f, map_zero_eq_one' := ?_, map_add_eq_mul' := ?_ }, hcont, ?_⟩⟩
  · simp [f]
  · intro x y
    simp only [f, QuotientAddGroup.mk_add, map_add, toMul_add]
  · intro h1
    apply hc
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c (QuotientAddGroup.mk a))
    have hfa : f a = 1 := by
      have := congrArg (fun ψ : AddChar F Circle => ψ a) h1
      simpa using this
    have hq' : Circle.exp (2 * Real.pi * q) = 1 := by
      have : f a = Additive.toMul (φ q) := by
        simp only [f, ← hq]; rfl
      rw [hfa] at this
      exact this.symm
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hq'
    have hqn : (q : ℝ) = n := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp at hn
      linarith
    have hqn' : q = n := by exact_mod_cast hqn
    rw [← hq, hqn']
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨n, by simp⟩

end GSpinGGP
