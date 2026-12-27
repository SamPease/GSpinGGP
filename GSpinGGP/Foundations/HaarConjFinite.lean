/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HaarLocal

/-!
# Conjugation by an element of finite order modulo a subgroup

If `w` normalizes a unimodular group `S ≤ G` and a power `wⁿ`, `n ≠ 0`, lies in `S`, conjugation by
`w` preserves the Haar measures of `S` (`MeasureTheory.map_eq_self_of_conj_of_pow_mem`).  Only the
topology of `S` is used.
-/

namespace MeasureTheory

/-- **Conjugation by an element of finite order modulo `S` preserves Haar measure on `S`**, for `S`
unimodular: if `φ` is an automorphism of `S` that is conjugation by `w`, and `wⁿ ∈ S`, `n ≠ 0`,
then `φⁿ` is an inner automorphism, so the modulus of `φ` is `1`. -/
theorem map_eq_self_of_conj_of_pow_mem {G : Type*} [Group G] {S : Subgroup G}
    [TopologicalSpace ↥S] [IsTopologicalGroup ↥S] [LocallyCompactSpace ↥S]
    [MeasurableSpace ↥S] [BorelSpace ↥S] (μ : Measure ↥S) [μ.IsHaarMeasure] [μ.Regular]
    [μ.IsMulRightInvariant] {w : G} (φ : ↥S ≃ₜ* ↥S)
    (hφ : ∀ s, (φ s : G) = w * s * w⁻¹) {n : ℕ} (hn : n ≠ 0) (hw : w ^ n ∈ S) : μ.map φ = μ := by
  -- the modulus is multiplicative along the powers of `φ`
  have key : ∀ k : ℕ, ∃ φk : ↥S ≃ₜ* ↥S, (∀ s, (φk s : G) = w ^ k * s * (w ^ k)⁻¹) ∧
      mulEquivHaarChar φk = mulEquivHaarChar φ ^ k := fun k => by
    induction k with
    | zero => exact ⟨.refl _, fun s => by simp, by rw [mulEquivHaarChar_refl, pow_zero]⟩
    | succ k ih =>
      obtain ⟨φk, h1, h2⟩ := ih
      refine ⟨φ.trans φk, fun s => ?_, by rw [mulEquivHaarChar_trans, h2, pow_succ']⟩
      rw [ContinuousMulEquiv.trans_apply, h1, hφ, pow_succ]
      group
  obtain ⟨φn, h1, h2⟩ := key n
  have h3 : μ.map φn = μ := by
    have e : (φn : ↥S → ↥S) = (fun s => s * (⟨w ^ n, hw⟩ : ↥S)⁻¹) ∘ fun s => ⟨w ^ n, hw⟩ * s :=
      funext fun s => Subtype.ext (h1 s)
    rw [e, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  have h4 : mulEquivHaarChar φ = 1 := (pow_eq_one_iff_of_nonneg (by positivity) hn).1
    (h2.symm.trans (mulEquivHaarChar_eq_one_of_map_eq μ h3))
  have h5 := mulEquivHaarChar_smul_map μ φ
  rwa [h4, one_smul] at h5

end MeasureTheory
