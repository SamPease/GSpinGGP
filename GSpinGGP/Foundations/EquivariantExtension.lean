/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Equivariant functions with prescribed support

* `exists_equivariant_extension`: for subgroups `P`, `K₁` of `G` and a multiplicative family `T` of
  operators on `P`, the function `p k ↦ T(p) v` on `P K₁`, extended by `0`.
-/

namespace GSpinGGP

/-- A function on `P K₁` with `f(p k) = T(p) v`, extended by `0`, if `T` is multiplicative on `P`
and `P ∩ K₁` fixes `v`. -/
theorem exists_equivariant_extension {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (P K₁ : Subgroup G) (T : ↥P → E →L[ℂ] E)
    (hT : ∀ p q e, T (p * q) e = T p (T q e)) {v : E} (hv : ∀ p : ↥P, (p : G) ∈ K₁ → T p v = v) :
    ∃ f : G → E, (∀ (p : ↥P) (x : G), f (p * x) = T p (f x)) ∧
      (∀ x, ∀ k ∈ K₁, f (x * k) = f x) ∧ (∀ p : ↥P, ∀ k ∈ K₁, f (p * k) = T p v) ∧
      ∀ x, (¬∃ p : ↥P, ∃ k ∈ K₁, x = p * k) → f x = 0 := by
  classical
  let f : G → E := fun x => if h : ∃ p : ↥P, ∃ k ∈ K₁, x = p * k then T h.choose v else 0
  have h1 : ∀ p : ↥P, ∀ k ∈ K₁, f (p * k) = T p v := fun p k hk => by
    have h : ∃ p' : ↥P, ∃ k' ∈ K₁, (p : G) * k = p' * k' := ⟨p, k, hk, rfl⟩
    obtain ⟨k', hk', e⟩ := h.choose_spec
    have hm : ((h.choose⁻¹ * p : ↥P) : G) ∈ K₁ := by
      have : ((h.choose⁻¹ * p : ↥P) : G) = k' * k⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e,
          mul_inv_cancel_right]
      rw [this]
      exact K₁.mul_mem hk' (K₁.inv_mem hk)
    have h2 : f (p * k) = T h.choose v := dite_eq_left h
    rw [h2]
    conv_rhs => rw [← mul_inv_cancel_left h.choose p, hT, hv _ hm]
  have h0 : ∀ x, (¬∃ p : ↥P, ∃ k ∈ K₁, x = p * k) → f x = 0 := fun x hx => dite_eq_right hx
  refine ⟨f, fun p x => ?_, fun x k hk => ?_, h1, h0⟩
  · by_cases hx : ∃ p : ↥P, ∃ k ∈ K₁, x = p * k
    · obtain ⟨q, k, hk, rfl⟩ := hx
      rw [h1 q k hk, ← mul_assoc, ← Subgroup.coe_mul, h1 _ k hk, hT]
    · rw [h0 x hx, map_zero]
      refine h0 _ fun ⟨q, k, hk, e⟩ => hx ⟨p⁻¹ * q, k, hk, ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← e, inv_mul_cancel_left]
  · by_cases hx : ∃ p : ↥P, ∃ k ∈ K₁, x = p * k
    · obtain ⟨q, k', hk', rfl⟩ := hx
      rw [mul_assoc, h1 q _ (K₁.mul_mem hk' hk), h1 q k' hk']
    · rw [h0 x hx]
      refine h0 _ fun ⟨q, k', hk', e⟩ => hx ⟨q, k' * k⁻¹, K₁.mul_mem hk' (K₁.inv_mem hk), ?_⟩
      rw [← mul_assoc, ← e, mul_inv_cancel_right]

end GSpinGGP
