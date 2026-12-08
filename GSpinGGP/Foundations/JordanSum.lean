/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.JordanAlgebra

/-!
# Jordan parts along a commuting sum of subspaces

Let `𝔪₁, 𝔪₂` be subspaces of a finite-dimensional algebra `A` over a perfect field, with
`𝔪₁ ∩ 𝔪₂ = 0`, every element of `𝔪₁` commuting with every element of `𝔪₂`, and each `𝔪ᵢ`
closed under Jordan parts (every `a ∈ 𝔪ᵢ` is `s + n` with `s, n ∈ 𝔪ᵢ` commuting, `s` semisimple
and `n` nilpotent). Then for `a ∈ 𝔪₁`, `c ∈ 𝔪₂`:

* `isNilpotent_of_isNilpotent_add_of_jordan`: `a + c` nilpotent implies `a` and `c` nilpotent;
* `isSS_of_isSS_add_of_jordan`: `a + c` semisimple implies `a` and `c` semisimple.

Indeed `a + c = (s₁ + s₂) + (n₁ + n₂)` with all four parts commuting, so `s₁ + s₂` is semisimple
and `n₁ + n₂` nilpotent; if `a + c` is nilpotent then `s₁ + s₂ = (a + c) − (n₁ + n₂)` is also
nilpotent, hence `0`, and `s₁ = −s₂ ∈ 𝔪₁ ∩ 𝔪₂ = 0`. The semisimple case is the same with the
nilpotent parts.

-/

namespace GSpinGGP

section Generic

variable {F : Type*} [NontriviallyNormedField F] [PerfectField F]
variable {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]

omit [PerfectField F] [FiniteDimensional F A] in
/-- A semisimple nilpotent element of `A` is `0`. -/
theorem eq_zero_of_isSS_of_isNilpotent {x : A} (hs : IsSS F x) (hn : IsNilpotent x) : x = 0 := by
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple
    (hn.map (Algebra.lmul F A)) hs
  exact Algebra.lmul_injective (R := F) (h0.trans (map_zero _).symm)

/-- The difference of commuting semisimple elements is semisimple. -/
theorem isSS_sub_of_commute {a c : A} (h : Commute a c) (ha : IsSS F a) (hc : IsSS F c) :
    IsSS F (a - c) := by
  unfold IsSS at *
  rw [show LinearMap.mulLeft F (a - c) = LinearMap.mulLeft F a - LinearMap.mulLeft F c from
    LinearMap.ext fun w => sub_mul a c w]
  exact Module.End.IsSemisimple.sub_of_commute (h.map (Algebra.lmul F A)) ha hc

variable {𝔪₁ 𝔪₂ : Submodule F A}

omit [PerfectField F] [FiniteDimensional F A] in
/-- The common setting: Jordan decompositions of `a ∈ 𝔪₁` and `c ∈ 𝔪₂` inside the summands give
`a + c = (s₁ + s₂) + (n₁ + n₂)`, a sum of commuting semisimple and nilpotent parts. -/
private theorem jordan_add_aux
    (hcomm : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, Commute a c)
    {s₁ n₁ s₂ n₂ : A} (hs₁ : s₁ ∈ 𝔪₁) (hn₁ : n₁ ∈ 𝔪₁) (hs₂ : s₂ ∈ 𝔪₂) (hn₂ : n₂ ∈ 𝔪₂)
    (hc₁ : Commute s₁ n₁) (hc₂ : Commute s₂ n₂) :
    Commute (s₁ + s₂) (n₁ + n₂) ∧ Commute s₁ s₂ ∧ Commute n₁ n₂ := by
  refine ⟨?_, hcomm _ hs₁ _ hs₂, hcomm _ hn₁ _ hn₂⟩
  refine Commute.add_left (Commute.add_right hc₁ (hcomm _ hs₁ _ hn₂))
    (Commute.add_right (hcomm _ hn₁ _ hs₂).symm hc₂)

/-- **Nilpotency splits along a commuting sum of Jordan-closed subspaces.** -/
theorem isNilpotent_of_isNilpotent_add_of_jordan (hdisj : Disjoint 𝔪₁ 𝔪₂)
    (hcomm : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, Commute a c)
    (hJ₁ : ∀ a ∈ 𝔪₁, ∃ s ∈ 𝔪₁, ∃ n ∈ 𝔪₁, IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ a = s + n)
    (hJ₂ : ∀ c ∈ 𝔪₂, ∃ s ∈ 𝔪₂, ∃ n ∈ 𝔪₂, IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ c = s + n)
    {a c : A} (ha : a ∈ 𝔪₁) (hc : c ∈ 𝔪₂) (h : IsNilpotent (a + c)) :
    IsNilpotent a ∧ IsNilpotent c := by
  obtain ⟨s₁, hs₁, n₁, hn₁, hss₁, hnil₁, hc₁, rfl⟩ := hJ₁ a ha
  obtain ⟨s₂, hs₂, n₂, hn₂, hss₂, hnil₂, hc₂, rfl⟩ := hJ₂ c hc
  obtain ⟨hsn, hss, hnn⟩ := jordan_add_aux hcomm hs₁ hn₁ hs₂ hn₂ hc₁ hc₂
  have he : s₁ + n₁ + (s₂ + n₂) = (s₁ + s₂) + (n₁ + n₂) := by abel
  have hN : IsNilpotent (n₁ + n₂) := hnn.isNilpotent_add hnil₁ hnil₂
  have hS : IsNilpotent (s₁ + s₂) := by
    have hcS : Commute (s₁ + n₁ + (s₂ + n₂)) (n₁ + n₂) := by
      rw [he]; exact hsn.add_left (Commute.refl _)
    have := hcS.isNilpotent_sub h hN
    rwa [he, add_sub_cancel_right] at this
  have h0 : s₁ + s₂ = 0 := eq_zero_of_isSS_of_isNilpotent (isSS_add_of_commute hss hss₁ hss₂) hS
  have hs₁0 : s₁ = 0 := by
    have hmem : s₁ ∈ 𝔪₂ := by
      rw [eq_neg_of_add_eq_zero_left h0]; exact 𝔪₂.neg_mem hs₂
    exact (Submodule.disjoint_def.mp hdisj) s₁ hs₁ hmem
  have hs₂0 : s₂ = 0 := by rw [hs₁0, zero_add] at h0; exact h0
  rw [hs₁0, hs₂0, zero_add, zero_add]
  exact ⟨hnil₁, hnil₂⟩

/-- **Semisimplicity splits along a commuting sum of Jordan-closed subspaces.** -/
theorem isSS_of_isSS_add_of_jordan (hdisj : Disjoint 𝔪₁ 𝔪₂)
    (hcomm : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, Commute a c)
    (hJ₁ : ∀ a ∈ 𝔪₁, ∃ s ∈ 𝔪₁, ∃ n ∈ 𝔪₁, IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ a = s + n)
    (hJ₂ : ∀ c ∈ 𝔪₂, ∃ s ∈ 𝔪₂, ∃ n ∈ 𝔪₂, IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ c = s + n)
    {a c : A} (ha : a ∈ 𝔪₁) (hc : c ∈ 𝔪₂) (h : IsSS F (a + c)) :
    IsSS F a ∧ IsSS F c := by
  obtain ⟨s₁, hs₁, n₁, hn₁, hss₁, hnil₁, hc₁, rfl⟩ := hJ₁ a ha
  obtain ⟨s₂, hs₂, n₂, hn₂, hss₂, hnil₂, hc₂, rfl⟩ := hJ₂ c hc
  obtain ⟨hsn, hss, hnn⟩ := jordan_add_aux hcomm hs₁ hn₁ hs₂ hn₂ hc₁ hc₂
  have he : s₁ + n₁ + (s₂ + n₂) = (s₁ + s₂) + (n₁ + n₂) := by abel
  have hS : IsSS F (s₁ + s₂) := isSS_add_of_commute hss hss₁ hss₂
  have hN : IsSS F (n₁ + n₂) := by
    have hcS : Commute (s₁ + n₁ + (s₂ + n₂)) (s₁ + s₂) := by
      rw [he]; exact (Commute.refl _).add_left hsn.symm
    have := isSS_sub_of_commute hcS h hS
    rwa [he, add_sub_cancel_left] at this
  have h0 : n₁ + n₂ = 0 :=
    eq_zero_of_isSS_of_isNilpotent hN (hnn.isNilpotent_add hnil₁ hnil₂)
  have hn₁0 : n₁ = 0 := by
    have hmem : n₁ ∈ 𝔪₂ := by
      rw [eq_neg_of_add_eq_zero_left h0]; exact 𝔪₂.neg_mem hn₂
    exact (Submodule.disjoint_def.mp hdisj) n₁ hn₁ hmem
  have hn₂0 : n₂ = 0 := by rw [hn₁0, zero_add] at h0; exact h0
  rw [hn₁0, hn₂0, add_zero, add_zero]
  exact ⟨hss₁, hss₂⟩

end Generic

end GSpinGGP
