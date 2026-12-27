/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Small generic lemmas

* `exists_fin_of_one_le_abs`, `sum_filter_Icc_ne_zero`: integers `1 ≤ |i| ≤ n` as `±(k + 1)`,
  `k : Fin n`, and the corresponding splitting of a sum over `{i ∈ [−r, r] : i ≠ 0}`.
* `Finset.prod_eq_of_mul_neg`: a product over a set symmetric under `a ↦ −a` of factors with
  `f(a) f(−a) = 1` for `a ≠ 0` is `f(0)`.
* `mem_iff_of_tendsto_of_isClopen`: an open, closed set invariant under maps `φ k` contains `x` iff
  it contains `y` when `φ k x` and `φ k y` have the same limit.
* `two_zpow_injective`: `w ↦ 2^w` is injective on `ℤ` in characteristic `0`.
* `inv_conj_eq_mul_of_conj_eq_mul`, `commute_inv_mul_of_conj_eq_mul`,
  `commute_inv_conj_of_conj_eq_mul`: group identities for `n x n⁻¹ = x s`, `s` a central involution.
-/

open Filter Topology

/-- A product over a set symmetric under `a ↦ −a` of factors with `f(a) f(−a) = 1` for `a ≠ 0` is
`f(0)`. -/
theorem Finset.prod_eq_of_mul_neg {K : Type*} [Field K] {S : Finset ℤ} (hS : ∀ a ∈ S, -a ∈ S)
    (h0 : 0 ∈ S) (f : ℤ → K) (hf : ∀ a ∈ S, a ≠ 0 → f a * f (-a) = 1) : ∏ a ∈ S, f a = f 0 := by
  rw [← Finset.mul_prod_erase S f h0]
  suffices h : ∏ a ∈ S.erase 0, f a = 1 by rw [h, mul_one]
  refine Finset.prod_involution (fun a _ => -a) (fun a ha => ?_) (fun a ha _ => ?_)
    (fun a ha => ?_) (fun a _ => neg_neg a)
  · exact hf a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  · have := Finset.ne_of_mem_erase ha; omega
  · exact Finset.mem_erase.2 ⟨by have := Finset.ne_of_mem_erase ha; omega,
      hS a (Finset.mem_of_mem_erase ha)⟩

namespace GSpinGGP

/-- `w ↦ 2^w` is injective (characteristic `0`). -/
theorem two_zpow_injective {F : Type*} [Field F] [CharZero F] :
    Function.Injective fun w : ℤ => (2 : F) ^ w := by
  intro m n hmn
  have h : (((2 : ℚ) ^ m : ℚ) : F) = (((2 : ℚ) ^ n : ℚ) : F) := by
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using hmn
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (Rat.cast_injective h)

/-- Every `i ∈ ℤ` with `1 ≤ |i| ≤ n` is `±(k + 1)` for some `k : Fin n`. -/
theorem exists_fin_of_one_le_abs {n : ℕ} {i : ℤ} (h1 : 1 ≤ |i|) (h2 : |i| ≤ n) :
    ∃ k : Fin n, i = (k : ℕ) + 1 ∨ i = -((k : ℕ) + 1 : ℤ) := by
  rcases le_or_gt 0 i with hi | hi
  · rw [abs_of_nonneg hi] at h1 h2
    exact ⟨⟨(i - 1).toNat, by omega⟩, Or.inl (by simp; omega)⟩
  · rw [abs_of_neg hi] at h1 h2
    exact ⟨⟨(-i - 1).toNat, by omega⟩, Or.inr (by simp; omega)⟩

/-- A sum over `{i ∈ [−r, r] : i ≠ 0}` splits into the sums over `i = k + 1` and `i = −(k + 1)`,
`k < r`. -/
theorem sum_filter_Icc_ne_zero {M : Type*} [AddCommMonoid M] (r : ℕ) (g : ℤ → M) :
    ∑ i ∈ (Finset.Icc (-(r : ℤ)) r).filter (· ≠ 0), g i =
      ∑ k : Fin r, g ((k : ℕ) + 1) + ∑ k : Fin r, g (-((k : ℕ) + 1 : ℤ)) := by
  rw [show ∑ k : Fin r, g ((k : ℕ) + 1) + ∑ k : Fin r, g (-((k : ℕ) + 1 : ℤ)) =
      ∑ x : Fin r ⊕ Fin r, Sum.elim (fun k : Fin r => g ((k : ℕ) + 1))
        (fun k : Fin r => g (-((k : ℕ) + 1 : ℤ))) x by rw [Fintype.sum_sum_type]; rfl]
  symm
  refine Finset.sum_bij (fun x _ => Sum.elim (fun k : Fin r => ((k : ℕ) : ℤ) + 1)
    (fun k : Fin r => -(((k : ℕ) : ℤ) + 1)) x) ?_ ?_ ?_ ?_
  · rintro (k | k) _ <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_filter,
      Finset.mem_Icc] <;> omega
  · rintro (a | a) _ (b | b) _ h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨k, rfl | rfl⟩ := exists_fin_of_one_le_abs (n := r) (i := i)
      (by rcases abs_cases i with h | h <;> omega) (by rcases abs_cases i with h | h <;> omega)
    · exact ⟨Sum.inl k, Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr k, Finset.mem_univ _, rfl⟩
  · rintro (k | k) _ <;> rfl

/-- If `S` is open and closed, invariant under maps `φ k` (`φ k x ∈ S ↔ x ∈ S`), and
`φ k x`, `φ k y` tend to the same limit, then `x ∈ S ↔ y ∈ S`. -/
theorem mem_iff_of_tendsto_of_isClopen {X : Type*} [TopologicalSpace X] {S : Set X}
    (ho : IsOpen S) (hc : IsClosed S) {φ : ℕ → X → X} (hφ : ∀ k x, φ k x ∈ S ↔ x ∈ S)
    {x y L : X} (hx : Tendsto (fun k => φ k x) atTop (𝓝 L))
    (hy : Tendsto (fun k => φ k y) atTop (𝓝 L)) : x ∈ S ↔ y ∈ S := by
  have key : ∀ {x y : X}, Tendsto (fun k => φ k x) atTop (𝓝 L) →
      Tendsto (fun k => φ k y) atTop (𝓝 L) → x ∈ S → y ∈ S := by
    intro x y hx hy hxS
    have hL : L ∈ S := hc.mem_of_tendsto hx (Eventually.of_forall fun k => (hφ k x).2 hxS)
    obtain ⟨k, hk⟩ := (hy.eventually (ho.mem_nhds hL)).exists
    exact (hφ k y).1 hk
  exact ⟨key hx hy, key hy hx⟩

section SignConj

variable {G : Type*} [Group G] {s x : G}

/-- If `n x n⁻¹ = x s` with `s` central of order dividing `2`, then `n⁻¹ x n = x s`. -/
theorem inv_conj_eq_mul_of_conj_eq_mul (hs : ∀ g, s * g = g * s) (hs2 : s * s = 1) {n : G}
    (h : n * x * n⁻¹ = x * s) : n⁻¹ * x * n = x * s := by
  have h1 : n⁻¹ * x * n * s = x := by
    calc n⁻¹ * x * n * s = n⁻¹ * x * (s * n) := by rw [hs n]; group
      _ = n⁻¹ * (x * s) * n := by group
      _ = n⁻¹ * (n * x * n⁻¹) * n := by rw [h]
      _ = x := by group
  calc n⁻¹ * x * n = n⁻¹ * x * n * (s * s) := by rw [hs2, mul_one]
    _ = (n⁻¹ * x * n * s) * s := by group
    _ = x * s := by rw [h1]

/-- Two elements conjugating `x` to `x s` differ by an element commuting with `x`. -/
theorem commute_inv_mul_of_conj_eq_mul (hs : ∀ g, s * g = g * s) (hs2 : s * s = 1) {n m : G}
    (hn : n * x * n⁻¹ = x * s) (hm : m * x * m⁻¹ = x * s) :
    n⁻¹ * m * x = x * (n⁻¹ * m) := by
  have hn' := inv_conj_eq_mul_of_conj_eq_mul hs hs2 hn
  have hsgs : ∀ g, s * g * s = g := fun g => by rw [hs g, mul_assoc, hs2, mul_one]
  calc n⁻¹ * m * x = n⁻¹ * (m * x * m⁻¹) * m := by group
    _ = n⁻¹ * (x * s) * m := by rw [hm]
    _ = (n⁻¹ * x * n) * (n⁻¹ * s * m) := by group
    _ = (x * s) * (n⁻¹ * s * m) := by rw [hn']
    _ = x * ((s * n⁻¹ * s) * m) := by group
    _ = x * (n⁻¹ * m) := by rw [hsgs]

/-- Conjugating an element of the centralizer of `x` by an `n` with `n x n⁻¹ = x s` stays in the
centralizer. -/
theorem commute_inv_conj_of_conj_eq_mul (hs : ∀ g, s * g = g * s) (hs2 : s * s = 1) {n g : G}
    (hn : n * x * n⁻¹ = x * s) (hg : g * x = x * g) :
    n⁻¹ * g * n * x = x * (n⁻¹ * g * n) := by
  have hn' := inv_conj_eq_mul_of_conj_eq_mul hs hs2 hn
  have hsgs : ∀ g, s * g * s = g := fun g => by rw [hs g, mul_assoc, hs2, mul_one]
  calc n⁻¹ * g * n * x = n⁻¹ * g * (n * x * n⁻¹) * n := by group
    _ = n⁻¹ * g * (x * s) * n := by rw [hn]
    _ = n⁻¹ * (g * x) * s * n := by group
    _ = n⁻¹ * (x * g) * s * n := by rw [hg]
    _ = (n⁻¹ * x * n) * (n⁻¹ * g * s * n) := by group
    _ = (x * s) * (n⁻¹ * g * s * n) := by rw [hn']
    _ = x * (s * (n⁻¹ * g) * s * n) := by group
    _ = x * (n⁻¹ * g * n) := by rw [hsgs]

end SignConj

end GSpinGGP
