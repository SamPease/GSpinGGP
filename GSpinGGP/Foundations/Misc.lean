/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Small generic lemmas

* `exists_fin_of_one_le_abs`, `sum_filter_Icc_ne_zero`: integers `1 ≤ |i| ≤ n` as `±(k + 1)`,
  `k : Fin n`, and the corresponding splitting of a sum over `{i ∈ [−r, r] : i ≠ 0}`.
* `Finset.prod_eq_of_mul_neg`: a product over a set symmetric under `a ↦ −a` of factors with
  `f(a) f(−a) = 1` for `a ≠ 0` is `f(0)`.
* `mem_iff_of_tendsto_of_isClopen`: an open, closed set invariant under maps `φ k` contains `x` iff
  it contains `y` when `φ k x` and `φ k y` have the same limit.
* `isLocallyConstant_indicator_of_isClopen`: the indicator of an open and closed set times a locally
  constant function is locally constant.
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

/-- The indicator of an open and closed set times a locally constant function is locally
constant. -/
theorem isLocallyConstant_indicator_of_isClopen {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClopen s) {f : X → ℂ} (hf : IsLocallyConstant f) : IsLocallyConstant (s.indicator f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [hs.isOpen.mem_nhds hx, hf.eventually_eq x] with y hy h
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx, h]
  · filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

end GSpinGGP
