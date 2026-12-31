/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The trace of a hermitian form of rank at most one

A hermitian form `B` of rank at most one, i.e. with `B(x, y) B(z, t) = B(z, y) B(x, t)`, is
semi-definite: `B(x, x) B(y, y) = |B(x, y)|²`.  Hence, if `B ≠ 0`, then `∑ᵢ B(bᵢ, bᵢ) ≠ 0` for every
finite basis `b` (`LinearMap.sum_apply_self_ne_zero_of_rank_le_one`).
-/

open scoped ComplexConjugate

namespace LinearMap

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜}

/-- `B(x, x) B(y, y) = |B(x, y)|²` for a hermitian form of rank at most one. -/
theorem apply_self_mul_apply_self_of_rank_le_one (hB : ∀ x y, conj (B x y) = B y x)
    (h : ∀ x y z t, B x y * B z t = B z y * B x t) (x y : V) :
    B x x * B y y = ((‖B x y‖ ^ 2 : ℝ) : 𝕜) := by
  rw [h, ← hB x y, mul_comm, RCLike.mul_conj, RCLike.ofReal_pow]

/-- **A nonzero hermitian form of rank at most one has nonzero trace**, for every finite basis. -/
theorem sum_apply_self_ne_zero_of_rank_le_one (hB : ∀ x y, conj (B x y) = B y x)
    (h : ∀ x y z t, B x y * B z t = B z y * B x t) (h0 : B ≠ 0) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 V) : ∑ i, B (b i) (b i) ≠ 0 := by
  have key := apply_self_mul_apply_self_of_rank_le_one hB h
  have hz {x y : V} (h1 : ((‖B x y‖ ^ 2 : ℝ) : 𝕜) = 0) : B x y = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (RCLike.ofReal_eq_zero.1 h1))
  -- some `B(b_k, b_k)` is not zero
  obtain ⟨k, hk⟩ : ∃ k, B (b k) (b k) ≠ 0 := by
    by_contra! h1
    exact h0 (b.ext fun i => b.ext fun j => hz (by rw [← key, h1, zero_mul]))
  -- `B(b_k, b_k) ∑ᵢ B(bᵢ, bᵢ) = ∑ᵢ |B(b_k, bᵢ)|² > 0`
  intro h1
  have h2 : ((∑ i, ‖B (b k) (b i)‖ ^ 2 : ℝ) : 𝕜) = 0 := by
    rw [RCLike.ofReal_sum, ← mul_zero (B (b k) (b k)), ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (key _ _).symm
  refine hk (hz ?_)
  rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1
    (RCLike.ofReal_eq_zero.1 h2) k (Finset.mem_univ k), RCLike.ofReal_zero]

end LinearMap
