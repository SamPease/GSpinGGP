/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Balls of units around `1` in an ultrametric field

For `F` a normed field with ultrametric norm and `0 < r ≤ 1`:

* `unitsBall F r`: the subgroup `{c ∈ F^× : ‖c - 1‖ < r}`; it is open and closed, and these
  subgroups form a basis of neighbourhoods of `1` (`exists_unitsBall_subset`).
* `neg_one_notMem_unitsBall`: `-1 ∉ unitsBall F r` when `r ≤ ‖2‖`.
* `norm_mul_sub_lt_of_mem_ball`, `norm_sub_one_lt_of_mem_ball`: for `d ≠ 0`, multiplication by
  `c` preserves the ball `‖τ - d‖ < r ‖d‖` iff `‖c - 1‖ < r` (on the ball).  These give a
  scalar `c` from the values of a function that scales by `c`.
-/

open Topology Filter

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- `‖c‖ = 1` when `‖c - 1‖ < 1`. -/
theorem norm_eq_one_of_norm_sub_one_lt_one {c : F} (h : ‖c - 1‖ < 1) : ‖c‖ = 1 := by
  have e : c = (c - 1) + 1 := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne),
    norm_one, max_eq_right h.le]

/-- `‖τ‖ = ‖d‖` when `‖τ - d‖ < ‖d‖`. -/
theorem norm_eq_of_norm_sub_lt {τ d : F} (h : ‖τ - d‖ < ‖d‖) : ‖τ‖ = ‖d‖ := by
  have e : τ = (τ - d) + d := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

/-- Multiplying by `c` with `‖c - 1‖ < r ≤ 1` preserves `‖τ - d‖ < r ‖d‖`. -/
theorem norm_mul_sub_lt_of_mem_ball {r : ℝ} (hr : r ≤ 1) {c τ d : F} (hc : ‖c - 1‖ < r)
    (hτ : ‖τ - d‖ < r * ‖d‖) : ‖c * τ - d‖ < r * ‖d‖ := by
  have hc1 : ‖c‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (hc.trans_le hr)
  have hd : 0 < ‖d‖ := by
    by_contra h
    have : ‖d‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [this, mul_zero] at hτ
    exact (norm_nonneg _).not_gt hτ
  have e : c * τ - d = c * (τ - d) + (c - 1) * d := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rwa [norm_mul, hc1, one_mul]
  · rw [norm_mul]; exact mul_lt_mul_of_pos_right hc hd

/-- If `τ` and `c τ` both lie in `‖· - d‖ < r ‖d‖`, `r ≤ 1`, then `‖c - 1‖ < r`. -/
theorem norm_sub_one_lt_of_mem_ball {r : ℝ} (hr : r ≤ 1) {c τ d : F}
    (hτ : ‖τ - d‖ < r * ‖d‖) (hcτ : ‖c * τ - d‖ < r * ‖d‖) : ‖c - 1‖ < r := by
  have hd : 0 < ‖d‖ := by
    by_contra h
    have : ‖d‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [this, mul_zero] at hτ
    exact (norm_nonneg _).not_gt hτ
  have hτd : ‖τ‖ = ‖d‖ :=
    norm_eq_of_norm_sub_lt (hτ.trans_le (by nlinarith [norm_nonneg d]))
  have e : (c - 1) * τ = (c * τ - d) - (τ - d) := by ring
  have h := (IsUltrametricDist.norm_add_le_max (c * τ - d) (-(τ - d))).trans_lt
    (max_lt hcτ (by rwa [norm_neg]))
  rw [← sub_eq_add_neg, ← e, norm_mul, hτd] at h
  exact lt_of_mul_lt_mul_right h hd.le

variable (F) in
/-- **The ball of units** `{c ∈ F^× : ‖c - 1‖ < r}`, a subgroup of `F^×` for `0 < r ≤ 1`. -/
def unitsBall (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : Subgroup Fˣ where
  carrier := {c | ‖(c : F) - 1‖ < r}
  one_mem' := by simpa using h0
  mul_mem' {a b} ha hb := by
    have ha1 : ‖(a : F)‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (lt_of_lt_of_le ha h1)
    have e : ((a * b : Fˣ) : F) - 1 = (a : F) * ((b : F) - 1) + ((a : F) - 1) := by
      push_cast; ring
    change ‖((a * b : Fˣ) : F) - 1‖ < r
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
    rw [norm_mul, ha1, one_mul]; exact hb
  inv_mem' {a} ha := by
    have ha1 : ‖(a : F)‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (lt_of_lt_of_le ha h1)
    have e : ((a⁻¹ : Fˣ) : F) - 1 = ((a⁻¹ : Fˣ) : F) * (1 - (a : F)) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    change ‖((a⁻¹ : Fˣ) : F) - 1‖ < r
    rw [e, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ha1, inv_one, one_mul, norm_sub_rev]
    exact ha

theorem mem_unitsBall {r : ℝ} {h0 : 0 < r} {h1 : r ≤ 1} {c : Fˣ} :
    c ∈ unitsBall F r h0 h1 ↔ ‖(c : F) - 1‖ < r := Iff.rfl

/-- `-1 ∉ unitsBall F r` when `r ≤ ‖2‖`. -/
theorem neg_one_notMem_unitsBall {r : ℝ} {h0 : 0 < r} {h1 : r ≤ 1} (h2 : r ≤ ‖(2 : F)‖) :
    (-1 : Fˣ) ∉ unitsBall F r h0 h1 := by
  rw [mem_unitsBall, Units.val_neg, Units.val_one, show (-1 : F) - 1 = -2 by ring, norm_neg]
  exact not_lt.mpr h2

/-- `unitsBall F r` is open. -/
theorem isOpen_unitsBall {r : ℝ} {h0 : 0 < r} {h1 : r ≤ 1} :
    IsOpen (unitsBall F r h0 h1 : Set Fˣ) :=
  isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const

/-- `unitsBall F r` is closed (the norm is ultrametric). -/
theorem isClosed_unitsBall {r : ℝ} {h0 : 0 < r} {h1 : r ≤ 1} :
    IsClosed (unitsBall F r h0 h1 : Set Fˣ) := by
  have e : (unitsBall F r h0 h1 : Set Fˣ) = Units.val ⁻¹' Metric.ball (1 : F) r := by
    ext c; simp [mem_unitsBall, dist_eq_norm]
  rw [e]
  exact (IsUltrametricDist.isClosed_ball (1 : F) r).preimage Units.continuous_val

omit [IsUltrametricDist F] in
/-- The balls of units form a basis of neighbourhoods of `1` in `F^×`. -/
theorem exists_unitsBall_subset {U : Set Fˣ} (hU : U ∈ 𝓝 (1 : Fˣ)) :
    ∃ r > 0, ∀ c : Fˣ, ‖(c : F) - 1‖ < r → c ∈ U := by
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, fun c hc => hVU (hrV ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  simpa using hc
