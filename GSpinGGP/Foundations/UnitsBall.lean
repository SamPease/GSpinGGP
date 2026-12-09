/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Field.UnitsBall
import TauCeti.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Balls of units around `1` in an ultrametric field

For `F` a normed field with ultrametric norm and `0 < r ≤ 1`:

* `isOpen_unitsBallSubgroup`, `isClosed_unitsBallSubgroup`: Tau Ceti's subgroup
  `TauCeti.unitsBallSubgroup F h0 h1 = {c ∈ F^× : ‖c - 1‖ < r}` is open and closed, and these
  subgroups form a basis of neighbourhoods of `1` (`exists_unitsBall_subset`).
* `neg_one_notMem_unitsBallSubgroup`: `-1` is not in it when `r ≤ ‖2‖`.
* `norm_mul_sub_lt_of_mem_ball`, `norm_sub_one_lt_of_mem_ball`: for `d ≠ 0`, multiplication by
  `c` preserves the ball `‖τ - d‖ < r ‖d‖` iff `‖c - 1‖ < r` (on the ball).  These give a
  scalar `c` from the values of a function that scales by `c`.
-/

open Topology Filter

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- Multiplying by `c` with `‖c - 1‖ < r ≤ 1` preserves `‖τ - d‖ < r ‖d‖`. -/
theorem norm_mul_sub_lt_of_mem_ball {r : ℝ} (hr : r ≤ 1) {c τ d : F} (hc : ‖c - 1‖ < r)
    (hτ : ‖τ - d‖ < r * ‖d‖) : ‖c * τ - d‖ < r * ‖d‖ := by
  have hc1 : ‖c‖ = 1 :=
    TauCeti.norm_eq_one_of_norm_one_sub_lt_one (norm_sub_rev c 1 ▸ hc.trans_le hr)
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
    (IsUltrametricDist.norm_eq_of_norm_sub_lt_left
      (norm_sub_rev τ d ▸ hτ.trans_le (by nlinarith [norm_nonneg d]))).symm
  have e : (c - 1) * τ = (c * τ - d) - (τ - d) := by ring
  have h := (IsUltrametricDist.norm_add_le_max (c * τ - d) (-(τ - d))).trans_lt
    (max_lt hcτ (by rwa [norm_neg]))
  rw [← sub_eq_add_neg, ← e, norm_mul, hτd] at h
  exact lt_of_mul_lt_mul_right h hd.le

/-- `-1 ∉ TauCeti.unitsBallSubgroup F h0 h1` when `r ≤ ‖2‖`. -/
theorem neg_one_notMem_unitsBallSubgroup {r : ℝ} {h0 : 0 < r} {h1 : r ≤ 1}
    (h2 : r ≤ ‖(2 : F)‖) : (-1 : Fˣ) ∉ TauCeti.unitsBallSubgroup F h0 h1 := by
  rw [TauCeti.mem_unitsBallSubgroup, Units.val_neg, Units.val_one,
    show (-1 : F) - 1 = -2 by ring, norm_neg]
  exact not_lt.mpr h2

/-- `TauCeti.unitsBallSubgroup F h0 h1` is open. -/
theorem isOpen_unitsBallSubgroup {r : ℝ} {h0 : 0 < r} {h1 : r ≤ 1} :
    IsOpen (TauCeti.unitsBallSubgroup F h0 h1 : Set Fˣ) :=
  isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const

/-- `TauCeti.unitsBallSubgroup F h0 h1` is closed (the norm is ultrametric). -/
theorem isClosed_unitsBallSubgroup {r : ℝ} {h0 : 0 < r} {h1 : r ≤ 1} :
    IsClosed (TauCeti.unitsBallSubgroup F h0 h1 : Set Fˣ) := by
  have e : (TauCeti.unitsBallSubgroup F h0 h1 : Set Fˣ) =
      Units.val ⁻¹' Metric.ball (1 : F) r := by
    ext c; simp [dist_eq_norm]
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
