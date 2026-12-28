/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.TorusIntegrability

/-!
# Measures of small balls, and a decay estimate over compact subsets of `F^×`

* `exists_haar_closedBall_le`: the Haar measure of a ball of radius `ρ` in a local field is
  `O(ρ^κ)` for some `κ > 0`.
* `exists_integral_one_add_norm_rpow_le` (Beuzart-Plessis, Astérisque 418, Lemma B.1.1, p. 281,
  printed there without proof): for a compact `U ⊆ F^×`,
  `∫_U (1 + |tx - t⁻¹y|)^{-δ} dt ≪ (1 + |x|)^{-δ'} (1 + |y|)^{-δ'}`, and the same with `tx - y`.

**Proof** of the second. For `k = 1, 2` and `m = max(‖x‖, ‖y‖)`, the set of `t ∈ U` with
`‖t^k x - y‖ ≤ s` has measure `O((s/m)^κ)` (`exists_measure_pow_mul_sub_le`): if `‖x‖` is much
smaller than `m` this forces `s ≫ m`; otherwise two points `t, t₀` of the set satisfy
`‖t^k - t₀^k‖ ≪ s/m`, so that `t` lies in a small ball about `t₀` or `-t₀`. Take `s = √m`.

Everything holds over every local field.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Pointwise

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [MeasurableSpace F] [BorelSpace F]

/-- **Small balls**: `μ(B(a, ρ)) ≤ C ρ^κ` for a Haar measure `μ` on a local field. -/
theorem exists_haar_closedBall_le (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (a : F) (ρ : ℝ), 0 ≤ ρ →
      μ (closedBall a ρ) ≤ ENNReal.ofReal (C * ρ ^ κ) := by
  obtain ⟨t, ht0, ht1⟩ := NormedField.exists_norm_lt_one F
  have ht : t ≠ 0 := norm_pos_iff.1 ht0
  have hα0 : 0 < absF t := absF_pos ht
  have hl : Real.log ‖t‖ < 0 := Real.log_neg ht0 ht1
  have hl' : Real.log (absF t) < 0 := Real.log_neg hα0 (absF_lt_one_of_norm_lt_one ht1)
  set κ := Real.log (absF t) / Real.log ‖t‖
  have hκ : 0 < κ := div_pos_of_neg_of_neg hl' hl
  have hpow : absF t = ‖t‖ ^ κ := by
    rw [Real.rpow_def_of_pos ht0, mul_div_cancel₀ _ hl.ne, Real.exp_log hα0]
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set M := μ (closedBall 0 1)
  have hM : M ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨(M.toReal + 1) * (‖t‖ ^ κ)⁻¹, κ, by positivity, hκ, fun a ρ hρ => ?_⟩
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  -- `‖t‖^(n+1) < ρ ≤ ‖t‖^n`, and `B(0, ρ) ⊆ t^n B(0, 1)`
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, ‖t‖ ^ (n + 1) < ρ ∧ ρ ≤ ‖t‖ ^ n := by
    obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow hρ ((one_lt_inv₀ ht0).2 ht1)
    refine ⟨-(n + 1), ?_, ?_⟩
    · rwa [show -(n + 1) + 1 = -n by ring, zpow_neg, ← inv_zpow]
    · rwa [zpow_neg, ← inv_zpow]
  have hn0 : t ^ n ≠ 0 := zpow_ne_zero n ht
  have hsub : closedBall (0 : F) ρ ⊆ (t ^ n) • closedBall (0 : F) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨(t ^ n)⁻¹ * x, ?_, mul_inv_cancel_left₀ hn0 x⟩
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_zpow, inv_mul_le_one₀ (zpow_pos ht0 n)]
    exact hx.trans hn2
  have hvol : μ (closedBall 0 ρ) ≤ ENNReal.ofReal (absF t ^ n) * M := by
    refine (measure_mono hsub).trans_eq ?_
    rw [← absF_zpow, ← absF_haar μ hn0]
  have ha : μ (closedBall a ρ) = μ (closedBall 0 ρ) := by
    rw [← measure_preimage_add μ a (closedBall a ρ)]; simp
  rw [ha]
  refine hvol.trans ?_
  rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : absF t ^ n ≤ (‖t‖ ^ κ)⁻¹ * ρ ^ κ := by
    rw [le_inv_mul_iff₀ (by positivity), hpow, ← zpow_one_add₀ (by positivity),
      ← Real.rpow_intCast, ← Real.rpow_mul ht0.le, mul_comm κ, Real.rpow_mul ht0.le,
      Real.rpow_intCast, add_comm]
    exact Real.rpow_le_rpow (by positivity) hn1.le hκ.le
  calc _ ≤ ((‖t‖ ^ κ)⁻¹ * ρ ^ κ) * (M.toReal + 1) := by gcongr; linarith
    _ = _ := by ring

/-- For `k = 1, 2`, the set of `t` with `‖t^k - t₀^k‖ ≤ r` has measure `O(r^κ)`, uniformly in
`t₀`: it lies in two balls of radius `√r` about `±t₀` (`k = 2`). -/
private theorem exists_measure_pow_sub_le (μ : Measure F) [μ.IsAddHaarMeasure] {k : ℕ}
    (hk : k = 1 ∨ k = 2) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (t₀ : F) (r : ℝ), 0 ≤ r →
      μ {t | ‖t ^ k - t₀ ^ k‖ ≤ r} ≤ ENNReal.ofReal (C * r ^ κ) := by
  obtain ⟨C, κ, hC, hκ, h⟩ := exists_haar_closedBall_le μ
  rcases hk with rfl | rfl
  · refine ⟨C, κ, hC, hκ, fun t₀ r hr => (measure_mono fun t ht => ?_).trans (h t₀ r hr)⟩
    simpa [dist_eq_norm] using ht
  · refine ⟨C + C, κ / 2, by positivity, by positivity, fun t₀ r hr => ?_⟩
    have hsub : {t : F | ‖t ^ 2 - t₀ ^ 2‖ ≤ r} ⊆ closedBall t₀ √r ∪ closedBall (-t₀) √r := by
      intro t ht
      by_contra hcon
      simp only [mem_union, mem_closedBall, dist_eq_norm, not_or, not_le, sub_neg_eq_add] at hcon
      refine absurd ht.out (not_le.2 ?_)
      rw [sq_sub_sq, mul_comm, norm_mul]
      calc r = √r * √r := (Real.mul_self_sqrt hr).symm
        _ < _ := mul_lt_mul'' hcon.1 hcon.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (h _ _ (Real.sqrt_nonneg r)) (h _ _ (Real.sqrt_nonneg r))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr, add_mul]
    ring_nf

/-- For `U` compact and `k = 1, 2`, the set of `t ∈ U` with `‖t^k x - y‖ ≤ s` has measure
`O((s/m)^κ)`, `m = max(‖x‖, ‖y‖)`. -/
private theorem exists_measure_pow_mul_sub_le (μ : Measure F) [μ.IsAddHaarMeasure] {U : Set F}
    (hU : IsCompact U) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (x y : F) (s : ℝ), 0 ≤ s → 0 < max ‖x‖ ‖y‖ →
      μ (U ∩ {t | ‖t ^ k * x - y‖ ≤ s}) ≤ ENNReal.ofReal (C * (s / max ‖x‖ ‖y‖) ^ κ) := by
  obtain ⟨C, κ, hC, hκ, h⟩ := exists_measure_pow_sub_le μ hk
  obtain ⟨A, hA1, hUA⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ U, ‖t ^ k‖ ≤ A := by
    obtain ⟨A, h⟩ := hU.exists_bound_of_continuousOn (f := fun t : F => t ^ k)
      (continuous_pow k).continuousOn
    exact ⟨max A 1, le_max_right _ _, fun t ht => (h t ht).trans (le_max_left _ _)⟩
  have hA : 0 < A := by linarith
  have hM : μ U ≠ ⊤ := hU.measure_ne_top
  refine ⟨C * (4 * A) ^ κ + (μ U).toReal * 2 ^ κ, κ, by positivity, hκ, fun x y s hs hm => ?_⟩
  set m := max ‖x‖ ‖y‖
  have hsm : 0 ≤ s / m := by positivity
  rcases (U ∩ {t | ‖t ^ k * x - y‖ ≤ s}).eq_empty_or_nonempty with he | ⟨t₀, ht₀U, ht₀⟩
  · simp [he]
  by_cases hx : m ≤ 2 * A * ‖x‖
  · -- `‖t^k - t₀^k‖ ≤ 4As/m`
    have hsub : U ∩ {t | ‖t ^ k * x - y‖ ≤ s} ⊆ {t | ‖t ^ k - t₀ ^ k‖ ≤ 4 * A * (s / m)} := by
      rintro t ⟨-, ht⟩
      have h1 : ‖t ^ k - t₀ ^ k‖ * ‖x‖ ≤ 2 * s := by
        rw [← norm_mul]
        calc _ = ‖(t ^ k * x - y) - (t₀ ^ k * x - y)‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (by linarith [ht.out, ht₀.out])
      rw [mem_ofPred_eq, ← mul_div_assoc, le_div_iff₀ hm]
      nlinarith [norm_nonneg (t ^ k - t₀ ^ k), mul_le_mul_of_nonneg_left hx
        (norm_nonneg (t ^ k - t₀ ^ k))]
    refine (measure_mono hsub).trans ((h t₀ _ (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [Real.mul_rpow (by positivity) hsm, add_mul, ← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · -- `m = ‖y‖` and `s ≥ m/2`
    have h2 : 1 ≤ 2 * (s / m) := by
      have h3 := hUA t₀ ht₀U
      have h4 : ‖t₀ ^ k * x‖ ≤ A * ‖x‖ := by rw [norm_mul]; gcongr
      have h5 : ‖y‖ ≤ ‖t₀ ^ k * x‖ + s := by
        calc ‖y‖ = ‖t₀ ^ k * x - (t₀ ^ k * x - y)‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (by linarith [ht₀.out])
      have h6 : m = ‖y‖ := by
        refine max_eq_right (not_lt.1 fun h7 => hx ?_)
        rw [show m = ‖x‖ from max_eq_left h7.le]
        nlinarith [norm_nonneg x]
      rw [← mul_div_assoc, one_le_div hm]
      linarith
    refine (measure_mono inter_subset_left).trans ?_
    rw [← ENNReal.ofReal_toReal hM]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ 2 ^ κ * (s / m) ^ κ := by
      rw [← Real.mul_rpow zero_le_two hsm]; exact Real.one_le_rpow h2 hκ.le
    calc (μ U).toReal ≤ (μ U).toReal * (2 ^ κ * (s / m) ^ κ) :=
          le_mul_of_one_le_right ENNReal.toReal_nonneg h3
      _ ≤ _ := by
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, add_mul, mul_assoc (μ U).toReal]
          exact le_add_of_nonneg_left (by positivity)

omit [NontriviallyNormedField F] [LocalField F] [BorelSpace F] in
/-- If `{t ∈ U : h(t) ≤ s}` has measure `O((s/m)^κ)`, then
`∫_U (1 + h)^{-δ} = O((1 + m)^{-η})` with `η = min(κ, δ)/2`: split at `h = √m`. -/
private theorem integral_one_add_rpow_le {μ : Measure F} {U : Set F}
    (hμ : μ U ≠ ⊤) {C κ δ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) {h : F → ℝ}
    (hh : Measurable h) (h0 : ∀ t, 0 ≤ h t) {m : ℝ} (hm : 0 ≤ m)
    (hle : ∀ s : ℝ, 0 ≤ s → 0 < m → μ (U ∩ {t | h t ≤ s}) ≤ ENNReal.ofReal (C * (s / m) ^ κ)) :
    ∫ t in U, (1 + h t) ^ (-δ) ∂μ ≤
      (C + (μ U).toReal) * 2 ^ (min κ δ / 2) * (1 + m) ^ (-(min κ δ / 2)) := by
  set η := min κ δ / 2
  have hη : 0 < η := by positivity
  have hfin : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hμ.lt_top⟩
  have hV : 0 ≤ (μ U).toReal := ENNReal.toReal_nonneg
  have hg1 : ∀ t, (1 + h t) ^ (-δ) ≤ 1 := fun t =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [h0 t]) (by linarith)
  have hg0 : ∀ t, 0 ≤ (1 + h t) ^ (-δ) := fun t => Real.rpow_nonneg (by linarith [h0 t]) _
  have h2 : (2 : ℝ) ^ η * (1 + m) ^ (-η) = ((1 + m) / 2) ^ (-η) := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  rw [mul_assoc, h2]
  rcases le_or_gt m 1 with hm1 | hm1
  · -- `m ≤ 1`: the integral is at most `μ(U)`
    have h3 : 1 ≤ ((1 + m) / 2) ^ (-η) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith) (by linarith)
    have h4 : ∫ t in U, (1 + h t) ^ (-δ) ∂μ ≤ (μ U).toReal := by
      refine (integral_mono_of_nonneg (.of_forall hg0) (integrable_const 1)
        (.of_forall hg1)).trans_eq ?_
      simp [Measure.real]
    nlinarith
  · -- `m > 1`: split at `√m`
    have hm0 : 0 < m := by linarith
    have hS : MeasurableSet {t | h t ≤ √m} := measurableSet_le hh measurable_const
    have h3 : ∀ t, (1 + h t) ^ (-δ) ≤
        {t | h t ≤ √m}.indicator (fun _ => (1 : ℝ)) t + √m ^ (-δ) := fun t => by
      by_cases ht : h t ≤ √m
      · rw [indicator_of_mem (show t ∈ {t | h t ≤ √m} from ht)]
        linarith [hg1 t, Real.rpow_nonneg (Real.sqrt_nonneg m) (-δ)]
      · rw [indicator_of_notMem (show t ∉ {t | h t ≤ √m} from ht), zero_add]
        exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hm0) (by linarith) (by linarith)
    have hint := (integrable_const (μ := μ.restrict U) (1 : ℝ)).indicator hS
    have h4 : ∫ t in U, (1 + h t) ^ (-δ) ∂μ ≤
        (μ (U ∩ {t | h t ≤ √m})).toReal + (μ U).toReal * √m ^ (-δ) := by
      refine (integral_mono_of_nonneg (.of_forall hg0) (hint.add (integrable_const _))
        (.of_forall h3)).trans_eq ?_
      refine (integral_add hint (integrable_const _)).trans ?_
      rw [integral_indicator_const _ hS]
      simp [Measure.real, Measure.restrict_apply hS, inter_comm]
    have h5 : (μ (U ∩ {t | h t ≤ √m})).toReal ≤ C * (√m / m) ^ κ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hle _ (Real.sqrt_nonneg m) hm0)
    have h6 : √m / m = √m ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_eq_iff hm0.ne', eq_comm, inv_mul_eq_iff_eq_mul₀
        (Real.sqrt_pos.2 hm0).ne', Real.mul_self_sqrt hm]
    -- `√m^{-β} ≤ ((1 + m)/2)^{-η}` for `β ≥ 2η`
    have h7 : ∀ β, 2 * η ≤ β → √m ^ (-β) ≤ ((1 + m) / 2) ^ (-η) := fun β hβ => by
      calc √m ^ (-β) ≤ √m ^ (-(2 * η)) :=
            Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.2 hm1.le) (by linarith)
        _ = m ^ (-η) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h8 : (√m / m) ^ κ ≤ ((1 + m) / 2) ^ (-η) := by
      rw [h6, ← Real.rpow_mul (Real.sqrt_nonneg m), neg_one_mul]
      exact h7 κ (by linarith [min_le_left κ δ, show 2 * η = min κ δ by ring])
    have h9 := h7 δ (by linarith [min_le_right κ δ, show 2 * η = min κ δ by ring])
    calc _ ≤ C * ((1 + m) / 2) ^ (-η) + (μ U).toReal * ((1 + m) / 2) ^ (-η) := by
          refine h4.trans (add_le_add (h5.trans ?_) ?_) <;> gcongr
      _ = _ := by ring

/-- **BP Lemma B.1.1** (Astérisque 418, p. 281; printed without proof). For a compact subset `U` of
`F^×` and `δ > 0` there is `δ' > 0` with
`∫_U (1 + |tx - t⁻¹y|)^{-δ} dt ≪ (1 + |x|)^{-δ'} (1 + |y|)^{-δ'}` and
`∫_U (1 + |tx - y|)^{-δ} dt ≪ (1 + |x|)^{-δ'} (1 + |y|)^{-δ'}` for all `x, y ∈ F`.

`U` need not contain a neighbourhood of `1`. The measure is the additive Haar measure of `F`, which
on `U` is equivalent to that of `F^×`; `‖·‖` is a fixed positive power of `|·|`, which rescales
`δ` and `δ'`. The statement and the proof are the same over every local field. -/
theorem exists_integral_one_add_norm_rpow_le (μ : Measure F) [μ.IsAddHaarMeasure] {U : Set F}
    (hU : IsCompact U) (h0 : (0 : F) ∉ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C δ' : ℝ, 0 < C ∧ 0 < δ' ∧ ∀ x y : F,
      ∫ t in U, (1 + ‖t * x - t⁻¹ * y‖) ^ (-δ) ∂μ ≤ C * ((1 + ‖x‖) ^ (-δ') * (1 + ‖y‖) ^ (-δ')) ∧
      ∫ t in U, (1 + ‖t * x - y‖) ^ (-δ) ∂μ ≤ C * ((1 + ‖x‖) ^ (-δ') * (1 + ‖y‖) ^ (-δ')) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h₁⟩ := exists_measure_pow_mul_sub_le μ hU (.inl rfl)
  obtain ⟨C₂, κ₂, hC₂, hκ₂, h₂⟩ := exists_measure_pow_mul_sub_le μ hU (.inr rfl)
  obtain ⟨A, hA, hUA⟩ : ∃ A : ℝ, 0 < A ∧ ∀ t ∈ U, ‖t‖ ≤ A := by
    obtain ⟨A, h⟩ := hU.exists_bound_of_continuousOn (f := fun t : F => t) continuousOn_id
    exact ⟨max A 1, by positivity, fun t ht => (h t ht).trans (le_max_left _ _)⟩
  have hμ : μ U ≠ ⊤ := hU.measure_ne_top
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set K₁ := (C₁ + (μ U).toReal) * 2 ^ (min κ₁ δ / 2)
  set K₂ := (C₂ * A ^ κ₂ + (μ U).toReal) * 2 ^ (min κ₂ δ / 2)
  set η := min (min κ₁ δ / 2) (min κ₂ δ / 2)
  have hη : 0 < η := by positivity
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  -- from `m = max(‖x‖, ‖y‖)` to the product
  have hprod : ∀ (x y : F) (K β : ℝ), 0 < K → K ≤ K₁ + K₂ → η ≤ β →
      K * (1 + max ‖x‖ ‖y‖) ^ (-β) ≤
        (K₁ + K₂) * ((1 + ‖x‖) ^ (-(η / 2)) * (1 + ‖y‖) ^ (-(η / 2))) := by
    intro x y K β hK hKle hβ
    set m := max ‖x‖ ‖y‖
    have hx : ‖x‖ ≤ m := le_max_left _ _
    have hy : ‖y‖ ≤ m := le_max_right _ _
    have hm : 0 ≤ m := (norm_nonneg x).trans hx
    have h3 : (1 + m) ^ (-β) ≤ (1 + ‖x‖) ^ (-(η / 2)) * (1 + ‖y‖) ^ (-(η / 2)) := by
      calc (1 + m) ^ (-β) ≤ (1 + m) ^ (-(η / 2) + -(η / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (1 + m) ^ (-(η / 2)) * (1 + m) ^ (-(η / 2)) := Real.rpow_add (by linarith) _ _
        _ ≤ _ := mul_le_mul
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
            (by positivity) (by positivity)
    exact mul_le_mul hKle h3 (by positivity) (by positivity)
  refine ⟨K₁ + K₂, η / 2, by positivity, by positivity, fun x y => ⟨?_, ?_⟩⟩
  · -- on `U`, `‖tx - t⁻¹y‖ ≤ s` implies `‖t²x - y‖ ≤ As`
    refine (integral_one_add_rpow_le hμ (C := C₂ * A ^ κ₂) (by positivity) hκ₂ hδ
      (h := fun t => ‖t * x - t⁻¹ * y‖) (by fun_prop) (fun _ => norm_nonneg _)
      (m := max ‖x‖ ‖y‖) (by positivity) fun s hs hm => ?_).trans
      (hprod x y K₂ _ hK₂ (by linarith) (min_le_right _ _))
    have hsub : U ∩ {t | ‖t * x - t⁻¹ * y‖ ≤ s} ⊆ U ∩ {t | ‖t ^ 2 * x - y‖ ≤ A * s} := by
      rintro t ⟨htU, ht⟩
      have ht0 : t ≠ 0 := fun h => h0 (h ▸ htU)
      refine ⟨htU, ?_⟩
      rw [mem_ofPred_eq, show t ^ 2 * x - y = t * (t * x - t⁻¹ * y) by field_simp, norm_mul]
      exact mul_le_mul (hUA t htU) ht (norm_nonneg _) hA.le
    refine (measure_mono hsub).trans ((h₂ x y _ (by positivity) hm).trans_eq ?_)
    rw [mul_div_assoc, Real.mul_rpow hA.le (by positivity), mul_assoc]
  · exact (integral_one_add_rpow_le hμ hC₁ hκ₁ hδ (h := fun t => ‖t * x - y‖) (by fun_prop)
      (fun _ => norm_nonneg _) (m := max ‖x‖ ‖y‖) (by positivity)
      fun s hs hm => by simpa only [pow_one] using h₁ x y s hs hm).trans
      (hprod x y K₁ _ hK₁ (by linarith) (min_le_left _ _))

end GSpinGGP
