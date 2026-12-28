/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The modular character of a matrix group has polynomial growth

`exists_modularCharacter_le_rpow`: let `R` be a finite-dimensional normed algebra over a local
field and `P` a locally compact group with a homomorphism `φ : P → R^×` inducing its topology. Then
`Δ_P(p) ≤ C (‖φ(p)‖ ‖φ(p)⁻¹‖)^α`.

**Proof.** Let `E_s = {x ∈ P : ‖φ(x) - 1‖ ≤ s}`, `D = ‖φ(p)‖ ‖φ(p)⁻¹‖`, `ε` with `E_ε` relatively
compact. Then `p E_{ε/D} p⁻¹ ⊆ E_ε`, so that `Δ_P(p) μ(E_{ε/D}) ≤ μ(E_ε)`. The unit ball of `R` is
covered by `M^k` translates of its multiple by `t^k` (`exists_cover_smul_pow`), so `E_ε` is covered
by `M^k` left translates of `E_{ε/D}` for `‖t‖^k` of the order of `1/D`, and `Δ_P(p) ≤ M^k`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ENNReal Pointwise

namespace GSpinGGP

/-- The unit ball of a finite-dimensional space is covered by `M^k` translates of its multiple by
`t^k`. -/
private theorem exists_cover_smul_pow {F : Type*} [NontriviallyNormedField F] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace F E]
    [ProperSpace E] {t : F} (ht : t ≠ 0) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ k : ℕ, ∃ Y : Finset E, Y.card ≤ M ^ k ∧
      closedBall (0 : E) 1 ⊆ ⋃ y ∈ Y, closedBall y (‖t‖ ^ k) := by
  classical
  obtain ⟨Z, -, hZ⟩ := (isCompact_closedBall (0 : E) 1).elim_nhds_subcover
    (fun y => closedBall y ‖t‖) fun y _ => closedBall_mem_nhds y (norm_pos_iff.2 ht)
  refine ⟨max 2 Z.card, le_max_left _ _, fun k => ?_⟩
  induction k with
  | zero => exact ⟨{0}, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Y, hY, hcov⟩ := ih
    refine ⟨Finset.image₂ (fun y z => y + t ^ k • z) Y Z, ?_, fun x hx => ?_⟩
    · refine (Finset.card_image₂_le _ _ _).trans ?_
      rw [pow_succ]
      exact Nat.mul_le_mul hY (le_max_right _ _)
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
      have htk : t ^ k ≠ 0 := pow_ne_zero k ht
      have h1 : (t ^ k)⁻¹ • (x - y) ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_pow, inv_mul_le_one₀ (by positivity)]
        rwa [mem_closedBall, dist_eq_norm] at hxy
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hZ h1)
      refine mem_iUnion₂.2 ⟨_, Finset.mem_image₂_of_mem hy hz, ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hxz ⊢
      rw [show x - (y + t ^ k • z) = t ^ k • ((t ^ k)⁻¹ • (x - y) - z) by
        rw [smul_sub, smul_inv_smul₀ htk]; abel, norm_smul, norm_pow, pow_succ]
      gcongr

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]

/-- **Polynomial growth of the modular character** of a group of invertible matrices:
`Δ_P(p) ≤ C D^α` as soon as `‖φ(p)‖ ‖φ(p)⁻¹‖ ≤ D` and `1 ≤ D`. -/
theorem exists_modularCharacter_le_rpow (F : Type*) [NontriviallyNormedField F] {R : Type*}
    [NormedRing R] [NormedAlgebra F R] [ProperSpace R] {φ : P →* Rˣ} (hφ : IsInducing φ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (p : P) (D : ℝ), 1 ≤ D →
      ‖((φ p : Rˣ) : R)‖ * ‖(((φ p)⁻¹ : Rˣ) : R)‖ ≤ D →
      (modularCharacter p : ℝ) ≤ C * D ^ α := by
  borelize P
  set μ : Measure P := haar
  set E : ℝ → Set P := fun s => {x | ‖((φ x : Rˣ) : R) - 1‖ ≤ s}
  have hf : IsInducing fun x : P => ((φ x : Rˣ) : R) := Units.isOpenEmbedding_val.isInducing.comp hφ
  -- `E_ε` lies in a compact set `K`, on which `‖φ(x)⁻¹‖ ≤ B`
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : P)
  obtain ⟨ε, hε, hε1, hEK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ E ε ⊆ K := by
    rw [hf.nhds_eq_comap, map_one, Units.val_one,
      (nhds_basis_closedBall.comap _).mem_iff] at hK1
    obtain ⟨ε, hε, h⟩ := hK1
    exact ⟨min ε 1, by positivity, min_le_right _ _, fun x hx =>
      h (mem_closedBall_iff_norm.2 (hx.trans (min_le_left _ _)))⟩
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ‖(((φ x)⁻¹ : Rˣ) : R)‖ ≤ B := by
    obtain ⟨B, h⟩ := hK.exists_bound_of_continuousOn (f := fun x => (((φ x)⁻¹ : Rˣ) : R))
      (Units.continuous_val.comp hφ.continuous.inv).continuousOn
    exact ⟨max B 1, le_max_right _ _, fun x hx => (h x hx).trans (le_max_left _ _)⟩
  have hE0 : ∀ s, 0 < s → μ (E s) ≠ 0 := fun s hs => (measure_pos_of_mem_nhds μ <| by
    rw [hf.nhds_eq_comap, map_one, Units.val_one]
    exact ⟨closedBall 1 s, closedBall_mem_nhds _ hs, fun x hx => mem_closedBall_iff_norm.1 hx⟩).ne'
  obtain ⟨t, ht0, ht1⟩ := NormedField.exists_norm_lt_one F
  obtain ⟨M, hM2, hcov⟩ := exists_cover_smul_pow (E := R) (norm_pos_iff.1 ht0)
  have hl : 0 < -Real.log ‖t‖ := neg_pos.2 (Real.log_neg ht0 ht1)
  have hM1 : (1 : ℝ) < M := by exact_mod_cast hM2
  set α := Real.log M / -Real.log ‖t‖
  have hα : 0 < α := div_pos (Real.log_pos hM1) hl
  have hMt : (M : ℝ) = ‖t‖ ^ (-α) := by
    rw [Real.rpow_def_of_pos ht0, mul_neg, ← neg_mul, mul_div_cancel₀ _ hl.ne',
      Real.exp_log (by linarith)]
  refine ⟨(2 * B / (ε * ‖t‖)) ^ α, α, by positivity, hα, fun p D hD hpD => ?_⟩
  -- the scale `‖t‖^k` with `‖t‖ c ≤ ‖t‖^k ≤ c`, `c = ε / (2BD)`
  set c := ε / (2 * B * D)
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hc hc1 ht0 ht1
  -- `μ(E_ε) ≤ M^k μ(E_{ε/D})`
  obtain ⟨Y, hY, hYcov⟩ := hcov (n + 1)
  have h1 : μ (E ε) ≤ (M : ℝ≥0∞) ^ (n + 1) * μ (E (ε / D)) := by
    have hsub : E ε ⊆ ⋃ y ∈ Y,
        {x | x ∈ E ε ∧ ((φ x : Rˣ) : R) - 1 ∈ closedBall y (‖t‖ ^ (n + 1))} :=
      fun x hx => by
        obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hYcov (mem_closedBall_zero_iff.2 (hx.out.trans hε1)))
        exact mem_iUnion₂.2 ⟨y, hy, hx, h⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (μ (E (ε / D))) fun y _ => ?_).trans ?_))
    · rcases Set.eq_empty_or_nonempty
        {x | x ∈ E ε ∧ ((φ x : Rˣ) : R) - 1 ∈ closedBall y (‖t‖ ^ (n + 1))} with h | ⟨x₀, hx₀, hx₀y⟩
      · rw [h]; simp
      rw [← measure_preimage_mul μ x₀⁻¹ (E (ε / D))]
      refine measure_mono fun x ⟨_, hxy⟩ => ?_
      have h2 : ‖((φ x : Rˣ) : R) - (φ x₀ : Rˣ)‖ ≤ 2 * ‖t‖ ^ (n + 1) := by
        have := dist_triangle_right (((φ x : Rˣ) : R) - 1) (((φ x₀ : Rˣ) : R) - 1) y
        rw [dist_eq_norm, sub_sub_sub_cancel_right] at this
        linarith [mem_closedBall.1 hxy, mem_closedBall.1 hx₀y]
      have h3 : ((φ (x₀⁻¹ * x) : Rˣ) : R) - 1 =
          (((φ x₀)⁻¹ : Rˣ) : R) * (((φ x : Rˣ) : R) - (φ x₀ : Rˣ)) := by
        rw [map_mul, map_inv, Units.val_mul, mul_sub, Units.inv_mul]
      change ‖((φ (x₀⁻¹ * x) : Rˣ) : R) - 1‖ ≤ ε / D
      rw [h3]
      calc _ ≤ B * (2 * ‖t‖ ^ (n + 1)) := (norm_mul_le _ _).trans
            (mul_le_mul (hB x₀ (hEK hx₀)) h2 (norm_nonneg _) (by linarith))
        _ ≤ B * (2 * c) := by gcongr
        _ = ε / D := by simp only [c]; field_simp
    · rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast hY
  -- `Δ(p) μ(E_{ε/D}) ≤ μ(E_ε)`
  have hEm : ∀ s, MeasurableSet (E s) := fun s =>
    (isClosed_le ((hf.continuous.sub continuous_const).norm) continuous_const).measurableSet
  have h2 : (modularCharacter p : ℝ≥0∞) * μ (E (ε / D)) ≤ μ (E ε) := by
    have h3 : (modularCharacter p : ℝ≥0∞) * μ (E (ε / D)) = μ ((· * p) ⁻¹' E (ε / D)) := by
      rw [← map_apply (measurable_mul_const p) (hEm _),
        map_right_mul_eq_modularCharacter_smul_of_regular]
      rfl
    rw [h3, ← measure_preimage_mul μ p⁻¹]
    refine measure_mono fun x hx => ?_
    have h4 : ((φ x : Rˣ) : R) - 1 = ((φ p : Rˣ) : R) *
        (((φ (p⁻¹ * x * p) : Rˣ) : R) - 1) * (((φ p)⁻¹ : Rˣ) : R) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv, ← Units.val_mul, ← Units.val_mul,
        ← map_inv, ← map_mul, ← map_mul]
      congr 4; group
    change ‖((φ x : Rˣ) : R) - 1‖ ≤ ε
    rw [h4]
    calc _ ≤ ‖((φ p : Rˣ) : R)‖ * (ε / D) * ‖(((φ p)⁻¹ : Rˣ) : R)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _))
      _ = ‖((φ p : Rˣ) : R)‖ * ‖(((φ p)⁻¹ : Rˣ) : R)‖ * (ε / D) := by ring
      _ ≤ D * (ε / D) := by gcongr
      _ = ε := by field_simp
  -- conclusion
  have hfin : μ (E (ε / D)) ≠ ⊤ :=
    ((measure_mono fun x hx => hEK (hx.out.trans (div_le_self hε.le hD))).trans_lt
      hK.measure_lt_top).ne
  have h5 : (modularCharacter p : ℝ≥0∞) ≤ (M : ℝ≥0∞) ^ (n + 1) :=
    (ENNReal.mul_le_mul_iff_left (hE0 _ (by positivity)) hfin).1 (h2.trans h1)
  have h6 : (modularCharacter p : ℝ) ≤ (M : ℝ) ^ (n + 1) := by exact_mod_cast h5
  refine h6.trans ?_
  have h7 : ‖t‖ * c ≤ ‖t‖ ^ (n + 1) := by rw [pow_succ']; gcongr
  calc (M : ℝ) ^ (n + 1) = (‖t‖ ^ (n + 1)) ^ (-α) := by
        rw [hMt, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
          ← Real.rpow_mul ht0.le, mul_comm]
    _ ≤ (‖t‖ * c) ^ (-α) := Real.rpow_le_rpow_of_nonpos (by positivity) h7 (by linarith)
    _ = (2 * B / (ε * ‖t‖) * D) ^ α := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        congr 1; simp only [c]; field_simp
    _ = _ := Real.mul_rpow (by positivity) (by positivity)

end GSpinGGP
