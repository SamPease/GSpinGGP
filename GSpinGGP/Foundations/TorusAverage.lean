/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HaarBall
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Averaging over a one-dimensional torus

`lintegral_lt_top_of_torus`: let `t ∈ F^×` act on a group `N` by automorphisms `c_t`, and let
`x, y : N → F` have weights `t`, `t⁻¹`.  For every `δ > 0` there is `δ' > 0` such that, if `Θ ≥ 0` on
`N` changes by bounded factors under `c_t` for `t` in a compact set and
`∫_N Θ (1 + |x|)^{-δ'} < ∞`, then `∫_N Θ (1 + |x + y|)^{-δ} < ∞`: average over `t` and apply
`exists_integral_one_add_norm_rpow_le` (BP Lemma B.1.1).  This is an argument of BP, Astérisque 418,
proof of Lemma 6.5.1(iii), pp. 141–143, for every local field.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

namespace GSpinGGP

variable {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  [MeasurableSpace N] [BorelSpace N]

/-- For a continuous family of automorphisms `c_t` and `t` in a compact set `U`,
`∫ f ≤ C ∫ f ∘ c_t`. -/
theorem exists_lintegral_le_comp_of_isCompact {T : Type*} [TopologicalSpace T]
    (μ : Measure N) [μ.IsHaarMeasure] [μ.Regular] (c : T → N ≃ₜ* N)
    (hc : Continuous fun p : T × N => c p.1 p.2)
    {U : Set T} (hU : IsCompact U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ U, ∀ f : N → ℝ≥0∞, Measurable f →
      ∫⁻ n, f n ∂μ ≤ C * ∫⁻ n, f (c t n) ∂μ := by
  obtain ⟨B, hB, hB1⟩ := exists_compact_mem_nhds (1 : N)
  have hB0 : μ B ≠ 0 := (measure_pos_of_mem_nhds μ hB1).ne'
  have hS : IsCompact ((fun p : T × N => c p.1 p.2) '' U ×ˢ B) := (hU.prod hB).image hc
  refine ⟨μ ((fun p : T × N => c p.1 p.2) '' U ×ˢ B) / μ B,
    ENNReal.div_ne_top hS.measure_ne_top hB0, fun t ht f hf => ?_⟩
  -- `μ = κ (c_t)_* μ`
  have hm : Measurable (c t) := (c t).continuous.measurable
  have := (c t).isHaarMeasure_map μ
  have : (μ.map (c t)).Regular := Regular.map (c t).toHomeomorph
  have hκ : μ = haarScalarFactor μ (μ.map (c t)) • μ.map (c t) :=
    isMulLeftInvariant_eq_smul_of_regular _ _
  set κ := haarScalarFactor μ (μ.map (c t))
  have h1 : (κ : ℝ≥0∞) * μ B ≤ μ ((fun p : T × N => c p.1 p.2) '' U ×ˢ B) := by
    have h2 : μ (c t '' B) = κ * μ B := by
      conv_lhs => rw [hκ]
      have h3 : μ.map (c t) (c t '' B) = μ (c t ⁻¹' (c t '' B)) :=
        (c t).toHomeomorph.toMeasurableEquiv.map_apply _
      rw [Set.preimage_image_eq _ (c t).injective] at h3
      rw [← h3]; rfl
    rw [← h2]
    exact measure_mono (Set.image_subset_iff.2 fun b hb => ⟨(t, b), ⟨ht, hb⟩, rfl⟩)
  calc ∫⁻ n, f n ∂μ = κ * ∫⁻ n, f (c t n) ∂μ := by
        conv_lhs => rw [hκ]
        rw [lintegral_smul_measure, lintegral_map hf hm]; rfl
    _ ≤ _ := by gcongr; exact (ENNReal.le_div_iff_mul_le (.inl hB0) (.inl hB.measure_ne_top)).2 h1

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]

/-- **Averaging over a torus**: see the file header. -/
theorem lintegral_lt_top_of_torus [SecondCountableTopology N] (μ : Measure N) [μ.IsHaarMeasure]
    (c : Fˣ → N ≃ₜ* N) (hc : Continuous fun p : Fˣ × N => c p.1 p.2) {x y : N → F}
    (hx : Continuous x) (hy : Continuous y) (hcx : ∀ t n, x (c t n) = t * x n)
    (hcy : ∀ t n, y (c t n) = (t : F)⁻¹ * y n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ Θ : N → ℝ≥0∞, Measurable Θ →
      (∀ U : Set Fˣ, IsCompact U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ U, ∀ n, Θ (c t n) ≤ C * Θ n) →
      ∫⁻ n, Θ n * ENNReal.ofReal ((1 + ‖x n‖) ^ (-δ')) ∂μ < ⊤ →
        ∫⁻ n, Θ n * ENNReal.ofReal ((1 + ‖x n + y n‖) ^ (-δ)) ∂μ < ⊤ := by
  borelize F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology F := secondCountable_of_proper
  let ν : Measure F := addHaar
  -- a compact neighbourhood `U` of `1` in `F^×`
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : Fˣ)
  set U' : Set F := Units.val '' U
  have hU' : IsCompact U' := hU.image Units.continuous_val
  have hU0 : (0 : F) ∉ U' := by rintro ⟨u, -, hu⟩; exact u.ne_zero hu
  have hνU : ν U' ≠ 0 := (measure_pos_of_mem_nhds ν
    (Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds hU1)).ne'
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_le_comp_of_isCompact μ c hc hU
  obtain ⟨C₃, δ', hC₃, hδ', h₃⟩ := exists_integral_one_add_norm_rpow_le ν hU' hU0 hδ
  refine ⟨δ', hδ', fun Θ hΘ hcΘ hfin => ?_⟩
  obtain ⟨C₂, hC₂, h₂⟩ := hcΘ U hU
  let g : F → ℝ≥0∞ := fun z => ENNReal.ofReal ((1 + ‖z‖) ^ (-δ))
  have hg : Measurable g := by
    have : Continuous fun z : F => (1 + ‖z‖) ^ (-δ) :=
      (continuous_const.add continuous_norm).rpow_const fun a =>
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg a)))
    exact this.measurable.ennreal_ofReal
  -- the bound for each `t`
  have hstep : ∀ t ∈ U', ∫⁻ n, Θ n * g (x n + y n) ∂μ ≤
      C₁ * C₂ * ∫⁻ n, Θ n * g (t * x n - t⁻¹ * -y n) ∂μ := by
    rintro _ ⟨t, ht, rfl⟩
    refine (h₁ t ht _ (hΘ.mul (hg.comp (hx.add hy).measurable))).trans ?_
    rw [mul_assoc, ← lintegral_const_mul' _ _ hC₂]
    gcongr with n
    change Θ (c t n) * g (x (c t n) + y (c t n)) ≤ _
    rw [hcx, hcy, mul_neg, sub_neg_eq_add, ← mul_assoc]
    gcongr
    exact h₂ t ht n
  -- integrate over `t`
  have hmeas : AEMeasurable (Function.uncurry fun (t : F) (n : N) =>
      Θ n * g (t * x n - t⁻¹ * -y n)) ((ν.restrict U').prod μ) := by
    have hm : Measurable fun p : F × N => p.1 * x p.2 - p.1⁻¹ * -y p.2 :=
      (measurable_fst.mul (hx.measurable.comp measurable_snd)).sub
        (measurable_fst.inv.mul (hy.measurable.comp measurable_snd).neg)
    exact ((hΘ.comp measurable_snd).mul (hg.comp hm)).aemeasurable
  have hinner : ∀ n, ∫⁻ t in U', g (t * x n - t⁻¹ * -y n) ∂ν ≤
      ENNReal.ofReal C₃ * ENNReal.ofReal ((1 + ‖x n‖) ^ (-δ')) := fun n => by
    have hco : ContinuousOn (fun t : F => (1 + ‖t * x n - t⁻¹ * -y n‖) ^ (-δ)) U' := by
      refine ContinuousOn.rpow_const ?_ fun t _ => Or.inl (by positivity)
      exact continuousOn_const.add (((continuousOn_id.mul continuousOn_const).sub
        ((continuousOn_id.inv₀ fun t ht h0 => hU0 (h0 ▸ ht)).mul continuousOn_const)).norm)
    rw [← ofReal_integral_eq_lintegral_ofReal (hco.integrableOn_compact hU')
      (.of_forall fun t => by positivity), ← ENNReal.ofReal_mul hC₃.le]
    refine ENNReal.ofReal_le_ofReal ((h₃ (x n) (-y n)).1.trans ?_)
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ?_) hC₃.le
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (-y n)]) (by linarith)
  have key : (∫⁻ n, Θ n * g (x n + y n) ∂μ) * ν U' ≤
      C₁ * C₂ * (ENNReal.ofReal C₃ * ∫⁻ n, Θ n * ENNReal.ofReal ((1 + ‖x n‖) ^ (-δ')) ∂μ) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hU'.measurableSet hstep).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC₁ hC₂)]
    gcongr
    rw [lintegral_lintegral_swap hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun n => ?_
    have hmn : Measurable fun t : F => g (t * x n - t⁻¹ * -y n) :=
      hg.comp ((measurable_id.mul_const _).sub (measurable_id.inv.mul_const _))
    rw [lintegral_const_mul _ hmn, mul_left_comm]
    gcongr
    exact hinner n
  exact ENNReal.lt_top_of_mul_ne_top_left (key.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hC₁.lt_top hC₂.lt_top)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))).ne hνU

end GSpinGGP
