/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.Sanity.XiIntegral
import GSpinGGP.TraceFormula.XiIntegralFourier

/-!
# Sanity checks for Thesis Lemma 9.1.4(ii)

* `torusModulus_ne_one`: for `r ≥ 1` the character `t ↦ δ_P(a(t))` is not trivial, so the weight in
  `φ'(t) = |t|⁻¹ δ_P(a(t)) φ(t)` is not `|t|⁻¹`.
* `exists_xiIntegral_torusAd_ne_zero`: for every GGP datum, every `χ` and every `t ∈ F^×` there are
  `f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)` and `φ ∈ C_c^∞(F^×)` supported near `t` with
  `𝒫_{H,ξ}(Ad_a(φ) f) ≠ 0`, so the identity of the lemma is not `0 = 0`.
* `exists_xiIntegral_torusAd_ne`: for `r ≥ 1` the identity is false without the factor `δ_P(a(t))`.
-/

open MeasureTheory MeasureTheory.Measure Topology

noncomputable section

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- For `r ≥ 1`, `δ_P(a(t)) ≠ 1` for `0 < |t| < 1`. -/
theorem torusModulus_ne_one (hr : 0 < d.r) {t : Fˣ} (ht : absF (t : F) < 1) :
    d.torusModulus t ≠ 1 := fun h => by
  have h1 := d.torusModulus_eq_prod t
  rw [h, NNReal.coe_one, Finset.prod_pow_eq_pow_sum] at h1
  refine (pow_lt_one₀ (absF_nonneg _) ht fun h0 => ?_).ne' h1
  have := Finset.sum_eq_zero_iff.1 h0 ⟨0, hr⟩ (Finset.mem_univ _)
  simp at this

variable (ψ : NontrivialAddChar F) (χ : CentralCharOn d) [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure]

/-- For every datum, `χ` and `t ∈ F^×` there are `f ∈ 𝒞^w` and `φ ∈ C_c^∞(F^×)`, with `δ_P ∘ a`
constant on the support of `φ`, such that `𝒫_{H,ξ}(Ad_a(φ) f) ≠ 0`. -/
theorem exists_xiIntegral_torusAd_ne_zero (IW : d.IwasawaDatum) (t : Fˣ) :
    ∃ f ∈ d.WeakSchwartzChi χ IW, ∃ φ : Fˣ → ℂ, IsTestFn φ ∧
      (∀ s, φ s ≠ 0 → d.torusModulus s = d.torusModulus t) ∧
        d.xiIntegral χ ψ IW (d.torusAd μ φ f) ≠ 0 := by
  classical
  obtain ⟨f₀, hf₀, hne⟩ := exists_xiIntegral_ne_zero ψ χ IW
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, -⟩ := mem_weakSchwartzChi_iff.1 hf₀
  have : CompleteSpace F := FiniteDimensional.completeSpace F F
  have hO := Units.isOpenEmbedding_val (R := F)
  have : LocallyCompactSpace Fˣ := hO.locallyCompactSpace
  have : T2Space Fˣ := hO.isEmbedding.t2Space
  have : TotallyDisconnectedSpace Fˣ := hO.isEmbedding.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have := isHaarMeasure_mulHaarF μ
  -- a compact open subgroup `U` of `F^×` with `a(U) ⊆ K'`
  obtain ⟨U, hUo, hUc, hU⟩ := exists_compactOpenSubgroup_subset (d.torusScaling ⁻¹' K')
    ((hK'o.preimage d.continuous_torusScaling).mem_nhds (by simp [K'.one_mem]))
  have hδ : ∀ u ∈ U, d.torusModulus u = 1 := fun u hu => by
    have : LocallyCompactSpace ↥d.flagParabolic := (d.isClosed_whittB _ _).locallyCompactSpace
    exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := U.map
      (d.torusScaling.codRestrict _ d.torusScaling_mem_flagParabolic))
      (hUc.image (d.continuous_torusScaling.subtype_mk _)) ⟨u, hu, rfl⟩
  -- `φ` is the indicator function of `t U` and `Ad_{a(t)} f = f₀`
  let V : Set Fˣ := (fun s => t⁻¹ * s) ⁻¹' (U : Set Fˣ)
  have hVo : IsOpen V := hUo.preimage (continuous_const.mul continuous_id)
  have hVc : IsCompact V := (Homeomorph.mulLeft t⁻¹).isCompact_preimage.2 hUc
  let φ : Fˣ → ℂ := V.indicator 1
  have hφ : IsTestFn φ := by
    refine ⟨isLocallyConstant_of_mul_right_invariant hUo fun s u hu => ?_,
      HasCompactSupport.intro hVc fun s hs => Set.indicator_of_notMem hs _⟩
    have : s * u ∈ V ↔ s ∈ V := by
      simp only [V, Set.mem_preimage, SetLike.mem_coe, ← mul_assoc]
      exact U.mul_mem_cancel_right hu
    by_cases hs : s ∈ V
    · simp [φ, hs, this.2 hs]
    · simp [φ, hs, mt this.1 hs]
  let f : ↥d.G → ℂ := fun g => f₀ ((d.torusScaling t⁻¹)⁻¹ * g * d.torusScaling t⁻¹)
  refine ⟨f, translate_mem_weakSchwartzChi hf₀ _ _, φ, hφ, fun s hs => ?_, ?_⟩
  · have hs' : s ∈ V := Set.mem_of_indicator_ne_zero hs
    rw [← mul_inv_cancel_left t s, map_mul, hδ _ hs', mul_one]
  · have h : d.torusAd μ φ f = ((mulHaarF μ).real V : ℂ) • f₀ := by
      funext g
      have h1 : ∀ s, φ s * f ((d.torusScaling s)⁻¹ * g * d.torusScaling s) =
          V.indicator (fun _ => f₀ g) s := fun s => by
        by_cases hs : s ∈ V
        · rw [Set.indicator_of_mem hs, show φ s = 1 from Set.indicator_of_mem hs _, one_mul]
          have hk : d.torusScaling (t⁻¹ * s) ∈ K' := hU hs
          rw [← isBiInvariant_iff_mul_mul.1 hK' _ (K'.inv_mem hk) _ hk g]
          refine congrArg f₀ ?_
          rw [mul_comm t⁻¹ s, map_mul]
          group
        · rw [Set.indicator_of_notMem hs, show φ s = 0 from Set.indicator_of_notMem hs _, zero_mul]
      rw [torusAd, integral_congr_ae (Filter.Eventually.of_forall h1),
        integral_indicator_const _ hVo.measurableSet, Complex.real_smul]
      rfl
    rw [h, d.xiIntegral_smul]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos ?_ hVc.measure_ne_top).ne') hne
    exact (hVo.measure_pos _ ⟨t, by simp [V, U.one_mem]⟩).ne'

/-- For `r ≥ 1` Thesis Lemma 9.1.4(ii) fails if `φ'(t) = |t|⁻¹ δ_P(a(t)) φ(t)` is replaced by
`|t|⁻¹ φ(t)`. -/
theorem exists_xiIntegral_torusAd_ne (IW : d.IwasawaDatum) (hr : 0 < d.r) :
    ∃ f ∈ d.WeakSchwartzChi χ IW, ∃ φ : Fˣ → ℂ, IsTestFn φ ∧
      d.xiIntegral χ ψ IW (d.torusAd μ φ f) ≠ ∫ q : d.HmodAGH, f (Quotient.out q : ↥d.H) *
        fourierWRT μ (LinearMap.mul F F) ψ
          (Function.extend Units.val (fun t : Fˣ => ((absF (t : F))⁻¹ : ℂ) * φ t) 0)
          (d.lam (Quotient.out q)) ∂haar := by
  obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt_one F
  let t : Fˣ := Units.mk0 x (norm_pos_iff.1 hx0)
  have ht := torusModulus_ne_one hr (t := t) (absF_lt_one_of_norm_lt_one hx)
  obtain ⟨f, hf, φ, hφ, hφt, hne⟩ := exists_xiIntegral_torusAd_ne_zero ψ χ μ IW t
  refine ⟨f, hf, φ, hφ, fun h => hne ?_⟩
  set w : F → ℂ := Function.extend Units.val (fun t : Fˣ => ((absF (t : F))⁻¹ : ℂ) * φ t) 0
    with hw
  -- `φ' = δ_P(a(t)) w`, as `δ_P ∘ a` is constant on the support of `φ`
  have h1 : d.torusWeight φ = fun x => (d.torusModulus t : ℂ) * w x := by
    funext x
    by_cases hx : ∃ s : Fˣ, (s : F) = x
    · obtain ⟨s, rfl⟩ := hx
      rw [torusWeight_coe, hw, Units.val_injective.extend_apply]
      by_cases hs : φ s = 0
      · simp [hs]
      · rw [hφt s hs]; push_cast; ring
    · rw [torusWeight, hw, Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]
      exact (mul_zero _).symm
  have h2 := xiIntegral_torusAd ψ μ hf hφ
  simp_rw [h1, fourierWRT, mul_assoc, integral_const_mul, mul_left_comm _ (d.torusModulus t : ℂ),
    integral_const_mul] at h2
  simp_rw [fourierWRT] at h
  rw [← h] at h2
  have h3 : ((d.torusModulus t : ℂ) - 1) * d.xiIntegral χ ψ IW (d.torusAd μ φ f) = 0 := by
    rw [sub_mul, one_mul, ← h2, sub_self]
  refine (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun h4 => ht ?_)
  exact NNReal.coe_injective (Complex.ofReal_injective h4)

end GSpinGGP.Sanity
