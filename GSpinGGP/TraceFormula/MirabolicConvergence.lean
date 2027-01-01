/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.WhittakerIntegrability
import GSpinGGP.TraceFormula.KernelBound
import GSpinGGP.TraceFormula.MirabolicLift
import GSpinGGP.TraceFormula.TemperedAsymptotics

/-!
# Convergence of the Whittaker expansion over the mirabolic group

Notation of `GSpinGGP.TraceFormula.MirabolicLift`; `μ` is a tempered representation of `GL_{r+1}`
and `W_w` are its Whittaker functions.

* `GGPData.exists_xiHG_mul_mirabWeight_diagonal_le`, `GGPData.exists_le_xiHG_mirabLift_diagonal`:
  `c δ_B(a)^{1/2} ≤ Ξ^{H̃\G̃}(a) δ(a)^{-1/2} ≤ C δ_B(a)^{1/2}` on the diagonal torus of `GL_r`.
* `GGPData.lintegral_whittakerFn_mul_xiHG_lt_top`:
  `∫_{N_r\GL_r} |W_w(γ)| Ξ^{H̃\G̃}(γ) σ(γ)^N δ(γ)^{-1/2} dγ < ∞`.
* `GGPData.whittakerExpansion` is `𝒫¹_{w,w'}(f)`, the integral of
  `W_w(γ) conj W_{w'}(γ') 𝒫_{H̃,ξ̃}(f(γ⁻¹ · γ')) δ(γγ')^{-1/2}` over `(N_r\GL_r)²`, and
  `GGPData.exists_whittakerExpansion_bound` is an integrable majorant on `𝒞^w`.
* `GGPData.exists_lintegral_translate_le`: the bound
  `∫_{H/A_{G,H}} |f(x⁻¹ h y)| dh ≤ C Ξ(x) σ(x)^N Ξ(y) σ(y)^N` for `f` of compact support
  modulo `A_G`.

These are Beuzart-Plessis, Astérisque 418, (7.4.17) and the convergence of `𝒫¹`, pp. 176-180, for
non-archimedean `F`.  Over `ℝ` his Lemma B.2.1 replaces Waldspurger's Lemme 3.7(i).
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F]

section Ultrametric

variable [LocalField F] [IsUltrametricDist F] (d : GGPData F)

/-! ## 1. `Ξ^{H̃\G̃} δ^{-1/2}` on `GL_r` -/

/-- **`Ξ^{H̃\G̃}(a) δ(a)^{-1/2} ≤ C δ_B(a)^{1/2}`** on the diagonal torus of `GL_r`. -/
theorem exists_xiHG_mul_mirabWeight_diagonal_le {C₀ : Set ↥d.G} (hC₀' : (interior C₀).Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin d.r → Fˣ,
      d.xiHG C₀ (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a))) *
        d.mirabWeight (GeneralLinearGroup.diagonal a) ≤ C * √(diagModulus a) := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨IW₀⟩ := d.base.exists_iwasawaDatum
  obtain ⟨c, hc, h⟩ := prop_8_4_1_ii_a_upper hb hf h0 C₀ hC₀' IW₀
  have hX : 0 ≤ IW₀.xiHC 1 := IW₀.toIwasawaDecomp.xi_nonneg 1
  refine ⟨c * IW₀.xiHC 1, by positivity, fun a => ?_⟩
  have ht := d.Pbar_mirabLift_diagonal_snd a
  have hM := mem_flagLeviZ_of_torusZ ht
  have h1 := h _ (d.mirabLift_diagonal_mem_cone hb hf a) ⟨_, hM⟩ 1 _
    (d.Pbar_mirabLift_fst _) ht (by rw [map_one, mul_one])
  have hp : 0 < ∏ i, absF (a i : F) ^ (d.m + d.r) :=
    Finset.prod_pos fun i _ => pow_pos (absF_pos (a i).ne_zero) _
  rw [d.modularCharacter_mirabLift_diagonal a hM, Real.sqrt_mul (diagModulus_pos a).le] at h1
  refine (mul_le_mul_of_nonneg_right h1 (d.mirabWeight_pos _).le).trans_eq ?_
  rw [d.mirabWeight_diagonal a]
  field_simp

/-- **`Ξ^{H̃\G̃}(ak) σ(ak)^N δ(ak)^{-1/2} ≤ C δ_B(a)^{1/2} (1 + ∑ |log |a_i||)^M`** for `a`
diagonal and `k ∈ GL_r(𝒪)`. -/
theorem exists_xiHG_mirabLift_le {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : Fin d.r → Fˣ, ∀ k ∈ integralGL F d.r,
      d.xiHG C₀ (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a * k))) *
        d.logNormHG (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a * k))) ^ N *
        d.mirabWeight (GeneralLinearGroup.diagonal a * k) ≤
      C * √(diagModulus a) * diagLogNorm a ^ M := by
  have hK := isCompact_integralGL F d.r
  have hK' := hK.image d.continuous_mirabLift
  obtain ⟨c₁, hc₁, h₁⟩ := d.prop_8_4_1_i_a C₀ hC₀ hC₀' hK'
  obtain ⟨c₂, hc₂, h₂⟩ := d.exists_xiHG_mul_mirabWeight_diagonal_le hC₀'
  obtain ⟨c₃, hc₃, h₃⟩ := d.exists_logNormHG_mul_le_add hK'
  obtain ⟨c₄, hc₄, h₄⟩ := d.exists_logNormHG_mirabLift_diagonal_le
  obtain ⟨c₅, h₅⟩ := hK.bddAbove_image d.continuous_mirabWeight.continuousOn
  have hc₅ : 0 ≤ c₅ := (d.mirabWeight_pos 1).le.trans (h₅ ⟨1, one_mem _, rfl⟩)
  refine ⟨N, c₁ * c₂ * (c₄ + c₃) ^ N * c₅, by positivity, fun a k hk => ?_⟩
  set t := GeneralLinearGroup.diagonal a
  have hkK : d.mirabLift k ∈ d.mirabLift '' (integralGL F d.r : Set (GL (Fin d.r) F)) :=
    ⟨k, hk, rfl⟩
  have hD := (d.mirabWeight_pos t).le
  have hL := one_le_diagLogNorm a
  have hδ := (diagModulus_pos a).le
  have e₁ := h₂ a
  have e₂ : d.logNormHG (d.mkHG (d.mirabLift t * d.mirabLift k)) ≤ (c₄ + c₃) * diagLogNorm a := by
    have := (h₃ (d.mirabLift t) _ hkK).1
    nlinarith [h₄ a]
  have e₃ := zero_le_one.trans (d.one_le_logNormHG (d.mkHG (d.mirabLift t * d.mirabLift k)))
  have e₄ : d.mirabWeight k ≤ c₅ := h₅ ⟨k, hk, rfl⟩
  have e₅ := (d.mirabWeight_pos k).le
  have e₆ := d.xiHG_nonneg C₀ (d.mkHG (d.mirabLift t))
  rw [map_mul, mirabWeight_mul]
  calc _ ≤ (c₁ * d.xiHG C₀ (d.mkHG (d.mirabLift t))) * ((c₄ + c₃) * diagLogNorm a) ^ N *
        (d.mirabWeight t * c₅) := by
        gcongr
        exact (h₁ _ _ hkK).1
    _ = c₁ * (d.xiHG C₀ (d.mkHG (d.mirabLift t)) * d.mirabWeight t) *
        ((c₄ + c₃) * diagLogNorm a) ^ N * c₅ := by ring
    _ ≤ c₁ * (c₂ * √(diagModulus a)) * ((c₄ + c₃) * diagLogNorm a) ^ N * c₅ := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

end Ultrametric

section PAdic

variable [PAdicField F]

/-- The opposite bound: `Ξ^{H̃\G̃}(a) δ(a)^{-1/2} ≥ c δ_B(a)^{1/2}` on the diagonal torus of `GL_r`.
So `δ^{-1/2}` is the power of `|det a|` for which the bound holds. -/
theorem exists_le_xiHG_mirabLift_diagonal (d : GGPData F) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Fin d.r → Fˣ, c * √(diagModulus a) ≤
      d.xiHG C₀ (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a))) *
        d.mirabWeight (GeneralLinearGroup.diagonal a) := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨IW₀⟩ := d.base.exists_iwasawaDatum
  obtain ⟨D, C, hC, h⟩ := prop_8_4_1_ii_a_lower hb hf h0 C₀ hC₀ hC₀' IW₀
  have hX : 0 < IW₀.xiHC 1 := IW₀.toIwasawaDecomp.xi_pos 1
  have hL : 0 < d.base.logNormModAG 1 :=
    zero_lt_one.trans_le (d.base.isLogNorm_logNormModAG.one_le 1)
  refine ⟨IW₀.xiHC 1 / (C * d.base.logNormModAG 1 ^ D), by positivity, fun a => ?_⟩
  set t := GeneralLinearGroup.diagonal a
  have ht := d.Pbar_mirabLift_diagonal_snd a
  have hM : d.mirabLift t ∈ d.flagLeviZ.M := mem_flagLeviZ_of_torusZ ht
  have h1 := h _ (d.mirabLift_diagonal_mem_cone hb hf a) ⟨_, hM⟩ 1 _
    (d.Pbar_mirabLift_fst t) ht (by rw [map_one, mul_one])
  have hp : 0 < ∏ i, absF (a i : F) ^ (d.m + d.r) :=
    Finset.prod_pos fun i _ => pow_pos (absF_pos (a i).ne_zero) _
  rw [d.modularCharacter_mirabLift_diagonal a hM, Real.sqrt_mul (diagModulus_pos a).le] at h1
  rw [d.mirabWeight_diagonal a, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hp)]
  linarith

/-- **The double integral `𝒫¹_{w,w'}(f)`**, equal to
`∫∫_{(N_r\GL_r)²} W(γ) conj W'(γ') 𝒫_{H̃,ξ̃}(f(γ⁻¹ · γ')) δ(γγ')^{-1/2} dγ' dγ` (the form
`𝒫¹` defined before (9.3.17) in the Thesis; Beuzart-Plessis, Astérisque 418, p. 176).
`F` is non-archimedean only because `xiIntegral` is; the formula is the same over `ℝ` and `ℂ`. -/
def whittakerExpansion (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype))
    (W W' : GL (Fin d.r) F → ℂ) (f : ↥d.G → ℂ) : ℂ :=
  ∫ q, ∫ q', W (CosetSpace.out _ q) * conj (W' (CosetSpace.out _ q')) *
    d.xiIntegral χ ψ IW (fun g =>
      f ((d.mirabLift (CosetSpace.out _ q))⁻¹ * g * d.mirabLift (CosetSpace.out _ q'))) *
    ((d.mirabWeight (CosetSpace.out _ q) * d.mirabWeight (CosetSpace.out _ q') : ℝ) : ℂ) ∂m ∂m

variable {d : GGPData F} [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)]

/-! ## 2. Convergence of `𝒫¹` -/

omit [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)] in
/-- `W_w(uγ) = conj ξ̃(u) W_w(γ)` for `u ∈ N_r`. -/
theorem whittakerFn_mirabLift_mul (ψ : NontrivialAddChar F)
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} {ℓ : Module.Dual ℂ ↥(smoothVectors μ)}
    (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ) (w : ↥(smoothVectors μ)) {u : GL (Fin d.r) F}
    (hu : u ∈ upperUnitriangularGroup (Fin d.r) F) (γ : GL (Fin d.r) F) :
    whittakerFn ℓ w (leftCornerGL (u * γ) 0) =
      conj (d.xi ψ.toAddChar ⟨d.mirabLift u, d.mirabLift_mem_H hu⟩) *
        whittakerFn ℓ w (leftCornerGL γ 0) := by
  have hu' := leftCornerGL_mem_upperUnitriangularGroup_iff.2 hu
  rw [d.xi_mirabLift ψ hu hu', Complex.conj_conj, whittakerFn_leftCornerGL_mul hℓ w hu']

section Whittaker

variable [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
  {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) (ψ : NontrivialAddChar F)
  {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
  (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
  {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
  (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype haar μU m)
include hμ hℓ hm

/-- **`∫_{N_r\GL_r} |W_w(γ)| Ξ^{H̃\G̃}(γ) σ(γ)^N δ(γ)^{-1/2} dγ < ∞`** for every `N`
(Beuzart-Plessis, Astérisque 418, (7.4.17), pp. 177-178; Thesis, (9.3.18)). -/
theorem lintegral_whittakerFn_mul_xiHG_lt_top {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) (w : ↥(smoothVectors μ)) :
    ∫⁻ q, ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0) *
      ((d.xiHG C₀ (d.mkHG (d.mirabLift (CosetSpace.out _ q))) *
        d.logNormHG (d.mkHG (d.mirabLift (CosetSpace.out _ q))) ^ N *
        d.mirabWeight (CosetSpace.out _ q) : ℝ) : ℂ)‖ₑ ∂m < ∞ := by
  obtain ⟨M, C, hC, h⟩ := d.exists_xiHG_mirabLift_le hC₀ hC₀' N
  refine lintegral_whittakerFn_mul_lt_top hμ hℓ μU hm (C := C) (N := M)
    (Θ := fun γ => d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N * d.mirabWeight γ) (fun u hu γ => ?_)
    (fun a k hk => ?_) w
  · simp only [d.mkHG_mirabLift_mul hu, d.mirabWeight_mul_left hu]
  · refine (abs_of_nonneg ?_).trans_le (h a k hk)
    exact mul_nonneg (mul_nonneg (d.xiHG_nonneg _ _) (pow_nonneg (zero_le_one.trans
      (d.one_le_logNormHG _)) _)) (d.mirabWeight_pos _).le

/-- `|W_w| Ξ^{H̃\G̃} σ^N δ^{-1/2}` is integrable on `N_r\GL_r`. -/
theorem integrable_whittakerFn_mul_xiHG {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) (w : ↥(smoothVectors μ)) :
    Integrable (fun q => ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0)‖ *
      (d.xiHG C₀ (d.mkHG (d.mirabLift (CosetSpace.out _ q))) *
        d.logNormHG (d.mkHG (d.mirabLift (CosetSpace.out _ q))) ^ N *
        d.mirabWeight (CosetSpace.out _ q))) m := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hX : Measurable fun γ : GL (Fin d.r) F => d.mkHG (d.mirabLift γ) :=
    (d.isQuotientMap_mkHG.continuous.comp d.continuous_mirabLift).measurable
  have hM := CosetSpace.measurable_comp_out (upperUnitriangularGroup (Fin d.r) F).subtype
    (G := fun γ => ‖whittakerFn ℓ w (leftCornerGL γ 0)‖ * (d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N * d.mirabWeight γ)) ?_ fun u γ => ?_
  · refine ⟨hM.aestronglyMeasurable, (lintegral_congr fun q => ?_).trans_lt
      (lintegral_whittakerFn_mul_xiHG_lt_top hμ ψ hℓ μU hm hC₀ hC₀' N w)⟩
    rw [← ofReal_norm, ← ofReal_norm]
    simp only [norm_mul, norm_norm, Complex.norm_real]
  · exact (continuous_whittakerFn_leftCornerGL ℓ w).norm.measurable.mul
      ((((d.measurable_xiHG hC₀).comp hX).mul ((d.measurable_logNormHG.comp hX).pow_const N)).mul
        d.continuous_mirabWeight.measurable)
  · have hW : ‖whittakerFn ℓ w (leftCornerGL (u * γ) 0)‖ =
        ‖whittakerFn ℓ w (leftCornerGL γ 0)‖ := by
      rw [whittakerFn_mirabLift_mul ψ hℓ w u.property, norm_mul, RCLike.norm_conj, d.norm_xi,
        one_mul]
    simp only [Subgroup.subtype_apply, hW, d.mkHG_mirabLift_mul u.property,
      d.mirabWeight_mul_left u.property]

/-- **An integrable majorant for `𝒫¹_{w,w'}` on `𝒞^w`**, linear in the seminorm `‖f‖_n` on the
functions bi-invariant under `K'`.  With the measurability of the integrand it gives the absolute
convergence and the continuity of `𝒫¹_{w,w'}` (Beuzart-Plessis, Astérisque 418, p. 177).  Over `ℝ`
the bound is one continuous seminorm on `𝒞^w`, without the open subgroup `K'`. -/
theorem exists_whittakerExpansion_bound (χ : CentralCharOn d) (IW : d.IwasawaDatum)
    (w w' : ↥(smoothVectors μ)) (n : ℕ) {K' : Subgroup ↥d.G} (hK' : IsOpen (K' : Set ↥d.G)) :
    ∃ B : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ×
        CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype → ℝ,
      Integrable B (m.prod m) ∧ ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f →
        d.HasWeakGrowth IW n f → ∀ q q',
        ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0) *
          conj (whittakerFn ℓ w' (leftCornerGL (CosetSpace.out _ q') 0)) *
          d.xiIntegral χ ψ IW (fun g =>
            f ((d.mirabLift (CosetSpace.out _ q))⁻¹ * g * d.mirabLift (CosetSpace.out _ q'))) *
          ((d.mirabWeight (CosetSpace.out _ q) * d.mirabWeight (CosetSpace.out _ q') : ℝ) : ℂ)‖ ≤
        d.weakSeminorm IW n f * B (q, q') := by
  have := isMulRightInvariant_unitriangular μU
  have := secondCountableTopology_GL F (Fin d.r)
  have := hm.sigmaFinite (isClosed_upperUnitriangularGroup _ _).isClosedEmbedding_subtypeVal
  obtain ⟨C₀, hC₀, h1⟩ := exists_compact_mem_nhds (1 : ↥d.G)
  have hC₀' : (interior C₀).Nonempty := ⟨1, mem_interior_iff_mem_nhds.2 h1⟩
  obtain ⟨N, h⟩ := exists_norm_xiIntegral_translate_le hC₀ hC₀' χ ψ IW n
  obtain ⟨C, hC, h⟩ := h K' hK'
  refine ⟨_, ((integrable_whittakerFn_mul_xiHG hμ ψ hℓ μU hm hC₀ hC₀' N w).mul_prod
    (integrable_whittakerFn_mul_xiHG hμ ψ hℓ μU hm hC₀ hC₀' N w')).const_mul C,
    fun f hf hfK hn q q' => ?_⟩
  have hb := h f hf hfK hn (d.mirabLift (CosetSpace.out _ q')) (d.mirabLift (CosetSpace.out _ q))
  have h2 := (d.mirabWeight_pos (CosetSpace.out _ q)).le
  have h3 := (d.mirabWeight_pos (CosetSpace.out _ q')).le
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg h2 h3)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_nonneg h2 h3)).trans_eq ?_
  ring

end Whittaker

end PAdic

/-! ## 3. Compact support: a bound for the integral over `H` -/

section Translates

variable [PAdicField F] {d : GGPData F} {χ : CentralCharOn d}

/-- If `f(x⁻¹ h₀ y) ≠ 0` for some `h₀ ∈ H`, and `f` has support in `A_G Ω`, then `x⁻¹ h₀ y = a ω`
with `a ∈ A_G` and `ω ∈ Ω`, and `y` and `x ω` have the same class in `H\G/A_G`. -/
private theorem exists_mkHG_eq_of_apply_ne_zero {f : ↥d.G → ℂ} {Ω : Set ↥d.G}
    (hsupp : Function.support f ⊆ (d.AG : Set ↥d.G) * Ω) {x y : ↥d.G} {h₀ : ↥d.H}
    (h0 : f (x⁻¹ * h₀ * y) ≠ 0) :
    ∃ a ∈ d.AG, ∃ ω ∈ Ω, a * ω = x⁻¹ * h₀ * y ∧ d.mkHG y = d.mkHG (x * ω) := by
  obtain ⟨a, ha, ω, hω, hx⟩ := Set.mem_mul.1 (hsupp (Function.mem_support.2 h0))
  refine ⟨a, ha, ω, hω, hx,
    (d.mkHG_eq_mkHG_iff _ _).2 ⟨(h₀ : ↥d.G), h₀.property, a⁻¹, inv_mem ha, ?_⟩⟩
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← Subgroup.mem_center_iff.1 (d.AG_le_center ha) ω |>.symm,
    hx]
  group

/-- `∫_{H/A_{G,H}} |f(x⁻¹ h y)| dh ≤ C Ξ^{H\G}(x) σ(x)^N Ξ^{H\G}(y) σ(y)^N` for `f` locally constant
and compactly supported modulo `A_G` (Beuzart-Plessis, Astérisque 418, absolute convergence of
(7.4.18), pp. 179-180).  If the integrand does not vanish then `y ∈ H x A_G Ω` with `Ω` compact, and
the integral is at most that of `Ξ σ^{-D}` over `y⁻¹ H y`, which is Thesis Prop. 8.4.1(v). -/
theorem exists_lintegral_translate_le (IW : d.IwasawaDatum) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) {f : ↥d.G → ℂ} (hf : IsLocallyConstant f)
    (hχ : IsChiEquivariant d χ f) (hfc : HasCompactSupportModAG d f) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x y : ↥d.G,
      ∫⁻ q : d.HmodAGH, ‖f (x⁻¹ * (Quotient.out q : ↥d.H) * y)‖ₑ ∂haar ≤
        ENNReal.ofReal (C * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ N) *
          (d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ N)) := by
  have hS := d.mem_HCSchwartzChi_of_hasCompactSupportModAG χ IW hf hχ hfc
  obtain ⟨Ω, hΩ, hsupp⟩ := hfc
  obtain ⟨D, C₁, d', hC₁, hd', h₁⟩ := exists_lintegralH_conj_le C₀ hC₀ hC₀' IW
  obtain ⟨c, hc, h₂⟩ := d.prop_8_4_1_i_a C₀ hC₀ hC₀' hΩ
  obtain ⟨c₁, hc₁, h₃⟩ := IW.exists_weight_mul_mul_le D hΩ (isCompact_singleton (x := 1))
  have hX := d.xiHG_nonneg C₀
  have hL := d.one_le_logNormHG
  have hB := d.schwartzSeminorm_nonneg IW D f
  set C₂ := d.schwartzSeminorm IW D f * c₁
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨⌈d'⌉₊, C₂ * C₁ * c, by positivity, fun x y => ?_⟩
  by_cases h0 : ∀ h : ↥d.H, f (x⁻¹ * h * y) = 0
  · simp [h0]
  push Not at h0
  -- the integrand is nonzero at `h₀`, and `x⁻¹ h₀ y = a ω` with `a ∈ A_G̃` and `ω ∈ Ω`
  obtain ⟨h₀, h0⟩ := h0
  obtain ⟨a, ha, ω, hω, hx, hy⟩ := exists_mkHG_eq_of_apply_ne_zero hsupp h0
  have hinv : ∀ z ∈ d.AG, ∀ g, ‖f (z * g)‖ₑ = ‖f g‖ₑ := fun z hz g => by
    have h := hχ ⟨z, hz⟩ g
    dsimp only at h
    rw [h, ← ofReal_norm, norm_mul, Circle.norm_coe, one_mul, ofReal_norm]
  have hpt : ∀ u : ↥d.H, ‖f (x⁻¹ * (h₀ * u : ↥d.H) * y)‖ₑ ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal (IW.weight D (y⁻¹ * u * y)) := fun u => by
    rw [show x⁻¹ * (h₀ * u : ↥d.H) * y = a * (ω * (y⁻¹ * u * y)) by
      rw [Subgroup.coe_mul, ← mul_assoc a ω, hx]; group, hinv a ha, ← ofReal_norm,
      ← ENNReal.ofReal_mul hC₂]
    refine ENNReal.ofReal_le_ofReal ((norm_le_schwartzSeminorm_mul_weight hS D _).trans ?_)
    rw [mul_assoc (d.schwartzSeminorm IW D f)]
    exact mul_le_mul_of_nonneg_left (by simpa using h₃ ω hω 1 rfl (y⁻¹ * u * y)) hB
  refine (lintegralH_mul_left (f := fun h : ↥d.H => ‖f (x⁻¹ * h * y)‖ₑ)
    (invariant_AGHinH (φ := fun g => ‖f g‖ₑ) hinv x⁻¹ y) h₀).symm.trans_le
      ((lintegral_mono fun q => hpt _).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h₁ y) _).trans ?_
  rw [← ENNReal.ofReal_mul hC₂]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `y` and `x ω` have the same class, so `Ξ(y) ≤ c Ξ(x)`
  have e1 : d.xiHG C₀ (d.mkHG y) ≤ c * d.xiHG C₀ (d.mkHG x) := hy ▸ (h₂ x ω hω).1
  have e2 : d.logNormHG (d.mkHG y) ^ d' ≤ d.logNormHG (d.mkHG y) ^ ⌈d'⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hL _) (Nat.le_ceil _)
  have e3 : 1 ≤ d.logNormHG (d.mkHG x) ^ ⌈d'⌉₊ := one_le_pow₀ (hL _)
  have e4 := hX (d.mkHG x)
  have e5 := hX (d.mkHG y)
  have e6 : 0 ≤ d.logNormHG (d.mkHG y) := zero_le_one.trans (hL _)
  calc
    _ ≤ C₂ * (C₁ * ((c * d.xiHG C₀ (d.mkHG x)) * d.xiHG C₀ (d.mkHG y)) *
        (d.logNormHG (d.mkHG y) ^ ⌈d'⌉₊ * d.logNormHG (d.mkHG x) ^ ⌈d'⌉₊)) := by
      rw [sq]
      gcongr
      exact e2.trans (le_mul_of_one_le_right (pow_nonneg e6 _) e3)
    _ = _ := by ring

end Translates

end GGPData

end GSpinGGP
