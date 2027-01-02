/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.InducedCharacter
import GSpinGGP.Sanity.GL2IsMx
import GSpinGGP.TraceFormula.ThetaFBPIndep

/-!
# The vanishing of orbital integrals of strongly cuspidal functions: an example

`integral_orbit_eq_zero_of_isStronglyCuspidalInline` at `GSpin₃ ≅ GL₂` (`gl2Data`), for the split
torus `M` (`gl2Levi`) and the regular element `x = diag(c, 1)`, `c ≠ 1` (`gl2Torus c`):

* `gl2_integral_orbit_eq_zero`: all hypotheses except the one on `f` hold, so the orbital integral
  at `x` of every strongly cuspidal `f ∈ C_c^∞(G(F))` is `0`.  No explicit strongly cuspidal `f` is
  computed.
* `exists_integral_orbit_ne_zero`: for every datum and every regular `x ∈ M(F)` some
  `f ∈ C_c^∞(G(F))` has a nonzero orbital integral at `x`; so strong cuspidality cannot be dropped
  (`gl2_exists_not_isStronglyCuspidalInline`).
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))

/-- The torus `M` of `gl2Levi` lies in the Borel subgroup of its flag. -/
theorem gl2_M_le_whittB : (𝕃).M ≤ (𝔾).whittB (𝕃).FW (𝕃).FV := fun _ hg =>
  ⟨(𝕃).hsW.flagLevi_le_flagStab hg.1, (𝕃).hsV.flagLevi_le_flagStab hg.2⟩

/-- **At `GL₂`, the orbital integral of a strongly cuspidal function at `diag(c, 1)`, `c ≠ 1`,
is `0`.** -/
theorem gl2_integral_orbit_eq_zero {c : Fˣ} (hc : (c : F) ≠ 1) {f : ↥(𝔾).G → ℂ}
    (hf : f ∈ testFunctions ↥(𝔾).G) (hcusp : IsStronglyCuspidalInline 𝔾 f)
    (μ : Measure ↥((𝔾).centG ((𝔾).inr (gl2Torus c)))) [μ.IsHaarMeasure] :
    ∫ q, f ((CosetSpace.out ((𝔾).centG ((𝔾).inr (gl2Torus c))).subtype q)⁻¹ *
        (𝔾).inr (gl2Torus c) * CosetSpace.out _ q)
      ∂(𝔾).orbQuotMeasure ((𝔾).inr (gl2Torus c)) μ = 0 :=
  ReducedLeviDatum.integral_orbit_eq_zero_of_isStronglyCuspidalInline hf hcusp
    (gl2_torus_mem_regularSet hc) (gl2_torus_mem_M c)
    AxiomRedTeam.InducedCharacterCheck.gl2_proper gl2_M_le_whittB μ

/-- **Some `f ∈ C_c^∞(G(F))` has a nonzero orbital integral at `x`**, for `x ∈ M(F)` regular: the
indicator function of a compact open neighbourhood `V` of `x`.  Otherwise `g⁻¹ x g ∉ V` for almost
all `g ∈ G_x(F)\G(F)`, and then the indicator function of a compact open neighbourhood of `1` in
`{g | g⁻¹ x g ∈ V}` would have integral `0` over `G(F)`, by Weil's formula. -/
theorem exists_integral_orbit_ne_zero {d : GGPData F} {L : d.ReducedLeviDatum} {x : ↥d.G}
    (hx : x ∈ regularSet d.G d.lie) (hxM : x ∈ L.M) (μ : Measure ↥(d.centG x))
    [μ.IsHaarMeasure] :
    ∃ f ∈ testFunctions ↥d.G,
      ∫ q, f ((CosetSpace.out (d.centG x).subtype q)⁻¹ * x * CosetSpace.out _ q)
        ∂d.orbQuotMeasure x μ ≠ 0 := by
  have := isMulRightInvariant_of_mem_regularSet hx μ
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hbasis := isTopologicalBasis_isCompact_isOpen (X := ↥d.G)
  set ι := (d.centG x).subtype
  obtain ⟨V, ⟨hVc, hVo⟩, hxV, -⟩ := hbasis.mem_nhds_iff.1 (univ_mem : Set.univ ∈ 𝓝 x)
  obtain ⟨W, ⟨hWc, hWo⟩, h1W, hWV⟩ := hbasis.mem_nhds_iff.1
    ((hVo.preimage (by fun_prop : Continuous fun g : ↥d.G => g⁻¹ * x * g)).mem_nhds
      (show (1 : ↥d.G) ∈ _ by simpa using hxV))
  have hf := indicator_mem_testFunctions hVc ⟨hVc.isClosed, hVo⟩
  refine ⟨_, hf, fun h0 => ?_⟩
  -- `g⁻¹ x g ∉ V` almost everywhere on `G_x(F)\G(F)`
  set F₀ : d.CentQuot x → ℝ := fun q =>
    V.indicator 1 ((CosetSpace.out ι q)⁻¹ * x * CosetSpace.out ι q)
  have hcoe : ∀ q, V.indicator (1 : ↥d.G → ℂ) ((CosetSpace.out ι q)⁻¹ * x * CosetSpace.out ι q) =
      (F₀ q : ℂ) := fun q => by
    by_cases h : (CosetSpace.out ι q)⁻¹ * x * CosetSpace.out ι q ∈ V <;> simp [F₀, h]
  have hint : Integrable (fun q => (F₀ q : ℂ)) (d.orbQuotMeasure x μ) := by
    simpa [← hcoe] using integrable_weight hx.1 (centG_le_M L.toFlagLeviDatum hx hxM)
      hf.1.continuous hf.2 (φ := fun _ => 1) continuous_const (fun _ _ _ => rfl) μ
  have hF₀ : F₀ =ᵐ[d.orbQuotMeasure x μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg
      (fun q => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hint.re).1 ?_
    have h1 : ∫ q, (F₀ q : ℂ) ∂d.orbQuotMeasure x μ = 0 :=
      (integral_congr_ae (.of_forall fun q => (hcoe q).symm)).trans h0
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  -- so the indicator function of `W` has integral `0`
  set φ : ↥d.G → ℝ := W.indicator (LocallyConstant.const _ 1)
  have hφ : Continuous φ :=
    (LocallyConstant.indicator (LocallyConstant.const _ (1 : ℝ)) ⟨hWc.isClosed, hWo⟩).continuous
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hWc fun g hg =>
    Set.indicator_of_notMem hg _
  have hpos : 0 < ∫ g, φ g ∂(Measure.haar : Measure ↥d.G) :=
    hφ.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφc
      (fun g => Set.indicator_nonneg (fun _ _ => zero_le_one) g) (x := 1) (by simp [φ, h1W])
  refine hpos.ne' ((d.orbQuotMeasure_spec μ φ hφ hφc).trans (integral_eq_zero_of_ae ?_))
  filter_upwards [hF₀] with q hq
  refine integral_eq_zero_of_ae (.of_forall fun c => Set.indicator_of_notMem (fun hc => ?_) _)
  have h2 : (CosetSpace.out ι q)⁻¹ * x * CosetSpace.out ι q ∈ V := by
    have h3 : ((c : ↥d.G) * CosetSpace.out ι q)⁻¹ * x * (c * CosetSpace.out ι q) ∈ V := hWV hc
    rwa [d.conj_mul_of_mem_centG x c.property] at h3
  simp [F₀, h2] at hq

/-- **Strong cuspidality cannot be dropped** in `gl2_integral_orbit_eq_zero`: some
`f ∈ C_c^∞(G(F))` has a nonzero orbital integral at `diag(c, 1)`; it is not strongly cuspidal. -/
theorem gl2_exists_not_isStronglyCuspidalInline {c : Fˣ} (hc : (c : F) ≠ 1)
    (μ : Measure ↥((𝔾).centG ((𝔾).inr (gl2Torus c)))) [μ.IsHaarMeasure] :
    ∃ f ∈ testFunctions ↥(𝔾).G, ¬ IsStronglyCuspidalInline 𝔾 f ∧
      ∫ q, f ((CosetSpace.out ((𝔾).centG ((𝔾).inr (gl2Torus c))).subtype q)⁻¹ *
          (𝔾).inr (gl2Torus c) * CosetSpace.out _ q)
        ∂(𝔾).orbQuotMeasure ((𝔾).inr (gl2Torus c)) μ ≠ 0 := by
  obtain ⟨f, hf, h⟩ := exists_integral_orbit_ne_zero (L := 𝕃) (gl2_torus_mem_regularSet hc)
    (gl2_torus_mem_M c) μ
  exact ⟨f, hf, fun hcusp => h (gl2_integral_orbit_eq_zero hc hf hcusp μ), h⟩

end GSpinGGP.GGPData
