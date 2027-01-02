/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AnisotropicCharacter
import GSpinGGP.Sanity.LpiSmooth
import GSpinGGP.Sanity.TemperedInduction
import GSpinGGP.Sanity.ToyThetaF
import GSpinGGP.TraceFormula.LpiNonvanishing

/-!
# Checks of `𝓛_π ≠ 0 ↔ m(π) ≠ 0` (Thesis Theorem 9.2.1) and of its ingredients

`toyD` is the degenerate datum with `G = A_G` (`r = 0`, `G/A_G` and `H\G/A_G` have one point); on
`gl2Data` (`G = GL₁ × GSpin₃`, `r = 1`) the datum `gl2Levi` has `M` a maximal torus and `P` a
Borel subgroup; the anisotropic datum (`dim W = 2`, `dim V = 3`, `r = 0`) is non-degenerate with
`H ≠ A_{G,H}` and `G ≠ A_G`.

* `anisotropic_LpiNeZero_iff_mult_ne_zero` (non-degenerate, `dim W = 2, dim V = 3, r = 0`):
  exercises `LpiNeZero_of_mult_ne_zero` and `LpiNeZero_iff_mult_ne_zero` on both truth values
  (`σ₀ = 1` with `m(σ₀) ≠ 0` and `𝓛_{σ₀} ≠ 0`; `σ₁ = η'` nontrivial on `H` with `m(σ₁) = 0` and
  `𝓛_{σ₁} = 0`), with `m(σ₀) ≠ 0` and `m(σ₁) = 0` verified independently.
* `toyD_LpiNeZero_of_mult_ne_zero` (**degenerate only**): on `toyD`, `m(1) ≠ 0`, and
  `LpiNeZero_of_mult_ne_zero` gives `𝓛_1 ≠ 0`, agreeing with `toyD_Lpi_trivialRep`.
* `toyD_integral_form_mul_schwartz_eq_HGQuot` (**degenerate only**): on `toyD`, the integral over
  `H\G/A_G` is `vol(G/A_G) ℓ(e) f(1)`.  It is obtained from
  `integral_form_mul_schwartz_eq_HGQuot` and the value of the integral over `G/A_G`, not computed
  independently.
* `gl2_nontrivial_parInd`, `gl2_rho_eq_smul_of_unitaryInd`, `gl2_hasCentralChar_parInd_iff_sigma`,
  `gl2_isTempIndData_unramTwist` (non-degenerate, `P ≠ G`): exercise `nontrivial_unitaryInd`,
  `rho_eq_smul_of_unitaryInd_rho_eq_smul_of_mem_center`, `unitaryInd_rho_eq_smul_iff_of_mem_center`,
  `ParIndData.hasCentralChar_parInd_iff_sigma`, and `ParIndData.isTempIndData_unramTwist` at the
  nonzero twist `gl2Nu0 ∈ (a_M^G)^* ⊆ chiSlice`.
* `gl2_isProperFlagPair_of_aMGDual_ne_bot` (non-degenerate): `(a_M^G)^* ≠ 0` for `gl2Levi`, and
  `P ≠ G`.
* `gl2_exists_charQuot_ne_one` (non-degenerate): for `gl2Levi` there are a Levi embedding `ι` and
  `x ∈ (a_M^G)^*` such that `e^{i⟨x, H_M(·)⟩}` is not trivial on `P/U`, but is trivial on the image
  of `ι`.
* `gl2_exists_aligned` (non-degenerate): the alignment of flags, for the Borel subgroup `w B w⁻¹`
  and the Levi datum `gl2Levi` of `B`, whose flags are different.

Not covered: an independent check of `m(π) ≠ 0 ⇒ 𝓛_π ≠ 0`, `integrable_form_mul_schwartz`, or
`integral_form_mul_schwartz_eq_HGQuot` on a datum with `r ≥ 1` (proper parabolic `P ≠ G`, such as
`gl2Data`) for an explicit irreducible infinite-dimensional tempered `π` with an explicit nonzero
form in `Hom_H(π^∞, ξ)`, which the library does not construct.  The formulas
`integral_form_mul_eq_apply`, `xiIntegral_wavePacketChi`, `xiIntegral_wavePacketChi_translate` and
`form_apply_eq_integral_LpiOp` have no check of their own and are used only through
`LpiNeZero_of_mult_ne_zero`.
-/

noncomputable section

open MeasureTheory Topology Module GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam

namespace GSpinGGP.LpiNonvanishingAudit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))
local notation "𝕋" => (toyD (F := F))

/-! ## The toy datum -/

/-- On `toyD`, `P = G` for all flags. -/
private theorem toyD_not_isProperFlagPair (FW : IsotropicFlag (𝕋).QW) (FV : IsotropicFlag (𝕋).QV) :
    ¬ (𝕋).IsProperFlagPair FW FV := fun h =>
  h (top_le_iff.1 ((toyD_AG_eq_top (F := F)).ge.trans ((𝕋).AG_le_whittB FW FV)))

/-- On `toyD`, `(a_M^G)^* = 0` for every `M`. -/
theorem toyD_aMGDual_eq_bot (L : (𝕋).ReducedLeviDatum) : L.aMGDual = ⊥ :=
  by_contra fun h => toyD_not_isProperFlagPair _ _ (L.isProperFlagPair_of_aMGDual_ne_bot h)

/-- **The theorem on the toy datum**: `m(1) ≠ 0`, and unconditional `LpiNeZero_of_mult_ne_zero`
gives `𝓛_1 ≠ 0`. -/
theorem toyD_LpiNeZero_of_mult_ne_zero (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    mult ψ (𝕋) (trivialRep ↥(𝕋).G) ≠ 0 ∧
      (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW (trivialRep ↥(𝕋).G) := by
  have hs (a : (trivialRep ↥(𝕋).G).H) : a ∈ localSmoothVectors F (trivialRep ↥(𝕋).G) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u a⟩
  have hm : mult ψ (𝕋) (trivialRep ↥(𝕋).G) ≠ 0 :=
    (𝕋).mult_ne_zero_of_Lpi_ne_zero ψ IW toyD_trivialRep_isTempCC.isTemperedChi
      (hs (1 : ℂ)) (hs (1 : ℂ)) (by rw [toyD_Lpi_trivialRep ψ IW 1 1]; simp)
  exact ⟨hm, LpiNeZero_of_mult_ne_zero ψ IW toyD_trivialRep_isTempCC hm⟩

/-- **The unfolding formula on the toy datum**: the integral over `H\G/A_G` is
`vol(G/A_G) ℓ(e) f(1)`, by `integral_form_mul_schwartz_eq_HGQuot` and the value of the integral over
`G/A_G`. -/
theorem toyD_integral_form_mul_schwartz_eq_HGQuot (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) {χ : CentralCharOn (𝕋)} {π : UnitaryRep ↥(𝕋).G}
    (hπ : (𝕋).IsTemperedChi χ π) (hadm : IsAdmissible π)
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π (𝕋).H ((𝕋).xi ψ.toAddChar))
    (e : ↥(localSmoothVectors F π)) {f : ↥(𝕋).G → ℂ} (hf : f ∈ (𝕋).HCSchwartzChi χ IW) :
    ∫ x : (𝕋).HGQuot, ℓ (localSmoothAction F π ((𝕋).repHG x) e) *
        (𝕋).xiIntegral χ ψ IW (fun g => f (g * (𝕋).repHG x)) ∂(𝕋).weilMeasureHG =
      (((𝕋).measGmodAG.real Set.univ : ℝ) : ℂ) * (ℓ e * f 1) := by
  rw [← integral_form_mul_schwartz_eq_HGQuot ψ IW hπ hadm hℓ e hf,
    integral_of_subsingleton (𝕋).measGmodAG _ (QuotientGroup.mk 1), Complex.real_smul,
    form_mul_schwartz_out_mk (χ := χ) (IW := IW) (π := π) hπ ℓ e hf]
  have h1 : localSmoothAction F π 1 e = e := Subtype.ext (by
    rw [localSmoothAction_apply, map_one]; rfl)
  rw [h1]

/-! ## A Borel subgroup of `GSpin₃` -/

open scoped GL2Instances

/-- `(a_M^G)^* ≠ 0` for `gl2Levi`, so the theorem gives `P ≠ G`. -/
theorem gl2_isProperFlagPair_of_aMGDual_ne_bot :
    (𝕃).aMGDual ≠ ⊥ ∧ (𝔾).IsProperFlagPair (𝕃).FW (𝕃).FV := by
  have := gl2_aMGDual_nontrivial (F := F)
  have h : (𝕃).aMGDual ≠ ⊥ := (Submodule.nontrivial_iff_ne_bot).1 this
  exact ⟨h, (𝕃).isProperFlagPair_of_aMGDual_ne_bot h⟩

/-- **A nontrivial character `e^{i⟨x, H_M(·)⟩}`, `x ∈ (a_M^G)^*`, of `P/U` that is trivial on the
image of a Levi embedding.** -/
theorem gl2_exists_charQuot_ne_one :
    ∃ (d' : GGPData F) (ι : ↥d'.G →* (𝔾).LeviQuot (𝕃).FW (𝕃).FV),
      (𝔾).IsLeviEmbedding (𝕃).FW (𝕃).FV d' ι ∧ ∃ x ∈ (𝕃).aMGDual,
        (∃ q, (𝕃).charQuot (𝕃).isLevi x q ≠ 1) ∧ ∀ g, (𝕃).charQuot (𝕃).isLevi x (ι g) = 1 := by
  obtain ⟨d', ι, hι⟩ : ∃ (d' : GGPData F) (ι : ↥d'.G →* (𝔾).LeviQuot (𝕃).FW (𝕃).FV),
      (𝔾).IsLeviEmbedding (𝕃).FW (𝕃).FV d' ι := by
    obtain ⟨d', hd'⟩ := (𝔾).exists_leviSpec (𝕃).FW (𝕃).FV
    exact ⟨d', (𝔾).exists_isLeviEmbedding _ _ hd'⟩
  set h := (𝕃).dualPair (gl2Nu0 (F := F)).val ((𝕃).HM gl2TorusPi)
  have h0 : h ≠ 0 := gl2_dualPair_gl2Nu0_HM_gl2TorusPi
  have hx := (𝕃).aMGDual.smul_mem (Real.pi / h) (gl2Nu0 (F := F)).2
  refine ⟨d', ι, hι, _, hx, ⟨(𝕃).isLevi.leviQuotEquiv gl2TorusPi, ?_⟩,
    (𝕃).charQuot_eq_one_of_isLeviEmbedding hι hx⟩
  have h1 : (𝕃).dualPair ((Real.pi / h) • (gl2Nu0 (F := F)).val) ((𝕃).HM gl2TorusPi) = Real.pi := by
    refine ((𝕃).dualPairCLM ((𝕃).HM gl2TorusPi)).map_smul (Real.pi / h) _ |>.trans ?_
    exact div_mul_cancel₀ _ h0
  rw [(𝕃).charQuot_leviQuotEquiv, ReducedLeviDatum.unitaryUnramChar_apply, h1]
  intro h2
  have h3 := congrArg (fun z : Circle => (z : ℂ)) h2
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h3
  norm_num at h3

/-- **Alignment of flags**: the flags of `w B w⁻¹` are not those of `gl2Levi`, and the theorem gives
aligned data with the same Levi subgroup and an equivalent induced representation. -/
theorem gl2_exists_aligned :
    let D := (gl2UnramData (F := F) 0).conj gl2Weyl
    D.FV ≠ (𝕃).FV ∧ ∃ (L' : (𝔾).ReducedLeviDatum) (D' : (𝔾).ParIndData)
      (hL' : (𝔾).IsLevi D'.FW D'.FV L'.M), D'.FW = L'.FW ∧ D'.FV = L'.FV ∧ L'.M = (𝕃).M ∧
        L'.IsSquareIntegrable (D'.leviRep hL') ∧
          ((𝔾).parInd D).IsEquivalent ((𝔾).parInd D') := by
  obtain ⟨h1, -, ⟨hL, hsq⟩, -⟩ := gl2_two_borels (F := F) 0
  exact ⟨h1, exists_aligned_reducedLeviDatum (𝕃) _ hL hsq⟩

/-- **Nontriviality of `unitaryInd`** on the Borel subgroup of `gl2Data`. -/
theorem gl2_nontrivial_parInd :
    Nontrivial ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).H := by
  have := secondCountableTopology_G_localField (𝔾)
  have := (𝔾).isMulRightInvariant_haar_G
  have : Nontrivial (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).sigmaP.H :=
    inferInstanceAs (Nontrivial ℂ)
  exact nontrivial_unitaryInd _ _

/-- **Converse and equivalence for the central action on `unitaryInd`** on the Borel subgroup of
`gl2Data` (`P ≠ G`, `A_G ≠ 1`): recovering the `A_G`-action on `D.sigmaP` and `D.σ` from
`HasCentralChar (𝔾.parInd D) 𝔾.AG 1`. -/
theorem gl2_hasCentralChar_parInd_iff_sigma :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    (∀ a : ↥(𝔾).AG, D.sigmaP.ρ ⟨(a : ↥(𝔾).G), (𝔾).AG_le_whittB D.FW D.FV a.property⟩ =
        (1 : ℂ) • 1) ∧
      (∀ a : ↥(𝔾).AG, D.σ.ρ (QuotientGroup.mk
        (⟨(a : ↥(𝔾).G), (𝔾).AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (1 : ℂ) • 1) := by
  intro D
  have := secondCountableTopology_G_localField (𝔾)
  have := (𝔾).isMulRightInvariant_haar_G
  have hχ : HasCentralChar ((𝔾).parInd D) (𝔾).AG (fun _ => (1 : ℂ)) :=
    D.hasCentralChar_parInd_of_sigma fun _ => ContinuousLinearMap.ext fun v => by
      change D.σ.ρ _ v = (1 : ℂ) • v; rw [one_smul]; exact one_smul ℂ v
  refine ⟨fun a => rho_eq_smul_of_unitaryInd_rho_eq_smul_of_mem_center D.toIwasawaDecomp D.sigmaP
    ((𝔾).AG_le_center a.property) ((𝔾).AG_le_whittB D.FW D.FV a.property) (hχ a),
    (ParIndData.hasCentralChar_parInd_iff_sigma (D := D)).1 hχ⟩

/-- **Nonzero twist in `chiSlice` is a tempered induction datum**: on `gl2Data` with Borel
subgroup `P ≠ G` and nonzero twist `gl2Nu0 ∈ (a_M^G)^* ⊆ chiSlice`. -/
theorem gl2_isTempIndData_unramTwist :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    (gl2Nu0 (F := F)).val ≠ 0 ∧
      (𝔾).IsTempIndData (CentralCharOn.one (𝔾))
        (D.unramTwist (𝕃) (𝕃).isLevi (gl2Nu0 (F := F)).val) := by
  intro D
  have hne : (gl2Nu0 (F := F)).val ≠ 0 := fun h => by
    have h0 := gl2_dualPair_gl2Nu0_HM_gl2TorusPi (F := F)
    rw [h, (𝕃).dualPair_zero_left] at h0
    exact h0 rfl
  have hχ : HasCentralChar ((𝔾).parInd D) (𝔾).AG
      (fun a => (((CentralCharOn.one (𝔾)).toHom a : Circle) : ℂ)) :=
    D.hasCentralChar_parInd_of_sigma fun _ => ContinuousLinearMap.ext fun v => by
      rw [CentralCharOn.one_toHom]
      change D.σ.ρ _ v = (1 : ℂ) • v; rw [one_smul]; exact one_smul ℂ v
  exact ⟨hne, ParIndData.isTempIndData_unramTwist (𝕃).isLevi (gl2_hypotheses (F := F)).1 hχ
    (gl2_isProperFlagPair_of_aMGDual_ne_bot (F := F)).2
    ((𝕃).aMGDual_le_chiSlice (gl2Nu0 (F := F)).property)⟩

/-! ## Non-degenerate anisotropic pair (`dim W = 2`, `dim V = 3`, `r = 0`) -/

/-- **Non-degenerate check of Thesis Theorem 9.2.1 (`𝓛_π ≠ 0 ↔ m(π) ≠ 0`) on both truth values**:
on an anisotropic datum with `dim W = 2, dim V = 3, r = 0` (so `H ≠ A_{G,H}`), the trivial
character `σ₀` has `m(σ₀) ≠ 0` (proved directly) and `𝓛_{σ₀} ≠ 0` (via `LpiNeZero_of_mult_ne_zero`),
while a character `σ₁` nontrivial on `H` and trivial on `A_{G,H}` has `m(σ₁) = 0` (proved directly)
and `¬ 𝓛_{σ₁} ≠ 0` (via `LpiNeZero_iff_mult_ne_zero`). -/
theorem anisotropic_LpiNeZero_iff_mult_ne_zero (ψ : NontrivialAddChar F) :
    ∃ (d : GGPData F) (χ₀ χ₁ : CentralCharOn d) (IW : d.IwasawaDatum)
      (σ₀ σ₁ : UnitaryRep ↥d.G),
      d.m = 2 ∧ d.r = 0 ∧ (∃ h ∈ d.H, h ∉ d.AGH) ∧
      IsTempCC d χ₀ σ₀ ∧ IsTempCC d χ₁ σ₁ ∧
      (mult ψ d σ₀ ≠ 0 ∧ d.LpiNeZero χ₀ ψ IW σ₀) ∧
      (mult ψ d σ₁ = 0 ∧ ¬ d.LpiNeZero χ₁ ψ IW σ₁) := by
  obtain ⟨d, hm, hr, hW, hV⟩ := exists_anisotropic_datum (F := F)
  have := compactSpace_GmodAG hW hV
  have := compactSpace_HmodAGH hr hW
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  obtain ⟨η, hη1, g, hηg⟩ := exists_character_ne_one d.nondeg ((finrank_fin_fun F).trans hm)
  let η' : ↥d.G →ₜ* Circle := ⟨η.toMonoidHom.comp d.fst, η.continuous.comp d.continuous_fst⟩
  let σ₀ : UnitaryRep ↥d.G := charRep (1 : ↥d.G →ₜ* Circle)
  let σ₁ : UnitaryRep ↥d.G := charRep η'
  have hσ₀ : IsTempered σ₀ := isTempered_twist_trivialRep 1
  have hσ₁ : IsTempered σ₁ := isTempered_twist_trivialRep η'
  have hAGH₀ : IsTrivialOn σ₀ (d.AGH : Set ↥d.G) := fun _ _ =>
    ContinuousLinearMap.ext fun v => one_smul ℂ v
  have hAGH₁ : IsTrivialOn σ₁ (d.AGH : Set ↥d.G) := by
    rintro _ ⟨t, rfl⟩
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : η' (d.diag (scalarGSpin d.QW t)) = 1 := hη1 t
    exact (congrArg (fun z : Circle => (z : ℂ) • v) h2).trans (one_smul ℂ v)
  let χ₀ := centralCharOf d σ₀ hσ₀ hAGH₀
  let χ₁ := centralCharOf d σ₁ hσ₁ hAGH₁
  have hCC₀ : IsTempCC d χ₀ σ₀ := centralCharOf_spec d σ₀ hσ₀ hAGH₀
  have hCC₁ : IsTempCC d χ₁ σ₁ := centralCharOf_spec d σ₁ hσ₁ hAGH₁
  have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  have hξ : ∀ h : ↥d.H, d.xi ψ.toAddChar h = 1 := fun h => by
    rw [xi, show d.lam h = 0 from Finset.sum_of_isEmpty _, AddChar.map_zero_eq_one, Circle.coe_one]
  -- Non-degeneracy: `d.diag g ∈ d.H \ d.AGH`.
  have hHne : ∃ h ∈ d.H, h ∉ d.AGH := ⟨d.diag g, d.diag_mem_H g, fun ⟨t, ht⟩ => by
    have hg : g = scalarGSpin d.QW t := (congrArg d.fst ht).symm
    exact hηg (hg ▸ hη1 t)⟩
  -- Direct proof that `mult ψ d σ₀ ≠ 0`.
  have hm₀ : mult ψ d σ₀ ≠ 0 := by
    rw [mult, ← localHasModel_iff_localMultiplicity_ne_zero, localHasModel_iff_ne_bot]
    have hsm : (1 : ℂ) ∈ localSmoothVectors F σ₀ := by
      rw [localSmoothVectors_of_isUltrametricDist]
      exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun _ _ => one_smul ℂ _⟩
    let ℓ : Module.Dual ℂ ↥(localSmoothVectors F σ₀) := (localSmoothVectors F σ₀).subtype
    have hℓmem : ℓ ∈ localEquivariantForms F σ₀ d.H (d.xi ψ.toAddChar) := by
      rw [mem_localEquivariantForms_of_isUltrametricDist]
      intro h v
      rw [hξ h, one_mul]
      exact one_smul ℂ (v.val : ℂ)
    intro hbot
    have hℓ0 : ℓ = 0 := (Submodule.eq_bot_iff _).1 hbot ℓ hℓmem
    exact one_ne_zero (LinearMap.congr_fun hℓ0 ⟨(1 : ℂ), hsm⟩)
  -- Direct proof that `mult ψ d σ₁ = 0`.
  have hm₁ : mult ψ d σ₁ = 0 := by
    by_contra hne
    have hne' : localMultiplicity F σ₁ d.H (d.xi ψ.toAddChar) ≠ 0 := hne
    rw [← localHasModel_iff_localMultiplicity_ne_zero, localHasModel_iff_ne_bot] at hne'
    obtain ⟨ℓ, hℓ, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
    apply hℓ0
    ext v
    have hact : localSmoothAction F σ₁ (d.diag g) v = (η g : ℂ) • v :=
      Subtype.ext (by
        change ((η' (d.diag g) : Circle) : ℂ) • (v.val : ℂ) = (η g : ℂ) • (v.val : ℂ)
        rfl)
    have heq := (mem_localEquivariantForms_of_isUltrametricDist _ _ _).1 hℓ
      ⟨d.diag g, d.diag_mem_H g⟩ v
    rw [hact, map_smul, smul_eq_mul, hξ, one_mul] at heq
    have hmul : ((η g : ℂ) - 1) * ℓ v = 0 := by linear_combination heq
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 fun h => hηg (Circle.ext h))
  exact ⟨d, χ₀, χ₁, IW, σ₀, σ₁, hm, hr, hHne, hCC₀, hCC₁,
    ⟨hm₀, LpiNeZero_of_mult_ne_zero ψ IW hCC₀ hm₀⟩,
    ⟨hm₁, (LpiNeZero_iff_mult_ne_zero ψ IW hCC₁).not.2 (not_not.2 hm₁)⟩⟩

end GSpinGGP.LpiNonvanishingAudit
