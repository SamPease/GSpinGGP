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
`H ≠ A_{G,H}`.

* `anisotropic_LpiNeZero_iff_mult_ne_zero` (non-degenerate, `dim W = 2, dim V = 3, r = 0`):
  reuses `exists_isTempered_Lpi_eq_zero` to test `LpiNeZero_of_mult_ne_zero` and
  `LpiNeZero_iff_mult_ne_zero` on both truth values (`σ₀` with `m(σ₀) ≠ 0`, `𝓛_{σ₀} ≠ 0`; `σ₁` with
  `m(σ₁) = 0`, `𝓛_{σ₁} = 0`), with both `m` and `𝓛` computed independently in
  `Sanity/AnisotropicCharacter.lean`.
* `toyD_LpiNeZero_of_mult_ne_zero` (**degenerate only**): on `toyD`, `m(1) ≠ 0`, and
  `LpiNeZero_of_mult_ne_zero` gives `𝓛_1 ≠ 0`, agreeing with `toyD_Lpi_trivialRep`.
* `toyD_integral_form_mul_schwartz_eq_HGQuot` (**degenerate only**): on `toyD`, the integral over
  `H\G/A_G` is `vol(G/A_G) ℓ(e) f(1)`.  It is obtained from
  `integral_form_mul_schwartz_eq_HGQuot` and the value of the integral over `G/A_G`, not computed
  independently.
* `gl2_nontrivial_parInd`, `gl2_hasCentralChar_parInd_iff_sigma`, `gl2_isTempIndData_unramTwist`,
  `gl2_mult_parInd_eq_mult_leviFactor` (non-degenerate, `P ≠ G`): exercise `nontrivial_unitaryInd`,
  `ParIndData.hasCentralChar_parInd_iff_sigma` (with a twist `ν ∉ chiSlice` whose central character
  is nontrivial on `A_G(F)`), `ParIndData.isTempIndData_unramTwist` (at the nonzero twist
  `gl2Nu0 ∈ (a_M^G)^* ⊆ chiSlice`), and `mult_parInd_eq_mult_leviFactor_padic`.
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

/-- **The theorem on the toy datum**: `m(1) ≠ 0`, and `LpiNeZero_of_mult_ne_zero` gives
`𝓛_1 ≠ 0`. -/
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
`gl2Data` (`P ≠ G`, `A_G ≠ 1`): twisting `σ = 1` by `ν ∉ chiSlice` yields a character of `P/U`
nontrivial on `A_G(F)`, so `HasCentralChar (i_P^G(σ_{iν})) A_G` holds for the nontrivial character
and fails for the trivial character `1` (testing both directions of
`ParIndData.hasCentralChar_parInd_iff_sigma` and `unitaryInd_rho_eq_smul_iff_of_mem_center`). -/
theorem gl2_hasCentralChar_parInd_iff_sigma :
    let D₀ := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    ∃ (ν : (𝕃).aMDual),
      let D := D₀.unramTwist (𝕃) (𝕃).isLevi ν
      HasCentralChar ((𝔾).parInd D) (𝔾).AG
          (fun a => ((𝕃).unitaryUnramChar ν ((𝕃).ofAG a) : ℂ)) ∧
        ¬ HasCentralChar ((𝔾).parInd D) (𝔾).AG (fun _ => (1 : ℂ)) ∧
        ∃ a : ↥(𝔾).AG,
          (D₀.σ.twist ((𝕃).charQuot (𝕃).isLevi ν)).ρ (QuotientGroup.mk
            (⟨(a : ↥(𝔾).G), (𝔾).AG_le_whittB D₀.FW D₀.FV a.property⟩ : ↥D₀.P)) ≠ (1 : ℂ) • 1 := by
  intro D₀
  have hne : (𝕃).chiSlice ≠ ⊤ := (WavePacketChiAudit.chiSlice_ne_bot_ne_top (𝕃)).2
  obtain ⟨ν, hν⟩ : ∃ ν : (𝕃).aMDual, ν ∉ (𝕃).chiSlice := by
    by_contra! h
    exact hne (top_le_iff.1 fun x _ => h x)
  rw [(𝕃).mem_chiSlice_iff, not_forall] at hν
  obtain ⟨a, ha⟩ := hν
  let D := D₀.unramTwist (𝕃) (𝕃).isLevi ν
  have hact (b : ↥(𝔾).AG) : (D₀.σ.twist ((𝕃).charQuot (𝕃).isLevi ν)).ρ (QuotientGroup.mk
      (⟨(b : ↥(𝔾).G), (𝔾).AG_le_whittB D₀.FW D₀.FV b.property⟩ : ↥D₀.P)) =
      ((𝕃).unitaryUnramChar ν ((𝕃).ofAG b) : ℂ) • 1 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hch : (𝕃).charQuot (𝕃).isLevi ν (QuotientGroup.mk
        (⟨(b : ↥(𝔾).G), (𝔾).AG_le_whittB D₀.FW D₀.FV b.property⟩ : ↥D₀.P)) =
        (𝕃).unitaryUnramChar ν ((𝕃).ofAG b) := by
      change (𝕃).unitaryUnramChar ν ((𝕃).isLevi.proj ⟨((𝕃).ofAG b : ↥(𝔾).G),
        (𝕃).isLevi.le ((𝕃).ofAG b).property⟩) = _
      rw [(𝕃).isLevi.proj_coe]
    change (((𝕃).charQuot (𝕃).isLevi ν (QuotientGroup.mk _) : Circle) : ℂ) • D₀.σ.ρ _ v =
      ((𝕃).unitaryUnramChar ν ((𝕃).ofAG b) : ℂ) • v
    rw [hch]
    have h0 (q : (𝔾).LeviQuot D₀.FW D₀.FV) : D₀.σ.ρ q v = v := one_smul ℂ v
    rw [h0]
    rfl
  have hne_op : (D₀.σ.twist ((𝕃).charQuot (𝕃).isLevi ν)).ρ (QuotientGroup.mk
      (⟨(a : ↥(𝔾).G), (𝔾).AG_le_whittB D₀.FW D₀.FV a.property⟩ : ↥D₀.P)) ≠ (1 : ℂ) • 1 := by
    rw [hact a]
    intro heq
    have h1 := DFunLike.congr_fun heq (1 : ℂ)
    change ((𝕃).unitaryUnramChar ν ((𝕃).ofAG a) : ℂ) • (1 : ℂ) = (1 : ℂ) • (1 : ℂ) at h1
    simp only [smul_eq_mul, mul_one] at h1
    exact ha (Circle.ext h1)
  refine ⟨ν, (ParIndData.hasCentralChar_parInd_iff_sigma (D := D)).2 hact, fun htriv => ?_,
    a, hne_op⟩
  exact hne_op ((ParIndData.hasCentralChar_parInd_iff_sigma (D := D)).1 htriv a)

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

/-- **Thesis Cor. 9.5.1(i) on `gl2Data`** (proper Borel subgroup `P ≠ G`, nonzero twist `gl2Nu0`):
`m(i_P^G(σ_{iν₀})) = m(σ')` for the `G̃`-factor `σ'` of `σ_{iν₀}`. -/
theorem gl2_mult_parInd_eq_mult_leviFactor (ψ : NontrivialAddChar F) :
    let D := (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).unramTwist
      (𝕃) (𝕃).isLevi (gl2Nu0 (F := F)).val
    ∃ (d' : GGPData F) (σ' : UnitaryRep ↥d'.G),
      IsTempered σ' ∧ (𝔾).IsLeviFactor D.FW D.FV d' D.σ σ' ∧
        mult ψ (𝔾) ((𝔾).parInd D) = mult ψ d' σ' := by
  intro D
  have hD := (gl2_isTempIndData_unramTwist (F := F)).2
  obtain ⟨d', ι, σ', hι, hσ', T, hT⟩ := exists_leviEmbedding_factor (𝔾) hD
  exact ⟨d', σ', hσ', ⟨ι, hι, T, hT⟩,
    mult_parInd_eq_mult_leviFactor_padic ψ (𝔾) hD hσ' ⟨ι, hι, T, hT⟩⟩

/-! ## Non-degenerate anisotropic pair (`dim W = 2`, `dim V = 3`, `r = 0`) -/

/-- **Non-degenerate check of Thesis Theorem 9.2.1 (`𝓛_π ≠ 0 ↔ m(π) ≠ 0`) on both truth values**:
reuses `exists_isTempered_Lpi_eq_zero` (`dim W = 2, dim V = 3, r = 0, H ≠ A_{G,H}`), where `m` and
`𝓛` are computed directly on both `σ₀` (`m ≠ 0, 𝓛 ≠ 0`) and `σ₁` (`m = 0, 𝓛 = 0`), and checks that
`LpiNeZero_of_mult_ne_zero` and `LpiNeZero_iff_mult_ne_zero` agree with both values. -/
theorem anisotropic_LpiNeZero_iff_mult_ne_zero (ψ : NontrivialAddChar F) :
    ∃ (d : GGPData F) (χ₀ χ₁ : CentralCharOn d) (IW : d.IwasawaDatum)
      (σ₀ σ₁ : UnitaryRep ↥d.G),
      d.m = 2 ∧ d.r = 0 ∧ (∃ h ∈ d.H, h ∉ d.AGH) ∧
      IsTempCC d χ₀ σ₀ ∧ IsTempCC d χ₁ σ₁ ∧
      (mult ψ d σ₀ ≠ 0 ∧ d.LpiNeZero χ₀ ψ IW σ₀) ∧
      (mult ψ d σ₁ = 0 ∧ ¬ d.LpiNeZero χ₁ ψ IW σ₁) := by
  obtain ⟨d, σ₀, σ₁, hm, hr, hHne, hσ₀, hσ₁, hAGH₀, hAGH₁, hm₀, hm₁, hL₀, hL₁⟩ :=
    exists_isTempered_Lpi_eq_zero (F := F) ψ
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  let χ₀ := centralCharOf d σ₀ hσ₀ hAGH₀
  let χ₁ := centralCharOf d σ₁ hσ₁ hAGH₁
  have hCC₀ : IsTempCC d χ₀ σ₀ := centralCharOf_spec d σ₀ hσ₀ hAGH₀
  have hCC₁ : IsTempCC d χ₁ σ₁ := centralCharOf_spec d σ₁ hσ₁ hAGH₁
  -- Both `LpiNeZero` values agree with the direct integral computations `hL₀`, `hL₁`.
  have _ : d.LpiNeZero χ₀ ψ IW σ₀ := hL₀ χ₀ IW hCC₀.isTemperedChi
  have _ : ¬ d.LpiNeZero χ₁ ψ IW σ₁ := hL₁ χ₁ IW hCC₁.isTemperedChi
  exact ⟨d, χ₀, χ₁, IW, σ₀, σ₁, hm, hr, hHne, hCC₀, hCC₁,
    ⟨hm₀, LpiNeZero_of_mult_ne_zero ψ IW hCC₀ hm₀⟩,
    ⟨hm₁, (LpiNeZero_iff_mult_ne_zero ψ IW hCC₁).not.2 (not_not.2 hm₁)⟩⟩

end GSpinGGP.LpiNonvanishingAudit
