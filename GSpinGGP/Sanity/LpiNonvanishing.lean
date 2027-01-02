/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.LpiSmooth
import GSpinGGP.Sanity.TemperedInduction
import GSpinGGP.Sanity.ToyThetaF
import GSpinGGP.TraceFormula.LpiNonvanishing

/-!
# Checks of `m(π) ≠ 0 ⇒ 𝓛_π ≠ 0` and of its ingredients

`toyD` is the degenerate datum with `G = A_G` (`r = 0`, `G/A_G` and `H\G/A_G` have one point); on
`gl2Data` (`G = GL₁ × GSpin₃`, `r = 1`) the datum `gl2Levi` has `M` a maximal torus and `P` a
Borel subgroup.

* `toyD_LpiNeZero_of_mult_ne_zero` (**degenerate only**): on `toyD`, all hypotheses of
  `LpiNeZero_of_mult_ne_zero_of_twist_invariance` hold for `π = 1`, including the invariance under
  twists (trivial since `(a_M^G)^* = 0`); the conclusion agrees with `toyD_Lpi_trivialRep`.
* `toyD_integral_form_mul_schwartz_eq_HGQuot` (**degenerate only**): on `toyD`, the integral over
  `H\G/A_G` is `vol(G/A_G) ℓ(e) f(1)`.  It is obtained from
  `integral_form_mul_schwartz_eq_HGQuot` and the value of the integral over `G/A_G`, not computed
  independently.
* `gl2_isProperFlagPair_of_aMGDual_ne_bot` (non-degenerate): `(a_M^G)^* ≠ 0` for `gl2Levi`, and
  `P ≠ G`.
* `gl2_exists_charQuot_ne_one` (non-degenerate): for `gl2Levi` there are a Levi embedding `ι` and
  `x ∈ (a_M^G)^*` such that `e^{i⟨x, H_M(·)⟩}` is not trivial on `P/U`, but is trivial on the image
  of `ι`.
* `gl2_exists_aligned` (non-degenerate): the alignment of flags, for the Borel subgroup `w B w⁻¹`
  and the Levi datum `gl2Levi` of `B`, whose flags are different.

Not covered: a non-degenerate example of `LpiNeZero_of_mult_ne_zero_of_twist_invariance`,
`integrable_form_mul_schwartz` or `integral_form_mul_schwartz_eq_HGQuot`.  This needs an explicit
irreducible tempered `π` on a datum with `P ≠ G`, such as `gl2Data`, with a nonzero form in
`Hom_H(π^∞, ξ)`, which the library does not construct.  The formulas `integral_form_mul_eq_apply`,
`xiIntegral_wavePacketChi`, `xiIntegral_wavePacketChi_translate` and `form_apply_eq_integral_LpiOp`
have no check of their own and are used only through `toyD_LpiNeZero_of_mult_ne_zero`.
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

/-- **The theorem on the toy datum**: `m(1) ≠ 0`, and the theorem gives `𝓛_1 ≠ 0`, with all its
hypotheses proved. -/
theorem toyD_LpiNeZero_of_mult_ne_zero (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    mult ψ (𝕋) (trivialRep ↥(𝕋).G) ≠ 0 ∧
      (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW (trivialRep ↥(𝕋).G) := by
  have hs (a : (trivialRep ↥(𝕋).G).H) : a ∈ localSmoothVectors F (trivialRep ↥(𝕋).G) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u a⟩
  have hm : mult ψ (𝕋) (trivialRep ↥(𝕋).G) ≠ 0 :=
    (𝕋).mult_ne_zero_of_Lpi_ne_zero ψ IW toyD_trivialRep_isTempCC.isTemperedChi
      (hs (1 : ℂ)) (hs (1 : ℂ)) (by rw [toyD_Lpi_trivialRep ψ IW 1 1]; simp)
  refine ⟨hm, LpiNeZero_of_mult_ne_zero_of_twist_invariance ψ IW toyD_trivialRep_isTempCC hm ?_⟩
  intro L D hL _ _ _ _ ν _ x
  have hx : (x : L.aMDual) = 0 := (Submodule.eq_bot_iff _).1 (toyD_aMGDual_eq_bot L) _ x.property
  rw [hx, add_zero]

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

end GSpinGGP.LpiNonvanishingAudit
