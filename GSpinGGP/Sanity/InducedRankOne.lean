/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.InducedRankOne
import GSpinGGP.Sanity.LpiSmooth

/-!
# Sanity checks for rank-one `𝓛_{π_ν}`, `T²`, regular twists, and `m(i_P^G(σ)) ≤ 1`

Non-vacuous probes on the proper parabolic induction datum `gl2Data` / `gl2Levi`
(`G = GL₁ × GSpin₃`, `M = GL₁ × GL₁ × GL₁`, `(a_M^G)^*` nontrivial by `gl2_aMGDual_nontrivial`,
`σ = 1` square-integrable modulo `A_M(F)` and NOT `G`-regular by `gl2_hypotheses`) and on `toyD`:

* `gl2_isTempered_and_weaklyContainedIn`: `D.leviRep` is tempered and `D.σ` is weakly contained
  in `leftRegular (P/U)`, derived solely from `gl2_hypotheses.1` (standard axioms only).
* `gl2_dense_isGRegular_and_exists`: in the nontrivial twist space `(a_M^G)^*`, the `G`-regular
  twists are dense and in particular there exists a nonzero `x ∈ (a_M^G)^*` such that
  `(D.unramTwist 𝕃 hL x).leviRep` is `G`-regular, even though `D.leviRep` at `x = 0` is NOT
  `G`-regular (`gl2_hypotheses.2`), proved using standard axioms only.
* `gl2_wavePacketChi_LpiOp_smul`: `ParIndData.hypotheses_LpiOp_smul_section` feeds
  `T²_ν = 𝓛_{π_ν}(π_ν(f₁)) • π_ν(f₀)` directly into `ParIndData.exists_wavePacketChi` on the
  proper parabolic `gl2Data` / `gl2Levi` for arbitrary test functions `f₀, f₁ ∈ C_c^∞(G(F))`,
  with no `heq`, `hσ_adm`, or weak-containment hypothesis supplied by the caller.
* `gl2_Lpi_mul_Lpi_everywhere` and `gl2_LpiOp_LpiSandwichOn`: rank at most one on
  `localSmoothVectors F π_ν` at every `ν ∈ (𝕃).chiSlice` and on `gl2Data.parInd D` itself
  (at the non-`G`-regular point `ν = 0`), plus `𝓛_{π_ν}(S L_{π_ν} T) = 𝓛_{π_ν}(S) 𝓛_{π_ν}(T)`.
* `gl2_mult_parInd_le_one`: `mult ψ gl2Data (gl2Data.parInd D) ≤ 1` from `h921` on irreducible
  subrepresentations of `gl2Data.parInd D`.
* `toyD_mult_parInd_le_one_unconditional`: on `toyD` (`P = G`, `σ = 1`), `h921` is discharged
  explicitly via `toyD_Lpi_trivialRep`, exercising `mult_parInd_le_one_of_isSquareIntegrable`
  with all hypotheses satisfied.
-/

open MeasureTheory Topology Filter Module GSpinGGP GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Proper parabolic probes on `gl2Data` / `gl2Levi` -/

section GL2InducedRankOne

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))

private local instance gl2_G_locallyCompact : LocallyCompactSpace ↥(𝔾).G :=
  (𝔾).instLocallyCompactSpaceG

private local instance gl2_M_locallyCompact : LocallyCompactSpace ↥(𝕃).M :=
  (𝕃).isLevi.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace

private local instance gl2_whittU_normal :
    (((𝔾).whittU (gl2Flag (F := F)).FW (gl2Flag (F := F)).FV).subgroupOf
      ((𝔾).whittB (gl2Flag (F := F)).FW (gl2Flag (F := F)).FV)).Normal :=
  (𝔾).whittU_normal _ _

private local instance gl2_Mamb_locallyCompact :
    LocallyCompactSpace ↥(gl2Flag (F := F)).Mamb :=
  subgroup_locallyCompactSpace_of_isClosed F (𝔾).ambient _ (gl2Flag (F := F)).isClosed_Mamb

private local instance gl2_Mamb_secondCountable :
    SecondCountableTopology ↥(gl2Flag (F := F)).Mamb :=
  subgroup_secondCountableTopology F (𝔾).ambient (gl2Flag (F := F)).Mamb

private local instance gl2ParInd_whittU_normal :
    (((𝔾).whittU (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FW
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FV).subgroupOf
      ((𝔾).whittB (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FW
        (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FV)).Normal :=
  (𝔾).whittU_normal _ _

private local instance gl2ParInd_leviQuot_locallyCompact :
    LocallyCompactSpace ((𝔾).LeviQuot
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FW
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FV) :=
  (gl2Flag (F := F)).equivLeviQuot.toHomeomorph.isOpenQuotientMap.locallyCompactSpace

private local instance gl2ParInd_leviQuot_secondCountable :
    SecondCountableTopology ((𝔾).LeviQuot
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FW
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FV) :=
  (gl2Flag (F := F)).equivLeviQuot.symm.toHomeomorph.isEmbedding.secondCountableTopology

private local instance gl2ParInd_leviQuot_t2 :
    T2Space ((𝔾).LeviQuot
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FW
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FV) :=
  (𝔾).t2Space_leviQuot _ _

private local instance gl2ParInd_leviQuot_measurable :
    MeasurableSpace ((𝔾).LeviQuot
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FW
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FV) :=
  (𝔾).measurableSpace_leviQuot _ _

private local instance gl2ParInd_leviQuot_borel :
    BorelSpace ((𝔾).LeviQuot
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FW
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one).FV) :=
  (𝔾).borelSpace_leviQuot _ _

/-- Shared `HasCentralChar` for `gl2ParIndData 1` with `χ = 1`. -/
private theorem gl2_hasCentralChar_one :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    HasCentralChar ((𝔾).parInd D) (𝔾).AG
      (fun a => (((CentralCharOn.one (𝔾)).toHom a : Circle) : ℂ)) := by
  intro D
  exact WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v

/-- **Square-integrable ⇒ tempered and weakly contained in `leftRegular`** on `gl2Data` /
`gl2Levi`, derived directly from `gl2_hypotheses.1` (standard axioms only). -/
theorem gl2_isTempered_and_weaklyContainedIn :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    IsTempered (D.leviRep (𝕃).isLevi) ∧
    WeaklyContainedIn D.σ (leftRegular ((𝔾).LeviQuot D.FW D.FV)) :=
  ⟨(gl2_hypotheses (F := F)).1.isTempered,
    ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable _ (𝕃) (𝕃).isLevi
      (gl2_hypotheses (F := F)).1⟩

/-- **Density and non-vacuous existence of `G`-regular twists** on `gl2Data` / `gl2Levi`
(standard axioms only): although `ν = 0` is NOT `G`-regular (`gl2_hypotheses.2`), the `G`-regular
twists are dense in the nontrivial space `(a_M^G)^*`, so a nonzero `G`-regular twist exists. -/
theorem gl2_dense_isGRegular_and_exists :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    Dense {x : ↥(𝕃).aMGDual |
      IsGRegular (𝕃).M ((D.unramTwist (𝕃) (𝕃).isLevi x.val).leviRep (𝕃).isLevi)} ∧
    ¬ IsGRegular (𝕃).M (D.leviRep (𝕃).isLevi) ∧
    ∃ x : ↥(𝕃).aMGDual, x ≠ 0 ∧
      IsGRegular (𝕃).M ((D.unramTwist (𝕃) (𝕃).isLevi x.val).leviRep (𝕃).isLevi) := by
  intro D
  have hdense0 := D.dense_isGRegular_unramTwist_shift (𝕃) (𝕃).isLevi (gl2_hypotheses (F := F)).1 0
  have hdense : Dense {x : ↥(𝕃).aMGDual |
      IsGRegular (𝕃).M ((D.unramTwist (𝕃) (𝕃).isLevi x.val).leviRep (𝕃).isLevi)} := by
    simpa only [zero_add] using hdense0
  have hnot0 : ¬ IsGRegular (𝕃).M (D.leviRep (𝕃).isLevi) := (gl2_hypotheses (F := F)).2
  have hne : ({x : ↥(𝕃).aMGDual |
      IsGRegular (𝕃).M ((D.unramTwist (𝕃) (𝕃).isLevi x.val).leviRep (𝕃).isLevi)}).Nonempty :=
    hdense.nonempty
  obtain ⟨x, hx⟩ := hne
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    have heq : ((D.unramTwist (𝕃) (𝕃).isLevi 0).leviRep (𝕃).isLevi).IsEquivalent
        (D.leviRep (𝕃).isLevi) := by
      have h1 := D.isEquivalent_comap_unramTwist (𝕃) (𝕃).isLevi 0
      refine h1.trans ⟨LinearIsometryEquiv.refl ℂ _, fun m v => ?_⟩
      change ((𝕃).unitaryUnramChar 0 m : ℂ) • (D.leviRep (𝕃).isLevi).ρ m v = _
      rw [(𝕃).unitaryUnramChar_zero]
      simp; rfl
    exact hnot0 ((isGRegular_congr heq).1 hx)
  exact ⟨hdense, hnot0, x, hx0, hx⟩

/-- The conclusion of `ParIndData.exists_wavePacketChi` applied to the section
`T²_ν = 𝓛_{π_ν}(π_ν(f₁)) • π_ν(f₀)` built from arbitrary test functions `f₀, f₁ ∈ C_c^∞(G(F))`
with `χ = 1`. -/
def HasLpiOpSmulWavePackets {d : GGPData F} (L : d.ReducedLeviDatum) (D : d.ParIndData)
    (hL : d.IsLevi D.FW D.FV L.M) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) : Prop :=
  ∀ (m : Measure d.GmodAG) [m.IsHaarMeasure],
    ∃ μ : L.aMDual → ℝ,
      ∀ {f₀ f₁ : ↥d.G → ℂ}, f₀ ∈ testFunctions ↥d.G → f₁ ∈ testFunctions ↥d.G →
        let T₂ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H := fun ν =>
          d.LpiOp (CentralCharOn.one d) ψ IW
            (d.parInd (D.unramTwist L hL ν))
            (D.twistConj L hL ν (D.testSection L hL f₁ ν)) •
            D.testSection L hL f₀ ν
        (∀ IW' : d.IwasawaDatum,
          D.wavePacketChi L hL μ T₂ ∈ d.HCSchwartzChi (CentralCharOn.one d) IW') ∧
        ∀ ν ∈ L.chiSlice,
          ∀ v ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
          ∀ w ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
            ∫ q : d.GmodAG,
              D.wavePacketChi L hL μ T₂ (Quotient.out q) *
                ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
              d.LpiOp (CentralCharOn.one d) ψ IW
                (d.parInd (D.unramTwist L hL ν))
                (opOf (d.parInd (D.unramTwist L hL ν)) f₁) *
              ⟪w, opOf (d.parInd (D.unramTwist L hL ν)) f₀ v⟫_ℂ

/-- Generic instantiation of `ParIndData.exists_wavePacketChi` on `hypotheses_LpiOp_smul_section`
for any square-integrable `σ` with `χ = 1` (no `heq`, `hσ_adm`, or weak-containment hypothesis). -/
theorem hasLpiOpSmulWavePackets_of_isSquareIntegrable {d : GGPData F} (L : d.ReducedLeviDatum)
    (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG
      (fun a => (((CentralCharOn.one d).toHom a : Circle) : ℂ))) :
    HasLpiOpSmulWavePackets L D hL ψ IW := by
  intro m _
  obtain ⟨μ, -, -, -, hwp⟩ := ParIndData.exists_wavePacketChi (hL := hL)
    hsq (CentralCharOn.one d) hχ m
  refine ⟨μ, fun {f₀ f₁} hf₀ hf₁ => ?_⟩
  obtain ⟨hT₀_cd, ⟨K₀, hK₀o, hT₀_bi⟩, hT₀_inv⟩ :=
    WavePacketChiAudit.hypotheses_testSection (L := L) (D := D) (hL := hL) hf₀
  obtain ⟨hT₁_cd, ⟨K₁, hK₁o, hT₁_bi⟩, hT₁_inv⟩ :=
    WavePacketChiAudit.hypotheses_testSection (L := L) (D := D) (hL := hL) hf₁
  let K' : Subgroup ↥d.G := K₀ ⊓ K₁
  have hK'o : IsOpen (K' : Set ↥d.G) := hK₀o.inter hK₁o
  have hT₀_bi' : D.IsBiInvariantSectionOn L hL L.chiSlice K'
      (D.testSection L hL f₀) := fun ν hν k hk => hT₀_bi ν hν k hk.1
  have hT₁_bi' : D.IsBiInvariantSectionOn L hL L.chiSlice K'
      (D.testSection L hL f₁) := fun ν hν k hk => hT₁_bi ν hν k hk.2
  obtain ⟨hT₂_cd, hT₂_bi, hT₂_inv⟩ := D.hypotheses_LpiOp_smul_section L hL
    hsq ψ IW hχ hK'o hT₀_cd hT₁_cd hT₀_bi' hT₁_bi' hT₀_inv hT₁_inv
  obtain ⟨hsch, hint⟩ := hwp _ hT₂_cd ⟨K', hK'o, hT₂_bi⟩ hT₂_inv
  refine ⟨hsch, fun ν hν v hv w hw => ?_⟩
  rw [(hint ν hν v hv w hw).2]
  have hconj : ∀ (c : ℂ) (T : (d.parInd D).H →L[ℂ] (d.parInd D).H),
      D.twistConj L hL ν (c • T) = c • D.twistConj L hL ν T := fun c T =>
    ContinuousLinearMap.ext fun u => by simp [ParIndData.twistConj_apply]
  rw [hconj, D.twistConj_testSection, D.twistConj_testSection]
  simp [inner_smul_right]

/-- **Wave packet for `T²_ν = 𝓛_{π_ν}(π_ν(f₁)) • π_ν(f₀)` on a proper parabolic subgroup**
(`gl2Data` / `gl2Levi`, `σ = 1`, `χ = 1`): `ParIndData.hypotheses_LpiOp_smul_section` discharges
smoothness, `K'`-bi-invariance, and intertwining invariance directly from `gl2_hypotheses.1`
(no `heq`, `hσ_adm`, or weak-containment hypothesis needed), feeding `T²` straight into
`ParIndData.exists_wavePacketChi`. -/
theorem gl2_wavePacketChi_LpiOp_smul (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum) :
    HasLpiOpSmulWavePackets (𝕃) (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)
      (𝕃).isLevi ψ IW :=
  hasLpiOpSmulWavePackets_of_isSquareIntegrable (𝕃) _ (𝕃).isLevi ψ IW
    (gl2_hypotheses (F := F)).1 (gl2_hasCentralChar_one (F := F))

/-- **Rank at most one everywhere on `(𝕃).chiSlice` and at `ν = 0`** on `gl2Data` / `gl2Levi`
(note `ν = 0` is NOT `G`-regular by `gl2_hypotheses.2`). -/
theorem gl2_Lpi_mul_Lpi_everywhere (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    (∀ ν ∈ (𝕃).chiSlice,
      ∀ a ∈ localSmoothVectors F ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)),
      ∀ b ∈ localSmoothVectors F ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)),
      ∀ c ∈ localSmoothVectors F ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)),
      ∀ e ∈ localSmoothVectors F ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)),
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) a b *
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) c e =
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) a e *
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) c b) ∧
    (∀ a ∈ localSmoothVectors F ((𝔾).parInd D),
      ∀ b ∈ localSmoothVectors F ((𝔾).parInd D),
      ∀ c ∈ localSmoothVectors F ((𝔾).parInd D),
      ∀ e ∈ localSmoothVectors F ((𝔾).parInd D),
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) a b *
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) c e =
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) a e *
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) c b) :=
  ⟨fun _ hν _ ha _ hb _ hc _ he =>
      ParIndData.Lpi_mul_Lpi_of_isSquareIntegrable _ (𝕃) (𝕃).isLevi
        (gl2_hypotheses (F := F)).1 ψ IW (gl2_hasCentralChar_one (F := F)) hν
        ha hb hc he,
    fun _ ha _ hb _ hc _ he =>
      ParIndData.Lpi_mul_Lpi_parInd_of_isSquareIntegrable _ (𝕃) (𝕃).isLevi
        (gl2_hypotheses (F := F)).1 ψ IW (gl2_hasCentralChar_one (F := F))
        ha hb hc he⟩

/-- **Multiplicity at most one on `gl2Data` / `gl2Levi`** (Item 4 probe, given `h921`). -/
theorem gl2_mult_parInd_le_one (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (h921 : let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
      ∀ (W : Submodule ℂ ((𝔾).parInd D).H) (hW : IsClosed (W : Set ((𝔾).parInd D).H))
        (hWi : ∀ g, ∀ v ∈ W, ((𝔾).parInd D).ρ g v ∈ W),
        (((𝔾).parInd D).subrep W hW hWi).IsIrreducible →
        mult ψ (𝔾) (((𝔾).parInd D).subrep W hW hWi) ≠ 0 →
        ∃ a ∈ localSmoothVectors F (((𝔾).parInd D).subrep W hW hWi),
        ∃ b ∈ localSmoothVectors F (((𝔾).parInd D).subrep W hW hWi),
          (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW (((𝔾).parInd D).subrep W hW hWi) a b ≠ 0) :
    mult ψ (𝔾) ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)) ≤ 1 :=
  ParIndData.mult_parInd_le_one_of_isSquareIntegrable _ (𝕃) (𝕃).isLevi
    (gl2_hypotheses (F := F)).1 ψ IW (gl2_hasCentralChar_one (F := F)) h921

end GL2InducedRankOne

/-! ## 2. Unconditional Item 4 probe on `toyD` (`h921` discharged via `toyD_Lpi_trivialRep`) -/

section ToyInducedRankOne

local notation "𝕋" => (toyD (F := F))

/-- **Unconditional Item 4 probe on `toyD`**: `mult ψ toyD (toyD.parInd toyTrivData) ≤ 1`,
exercising `ParIndData.mult_parInd_le_one_of_isSquareIntegrable` with `h921` discharged explicitly
from `toyD_Lpi_trivialRep` (no unproved `h921` hypothesis left open). -/
theorem toyD_mult_parInd_le_one_unconditional (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    mult ψ (𝕋) ((𝕋).parInd (toyTrivData (F := F))) ≤ 1 := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  let D := toyTrivData (F := F)
  have hL : (𝕋).IsLevi D.FW D.FV L.M := by have := L.isLevi; rwa [hW, hV] at this
  have hsq : L.IsSquareIntegrable (D.leviRep hL) := by
    have heq : (D.leviRep hL).IsEquivalent (trivialRep ↥L.M) :=
      ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩
    exact (L.isSquareIntegrable_congr heq).2 (toyD_isSquareIntegrable L)
  have hσ_triv : ∀ q (v : D.σ.H), D.σ.ρ q v = v := fun q v => trivialRep_ρ_apply _ q v
  have hχ : HasCentralChar ((𝕋).parInd D) (𝕋).AG
      (fun a => (((CentralCharOn.one (𝕋)).toHom a : Circle) : ℂ)) :=
    WavePacketChiAudit.hasCentralChar_parInd_of_trivial D hσ_triv
  -- `toyD.parInd D` is 1-dimensional and unitarily equivalent to `trivialRep`, where `Lpi 1 1 = 1`.
  have hP : ∀ g : ↥(𝕋).G, g ∈ D.P := fun g => by
    change g ∈ (𝕋).whittB (emptyFlag _) (emptyFlag _)
    rw [whittB_emptyFlag]; trivial
  have hU_triv : (trivialRep ↥(𝕋).G).IsEquivalent ((𝕋).parInd D) := by
    have hD_triv : ∀ g, ((𝕋).parInd D).ρ g = ContinuousLinearMap.id ℂ _ := fun g => by
      refine ContinuousLinearMap.ext fun v => ?_
      change D.rho g v = v
      induction v using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (D.rho g).continuous continuous_id
      | ih f =>
        rw [D.rho_coe]
        refine congrArg _ (Subtype.ext (funext fun x => ?_))
        change D.toFun f (x * g) = D.toFun f x
        rw [toyD_G_comm x g]
        let gP : ↥D.P := ⟨g, hP g⟩
        have h1 := D.apply_mul_of_mem (D.toFun_mem f) gP x
        rw [h1, toyD_delta D gP, Real.sqrt_one, Complex.ofReal_one, one_smul]
        exact hσ_triv _ _
    let e0 : D.σ.H := (1 : ℂ)
    let e1 : D.Pre := ⟨fun _ => e0, ⟨fun p _ => by
      rw [toyD_delta D p, Real.sqrt_one, Complex.ofReal_one, one_smul]
      exact (hσ_triv (QuotientGroup.mk p) e0).symm, continuous_const⟩⟩
    have he1 : D.toFun e1 1 ≠ 0 := show (1 : ℂ) ≠ 0 from one_ne_zero
    have hf_eq : ∀ f : D.Pre, ∃ c : ℂ, f = c • e1 := fun f => by
      let c : ℂ := D.toFun f 1
      refine ⟨c, Subtype.ext (funext fun g => ?_)⟩
      let gP : ↥D.P := ⟨g, hP g⟩
      have h1 := D.apply_mul_of_mem (D.toFun_mem f) gP 1
      rw [mul_one, toyD_delta D gP, Real.sqrt_one, Complex.ofReal_one, one_smul] at h1
      change D.toFun f g = c • e0
      have h2 : D.toFun f g = D.toFun f 1 := h1.trans (hσ_triv (QuotientGroup.mk gP) _)
      exact h2.trans (show c = c * (1 : ℂ) from (mul_one c).symm)
    have he1_ne : (e1 : D.Hil) ≠ 0 := fun h0 => by
      have hn : ‖e1‖ = 0 := by
        rw [← UniformSpace.Completion.norm_coe]; exact (congrArg norm h0).trans norm_zero
      exact he1 (congrFun (congrArg Subtype.val (D.eq_zero_of_norm_eq_zero hn)) 1)
    have hspan : ∀ w : ((𝕋).parInd D).H, ∃ c : ℂ, w = c • (e1 : D.Hil) := by
      let S₀ : Submodule ℂ D.Hil := Submodule.span ℂ {(e1 : D.Hil)}
      have hall₀ : ∀ w : D.Hil, w ∈ S₀ := fun w => by
        induction w using UniformSpace.Completion.induction_on with
        | hp => exact S₀.isClosed_of_finiteDimensional
        | ih f =>
          obtain ⟨c, rfl⟩ := hf_eq f
          rw [UniformSpace.Completion.coe_smul]
          exact S₀.smul_mem c (Submodule.subset_span (Set.mem_singleton _))
      intro w
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hall₀ w)
      exact ⟨c, hc.symm⟩
    let e1H : ((𝕋).parInd D).H := (e1 : D.Hil)
    have he1H_ne : e1H ≠ 0 := he1_ne
    let v₀ : ((𝕋).parInd D).H := ((‖e1H‖⁻¹ : ℝ) : ℂ) • e1H
    have hv₀_norm : ‖v₀‖ = 1 := by
      change ‖((‖e1H‖⁻¹ : ℝ) : ℂ) • e1H‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 he1H_ne)]
    let S : Submodule ℂ ((𝕋).parInd D).H := Submodule.span ℂ {v₀}
    have htop : S = ⊤ := eq_top_iff.2 fun w _ => by
      obtain ⟨c, rfl⟩ := hspan w
      refine Submodule.mem_span_singleton.2 ⟨c * (‖e1H‖ : ℂ), ?_⟩
      change (c * (‖e1H‖ : ℂ)) • (((‖e1H‖⁻¹ : ℝ) : ℂ) • e1H) = c • e1H
      rw [smul_smul, mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 he1H_ne), Complex.ofReal_one, mul_one]
    let toTop : ↥S ≃ₗᵢ[ℂ] ((𝕋).parInd D).H :=
      { toLinearEquiv := LinearEquiv.ofTop _ htop
        norm_map' := fun _ => rfl }
    let U : (trivialRep ↥(𝕋).G).H ≃ₗᵢ[ℂ] ((𝕋).parInd D).H :=
      (LinearIsometryEquiv.refl ℂ ℂ).trans
        ((LinearIsometryEquiv.toSpanUnitSingleton v₀ hv₀_norm).trans toTop)
    exact ⟨U, fun g z => by rw [trivialRep_ρ_apply, hD_triv g, ContinuousLinearMap.id_apply]⟩
  refine D.mult_parInd_le_one_of_isSquareIntegrable L hL hsq ψ IW hχ fun W hW hWi hirr _ => ?_
  obtain ⟨U, hU⟩ := hU_triv
  have : Nontrivial W := hirr.1
  obtain ⟨w, hw0⟩ := exists_ne (0 : W)
  -- `w` is a nonzero multiple of `U 1`, so `Lpi (subrep W) w w ≠ 0`.
  let z : ℂ := U.symm w.val
  have hz0 : z ≠ 0 := fun h0 => hw0 (Subtype.ext (by
    have h1 : U (U.symm w.val) = U 0 := congrArg U h0
    rwa [U.apply_symm_apply, map_zero] at h1))
  have hw_sm : w ∈ localSmoothVectors F (((𝕋).parInd D).subrep W hW hWi) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    refine (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun g _ => Subtype.ext ?_⟩
    change ((𝕋).parInd D).ρ g w.val = w.val
    have := hU g (U.symm w.val)
    rw [trivialRep_ρ_apply, U.apply_symm_apply] at this
    exact this.symm
  refine ⟨w, hw_sm, w, hw_sm, ?_⟩
  have hmap1 := (𝕋).Lpi_map (π := ((𝕋).parInd D).subrep W hW hWi) (χ := CentralCharOn.one (𝕋))
    ψ IW W.subtypeₗᵢ w w fun _ _ => rfl
  have hmap2 := (𝕋).Lpi_map (χ := CentralCharOn.one (𝕋)) ψ IW U.toLinearIsometry
    (U.symm w.val) (U.symm w.val) hU
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, U.apply_symm_apply] at hmap2
  rw [← hmap1]
  change (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW ((𝕋).parInd D) w.val w.val ≠ 0
  rw [hmap2]
  change (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW (trivialRep ↥(𝕋).G) z z ≠ 0
  rw [toyD_Lpi_trivialRep ψ IW z z]
  exact mul_ne_zero hz0 (star_ne_zero.2 hz0)

end ToyInducedRankOne

end GSpinGGP.Sanity
