/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndRegular
import GSpinGGP.TraceFormula.InducedRankOne
import GSpinGGP.Sanity.LpiSmooth

/-!
# Sanity checks for rank-one `𝓛_{π_ν}`, `T²`, regular twists, and `m(i_P^G(σ)) ≤ 1`

Non-vacuous probes on the proper parabolic induction datum `gl2Data` / `gl2Levi`
(`G = GL₁ × GSpin₃`, `M = GL₁ × GL₁ × GL₁`, `(a_M^G)^*` nontrivial by `gl2_aMGDual_nontrivial`,
`σ = 1` square-integrable modulo `A_M(F)` and NOT `G`-regular by `gl2_hypotheses`) and on `toyD`:

* `gl2_isTempered_and_weaklyContainedIn`: `D.leviRep` is tempered and `D.σ` is weakly contained
  in `leftRegular (P/U)`, derived solely from `gl2_hypotheses.1` (standard axioms only).
* `gl2_weaklyContainedIn_parInd`: hence `gl2Data.parInd D` is weakly contained in `leftRegular G`
  (`GGPData.weaklyContainedIn_parInd` for a proper parabolic subgroup; standard axioms only).
* `weaklyContainedIn_trivialRep_iff`: the hypothesis `IsCoeffLimit (leftRegular G) 1` of
  `GGPData.weaklyContainedIn_parInd_of_isCoeffLimit_one` says that the trivial representation is
  weakly contained in `leftRegular G`.
* `gl2_dense_isGRegular_and_exists`: in the nontrivial twist space `(a_M^G)^*`, the `G`-regular
  twists are dense and in particular there exists a nonzero `x ∈ (a_M^G)^*` such that
  `(D.unramTwist 𝕃 hL x).leviRep` is `G`-regular, even though `D.leviRep` at `x = 0` is NOT
  `G`-regular (`gl2_hypotheses.2`), proved using standard axioms only.
* `gl2_wavePacketChi_LpiOp_smul`: `ParIndData.hypotheses_LpiOp_smul_section` feeds
  `T²_ν = 𝓛_{π_ν}(π_ν(f₁)) • π_ν(f₀)` directly into `ParIndData.exists_wavePacketChi` on the
  proper parabolic `gl2Data` / `gl2Levi` for arbitrary test functions `f₀, f₁ ∈ C_c^∞(G(F))`,
  with no `heq`, `hσ_adm`, or weak-containment hypothesis supplied by the caller.
* `gl2_Lpi_mul_Lpi_everywhere`: rank at most one on `localSmoothVectors F π_ν` at every
  `ν ∈ (𝕃).chiSlice` and on `gl2Data.parInd D` itself (at the non-`G`-regular point `ν = 0`).
* `gl2_mult_parInd_le_one`: `mult ψ gl2Data (gl2Data.parInd D) ≤ 1` from `h921` on irreducible
  representations embedding isometrically into `gl2Data.parInd D`.
* `gl2_mult_parInd_le_one_of_isTempCC`: the same with `h921` asked only of tempered `τ` with central
  character `χ = 1`; the weak containment of `gl2Data.parInd D` in `leftRegular G` is not a
  hypothesis.
* `toyD_mult_parInd_le_one_unconditional` and `toyD_mult_le_one_of_isometry`: on `toyD`
  (`P = G`, `σ = 1`), `h921` is discharged explicitly via `toyD_Lpi_trivialRep`, exercising both
  `ParIndData.mult_parInd_le_one_of_isSquareIntegrable` and
  `GGPData.mult_le_one_of_isometry_squareIntegrable` without an open `h921` hypothesis (still
  using the literature axioms of `mult_parInd_le_one_of_isSquareIntegrable`).
-/

open MeasureTheory Topology Filter Module GSpinGGP GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- `IsCoeffLimit (leftRegular G) 1` is weak containment of the trivial representation. -/
theorem weaklyContainedIn_trivialRep_iff {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    WeaklyContainedIn (trivialRep G) (leftRegular G) ↔
      IsCoeffLimit (leftRegular G) fun _ => 1 := by
  have key (v : ℂ) : (fun g : G => ⟪(trivialRep G).ρ g v, v⟫_ℂ) = (‖v‖ ^ 2) • fun _ => (1 : ℂ) := by
    funext g
    refine (congrArg (fun z : ℂ => ⟪z, v⟫_ℂ) (trivialRep_ρ_apply G g v)).trans ?_
    rw [inner_self_eq_norm_sq_to_K]
    simp
  refine ⟨fun h => ?_, fun h v => ?_⟩
  · simpa [key] using weaklyContainedIn_iff_isCoeffLimit.1 h (1 : ℂ)
  · have h2 : IsCoeffLimit (leftRegular G) fun g : G => ⟪(trivialRep G).ρ g v, v⟫_ℂ :=
      key v ▸ h.smul (sq_nonneg ‖(v : ℂ)‖)
    exact h2

/-! ## 1. Proper parabolic probes on `gl2Data` / `gl2Levi` -/

section GL2InducedRankOne

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))

open scoped GL2Instances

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

/-- **The representation induced from `σ = 1`** along the proper parabolic subgroup of `gl2Data` is
weakly contained in `leftRegular G` (standard axioms only). -/
theorem gl2_weaklyContainedIn_parInd :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    WeaklyContainedIn ((𝔾).parInd D) (leftRegular ↥(𝔾).G) :=
  GGPData.weaklyContainedIn_parInd _ gl2_isTempered_and_weaklyContainedIn.2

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
  obtain ⟨x, hx⟩ := hdense.nonempty
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    have heq : ((D.unramTwist (𝕃) (𝕃).isLevi 0).leviRep (𝕃).isLevi).IsEquivalent
        (D.leviRep (𝕃).isLevi) :=
      (D.isEquivalent_comap_unramTwist (𝕃) (𝕃).isLevi 0).trans ((𝕃).isEquivalent_unramTwist_zero _)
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
private theorem hasLpiOpSmulWavePackets_of_isSquareIntegrable {d : GGPData F}
    (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (hsq : L.IsSquareIntegrable (D.leviRep hL))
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

/-- **Multiplicity at most one on `gl2Data` / `gl2Levi`** (given `h921`). -/
theorem gl2_mult_parInd_le_one (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (h921 : let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
      ∀ (τ : UnitaryRep ↥(𝔾).G) (T : τ.H →ₗᵢ[ℂ] ((𝔾).parInd D).H),
        (∀ g v, T (τ.ρ g v) = ((𝔾).parInd D).ρ g (T v)) → τ.IsIrreducible → mult ψ (𝔾) τ ≠ 0 →
        ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
          (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW τ a b ≠ 0) :
    mult ψ (𝔾) ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)) ≤ 1 :=
  ParIndData.mult_parInd_le_one_of_isSquareIntegrable _ (𝕃) (𝕃).isLevi
    (gl2_hypotheses (F := F)).1 ψ IW (gl2_hasCentralChar_one (F := F)) h921

/-- **Multiplicity at most one on `gl2Data` / `gl2Levi`**, given `h921` for the irreducible tempered
representations with central character `χ = 1`. -/
theorem gl2_mult_parInd_le_one_of_isTempCC (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (h921 : ∀ τ : UnitaryRep ↥(𝔾).G, IsTempCC (𝔾) (CentralCharOn.one (𝔾)) τ → mult ψ (𝔾) τ ≠ 0 →
      ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
        (𝔾).Lpi (CentralCharOn.one (𝔾)) ψ IW τ a b ≠ 0) :
    mult ψ (𝔾) ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)) ≤ 1 :=
  ParIndData.mult_parInd_le_one_of_isSquareIntegrable_of_isTempCC _ (𝕃) (𝕃).isLevi
    (gl2_hypotheses (F := F)).1 ψ IW (gl2_hasCentralChar_one (F := F)) h921

end GL2InducedRankOne

/-! ## 2. Multiplicity-one probes on `toyD` (`h921` discharged via `toyD_Lpi_trivialRep`) -/

section ToyInducedRankOne

local notation "𝕋" => (toyD (F := F))

/-- `toyD.parInd toyTrivData` is unitarily equivalent to `trivialRep ↥toyD.G`, via
`unramTwist_zero_equiv_of_topLevi` and `twistEquiv` at `0`. -/
private theorem toyD_trivialRep_equiv_parInd
    (L : (𝕋).ReducedLeviDatum) (hM : L.M = ⊤)
    (hL : (𝕋).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M) :
    (trivialRep ↥(𝕋).G).IsEquivalent ((𝕋).parInd (toyTrivData (F := F))) := by
  let D := toyTrivData (F := F)
  have hP : ∀ g : ↥(𝕋).G, g ∈ D.P := fun g => by
    change g ∈ (𝕋).whittB (emptyFlag _) (emptyFlag _)
    rw [whittB_emptyFlag]; trivial
  have hσ_triv : ∀ q (v : D.σ.H), D.σ.ρ q v = v := fun q v => trivialRep_ρ_apply _ q v
  let e0 : D.σ.H := (1 : ℂ)
  refine (unramTwist_zero_equiv_of_topLevi L hM D hL hP toyD_G_comm
    (fun p => toyD_delta (D.unramTwist L hL 0) p) hσ_triv e0 (one_ne_zero (α := ℂ))
    fun v => ⟨v, show v = (show ℂ from v) * (1 : ℂ) from (mul_one (M := ℂ) v).symm⟩).trans
    (UnitaryRep.IsEquivalent.symm ⟨D.twistEquiv L hL 0, fun g v => ?_⟩)
  rw [← D.compactRho_zero L hL g]
  exact D.twistEquiv_compactRho L hL 0 g v

/-- Discharging `h921` on `toyD.parInd toyTrivData` via `toyD_Lpi_trivialRep`. -/
private theorem toyD_h921_parInd (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum)
    (hU_triv : (trivialRep ↥(𝕋).G).IsEquivalent ((𝕋).parInd (toyTrivData (F := F))))
    (τ : UnitaryRep ↥(𝕋).G) (T : τ.H →ₗᵢ[ℂ] ((𝕋).parInd (toyTrivData (F := F))).H)
    (hT : ∀ g v, T (τ.ρ g v) = ((𝕋).parInd (toyTrivData (F := F))).ρ g (T v))
    (hirr : τ.IsIrreducible) :
    ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
      (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW τ a b ≠ 0 := by
  obtain ⟨U, hU⟩ := hU_triv
  have : Nontrivial τ.H := hirr.1
  obtain ⟨w, hw0⟩ := exists_ne (0 : τ.H)
  let z : ℂ := U.symm (T w)
  have hz0 : z ≠ 0 := fun h0 => hw0 (T.injective (by
    rw [map_zero]
    have h1 : U (U.symm (T w)) = U 0 := congrArg U h0
    rwa [U.apply_symm_apply, map_zero] at h1))
  have hw_sm : w ∈ localSmoothVectors F τ := by
    rw [localSmoothVectors_of_isUltrametricDist]
    refine (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun g _ => T.injective ?_⟩
    rw [hT g w]
    have := hU g (U.symm (T w))
    rw [trivialRep_ρ_apply, U.apply_symm_apply] at this
    exact this.symm
  refine ⟨w, hw_sm, w, hw_sm, ?_⟩
  have hmap1 := (𝕋).Lpi_map (χ := CentralCharOn.one (𝕋)) ψ IW T w w hT
  have hmap2 := (𝕋).Lpi_map (χ := CentralCharOn.one (𝕋)) ψ IW U.toLinearIsometry
    (U.symm (T w)) (U.symm (T w)) hU
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, U.apply_symm_apply] at hmap2
  rw [← hmap1, hmap2]
  change (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW (trivialRep ↥(𝕋).G) z z ≠ 0
  rw [toyD_Lpi_trivialRep ψ IW z z]
  exact mul_ne_zero hz0 (star_ne_zero.2 hz0)

/-- **Multiplicity-one probe on `toyD` without an open `h921` hypothesis**:
`mult ψ toyD (toyD.parInd toyTrivData) ≤ 1`, exercising
`ParIndData.mult_parInd_le_one_of_isSquareIntegrable` with `h921` discharged explicitly from
`toyD_Lpi_trivialRep` (still using the literature axioms of
`mult_parInd_le_one_of_isSquareIntegrable`). -/
theorem toyD_mult_parInd_le_one_unconditional (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    mult ψ (𝕋) ((𝕋).parInd (toyTrivData (F := F))) ≤ 1 := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  let D := toyTrivData (F := F)
  have hL : (𝕋).IsLevi D.FW D.FV L.M := by have := L.isLevi; rwa [hW, hV] at this
  have hsq : L.IsSquareIntegrable (D.leviRep hL) := by
    have heq : (D.leviRep hL).IsEquivalent (trivialRep ↥L.M) :=
      ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩
    exact (L.isSquareIntegrable_congr heq).2 (toyD_isSquareIntegrable L)
  have hχ : HasCentralChar ((𝕋).parInd D) (𝕋).AG
      (fun a => (((CentralCharOn.one (𝕋)).toHom a : Circle) : ℂ)) :=
    WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun q v => trivialRep_ρ_apply _ q v
  have hU_triv := toyD_trivialRep_equiv_parInd L hM hL
  exact D.mult_parInd_le_one_of_isSquareIntegrable L hL hsq ψ IW hχ
    fun τ T hT hirr _ => toyD_h921_parInd ψ IW hU_triv τ T hT hirr

/-- **Isometric-embedding multiplicity-one probe on `toyD`**: exercises
`GGPData.mult_le_one_of_isometry_squareIntegrable` on `trivialRep ↥toyD.G` embedding isometrically
into `toyD.parInd toyTrivData`, with `h921` discharged explicitly from `toyD_Lpi_trivialRep`
(still using the literature axioms of `mult_parInd_le_one_of_isSquareIntegrable`). -/
theorem toyD_mult_le_one_of_isometry (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    mult ψ (𝕋) (trivialRep ↥(𝕋).G) ≤ 1 := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  let D := toyTrivData (F := F)
  have hL : (𝕋).IsLevi D.FW D.FV L.M := by have := L.isLevi; rwa [hW, hV] at this
  have hsq : L.IsSquareIntegrable (D.leviRep hL) := by
    have heq : (D.leviRep hL).IsEquivalent (trivialRep ↥L.M) :=
      ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩
    exact (L.isSquareIntegrable_congr heq).2 (toyD_isSquareIntegrable L)
  have hχ : HasCentralChar ((𝕋).parInd D) (𝕋).AG
      (fun a => (((CentralCharOn.one (𝕋)).toHom a : Circle) : ℂ)) :=
    WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun q v => trivialRep_ρ_apply _ q v
  obtain ⟨U, hU⟩ := toyD_trivialRep_equiv_parInd L hM hL
  exact (𝕋).mult_le_one_of_isometry_squareIntegrable hL hsq ψ IW hχ U.toLinearIsometry hU
    fun τ T hT hirr _ => toyD_h921_parInd ψ IW ⟨U, hU⟩ τ T hT hirr

end ToyInducedRankOne

end GSpinGGP.Sanity
