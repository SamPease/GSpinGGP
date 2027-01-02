/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.WholeSystem
import GSpinGGP.Sanity.InducedRankOne
import GSpinGGP.Sanity.LpiComparison
import GSpinGGP.TraceFormula.TemperedRankOne

/-!
# Checks of `m(i_Q^G(σ)) ≤ 1` and `𝓛_{i_Q^G(σ)} ≠ 0 ↔ m(i_Q^G(σ)) ≠ 0`

Checks of `ParIndData.mult_parInd_le_one_and_LpiNeZero_iff_of_h921`.

* `gl2_mult_parInd_le_one_and_LpiNeZero_iff` (non-degenerate): on `gl2Data`
  (`G = GL₁ × GSpin₃`, `r = 1`), `Q` a Borel subgroup and `σ = 1` on the torus, the hypotheses on
  `σ` and on the central character hold.  The hypothesis `m(τ) ≠ 0 → 𝓛_τ ≠ 0` on `Temp(G, χ)`
  (Thesis Thm 9.2.1) is kept.
* `toyD_LpiNeZero_of_nontrivial`: on `toyD`, where `G = A_G`, `𝓛_π ≠ 0` for every `π ≠ 0` with
  trivial central character; in particular that hypothesis holds.
* `toyD_mult_parInd_eq_one` (**degenerate only**, `Q = G`, `σ = 1`): all hypotheses hold, and the
  two conclusions give `m(i_G^G(1)) = 1`.

Not covered: a proof of `m(τ) ≠ 0 → 𝓛_τ ≠ 0` on a datum with a proper parabolic subgroup without
Thesis Thm 9.2.1, and a tempered `σ` with `m(i_Q^G(σ)) = 0`, which needs an irreducible tempered
representation without a model; the library constructs none.
-/

noncomputable section

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam

namespace GSpinGGP.InducedMultAudit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))
local notation "𝕋" => (toyD (F := F))

/-! ## A Borel subgroup of `GSpin₃` -/

section GL2

open scoped GL2Instances

/-- **The statement for the Borel subgroup of `gl2Data` and `σ = 1`**, given `m(τ) ≠ 0 → 𝓛_τ ≠ 0`
on `Temp(G, 1)`. -/
theorem gl2_mult_parInd_le_one_and_LpiNeZero_iff (ψ : NontrivialAddChar F)
    (IW : (𝔾).IwasawaDatum)
    (h921 : ∀ τ : UnitaryRep ↥(𝔾).G, IsTempCC (𝔾) (CentralCharOn.one (𝔾)) τ → mult ψ (𝔾) τ ≠ 0 →
      (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW τ) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    mult ψ (𝔾) ((𝔾).parInd D) ≤ 1 ∧
      ((𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW ((𝔾).parInd D) ↔
        mult ψ (𝔾) ((𝔾).parInd D) ≠ 0) := by
  intro D
  exact D.mult_parInd_le_one_and_LpiNeZero_iff_of_h921
    (D.isTempered_σ_of_isSquareIntegrable (𝕃) (𝕃).isLevi (gl2_hypotheses (F := F)).1) ψ IW
    (WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v) h921

end GL2

/-! ## The toy datum -/

/-- **`𝓛_π ≠ 0` on `toyD`** for every `π ≠ 0` on which `A_G = G` acts trivially: a unit vector of
`π` spans a copy of the trivial representation. -/
theorem toyD_LpiNeZero_of_nontrivial (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum)
    {π : UnitaryRep ↥(𝕋).G} [Nontrivial π.H]
    (hχ : HasCentralChar π (𝕋).AG
      (fun a => (((CentralCharOn.one (𝕋)).toHom a : Circle) : ℂ))) :
    (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW π := by
  have h1 (g : ↥(𝕋).G) (v : π.H) : π.ρ g v = v := by
    have := DFunLike.congr_fun (hχ ⟨g, toyD_AG_eq_top (F := F) ▸ Subgroup.mem_top g⟩) v
    simpa [CentralCharOn.one_toHom] using this
  have hs (v : π.H) : v ∈ localSmoothVectors F π := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun g _ => h1 g v⟩
  obtain ⟨v, hv⟩ := exists_norm_eq π.H zero_le_one
  obtain ⟨a, -, b, -, hab⟩ := toyD_lpiNeZero ψ IW
  let T : (trivialRep ↥(𝕋).G).H →ₗᵢ[ℂ] π.H := LinearIsometry.toSpanSingleton ℂ π.H hv
  refine ⟨T a, hs _, T b, hs _, ?_⟩
  rwa [(𝕋).Lpi_map ψ IW T a b fun g w => by rw [trivialRep_ρ_apply, h1]]

/-- **On `toyD`, `Q = G`, `σ = 1`, all hypotheses hold**, and the conclusions give
`m(i_G^G(1)) = 1`. -/
theorem toyD_mult_parInd_eq_one (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    mult ψ (𝕋) ((𝕋).parInd (toyTrivData (F := F))) = 1 := by
  let D := toyTrivData (F := F)
  have hσ (q) (v : D.σ.H) : D.σ.ρ q v = v := trivialRep_ρ_apply _ q v
  have hχ := WavePacketChiAudit.hasCentralChar_parInd_of_trivial D hσ
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  have hL : (𝕋).IsLevi D.FW D.FV L.M := by have := L.isLevi; rwa [hW, hV] at this
  have hsq : L.IsSquareIntegrable (D.leviRep hL) := toyD_isSquareIntegrable L
  obtain ⟨v, -, hv⟩ := toyD_exists_ne_zero_smoothVector L hM D rfl rfl hL hσ (1 : ℂ)
    (one_ne_zero (α := ℂ))
  have : Nontrivial ((𝕋).parInd D).H :=
    ⟨(D.twistEquiv L hL 0).symm v, 0, fun h => hv ((map_eq_zero_iff _
      (D.twistEquiv L hL 0).symm.injective).1 h)⟩
  obtain ⟨hle, hiff⟩ := D.mult_parInd_le_one_and_LpiNeZero_iff_of_h921
    (D.isTempered_σ_of_isSquareIntegrable L hL hsq) ψ IW hχ
    fun τ hτ _ => have := hτ.1.1.1; toyD_LpiNeZero_of_nontrivial ψ IW hτ.2
  exact (Order.le_one_iff.1 hle).resolve_left (hiff.1 (toyD_LpiNeZero_of_nontrivial ψ IW hχ))

end GSpinGGP.InducedMultAudit
