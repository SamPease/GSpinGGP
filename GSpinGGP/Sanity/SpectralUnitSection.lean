/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AnisotropicCharacter
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandra
import GSpinGGP.Sanity.InducedMult
import GSpinGGP.TraceFormula.InducedLpi
import GSpinGGP.TraceFormula.SpectralUnitSection

/-!
# Checks of single-slice unit sections and subrepresentation descent for `𝓛_π`

Checks of `ParIndData.exists_unitLpiSection`, `ParIndData.exists_multLpiSection_of_h921`, and
`GGPData.LpiOp_subrep_eq_mult`.

## Proper parabolic orbit on `gl2Data` / `gl2Levi` (`G = GL₁ × GSpin₃`, `r = 1`, `P = B ≠ G`)

* `gl2_exists_unitLpiSection_nonzero` (proper parabolic with `(a_M^G)^* ≠ 0`, zero open hypotheses):
  instantiates `ParIndData.exists_unitLpiSection` on `gl2ParIndData 1` (`σ = 1`, `χ = 1`),
  discharging `hsq`, `hχ`, and `htwist` (via Thesis Prop. 9.3.7, `LpiNeZero_unramTwist_iff`), and
  proves `𝓛_{π_0}(T_0) = 1` and `T 0 ≠ 0` (via `LpiNeZero_parInd_iff_centralCharOf` and
  `LpiNeZero_of_m_le_one`).
* `gl2_exists_multLpiSection_of_h921` (proper parabolic, open `h921`): instantiates
  `ParIndData.exists_multLpiSection_of_h921` on `gl2Data` / `gl2Levi`, discharging `hsq`, `hχ`,
  and `htwist`, and keeping `h921` as an open hypothesis.
* `gl2_LpiOp_subrep_eq_mult` (infinite-dimensional principal series `i_B^G(1)`): discharges
  `IsTemperedChi` and `IsAdmissible` for `gl2Data.parInd (gl2ParIndData 1)`.  Because unitary
  principal series of `GL₂` are irreducible, every `S` here is mathematically `0` or onto; proper
  nonzero subrepresentations are tested next on an anisotropic datum.

## Proper nonzero subrepresentations (`m = 1` and `m = 0`) on an anisotropic `(2, 3)` datum

* `anisotropic_LpiOp_subrep_eq_mult_proper_nonzero`: on the anisotropic datum of dimension `(2, 3)`
  (`exists_anisotropic_datum`), `π' = charRep 1 ⊕ charRep η'` is a reducible tempered
  representation with trivial central character (`m(π') = 1`) whose two proper nonzero summands
  have `m(charRep 1) = 1` and `m(charRep η') = 0`.  For `T' = c • P₀ + P₁` (nonzero on both
  summands, `𝓛_{π'}(T') = 1`), `LpiOp_subrep_eq_mult` descends to both summands, giving
  `m(charRep 1) ≤ 1 ∧ 𝓛_{charRep 1}(c • id) = 1` and `m(charRep η') ≤ 1 ∧ 𝓛_{charRep η'}(id) = 0`.

## Degenerate probes and counterexample on `toyD` (`P = G`, `σ = 1`, `χ = 1`)

* `toyD_exists_multLpiSection` (degenerate datum with `(a_M^G)^* = 0`, zero open hypotheses):
  discharges `hsq`, `hχ`, `h921`, and `htwist` explicitly on `toyD` / `toyTrivData` and obtains a
  smooth section `T` with `𝓛_{π_0}(T_0) = 1` and `T 0 ≠ 0`.
* `toyD_LpiOp_subrep_eq_mult_both_branches` (degenerate datum, zero representation for the `m = 0`
  branch, standard axioms only): instantiates `GGPData.LpiOp_subrep_eq_mult` on `π' = trivialRep`
  for `π = trivialRep` (`m = 1`) and `π = 0` (`m = 0`).
* `toyD_LpiOp_subrep_counterexample_without_mult_le_one` (standard axioms only): on `toyD`, the
  2-dimensional trivial representation `π' = 1 ⊕ 1` (`m(π') = 2`) with `T' = 2 • P₀` satisfies
  every hypothesis of `LpiOp_subrep_eq_mult` except `mult ψ d π' ≤ 1`, and fails its conclusion on
  the first summand (`𝓛_1(2 • id) = 2 ≠ 1 = m(1)`), confirming that `m(π') ≤ 1` cannot be dropped.

Not covered: an explicit single-slice example where `𝓛_{π_ν} ≠ 0` on some connected components of
`L.chiTorus` and `𝓛_{π_ν} = 0` on others (for instance the anisotropic datum of dimension `(2, 3)`
with `W` the norm form of a ramified quadratic extension `E/F`, `σ = 1`, and the twist by `η ∘ N`
on `GSpin(W)`, `η` the unramified quadratic character of `F^×`), which the library does not
construct yet.
-/

noncomputable section

open MeasureTheory Topology Module GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped InnerProductSpace ContDiff

namespace GSpinGGP.SpectralUnitSectionAudit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (gl2Data (F := F))
local notation "𝕃" => (gl2Levi (F := F))
local notation "𝕋" => (toyD (F := F))

/-! ## 1. Proper parabolic orbit on `gl2Data` / `gl2Levi` -/

section GL2

open scoped GL2Instances

/-- Every twist `D_ν` (`ν ∈ (gl2Levi).chiSlice`) of `gl2ParIndData 1` is a tempered induction
datum with trivial central character. -/
private theorem gl2_isTempIndData_unramTwist {ν : (𝕃).aMDual} (hν : ν ∈ (𝕃).chiSlice) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    (𝔾).IsTempIndData (CentralCharOn.one (𝔾)) (D.unramTwist (𝕃) (𝕃).isLevi ν) := by
  intro D
  have hne : (𝕃).aMGDual ≠ ⊥ :=
    (Submodule.nontrivial_iff_ne_bot).mp (gl2_aMGDual_nontrivial (F := F))
  refine ⟨(𝕃).isProperFlagPair_of_aMGDual_ne_bot hne,
    (D.unramTwist (𝕃) (𝕃).isLevi ν).isTempered_σ_of_isSquareIntegrable (𝕃) (𝕃).isLevi
      (ParIndData.isSquareIntegrable_leviRep_unramTwist (gl2_hypotheses (F := F)).left ν),
    (𝔾).AG_le_whittB _ _, fun a => ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : (𝕃).charQuot (𝕃).isLevi ν
      (QuotientGroup.mk (⟨(a : ↥(𝔾).G), (𝔾).AG_le_whittB D.FW D.FV a.property⟩ :
        ↥(D.unramTwist (𝕃) (𝕃).isLevi ν).P)) = 1 :=
    ((𝕃).charQuot_leviQuotEquiv (𝕃).isLevi ν ((𝕃).ofAG a)).trans (hν a)
  change (((𝕃).charQuot (𝕃).isLevi ν (QuotientGroup.mk _) : Circle) : ℂ) •
      D.σ.ρ (QuotientGroup.mk _) v = (((CentralCharOn.one (𝔾)).toHom a : Circle) : ℂ) • v
  rw [h1, Circle.coe_one, one_smul, CentralCharOn.one_toHom, one_apply, Circle.coe_one]
  exact (one_smul ℂ v).trans (one_smul ℂ v).symm

/-- Twist invariance `htwist` holds unconditionally on `gl2Data` / `gl2Levi` by Thesis Prop. 9.3.7
(`LpiNeZero_unramTwist_iff`). -/
private theorem gl2_htwist (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    ∀ ν ∈ (𝕃).chiSlice, ∀ x : ↥(𝕃).aMGDual,
      (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
          ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi (ν + x))) ↔
        (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
          ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) := by
  intro D ν hν x
  exact LpiNeZero_unramTwist_iff (𝕃) (𝕃).isLevi rfl rfl x.property
    (gl2_isTempIndData_unramTwist ((𝕃).chiSlice.add_mem hν ((𝕃).aMGDual_le_chiSlice x.property)))
    (gl2_isTempIndData_unramTwist hν) ψ IW

/-- **Unconditional nonzero unit section on the proper Borel orbit of `gl2Data`** (`σ = 1`,
`χ = 1`, `(a_M^G)^* ≠ 0`): discharges `hsq`, `hχ`, and `htwist` (via Thesis Prop. 9.3.7), and
shows `𝓛_{π_0}(T_0) = 1` and `T 0 ≠ 0`. -/
theorem gl2_exists_unitLpiSection_nonzero (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    (𝕃).aMGDual ≠ ⊥ ∧
    ∃ T : (𝕃).aMDual → ((𝔾).parInd D).H →L[ℂ] ((𝔾).parInd D).H,
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥(𝔾).G, IsOpen (K' : Set ↥(𝔾).G) ∧
        D.IsBiInvariantSection (𝕃) (𝕃).isLevi K' T) ∧
      D.IsIntertwiningInvariant (𝕃) (𝕃).isLevi T ∧
      (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW
        ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi 0))
        (D.twistConj (𝕃) (𝕃).isLevi 0 (T 0)) = 1 ∧
      T 0 ≠ 0 := by
  intro D
  have hne : (𝕃).aMGDual ≠ ⊥ :=
    (Submodule.nontrivial_iff_ne_bot).mp (gl2_aMGDual_nontrivial (F := F))
  obtain ⟨T, hcd, hbi, hinv, hval⟩ :=
    D.exists_unitLpiSection (𝕃) (𝕃).isLevi (gl2_hypotheses (F := F)).left ψ IW
      (WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v)
      (gl2_htwist ψ IW)
  have hD0 : (𝔾).IsTempIndData (CentralCharOn.one (𝔾)) (D.unramTwist (𝕃) (𝕃).isLevi 0) :=
    gl2_isTempIndData_unramTwist (F := F) (𝕃).chiSlice.zero_mem
  have hL0 : (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW
      ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi 0)) := by
    obtain ⟨d', ι, σ', hι, hσ', S', hS'⟩ := exists_leviEmbedding_factor (𝔾) hD0
    obtain ⟨IW'⟩ := d'.exists_iwasawaDatum
    have hd' : d'.m ≤ 1 ∧ d'.r = 0 := by
      have hm : (𝔾).m = 0 := rfl
      have hr : (𝔾).r = 1 := rfl
      have hVpos : 1 ≤ finrank F ↥(D.unramTwist (𝕃) (𝕃).isLevi 0).FV.top :=
        D.FV.one_le_finrank_top Nat.zero_lt_one
      rcases hι with ⟨_, _, _, _, h2, h3, _⟩ | ⟨_, _, _, _, h2, h3, _⟩ <;> omega
    have hfac : (𝔾).IsLeviFactor (D.unramTwist (𝕃) (𝕃).isLevi 0).FW
        (D.unramTwist (𝕃) (𝕃).isLevi 0).FV d' (D.unramTwist (𝕃) (𝕃).isLevi 0).σ σ' :=
      ⟨ι, hι, S', hS'⟩
    have htriv' := IsLeviFactor.isTrivialOn_AGH (𝔾) hD0 hfac
    have hcc' := (centralCharOf_spec d' σ' hσ' htriv').isTemperedChi
    have hL' : d'.LpiNeZero (centralCharOf d' σ' hσ' htriv') ψ IW' σ' :=
      LpiNeZero_of_m_le_one hd'.1 hd'.2 hσ'.1 hcc' ψ IW'
    exact (LpiNeZero_parInd_iff_centralCharOf hD0 hσ'.1 hfac ψ IW IW').mpr hL'
  have h0 := hval 0 (𝕃).chiSlice.zero_mem
  rw [ite_eq_left hL0] at h0
  refine ⟨hne, T, hcd, hbi, hinv, h0, fun hT0 => ?_⟩
  have hcz := D.twistConj_zero (𝕃) (𝕃).isLevi 0
  rw [hT0, hcz, (𝔾).LpiOp_zero] at h0
  exact zero_ne_one h0

/-- **Multiplicity section on the proper Borel orbit of `gl2Data`** (`σ = 1`, `χ = 1`),
discharging `hsq`, `hχ`, and `htwist` and keeping `h921` as an open hypothesis. -/
theorem gl2_exists_multLpiSection_of_h921 (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (h921 : ∀ τ : UnitaryRep ↥(𝔾).G, IsTempCC (𝔾) (CentralCharOn.one (𝔾)) τ → mult ψ (𝔾) τ ≠ 0 →
      (𝔾).LpiNeZero (CentralCharOn.one (𝔾)) ψ IW τ) :
    let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
    ∃ T : (𝕃).aMDual → ((𝔾).parInd D).H →L[ℂ] ((𝔾).parInd D).H,
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥(𝔾).G, IsOpen (K' : Set ↥(𝔾).G) ∧
        D.IsBiInvariantSection (𝕃) (𝕃).isLevi K' T) ∧
      D.IsIntertwiningInvariant (𝕃) (𝕃).isLevi T ∧
      ∀ ν ∈ (𝕃).chiSlice,
        mult ψ (𝔾) ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν)) ≤ 1 ∧
        (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW
            ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν))
            (D.twistConj (𝕃) (𝕃).isLevi ν (T ν)) =
          ((mult ψ (𝔾) ((𝔾).parInd (D.unramTwist (𝕃) (𝕃).isLevi ν))).toNat : ℂ) := by
  intro D
  exact D.exists_multLpiSection_of_h921 (𝕃) (𝕃).isLevi (gl2_hypotheses (F := F)).left ψ IW
    (WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v) h921
    (gl2_htwist ψ IW)

/-- **Subrepresentation descent on the infinite-dimensional principal series of `gl2Data`**:
discharges `IsTemperedChi` and `IsAdmissible` for `π' = i_B^G(1)`. -/
theorem gl2_LpiOp_subrep_eq_mult (ψ : NontrivialAddChar F) (IW : (𝔾).IwasawaDatum)
    (hm' : mult ψ (𝔾)
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)) ≤ 1)
    {π : UnitaryRep ↥(𝔾).G}
    (S : π.H →ₗᵢ[ℂ]
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).H)
    (hS : ∀ g v, S (π.ρ g v) =
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).ρ g (S v))
    {K' : Subgroup ↥(𝔾).G} (hK'o : IsOpen (K' : Set ↥(𝔾).G))
    {T' : ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).H →L[ℂ]
          ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).H}
    (hT'_bi : ∀ k ∈ K',
      ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).ρ k ∘L T' = T' ∧
      T' ∘L ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)).ρ k = T')
    {T : π.H →L[ℂ] π.H}
    (hT : ∀ v ∈ localSmoothVectors F π, ∀ w ∈ localSmoothVectors F π,
      ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ)
    (hval : (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW
        ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)) T' =
      ((mult ψ (𝔾)
        ((𝔾).parInd (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one))).toNat : ℂ)) :
    mult ψ (𝔾) π ≤ 1 ∧
      (𝔾).LpiOp (CentralCharOn.one (𝔾)) ψ IW π T = ((mult ψ (𝔾) π).toNat : ℂ) := by
  let D := InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one
  have hπ' : (𝔾).IsTemperedChi (CentralCharOn.one (𝔾)) ((𝔾).parInd D) :=
    ⟨gl2_weaklyContainedIn_parInd (F := F),
      WavePacketChiAudit.hasCentralChar_parInd_of_trivial D fun _ v => one_smul ℂ v⟩
  have hadm' : IsAdmissible ((𝔾).parInd D) :=
    ParIndData.isAdmissible_parInd_of_isSquareIntegrable (gl2_hypotheses (F := F)).left
  exact (𝔾).LpiOp_subrep_eq_mult ψ IW hπ' hadm' hm' S hS hK'o hT'_bi hT hval

end GL2

/-! ## 2. Proper nonzero subrepresentations (`m = 1` and `m = 0`) on an anisotropic datum -/

/-- For a datum with `r = 0`, `m(charRep 1) = 1` (standard axioms only). -/
private theorem mult_charRep_one_of_r_eq_zero {d : GGPData F} (hr : d.r = 0)
    (ψ : NontrivialAddChar F) : mult ψ d (charRep (1 : ↥d.G →ₜ* Circle)) = 1 := by
  have hξ : ∀ h : ↥d.H, d.xi ψ.toAddChar h = 1 := fun h => by
    have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
    have hlam : d.lam h = 0 := Finset.sum_of_isEmpty _
    simp [GGPData.xi, hlam]
  have hle : mult ψ d (charRep (1 : ↥d.G →ₜ* Circle)) ≤ 1 := by
    rw [mult_eq_multiplicity]
    have : FiniteDimensional ℂ (charRep (1 : ↥d.G →ₜ* Circle)).H :=
      inferInstanceAs (FiniteDimensional ℂ ℂ)
    have h1 : Module.finrank ℂ (charRep (1 : ↥d.G →ₜ* Circle)).H = 1 := Module.finrank_self ℂ
    have hD : Module.finrank ℂ (Module.Dual ℂ ↥(smoothVectors (charRep (1 : ↥d.G →ₜ* Circle))))
        ≤ 1 := by
      rw [Subspace.dual_finrank_eq]
      exact (Submodule.finrank_le _).trans h1.le
    have hE : Module.rank ℂ
        ↥(equivariantForms (charRep (1 : ↥d.G →ₜ* Circle)) d.H (d.xi ψ.toAddChar)) ≤ 1 :=
      (Submodule.rank_le _).trans (by rw [← Module.finrank_eq_rank]; exact_mod_cast hD)
    unfold GSpinGGP.multiplicity
    exact (Cardinal.toENat.monotone' hE).trans (by simp)
  have hne : mult ψ d (charRep (1 : ↥d.G →ₜ* Circle)) ≠ 0 := by
    rw [mult_eq_multiplicity]
    have heq : (charRep (1 : ↥d.G →ₜ* Circle)).IsEquivalent (trivialRep ↥d.G) :=
      ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ v => one_smul ℂ v⟩
    rw [multiplicity_congr heq d.H (d.xi ψ.toAddChar)]
    exact (hasModel_iff_multiplicity_ne_zero _ _ _).mp (trivialRep_hasModel _ d.H _ hξ)
  exact (Order.le_one_iff.mp hle).resolve_left hne

/-- For a datum with `r = 0` and a character `η` nontrivial on `H`, `m(charRep η) = 0` (standard
axioms only). -/
private theorem mult_charRep_eq_zero_of_ne_one_on_H {d : GGPData F} (hr : d.r = 0)
    (ψ : NontrivialAddChar F) {η : ↥d.G →ₜ* Circle} {h : ↥d.G} (hh : h ∈ d.H) (hne : η h ≠ 1) :
    mult ψ d (charRep η) = 0 := by
  rw [mult_eq_multiplicity]
  have hξ : d.xi ψ.toAddChar ⟨h, hh⟩ = 1 := by
    have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
    have hlam : d.lam ⟨h, hh⟩ = 0 := Finset.sum_of_isEmpty _
    simp [GGPData.xi, hlam]
  have hbot : equivariantForms (charRep η) d.H (d.xi ψ.toAddChar) = ⊥ := by
    rw [eq_bot_iff]
    intro ℓ hℓ
    refine LinearMap.ext fun v => ?_
    have h1 := hℓ ⟨h, hh⟩ v
    rw [hξ, one_mul] at h1
    have hact : smoothAction (charRep η) (⟨h, hh⟩ : ↥d.H) v = (η h : ℂ) • v := Subtype.ext rfl
    rw [hact, map_smul, smul_eq_mul] at h1
    have hsub : ((η h : ℂ) - 1) * ℓ v = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun hc => hne (Circle.ext hc))
  unfold GSpinGGP.multiplicity
  rw [hbot, rank_bot, map_zero]

/-- Coordinate projections `P₀, P₁` on `ℂ² = EuclideanSpace ℂ (Fin 2)`. -/
private def proj2 (j : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ (EuclideanSpace.basisFun (Fin 2) ℂ j)).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ j)

private theorem proj2_apply (j : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (proj2 j x) i = if i = j then x j else 0 := by
  have h : proj2 j x = x j • EuclideanSpace.basisFun (Fin 2) ℂ j := by
    change ⟪EuclideanSpace.basisFun (Fin 2) ℂ j, x⟫_ℂ • EuclideanSpace.basisFun (Fin 2) ℂ j = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  rw [h]; fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

/-- The direct sum unitary representation `1 ⊕ η'` on `EuclideanSpace ℂ (Fin 2)`. -/
private abbrev charSumRep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (η' : G →ₜ* Circle) : UnitaryRep G where
  H := EuclideanSpace ℂ (Fin 2)
  toContRepresentation :=
    { toMonoidHom :=
        { toFun := fun g => proj2 0 + (η' g : ℂ) • proj2 1
          map_one' := ContinuousLinearMap.ext fun x => by
            ext i; fin_cases i
            · change (proj2 0 x) 0 + (η' 1 : ℂ) * (proj2 1 x) 0 = x 0
              rw [proj2_apply, proj2_apply]; simp
            · change (proj2 0 x) 1 + (η' 1 : ℂ) * (proj2 1 x) 1 = x 1
              rw [proj2_apply, proj2_apply]; simp
          map_mul' := fun g₁ g₂ => ContinuousLinearMap.ext fun x => by
            ext i; fin_cases i
            · change (proj2 0 x) 0 + (η' (g₁ * g₂) : ℂ) * (proj2 1 x) 0 =
                (proj2 0 ((proj2 0 + (η' g₂ : ℂ) • proj2 1) x)) 0 +
                  (η' g₁ : ℂ) * (proj2 1 ((proj2 0 + (η' g₂ : ℂ) • proj2 1) x)) 0
              simp [proj2_apply]
            · change (proj2 0 x) 1 + (η' (g₁ * g₂) : ℂ) * (proj2 1 x) 1 =
                (proj2 0 ((proj2 0 + (η' g₂ : ℂ) • proj2 1) x)) 1 +
                  (η' g₁ : ℂ) * (proj2 1 ((proj2 0 + (η' g₂ : ℂ) • proj2 1) x)) 1
              simp [proj2_apply, mul_assoc] } }
  isUnitary := fun g x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 (z : EuclideanSpace ℂ (Fin 2)) :
        ((proj2 0 + (η' g : ℂ) • proj2 1) z) 0 = z 0 := by
      change (proj2 0 z) 0 + (η' g : ℂ) * (proj2 1 z) 0 = z 0
      rw [proj2_apply, proj2_apply]; simp
    have h1 (z : EuclideanSpace ℂ (Fin 2)) :
        ((proj2 0 + (η' g : ℂ) • proj2 1) z) 1 = (η' g : ℂ) * z 1 := by
      change (proj2 0 z) 1 + (η' g : ℂ) * (proj2 1 z) 1 = (η' g : ℂ) * z 1
      rw [proj2_apply, proj2_apply]; simp
    change ((proj2 0 + (η' g : ℂ) • proj2 1) y) 0 * star (((proj2 0 + (η' g : ℂ) • proj2 1) x) 0) +
        ((proj2 0 + (η' g : ℂ) • proj2 1) y) 1 * star (((proj2 0 + (η' g : ℂ) • proj2 1) x) 1) =
      y 0 * star (x 0) + y 1 * star (x 1)
    rw [h0, h0, h1, h1, star_mul']
    have hunit : (η' g : ℂ) * star (η' g : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
        Complex.ofReal_one]
    linear_combination (y 1 * star (x 1)) * hunit
  strongCont := fun x =>
    continuous_const.add ((continuous_subtypeVal.comp η'.continuous).smul continuous_const)

private theorem charSumRep_ρ_apply {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (η' : G →ₜ* Circle) (g : G) (x : EuclideanSpace ℂ (Fin 2)) :
    ((charSumRep η').ρ g x) 0 = x 0 ∧ ((charSumRep η').ρ g x) 1 = (η' g : ℂ) * x 1 := by
  constructor
  · change (proj2 0 x) 0 + (η' g : ℂ) * (proj2 1 x) 0 = x 0
    rw [proj2_apply, proj2_apply]; simp
  · change (proj2 0 x) 1 + (η' g : ℂ) * (proj2 1 x) 1 = (η' g : ℂ) * x 1
    rw [proj2_apply, proj2_apply]; simp

/-- `charSumRep η'` is tempered with trivial central character whenever `G/A_G` is compact and
`η'|_{A_G} = 1`. -/
private theorem isTemperedChi_charSumRep {d : GGPData F} [CompactSpace d.GmodAG]
    (η' : ↥d.G →ₜ* Circle) (hη'_AG : ∀ a : ↥d.AG, η' a = 1) :
    let π' := charSumRep η'
    let π₁ := charRep (1 : ↥d.G →ₜ* Circle)
    let π₂ := charRep η'
    let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    let S₁ : π₁.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ _ (b₂.orthonormal.left 0)
    let S₂ : π₂.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ _ (b₂.orthonormal.left 1)
    (∀ g v, S₁ (π₁.ρ g v) = π'.ρ g (S₁ v)) ∧
    (∀ g v, S₂ (π₂.ρ g v) = π'.ρ g (S₂ v)) ∧
    d.IsTemperedChi (CentralCharOn.one d) π' := by
  intro π' π₁ π₂ b₂ S₁ S₂
  have hS₁ : ∀ g v, S₁ (π₁.ρ g v) = π'.ρ g (S₁ v) := fun g v => by
    let v' : ℂ := v
    have h1 : π₁.ρ g v = v := one_smul ℂ v
    rw [h1]
    ext i; fin_cases i
    · change (v' • b₂ 0) 0 = ((charSumRep η').ρ g (S₁ v)) 0
      rw [(charSumRep_ρ_apply η' g (S₁ v)).left]; rfl
    · change (v' • b₂ 0) 1 = ((charSumRep η').ρ g (S₁ v)) 1
      rw [(charSumRep_ρ_apply η' g (S₁ v)).right]
      change (v' • b₂ 0) 1 = (η' g : ℂ) * (v' • b₂ 0) 1
      simp [b₂, EuclideanSpace.basisFun_apply]
  have hS₂ : ∀ g v, S₂ (π₂.ρ g v) = π'.ρ g (S₂ v) := fun g v => by
    let v' : ℂ := v
    ext i; fin_cases i
    · change (((η' g : ℂ) * v') • b₂ 1) 0 = ((charSumRep η').ρ g (S₂ v)) 0
      rw [(charSumRep_ρ_apply η' g (S₂ v)).left]
      change (((η' g : ℂ) * v') • b₂ 1) 0 = (v' • b₂ 1) 0
      simp [b₂, EuclideanSpace.basisFun_apply]
    · change (((η' g : ℂ) * v') • b₂ 1) 1 = ((charSumRep η').ρ g (S₂ v)) 1
      rw [(charSumRep_ρ_apply η' g (S₂ v)).right]
      change (((η' g : ℂ) * v') • b₂ 1) 1 = (η' g : ℂ) * (v' • b₂ 1) 1
      simp [b₂, EuclideanSpace.basisFun_apply]
  refine ⟨hS₁, hS₂, weaklyContainedIn_of_dense_span (S := {b₂ 0, b₂ 1}) ?_ ?_, fun a =>
    ContinuousLinearMap.ext fun x => by
      ext i; fin_cases i
      · have h := (charSumRep_ρ_apply η' a.val x).left
        simpa [π', CentralCharOn.one_toHom] using h
      · have h := (charSumRep_ρ_apply η' a.val x).right
        simpa [π', hη'_AG a, CentralCharOn.one_toHom] using h⟩
  · have htop : Submodule.span ℂ ({b₂ 0, b₂ 1} : Set (EuclideanSpace ℂ (Fin 2))) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x = x 0 • b₂ 0 + x 1 • b₂ 1 := by
        ext i; fin_cases i <;> simp [b₂, EuclideanSpace.basisFun_apply]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    rw [htop]; exact dense_univ
  · rintro v (rfl | rfl)
    · let one₁ : π₁.H := (1 : ℂ)
      have h := weaklyContainedIn_iff_isCoeffLimit.mp
        (isTempered_twist_trivialRep (1 : ↥d.G →ₜ* Circle)).2 one₁
      have heq : (fun g : ↥d.G => ⟪π'.ρ g (b₂ 0), b₂ 0⟫_ℂ) =
          fun g : ↥d.G => ⟪π₁.ρ g one₁, one₁⟫_ℂ := funext fun g => by
        have hb : b₂ 0 = S₁ one₁ := (one_smul ℂ (b₂ 0)).symm
        rw [hb, ← hS₁ g one₁, S₁.inner_map_map]
      exact heq ▸ h
    · let one₂ : π₂.H := (1 : ℂ)
      have h := weaklyContainedIn_iff_isCoeffLimit.mp
        (isTempered_twist_trivialRep η').2 one₂
      have heq : (fun g : ↥d.G => ⟪π'.ρ g (b₂ 1), b₂ 1⟫_ℂ) =
          fun g : ↥d.G => ⟪π₂.ρ g one₂, one₂⟫_ℂ := funext fun g => by
        have hb : b₂ 1 = S₂ one₂ := (one_smul ℂ (b₂ 1)).symm
        rw [hb, ← hS₂ g one₂, S₂.inner_map_map]
      exact heq ▸ h

/-- **Subrepresentation descent on proper nonzero summands (`m = 1` and `m = 0`)**: on the
anisotropic datum of dimension `(2, 3)`, `π' = charRep 1 ⊕ charRep η'` has `m(π') = 1`,
`T' = c • P₀ + P₁` is nonzero on both summands with `𝓛_{π'}(T') = 1`, and `LpiOp_subrep_eq_mult`
gives `m(π₁) ≤ 1 ∧ 𝓛_{π₁}(c • id) = 1` on `π₁ = charRep 1` and `m(π₂) ≤ 1 ∧ 𝓛_{π₂}(id) = 0` on
`π₂ = charRep η'`. -/
theorem anisotropic_LpiOp_subrep_eq_mult_proper_nonzero (ψ : NontrivialAddChar F) :
    ∃ (d : GGPData F) (IW : d.IwasawaDatum) (π₁ π₂ π' : UnitaryRep ↥d.G)
      (S₁ : π₁.H →ₗᵢ[ℂ] π'.H) (S₂ : π₂.H →ₗᵢ[ℂ] π'.H)
      (T₁ : π₁.H →L[ℂ] π₁.H) (T₂ : π₂.H →L[ℂ] π₂.H),
      Nontrivial π₁.H ∧ Nontrivial π₂.H ∧
      (∀ g v, S₁ (π₁.ρ g v) = π'.ρ g (S₁ v)) ∧ (∀ g v, S₂ (π₂.ρ g v) = π'.ρ g (S₂ v)) ∧
      S₁.toLinearMap.range ≠ ⊤ ∧ S₂.toLinearMap.range ≠ ⊤ ∧
      T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
      mult ψ d π₁ = 1 ∧ mult ψ d π₂ = 0 ∧ mult ψ d π' = 1 ∧
      (mult ψ d π₁ ≤ 1 ∧ d.LpiOp (CentralCharOn.one d) ψ IW π₁ T₁ = 1) ∧
      (mult ψ d π₂ ≤ 1 ∧ d.LpiOp (CentralCharOn.one d) ψ IW π₂ T₂ = 0) := by
  obtain ⟨d, hm, hr, hW, hV⟩ := exists_anisotropic_datum (F := F)
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  have := compactSpace_GmodAG hW hV
  have := compactSpace_HmodAGH hr hW
  obtain ⟨η, hη_sc, g₀, hg₀⟩ := exists_character_ne_one d.nondeg ((finrank_fin_fun F).trans hm)
  let η' : ↥d.G →ₜ* Circle := ⟨η.toMonoidHom.comp d.fst, η.continuous.comp d.continuous_fst⟩
  have hη'_AG : ∀ a : ↥d.AG, η' a = 1 := fun a => by
    have hnotW : ¬ IsHypPlane d.QW := fun h => by
      obtain ⟨f, f', hf, _, hpol⟩ := exists_hypPair_of_isHypPlane h
      rw [hW f hf, QuadraticMap.polar_zero_left] at hpol
      exact zero_ne_one hpol
    have hnotV : ¬ IsHypPlane d.QV := fun h => by
      obtain ⟨f, f', hf, _, hpol⟩ := exists_hypPair_of_isHypPlane h
      rw [hV f hf, QuadraticMap.polar_zero_left] at hpol
      exact zero_ne_one hpol
    obtain ⟨c₁, c₂, ha⟩ := d.exists_eq_scalarPair_of_mem_AG hnotW hnotV a.property
    change η (d.fst a.val) = 1
    rw [ha, GGPData.scalarPair, d.fst_pair]
    exact hη_sc c₁
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  let π' : UnitaryRep ↥d.G := charSumRep η'
  let π₁ := charRep (1 : ↥d.G →ₜ* Circle)
  let π₂ := charRep η'
  let S₁ : π₁.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ H₂ (b₂.orthonormal.left 0)
  let S₂ : π₂.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ H₂ (b₂.orthonormal.left 1)
  obtain ⟨hS₁, hS₂, hπ'_temp⟩ := isTemperedChi_charSumRep η' hη'_AG
  have : FiniteDimensional ℂ π'.H := inferInstanceAs (FiniteDimensional ℂ H₂)
  have hadm' : IsAdmissible π' := fun K _ _ =>
    Module.Finite.of_injective (fixedSpace π' K).subtype Subtype.val_injective
  -- Compute multiplicities: `m(π₁) = 1`, `m(π₂) = 0`, `m(π') = 1`.
  have hm₁ : mult ψ d π₁ = 1 := mult_charRep_one_of_r_eq_zero hr ψ
  have hm₂ : mult ψ d π₂ = 0 := mult_charRep_eq_zero_of_ne_one_on_H hr ψ (d.diag_mem_H g₀) hg₀
  let W₁ : Submodule ℂ π'.H := S₁.toLinearMap.range
  have hW₁c : IsClosed (W₁ : Set π'.H) := S₁.isometry.isClosedEmbedding.isClosed_range
  have hW₁i : ∀ g, ∀ v ∈ W₁, π'.ρ g v ∈ W₁ := by
    rintro g _ ⟨v, rfl⟩; exact ⟨π₁.ρ g v, hS₁ g v⟩
  have hS₂_orth : ∀ z : π₂.H, S₂ z ∈ W₁ᗮ := by
    intro z y hy; rcases hy with ⟨w, rfl⟩
    let w' : ℂ := w
    let z' : ℂ := z
    change ⟪w' • b₂ 0, z' • b₂ 1⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, b₂.orthonormal.right (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, mul_zero]
  let oneC : π₁.H := (1 : ℂ)
  let e₂ : π₂.H ≃ₗᵢ[ℂ] (π'.subrepOrth W₁ hW₁i).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := S₂.toLinearMap.codRestrict W₁ᗮ hS₂_orth
        norm_map' := fun v => S₂.norm_map v }
      (fun ⟨x, hx⟩ => by
        refine ⟨show π₂.H from x 1, Subtype.ext ?_⟩
        have hx0 : x 0 = 0 := by
          have h := hx (b₂ 0) ⟨oneC, one_smul ℂ (b₂ 0)⟩
          have h' : ⟪b₂ 0, x⟫_ℂ = 0 := h
          simpa [b₂, EuclideanSpace.basisFun_apply] using h'
        ext i; change (x 1 • b₂ 1) i = x i; fin_cases i <;> simp [b₂, hx0])
  have hm' : mult ψ d π' = 1 := by
    rw [mult_eq_multiplicity, π'.multiplicity_eq_add_subrep W₁ hW₁c hW₁i d.H (d.xi ψ.toAddChar),
      ← multiplicity_congr ⟨S₁.equivRange, fun g v => Subtype.ext (hS₁ g v)⟩ d.H (d.xi ψ.toAddChar),
      ← multiplicity_congr ⟨e₂, fun g v => Subtype.ext (hS₂ g v)⟩ d.H (d.xi ψ.toAddChar),
      ← mult_eq_multiplicity, ← mult_eq_multiplicity, hm₁, hm₂, add_zero]
  -- Find an open subgroup `K'` on which `η' = 1` (via density of smooth vectors of `π₂`).
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have : Nontrivial π₂.H := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨z, hz_sm, hz0⟩ := (dense_smoothVectors_of_compactOpen exists_compactOpenSubgroup_subset
    π₂).exists_mem_open isOpen_compl_singleton (exists_ne (0 : π₂.H))
  have hz_ne : (z : ℂ) ≠ 0 := Set.mem_compl_singleton_iff.mp hz0
  obtain ⟨K', hK'o, hK'fix⟩ := (mem_smoothVectors_iff π₂).mp hz_sm
  have hK'η : ∀ k ∈ K', η' k = 1 := fun k hk => by
    have h := hK'fix k hk
    change (η' k : ℂ) • (z : ℂ) = (z : ℂ) at h
    exact Circle.ext ((mul_eq_right₀ hz_ne).mp h)
  -- Define `T' = c • P₀ + P₁`, where `c = (𝓛_{π₁}(1, 1))⁻¹`.
  have hπ₁_temp : d.IsTemperedChi (CentralCharOn.one d) π₁ :=
    hπ'_temp.of_isometry S₁ hS₁
  have h1_sm : (1 : ℂ) ∈ localSmoothVectors F π₁ := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).mpr ⟨⊤, isOpen_univ, fun _ _ => one_smul ℂ _⟩
  have hL1_ne : d.Lpi (CentralCharOn.one d) ψ IW π₁ (1 : ℂ) (1 : ℂ) ≠ 0 :=
    Lpi_self_ne_zero_of_fixed hr hπ₁_temp ψ IW h1_sm (one_ne_zero (α := ℂ))
      fun _ _ => one_smul ℂ _
  let c : ℂ := (d.Lpi (CentralCharOn.one d) ψ IW π₁ (1 : ℂ) (1 : ℂ))⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hL1_ne
  let T' : π'.H →L[ℂ] π'.H := c • proj2 0 + proj2 1
  let T₁ : π₁.H →L[ℂ] π₁.H := c • ContinuousLinearMap.id ℂ π₁.H
  let T₂ : π₂.H →L[ℂ] π₂.H := ContinuousLinearMap.id ℂ π₂.H
  have hT'_S₁ (v : π₁.H) : T' (S₁ v) = S₁ (T₁ v) := by
    let v' : ℂ := v
    ext i; fin_cases i
    · change c * (proj2 0 (v' • b₂ 0)) 0 + (proj2 1 (v' • b₂ 0)) 0 = ((c * v') • b₂ 0) 0
      rw [proj2_apply, proj2_apply]; simp [b₂, EuclideanSpace.basisFun_apply]
    · change c * (proj2 0 (v' • b₂ 0)) 1 + (proj2 1 (v' • b₂ 0)) 1 = ((c * v') • b₂ 0) 1
      rw [proj2_apply, proj2_apply]; simp [b₂, EuclideanSpace.basisFun_apply]
  have hT'_S₂ (v : π₂.H) : T' (S₂ v) = S₂ (T₂ v) := by
    let v' : ℂ := v
    ext i; fin_cases i
    · change c * (proj2 0 (v' • b₂ 1)) 0 + (proj2 1 (v' • b₂ 1)) 0 = (v' • b₂ 1) 0
      rw [proj2_apply, proj2_apply]; simp [b₂, EuclideanSpace.basisFun_apply]
    · change c * (proj2 0 (v' • b₂ 1)) 1 + (proj2 1 (v' • b₂ 1)) 1 = (v' • b₂ 1) 1
      rw [proj2_apply, proj2_apply]; simp [b₂, EuclideanSpace.basisFun_apply]
  have hT'_bi : ∀ k ∈ K', π'.ρ k ∘L T' = T' ∧ T' ∘L π'.ρ k = T' := fun k hk => by
    have hρk : π'.ρ k = ContinuousLinearMap.id ℂ H₂ := ContinuousLinearMap.ext fun x => by
      ext i; fin_cases i
      · exact (charSumRep_ρ_apply η' k x).left
      · exact (charSumRep_ρ_apply η' k x).right.trans
          (by rw [hK'η k hk, Circle.coe_one, one_mul]; rfl)
    rw [hρk, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact ⟨rfl, rfl⟩
  have hval : d.LpiOp (CentralCharOn.one d) ψ IW π' T' = ((mult ψ d π').toNat : ℂ) := by
    have hadd := d.LpiOp_eq_add_subrep (χ := CentralCharOn.one d) ψ IW hadm'
      (fun x hx y hy => d.matCoeff_mem_weakSchwartzChi IW hπ'_temp hx hy) W₁ hW₁i hK'o hT'_bi
    have hπ₂_temp : d.IsTemperedChi (CentralCharOn.one d) π₂ := hπ'_temp.of_isometry S₂ hS₂
    have hnot2 : ¬ d.LpiNeZero (CentralCharOn.one d) ψ IW π₂ :=
      not_LpiNeZero_twist_trivialRep hr hπ₂_temp ψ IW (d.diag_mem_H g₀) hg₀
    have hL2_zero : d.LpiOp (CentralCharOn.one d) ψ IW (π'.subrepOrth W₁ hW₁i)
        (W₁ᗮ.orthogonalProjectionOnto ∘L T' ∘L W₁ᗮ.subtypeL) = 0 := by
      have hnot_orth : ¬ d.LpiNeZero (CentralCharOn.one d) ψ IW (π'.subrepOrth W₁ hW₁i) :=
        mt (exists_Lpi_ne_zero_iff_of_isEquivalent (CentralCharOn.one d) ψ IW
          ⟨e₂, fun g v => Subtype.ext (hS₂ g v)⟩).mpr hnot2
      have htemp_orth : d.IsTemperedChi (CentralCharOn.one d) (π'.subrepOrth W₁ hW₁i) :=
        hπ'_temp.of_isometry W₁ᗮ.subtypeₗᵢ fun _ _ => rfl
      have hW₁oi : ∀ g, ∀ v ∈ W₁ᗮ, π'.ρ g v ∈ W₁ᗮ :=
        fun g _ hv => π'.isUnitary.apply_mem_orthogonal hW₁i g hv
      exact d.LpiOp_eq_zero_of_not_LpiNeZero (CentralCharOn.one d) ψ IW
        (π'.isAdmissible_subrep hadm' W₁ᗮ (Submodule.isClosed_orthogonal W₁) hW₁oi)
        (fun x hx y hy => d.matCoeff_mem_weakSchwartzChi IW htemp_orth hx hy) hnot_orth hK'o
        (π'.biInvariant_compress_subrep W₁ᗮ hW₁oi hT'_bi)
    have hL1_val : d.LpiOp (CentralCharOn.one d) ψ IW (π'.subrep W₁ hW₁c hW₁i)
        (W₁.orthogonalProjectionOnto ∘L T' ∘L W₁.subtypeL) = 1 := by
      let e₁ : π₁.H ≃ₗᵢ[ℂ] (π'.subrep W₁ hW₁c hW₁i).H := S₁.equivRange
      have hconj : (W₁.orthogonalProjectionOnto ∘L T' ∘L W₁.subtypeL :
            (π'.subrep W₁ hW₁c hW₁i).H →L[ℂ] (π'.subrep W₁ hW₁c hW₁i).H) =
          e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L T₁ ∘L
            e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
        refine ContinuousLinearMap.ext fun y => ?_
        obtain ⟨v, rfl⟩ := e₁.surjective y
        refine Subtype.ext ?_
        have hsymm : e₁.symm (e₁ v) = v := e₁.symm_apply_apply v
        change W₁.starProjection (T' (S₁ v)) = S₁ (T₁ (e₁.symm (e₁ v)))
        rw [hsymm, hT'_S₁ v]
        exact W₁.starProjection_eq_self_iff.mpr ⟨T₁ v, rfl⟩
      have hL1_eq : d.LpiOp (CentralCharOn.one d) ψ IW (π'.subrep W₁ hW₁c hW₁i)
          (W₁.orthogonalProjectionOnto ∘L T' ∘L W₁.subtypeL) =
          d.LpiOp (CentralCharOn.one d) ψ IW π₁ T₁ := by
        rw [hconj]
        exact d.LpiOp_conj (CentralCharOn.one d) ψ IW e₁ (fun g v => Subtype.ext (hS₁ g v)) T₁
      rw [hL1_eq]
      have hT₁_rk : T₁ = c • (innerSL ℂ oneC).smulRight oneC :=
        ContinuousLinearMap.ext fun v => by
          let v' : ℂ := v
          change c * v' = c * (⟪(1 : ℂ), v'⟫_ℂ * (1 : ℂ))
          simp
      rw [hT₁_rk, d.LpiOp_smul, d.LpiOp_smulRight]
      exact inv_mul_cancel₀ hL1_ne
    rw [hadd, hL1_val, hL2_zero, add_zero, hm', ENat.toNat_one, Nat.cast_one]
  -- Apply `LpiOp_subrep_eq_mult` to BOTH proper nonzero summands `π₁` and `π₂`.
  have hres₁ := d.LpiOp_subrep_eq_mult ψ IW hπ'_temp hadm' hm'.le S₁ hS₁ hK'o hT'_bi (T := T₁)
    (fun v _ w _ => by rw [hT'_S₁ v, S₁.inner_map_map]) hval
  have hres₂ := d.LpiOp_subrep_eq_mult ψ IW hπ'_temp hadm' hm'.le S₂ hS₂ hK'o hT'_bi (T := T₂)
    (fun v _ w _ => by rw [hT'_S₂ v, S₂.inner_map_map]) hval
  have hT₁_ne : T₁ ≠ 0 := fun h => by
    have := DFunLike.congr_fun h (1 : ℂ)
    change c • (1 : ℂ) = 0 at this
    rw [smul_eq_mul, mul_one] at this
    exact hc0 this
  have hT₂_ne : T₂ ≠ 0 := fun h => one_ne_zero (α := ℂ) (DFunLike.congr_fun h (1 : ℂ))
  have hS₁_ne_top : S₁.toLinearMap.range ≠ ⊤ := fun htop => by
    obtain ⟨v, hv⟩ : b₂ 1 ∈ S₁.toLinearMap.range := htop.symm ▸ Submodule.mem_top
    have h1 := congrArg (fun x : H₂ => x 1) hv
    let v' : ℂ := v
    change (v' • b₂ 0) 1 = (b₂ 1) 1 at h1
    simp [b₂, EuclideanSpace.basisFun_apply] at h1
  have hS₂_ne_top : S₂.toLinearMap.range ≠ ⊤ := fun htop => by
    obtain ⟨v, hv⟩ : b₂ 0 ∈ S₂.toLinearMap.range := htop.symm ▸ Submodule.mem_top
    have h0 := congrArg (fun x : H₂ => x 0) hv
    let v' : ℂ := v
    change (v' • b₂ 1) 0 = (b₂ 0) 0 at h0
    simp [b₂, EuclideanSpace.basisFun_apply] at h0
  exact ⟨d, IW, π₁, π₂, π', S₁, S₂, T₁, T₂, inferInstanceAs (Nontrivial ℂ),
    inferInstanceAs (Nontrivial ℂ), hS₁, hS₂, hS₁_ne_top, hS₂_ne_top, hT₁_ne, hT₂_ne,
    hm₁, hm₂, hm', ⟨hres₁.1, by simpa [hm₁] using hres₁.2⟩,
    ⟨hres₂.1, by simpa [hm₂] using hres₂.2⟩⟩

/-! ## 3. Degenerate probes and counterexample on `toyD` -/

/-- **Unconditional single-slice multiplicity section on `toyD`** (`P = G`, `(a_M^G)^* = 0`,
`σ = 1`, `χ = 1`): all hypotheses (`hsq`, `hχ`, `h921`, `htwist`) are discharged, and the resulting
smooth section `T` satisfies `𝓛_{π_0}(T_0) = 1` and `T 0 ≠ 0`. -/
theorem toyD_exists_multLpiSection (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    ∃ (L : (𝕋).ReducedLeviDatum)
      (hL : (𝕋).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M)
      (T : L.aMDual → ((𝕋).parInd (toyTrivData (F := F))).H →L[ℂ]
        ((𝕋).parInd (toyTrivData (F := F))).H),
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥(𝕋).G, IsOpen (K' : Set ↥(𝕋).G) ∧
        (toyTrivData (F := F)).IsBiInvariantSection L hL K' T) ∧
      (toyTrivData (F := F)).IsIntertwiningInvariant L hL T ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW
        ((𝕋).parInd ((toyTrivData (F := F)).unramTwist L hL 0))
        ((toyTrivData (F := F)).twistConj L hL 0 (T 0)) = 1 ∧
      T 0 ≠ 0 := by
  let D := toyTrivData (F := F)
  have hσ (q) (v : D.σ.H) : D.σ.ρ q v = v := trivialRep_ρ_apply _ q v
  have hχ := WavePacketChiAudit.hasCentralChar_parInd_of_trivial D hσ
  obtain ⟨L, hW, hV, _⟩ := exists_toyD_topLevi (F := F)
  have hL : (𝕋).IsLevi D.FW D.FV L.M := by have := L.isLevi; rwa [hW, hV] at this
  have hsq : L.IsSquareIntegrable (D.leviRep hL) := toyD_isSquareIntegrable L
  have h921 : ∀ τ : UnitaryRep ↥(𝕋).G, IsTempCC (𝕋) (CentralCharOn.one (𝕋)) τ → mult ψ (𝕋) τ ≠ 0 →
      (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW τ := fun τ hτ _ => by
    have := hτ.left.left.left
    exact InducedMultAudit.toyD_LpiNeZero_of_nontrivial ψ IW hτ.right
  have haMG : L.aMGDual = ⊥ := by_contra fun h =>
    L.isProperFlagPair_of_aMGDual_ne_bot h
      (top_le_iff.mp ((toyD_AG_eq_top (F := F)).ge.trans ((𝕋).AG_le_whittB _ _)))
  have htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW ((𝕋).parInd (D.unramTwist L hL (ν + x))) ↔
        (𝕋).LpiNeZero (CentralCharOn.one (𝕋)) ψ IW ((𝕋).parInd (D.unramTwist L hL ν)) := by
    intro ν _ x
    have hx : (x : L.aMDual) = 0 := (Submodule.eq_bot_iff _).mp haMG _ x.property
    rw [hx, add_zero]
  obtain ⟨T, hcd, hbi, hinv, hval⟩ :=
    D.exists_multLpiSection_of_h921 L hL hsq ψ IW hχ h921 htwist
  obtain ⟨-, h0⟩ := hval 0 L.chiSlice.zero_mem
  have hm0 : mult ψ (𝕋) ((𝕋).parInd (D.unramTwist L hL 0)) = 1 := by
    have heq : ((𝕋).parInd (D.unramTwist L hL 0)).IsEquivalent ((𝕋).parInd D) :=
      UnitaryRep.IsEquivalent.symm ⟨D.twistEquiv L hL 0, fun g v => by
        rw [← D.compactRho_zero L hL g]; exact D.twistEquiv_compactRho L hL 0 g v⟩
    rw [mult_eq_multiplicity, multiplicity_congr heq (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← mult_eq_multiplicity]
    exact InducedMultAudit.toyD_mult_parInd_eq_one ψ IW
  rw [hm0, ENat.toNat_one, Nat.cast_one] at h0
  refine ⟨L, hL, T, hcd, hbi, hinv, h0, fun hT0 => ?_⟩
  rw [hT0, ParIndData.twistConj_zero, (𝕋).LpiOp_zero] at h0
  exact zero_ne_one h0

/-- **Both branches of `LpiOp_subrep_eq_mult` on `toyD`** (zero representation for the `m = 0`
branch, standard axioms only): on `π' = trivialRep` (`m(π') = 1`, `T' = id`, `𝓛_{π'}(id) = 1`),
`LpiOp_subrep_eq_mult` yields `m(π) ≤ 1 ∧ 𝓛_π(id) = 1` for `π = trivialRep` and
`m(π₀) ≤ 1 ∧ 𝓛_{π₀}(0) = 0` for the zero subrepresentation. -/
theorem toyD_LpiOp_subrep_eq_mult_both_branches (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) :
    let π' := trivialRep ↥(𝕋).G
    let π₀ := π'.subrep ⊥ isClosed_singleton
      (fun g v hv => by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _)
    (mult ψ (𝕋) π' ≤ 1 ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π' (ContinuousLinearMap.id ℂ π'.H) = 1) ∧
    (mult ψ (𝕋) π₀ ≤ 1 ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₀ (0 : π₀.H →L[ℂ] π₀.H) = 0) := by
  intro π' π₀
  have hm' : mult ψ (𝕋) π' = 1 := (mult_eq_multiplicity _ _ _).trans (toyD_mult_eq_one_check ψ)
  have : FiniteDimensional ℂ π'.H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have hadm' : IsAdmissible π' := fun K _ _ =>
    Module.Finite.of_injective (fixedSpace π' K).subtype Subtype.val_injective
  have hval : (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π' (ContinuousLinearMap.id ℂ π'.H) =
      ((mult ψ (𝕋) π').toNat : ℂ) := by
    rw [hm', ENat.toNat_one, Nat.cast_one]
    exact toyD_LpiOp_id ψ IW
  have hbi : ∀ k ∈ (⊤ : Subgroup ↥(𝕋).G),
      π'.ρ k ∘L ContinuousLinearMap.id ℂ π'.H = ContinuousLinearMap.id ℂ π'.H ∧
      ContinuousLinearMap.id ℂ π'.H ∘L π'.ρ k = ContinuousLinearMap.id ℂ π'.H := fun k _ => by
    constructor <;> refine ContinuousLinearMap.ext fun v => trivialRep_ρ_apply _ k v
  have h1 := (𝕋).LpiOp_subrep_eq_mult ψ IW toyD_trivialRep_isTempCC.isTemperedChi hadm'
    hm'.le (LinearIsometry.id : π'.H →ₗᵢ[ℂ] π'.H) (fun _ _ => rfl) isOpen_univ hbi
    (T := ContinuousLinearMap.id ℂ π'.H) (fun _ _ _ _ => rfl) hval
  have h0 := (𝕋).LpiOp_subrep_eq_mult ψ IW toyD_trivialRep_isTempCC.isTemperedChi hadm'
    hm'.le (⊥ : Submodule ℂ π'.H).subtypeₗᵢ (fun _ _ => rfl) isOpen_univ hbi
    (T := (0 : π₀.H →L[ℂ] π₀.H)) (fun v _ w _ => by
      have hv : (v : (⊥ : Submodule ℂ π'.H)).val = 0 :=
        (Submodule.mem_bot ℂ).mp (v : (⊥ : Submodule ℂ π'.H)).property
      change ⟪w, 0⟫_ℂ = ⟪(w : (⊥ : Submodule ℂ π'.H)).val, (v : (⊥ : Submodule ℂ π'.H)).val⟫_ℂ
      rw [hv, inner_zero_right, inner_zero_right]) hval
  have hm0 : mult ψ (𝕋) π₀ = 0 := by
    rw [mult_eq_multiplicity]
    have : Subsingleton π₀.H := ⟨fun a b => Subtype.ext (by
      rw [(Submodule.mem_bot ℂ).mp a.property, (Submodule.mem_bot ℂ).mp b.property])⟩
    exact π₀.multiplicity_eq_zero_of_subsingleton (𝕋).H ((𝕋).xi ψ.toAddChar)
  exact ⟨⟨h1.1, by simpa [hm'] using h1.2⟩,
    ⟨h0.1, by rw [hm0, ENat.toNat_zero, Nat.cast_zero] at h0; exact h0.2⟩⟩

/-- **Necessity of `mult ψ d π' ≤ 1` in `LpiOp_subrep_eq_mult`** (standard axioms only):
on `toyD`, the 2-dimensional trivial representation `π' = 1 ⊕ 1` has `m(π') = 2`, is admissible and
`IsTemperedChi`, and the `⊤`-bi-invariant operator `T' = 2 • P₀` (twice the projection onto the
first coordinate) satisfies `𝓛_{π'}(T') = 2 = m(π')`, yet on the first summand `π = 1` the
restricted operator `T = 2 • id` has `𝓛_π(T) = 2 ≠ 1 = m(π)`. -/
theorem toyD_LpiOp_subrep_counterexample_without_mult_le_one (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) :
    ∃ (π π' : UnitaryRep ↥(𝕋).G) (S : π.H →ₗᵢ[ℂ] π'.H) (T' : π'.H →L[ℂ] π'.H)
      (T : π.H →L[ℂ] π.H),
      (𝕋).IsTemperedChi (CentralCharOn.one (𝕋)) π' ∧
      IsAdmissible π' ∧
      (∀ g v, S (π.ρ g v) = π'.ρ g (S v)) ∧
      (∀ k ∈ (⊤ : Subgroup ↥(𝕋).G), π'.ρ k ∘L T' = T' ∧ T' ∘L π'.ρ k = T') ∧
      (∀ v ∈ localSmoothVectors F π, ∀ w ∈ localSmoothVectors F π,
        ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ) ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π' T' = ((mult ψ (𝕋) π').toNat : ℂ) ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π T ≠ ((mult ψ (𝕋) π).toNat : ℂ) := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let π' : UnitaryRep ↥(𝕋).G :=
    { H := H₂
      toContRepresentation :=
        { toMonoidHom :=
            { toFun := fun _ => ContinuousLinearMap.id ℂ H₂
              map_one' := rfl
              map_mul' := fun _ _ => rfl } }
      isUnitary := fun _ _ _ => rfl
      strongCont := fun _ => continuous_const }
  let π := trivialRep ↥(𝕋).G
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  have hb0_norm : ‖b₂ 0‖ = 1 := b₂.orthonormal.left 0
  have hb1_norm : ‖b₂ 1‖ = 1 := b₂.orthonormal.left 1
  let S : π.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ H₂ hb0_norm
  let S₁ : π.H →ₗᵢ[ℂ] π'.H := LinearIsometry.toSpanSingleton ℂ H₂ hb1_norm
  have hπ'_temp : (𝕋).IsTemperedChi (CentralCharOn.one (𝕋)) π' := by
    refine ⟨weaklyContainedIn_iff_isCoeffLimit.mpr fun v => ?_, fun a =>
      ContinuousLinearMap.ext fun x => by simp [π', CentralCharOn.one_toHom]; rfl⟩
    have h1 : IsCoeffLimit (leftRegular ↥(𝕋).G) fun _ => (1 : ℂ) :=
      (weaklyContainedIn_trivialRep_iff (G := ↥(𝕋).G)).mp toyD_trivialRep_isTempCC.left.right
    have hcoef : (fun g : ↥(𝕋).G => ⟪π'.ρ g v, v⟫_ℂ) = (‖v‖ ^ 2) • fun _ => (1 : ℂ) := by
      funext g
      change ⟪v, v⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      simp
    exact hcoef ▸ h1.smul (sq_nonneg ‖v‖)
  have : FiniteDimensional ℂ π'.H := inferInstanceAs (FiniteDimensional ℂ H₂)
  have hadm' : IsAdmissible π' := fun K _ _ =>
    Module.Finite.of_injective (fixedSpace π' K).subtype Subtype.val_injective
  let W₀ : Submodule ℂ π'.H := S.toLinearMap.range
  have hW₀c : IsClosed (W₀ : Set π'.H) := S.isometry.isClosedEmbedding.isClosed_range
  have hW₀i : ∀ g, ∀ v ∈ W₀, π'.ρ g v ∈ W₀ := fun _ _ hv => hv
  have hS₁_orth : ∀ z : π.H, S₁ z ∈ W₀ᗮ := by
    intro z y hy
    rcases hy with ⟨w, rfl⟩
    let w' : ℂ := w
    let z' : ℂ := z
    change ⟪w' • b₂ 0, z' • b₂ 1⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, b₂.orthonormal.right (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, mul_zero]
  let one : π.H := (1 : ℂ)
  let e₁ : π.H ≃ₗᵢ[ℂ] (π'.subrepOrth W₀ hW₀i).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := S₁.toLinearMap.codRestrict W₀ᗮ hS₁_orth
        norm_map' := fun v => S₁.norm_map v }
      (fun ⟨x, hx⟩ => by
        refine ⟨show π.H from x 1, Subtype.ext ?_⟩
        have hx0 : x 0 = 0 := by
          have h := hx (b₂ 0) ⟨one, one_smul ℂ (b₂ 0)⟩
          have h' : ⟪b₂ 0, x⟫_ℂ = 0 := h
          simpa [b₂, EuclideanSpace.basisFun_apply] using h'
        ext i
        change (x 1 • b₂ 1) i = x i
        fin_cases i <;> simp [b₂, hx0])
  have hm_triv : mult ψ (𝕋) π = 1 :=
    (mult_eq_multiplicity _ _ _).trans (toyD_mult_eq_one_check ψ)
  have hm' : mult ψ (𝕋) π' = 2 := by
    rw [mult_eq_multiplicity, π'.multiplicity_eq_add_subrep W₀ hW₀c hW₀i (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← multiplicity_congr ⟨S.equivRange, fun _ _ => Subtype.ext rfl⟩ (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← multiplicity_congr ⟨e₁, fun _ _ => Subtype.ext rfl⟩ (𝕋).H ((𝕋).xi ψ.toAddChar),
      ← mult_eq_multiplicity, hm_triv]
    norm_num
  let T' : π'.H →L[ℂ] π'.H := (2 : ℂ) • (innerSL ℂ (b₂ 0)).smulRight (b₂ 0)
  let T : π.H →L[ℂ] π.H := (2 : ℂ) • ContinuousLinearMap.id ℂ π.H
  refine ⟨π, π', S, T', T, hπ'_temp, hadm', fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro v _ w _
    let v' : ℂ := v
    let w' : ℂ := w
    have hSv : S v = v' • b₂ 0 := rfl
    have hSw : S w = w' • b₂ 0 := rfl
    have hT'v : T' (S v) = (2 : ℂ) • (⟪b₂ 0, v' • b₂ 0⟫_ℂ • b₂ 0) := by
      rw [hSv]; rfl
    rw [hSw, hT'v]
    change ⟪w', (2 : ℂ) • v'⟫_ℂ = _
    simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hb0_norm]
    norm_num
  · rw [hm', (𝕋).LpiOp_smul, (𝕋).LpiOp_smulRight]
    have hL : (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW π' (b₂ 0) (b₂ 0) = 1 := by
      have h1 : (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW π' (S one) (S one) =
          (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW π one one :=
        (𝕋).Lpi_map ψ IW S one one fun _ _ => rfl
      have hS1 : S one = b₂ 0 := one_smul ℂ (b₂ 0)
      rw [hS1] at h1
      rw [h1]
      exact (toyD_Lpi_trivialRep ψ IW 1 1).trans (by rw [map_one, mul_one])
    rw [hL, mul_one]
    norm_num
  · rw [hm_triv, (𝕋).LpiOp_smul, toyD_LpiOp_id ψ IW, mul_one, ENat.toNat_one, Nat.cast_one]
    norm_num

end GSpinGGP.SpectralUnitSectionAudit
