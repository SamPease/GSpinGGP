/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.AlignedLeviDatum
import GSpinGGP.GGP.LeviFactor
import GSpinGGP.TraceFormula.FlagRemoval
import GSpinGGP.TraceFormula.TemperedRankOne

/-!
# `𝓛` of a parabolically induced representation

Thesis Prop. 9.3.7 (Beuzart-Plessis, Astérisque 418, Prop. 7.4.1): for a GGP datum `d`, a parabolic
subgroup `P = M U` and an irreducible tempered representation `σ` of `M`, let `d'` be the datum of
the classical part of `M` and `σ'` the corresponding factor of `σ`.  Then `𝓛_{i_P(σ)} ≠ 0` if and
only if `𝓛_{σ'} ≠ 0`.  The statements use `IsTempIndData`, which requires `P` to be proper; the
proofs do not use properness, and `pairLpiNeZero_ind_flag_iff` also covers `P = G`.

* `GGPData.LpiNeZero_parInd_iff_leviFactor`: the statement, for any central character of `σ'`;
* `GGPData.LpiNeZero_parInd_iff_centralCharOf`: the same with the central character of `σ'` computed
  from `σ'`;
* `GGPData.LpiNeZero_parInd_iff_of_common_leviFactor`, `GGPData.LpiNeZero_unramTwist_iff`: two
  induction data with a common factor `σ'` have `𝓛 ≠ 0` together; in particular the twists by
  `ν + x` and by `ν`, for `x ∈ (a_M^G)^*`;
* `GGPData.ParIndData.hasCentralChar_parInd_iff_sigma`,
  `GGPData.ParIndData.isTempIndData_unramTwist`:
  `A_G(F)` acts on `i_P^G(σ)` by `χ` iff it acts on `σ` by `χ`, and the twists of a
  square-integrable datum in `L.chiSlice` are tempered induction data with central character `χ`;
* `GGPData.htwist_of_isTempIndData`: the hypothesis `htwist` of
  `GGPData.LpiNeZero_of_mult_ne_zero_of_twist_invariance`, given that the twists of a
  square-integrable `σ` with the right central character are tempered induction data.

Non-archimedean, because `GGPData.LpiNeZero` is; over `ℝ` and `ℂ` the statements are the same.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Module

namespace GSpinGGP

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

variable {F : Type} [NontriviallyNormedField F]

/-- A datum presents its own pair of spaces.  Unified: every local field. -/
theorem GGPData.presents_self [LocalField F] (d : GGPData F) :
    Presents d d.QW d.QV d.pairEquiv.symm :=
  .inl ⟨.refl _, .refl _, fun _ =>
    (Prod.ext (GSpin.map_refl d.nondeg _) (GSpin.map_refl d.nondeg_QV _)).symm⟩

namespace GGPData

variable [PAdicField F] {d d' : GGPData F} {D : d.ParIndData}

/-- The parabolic subgroup `P` of `D` in `GSpin(W) × GSpin(V)`, with the projection to `P/U`. -/
private def pairParQuot (D : d.ParIndData) :
    ParQuot (↥(GSpin d.QW) × ↥(GSpin d.QV)) (d.LeviQuot D.FW D.FV) :=
  D.toParQuot.preEquiv d.pairEquiv

private theorem isFlagProj_pairParQuot (D : d.ParIndData) :
    IsFlagProj D.FW D.FV (pairParQuot D) where
  mem_P g := by
    change d.fst (d.pair g) ∈ flagStab D.FW ∧ d.snd (d.pair g) ∈ flagStab D.FV ↔ _
    rw [d.fst_pair, d.snd_pair]
  q_eq_one p := (QuotientGroup.eq_one_iff (⟨d.pairEquiv p.1, p.2⟩ : ↥(d.whittB D.FW D.FV))).trans
    (by
      change d.fst (d.pair p.1) ∈ flagUnip D.FW ∧ d.snd (d.pair p.1) ∈ flagUnip D.FV ↔ _
      rw [d.fst_pair, d.snd_pair])

private theorem parInd_isEquivalent (D : d.ParIndData)
    [(haar : Measure (↥(GSpin d.QW) × ↥(GSpin d.QV))).IsMulRightInvariant] :
    (((pairParQuot D).ind D.σ).comapCME d.pairEquiv.symm).IsEquivalent (d.parInd D) := by
  obtain ⟨U, hU⟩ := (D.toParQuot.comapCME_ind_isEquivalent d.pairEquiv D.σ).symm
  exact ⟨U, fun g v => (hU (d.pairEquiv.symm g) v).trans
    (congrArg (fun x => (d.parInd D).ρ x (U v)) (d.pairEquiv.apply_symm_apply g))⟩

/-- `π` and a representation `ρ` of `GSpin(W) × GSpin(V)` which corresponds to it. -/
private theorem lpiNeZero_iff_pair {χ : CentralCharOn d} {π : UnitaryRep ↥d.G}
    (hπ : d.IsTemperedChi χ π) {ρ : UnitaryRep (↥(GSpin d.QW) × ↥(GSpin d.QV))}
    (E : (ρ.comapCME d.pairEquiv.symm).IsEquivalent π) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) : PairTempered d.QW d.QV ρ ∧
      (d.LpiNeZero χ ψ IW π ↔ PairLpiNeZero ψ d.QW d.QV ρ) := by
  obtain ⟨U, hU⟩ := id E
  have hρ := hπ.of_isometry U.toLinearIsometry hU
  exact ⟨⟨d, _, χ, d.presents_self, hρ⟩,
    (exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW E.symm).trans
      (pairLpiNeZero_iff d.presents_self hρ IW).symm⟩

private theorem isEquivalent_comapCME_pairEquiv (π : UnitaryRep ↥d.G) :
    ((π.comapCME d.pairEquiv).comapCME d.pairEquiv.symm).IsEquivalent π :=
  ⟨.refl ℂ π.H, fun g v => congrArg (fun x => π.ρ x v) (d.pairEquiv.apply_symm_apply g)⟩

/-- **Thesis, Prop. 9.3.7** (Beuzart-Plessis, Astérisque 418, Prop. 7.4.1): `𝓛 ≠ 0` for `i_P(σ)` if
and only if `𝓛 ≠ 0` for the factor `σ'` of `σ` on the classical part of the Levi quotient.

`χ'` is determined by `σ'` (`LpiNeZero_parInd_iff_centralCharOf`).  The factor `σ'` is assumed
irreducible; it is tempered because `σ` is (`IsLeviFactor.weaklyContainedIn`).  `IsTempIndData`
contains that `P` is proper (`hD.proper`), but the proof does not use it, so the argument also
covers `P = G`; `pairLpiNeZero_ind_flag_iff` has no such hypothesis.

Non-archimedean, because `LpiNeZero` is; the statement over `ℝ` and `ℂ` is the same. -/
theorem LpiNeZero_parInd_iff_leviFactor {χ : CentralCharOn d} {χ' : CentralCharOn d'}
    {σ' : UnitaryRep ↥d'.G} (hD : d.IsTempIndData χ D) (hσ' : σ'.IsIrreducible)
    (hχ' : d'.IsTemperedChi χ' σ') (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ')
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (IW' : d'.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) ↔ d'.LpiNeZero χ' ψ IW' σ' := by
  have hh := GSpin.isMulRightInvariant_haar_prod d.nondeg d.nondeg_QV
  have hσa := cartier_admissible_leviQuot d D.FW D.FV D.σ hD.tempered.1
  have : T2Space (d.LeviQuot D.FW D.FV) := d.t2Space_leviQuot D.FW D.FV
  have hπ : d.IsTemperedChi χ (d.parInd D) :=
    ⟨weaklyContainedIn_parInd D hD.tempered.2, hD.hasCentralChar_parInd⟩
  obtain ⟨hρ, e'⟩ := lpiNeZero_iff_pair hχ' (isEquivalent_comapCME_pairEquiv σ') ψ IW'
  have hρi := (UnitaryRep.isIrreducible_comapCME d'.pairEquiv σ').2 hσ'
  have hV := d.finrank_V
  have hV' := d'.finrank_V
  have hW : finrank F (Fin d.m → F) = d.m := finrank_fin_fun F
  have hW' : finrank F (Fin d'.m → F) = d'.m := finrank_fin_fun F
  refine (lpiNeZero_iff_pair hπ (parInd_isEquivalent D) ψ IW).2.trans (Iff.trans ?_ e'.symm)
  obtain ⟨ι, hι, T, hT⟩ := hf
  rcases hι with ⟨jW, jV, h1, h2, h3, h4, h5⟩ | ⟨jW, jV, h1, h2, h3, h4, h5⟩
  · refine pairLpiNeZero_ind_flag_iff d.nondeg d.nondeg_QV (isFlagProj_pairParQuot D) d'.nondeg
      d'.nondeg_QV jW jV h1 h2 (by omega) (by omega) hD.tempered hσa hρi hρ T (fun g p hp v => ?_) ψ
    obtain ⟨p', hp', hι⟩ := h5 (d'.pairEquiv g)
    refine (hT _ v).trans (congrArg (fun m => D.σ.ρ m (T v)) (hι.trans ?_))
    exact congrArg QuotientGroup.mk (Subtype.ext (hp'.trans (congrArg d.pair hp.symm)))
  · refine Iff.trans ?_ pairLpiNeZero_swap_iff
    refine pairLpiNeZero_ind_flag_iff d.nondeg d.nondeg_QV (isFlagProj_pairParQuot D) d'.nondeg_QV
      d'.nondeg jW jV h1 h2 (by omega) (by omega) hD.tempered hσa
      ((UnitaryRep.isIrreducible_comapCME _ _).2 hρi) hρ.swap T (fun g p hp v => ?_) ψ
    obtain ⟨p', hp', hι⟩ := h5 (d'.pairEquiv (g.2, g.1))
    refine (hT _ v).trans (congrArg (fun m => D.σ.ρ m (T v)) (hι.trans ?_))
    exact congrArg QuotientGroup.mk (Subtype.ext (hp'.trans (congrArg d.pair hp.symm)))

/-- **Thesis, Prop. 9.3.7, with the central character computed from `σ'`**: the form in which the
central character of `σ'` is not a hypothesis.  As in `LpiNeZero_parInd_iff_leviFactor`, that `P` is
proper is not used.

A remark on the use in families (Thesis Thm. 9.2.1): twisting `σ` by an unramified character of `M`
which is trivial on the classical part does not change `σ'`, so by this theorem `𝓛 ≠ 0` does not
change either.  For the flags of a reduced Levi datum and `x ∈ (a_M^G)^*` the character
`e^{i⟨x, H_M(·)⟩}` is such a character (`ReducedLeviDatum.charQuot_eq_one_of_isLeviEmbedding`).

Non-archimedean, because `LpiNeZero` is; the statement over `ℝ` and `ℂ` is the same. -/
theorem LpiNeZero_parInd_iff_centralCharOf {χ : CentralCharOn d} {σ' : UnitaryRep ↥d'.G}
    (hD : d.IsTempIndData χ D) (hσ' : σ'.IsIrreducible)
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (IW' : d'.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) ↔
      d'.LpiNeZero (centralCharOf d' σ' ⟨hσ', hf.weaklyContainedIn hD.tempered.2⟩
        (IsLeviFactor.isTrivialOn_AGH d hD hf)) ψ IW' σ' :=
  LpiNeZero_parInd_iff_leviFactor hD hσ' (centralCharOf_spec d' σ' _ _).isTemperedChi hf ψ IW IW'

/-! ## Two data with a common factor -/

section Common

variable {D₁ : d.ParIndData} {χ : CentralCharOn d}

/-- **`𝓛 ≠ 0` depends only on the factor `σ'`**, for data with the same central character. -/
theorem LpiNeZero_parInd_iff_of_common_leviFactor {σ' : UnitaryRep ↥d'.G}
    (hD : d.IsTempIndData χ D) (hD₁ : d.IsTempIndData χ D₁) (hσ' : σ'.IsIrreducible)
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') (hf₁ : d.IsLeviFactor D₁.FW D₁.FV d' D₁.σ σ')
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) ↔ d.LpiNeZero χ ψ IW (d.parInd D₁) := by
  obtain ⟨IW'⟩ := d'.exists_iwasawaDatum
  exact (LpiNeZero_parInd_iff_centralCharOf hD hσ' hf ψ IW IW').trans
    (LpiNeZero_parInd_iff_centralCharOf hD₁ hσ' hf₁ ψ IW IW').symm

/-- A factor of the twist of `σ` by `ν` is a factor of the twist by `ν + x`. -/
private theorem isLeviFactor_unramTwist_add (L : d.ReducedLeviDatum)
    (hL : d.IsLevi D.FW D.FV L.M) (hFW : D.FW = L.FW) (hFV : D.FV = L.FV) {ν : L.aMDual}
    {x : L.aMDual} (hx : x ∈ L.aMGDual) {ι : ↥d'.G →* d.LeviQuot D.FW D.FV}
    (hι : d.IsLeviEmbedding D.FW D.FV d' ι) {σ' : UnitaryRep ↥d'.G} (T : σ'.H →ₗᵢ[ℂ] D.σ.H)
    (hT : ∀ g v, T (σ'.ρ g v) = (D.σ.twist (L.charQuot hL ν)).ρ (ι g) (T v)) :
    d.IsLeviFactor D.FW D.FV d' (D.σ.twist (L.charQuot hL (ν + x))) σ' :=
  ⟨ι, hι, T, fun g v => (hT g v).trans (congrArg (fun z : Circle => (z : ℂ) • D.σ.ρ (ι g) (T v))
    (L.charQuot_add_apply hL hFW hFV ν hx hι g).symm)⟩

/-- **The condition is the same for the twists by `ν + x` and by `ν`**, `x ∈ (a_M^G)^*`, given that
both twists are tempered induction data: they have the same factor `σ'`. -/
theorem LpiNeZero_unramTwist_iff (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)
    (hFW : D.FW = L.FW) (hFV : D.FV = L.FV) {ν : L.aMDual} {x : L.aMDual} (hx : x ∈ L.aMGDual)
    (h₁ : d.IsTempIndData χ (D.unramTwist L hL (ν + x)))
    (h₀ : d.IsTempIndData χ (D.unramTwist L hL ν)) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) := by
  obtain ⟨d', ι, σ', hι, hσ', T, hT⟩ := exists_leviEmbedding_factor d h₀
  have key := LpiNeZero_parInd_iff_of_common_leviFactor (D := D.unramTwist L hL (ν + x))
    (D₁ := D.unramTwist L hL ν) (d' := d') (σ' := σ') h₁ h₀ hσ'.1
  exact key (isLeviFactor_unramTwist_add L hL hFW hFV hx hι T hT) ⟨ι, hι, T, hT⟩ ψ IW

/-- **`A_G(F)` acts on `i_P^G(σ)` by `χ` iff it acts on `σ` by `χ`**
(`unitaryInd_rho_eq_smul_iff_of_mem_center`).  For a `CentralCharOn d`, the right-hand side is
`ParIndData.AGActsBy` (`TraceFormula/MirabolicComparison.lean`).

Three cases: `F` `p`-adic only because `AG_le_whittB` binds `[PAdicField F]`; the statement and
proof are the same over `ℝ` and `ℂ`. -/
theorem ParIndData.hasCentralChar_parInd_iff_sigma {D : d.ParIndData} {χ : ↥d.AG → ℂ} :
    HasCentralChar (d.parInd D) d.AG χ ↔
      ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
        (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = χ a • 1 :=
  forall_congr' fun a =>
    unitaryInd_rho_eq_smul_iff_of_mem_center D.toIwasawaDecomp D.sigmaP (d.AG_le_center a.property)
      (d.AG_le_whittB D.FW D.FV a.property) (χ a)

/-- **Every twist in `L.chiSlice` of a square-integrable datum with proper flags and central
character `χ` is a tempered induction datum with central character `χ`.**

Three cases: `F` `p`-adic; over `ℝ` and `ℂ`, `chiSlice = (a_M^G)^*` and every twist in
`i(a_M^G)^*` preserves temperedness and the central character `χ` on `A_G(F)`. -/
theorem ParIndData.isTempIndData_unramTwist {L : d.ReducedLeviDatum} {D : d.ParIndData}
    (hL : d.IsLevi D.FW D.FV L.M) (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d}
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (hprop : d.IsProperFlagPair D.FW D.FV) {ν : L.aMDual} (hν : ν ∈ L.chiSlice) :
    d.IsTempIndData χ (D.unramTwist L hL ν) := by
  have htemp : IsTempered (D.unramTwist L hL ν).σ :=
    (D.unramTwist L hL ν).isTempered_σ_of_isSquareIntegrable L hL
      (ParIndData.isSquareIntegrable_leviRep_unramTwist hsq ν)
  have hcc : HasCentralChar (d.parInd (D.unramTwist L hL ν)) d.AG
      (fun a => ((χ.toHom a : Circle) : ℂ)) :=
    ParIndData.hasCentralChar_of_mem_chiSlice hχ hν
  have hσcc := ParIndData.hasCentralChar_parInd_iff_sigma (D := D.unramTwist L hL ν).1 hcc
  exact ⟨hprop, htemp, d.AG_le_whittB D.FW D.FV, hσcc⟩

/-- **The hypothesis `htwist` of `LpiNeZero_of_mult_ne_zero_of_twist_invariance`** follows if the
twists `σ_{iν}`, `ν ∈ i a*_{M,χ}`, are tempered induction data with central character `χ` for
proper flags.  If the flags are not proper, `(a_M^G)^* = 0`. -/
theorem htwist_of_isTempIndData (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (h : ∀ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M),
      D.FW = L.FW → D.FV = L.FV → L.IsSquareIntegrable (D.leviRep hL) →
      HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)) →
      d.IsProperFlagPair L.FW L.FV → ∀ ν ∈ L.chiSlice,
        d.IsTempIndData χ (D.unramTwist L hL ν)) :
    ∀ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M),
      D.FW = L.FW → D.FV = L.FV → L.IsSquareIntegrable (D.leviRep hL) →
      HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)) →
      ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
          d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) := by
  intro L D hL hFW hFV hsq hχ ν hν x
  by_cases h0 : L.aMGDual = ⊥
  · rw [show (x : L.aMDual) = 0 from (Submodule.eq_bot_iff _).1 h0 _ x.2, add_zero]
  · have hT := h L D hL hFW hFV hsq hχ (L.isProperFlagPair_of_aMGDual_ne_bot h0)
    exact LpiNeZero_unramTwist_iff L hL hFW hFV x.2
      (hT _ (L.chiSlice.add_mem hν (L.aMGDual_le_chiSlice x.2))) (hT ν hν) ψ IW

end Common

end GGPData

end GSpinGGP
