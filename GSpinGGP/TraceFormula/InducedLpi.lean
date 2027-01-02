/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviFactor
import GSpinGGP.TraceFormula.FlagRemoval
import GSpinGGP.TraceFormula.TemperedRankOne

/-!
# `𝓛` of a parabolically induced representation

Thesis Prop. 9.3.7 (Beuzart-Plessis, Astérisque 418, Prop. 7.4.1): for a GGP datum `d`, a parabolic
subgroup `P = M U` and an irreducible tempered representation `σ` of `M`, let `d'` be the datum of
the classical part of `M` and `σ'` the corresponding factor of `σ`.  Then `𝓛_{i_P(σ)} ≠ 0` if and
only if `𝓛_{σ'} ≠ 0`.

* `GGPData.LpiNeZero_parInd_iff_leviFactor`: the statement, for any central character of `σ'`;
* `GGPData.LpiNeZero_parInd_iff_centralCharOf`: the same with the central character of `σ'` computed
  from `σ'`.

Non-archimedean, because `GGPData.LpiNeZero` is; over `ℝ` and `ℂ` the statements are the same.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Module

namespace GSpinGGP

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

variable {F : Type} [NontriviallyNormedField F]

/-- `GSpin.map` of the identity is the identity. -/
private theorem map_refl_apply [LocalField F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) (g : ↥(GSpin Q)) :
    GSpin.map (QuadraticMap.IsometryEquiv.refl Q).toIsometry hQ g = g :=
  Subtype.ext (Units.ext ((GSpin.coe_map _ _ _).trans
    (AlgHom.congr_fun (CliffordAlgebra.map_id Q) _)))

/-- A datum presents its own pair of spaces.  Unified: every local field. -/
theorem GGPData.presents_self [LocalField F] (d : GGPData F) :
    Presents d d.QW d.QV d.pairEquiv.symm :=
  .inl ⟨.refl _, .refl _, fun _ =>
    (Prod.ext (map_refl_apply d.nondeg _) (map_refl_apply d.nondeg_QV _)).symm⟩

namespace GGPData

variable [PAdicField F] {d d' : GGPData F} {D : d.ParIndData}

/-- The parabolic subgroup `P` of `D` with the projection to `P/U`. -/
private def leviParQuot (D : d.ParIndData) : ParQuot ↥d.G (d.LeviQuot D.FW D.FV) where
  toIwasawaDecomp := D.toIwasawaDecomp
  q := QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf (d.whittB D.FW D.FV))
  isOpenQuotientMap_q := (QuotientGroup.isOpenQuotientMap_mk :
    IsOpenQuotientMap (QuotientGroup.mk : ↥(d.whittB D.FW D.FV) → d.LeviQuot D.FW D.FV))

/-- The same subgroup in `GSpin(W) × GSpin(V)`. -/
private def pairParQuot (D : d.ParIndData) :
    ParQuot (↥(GSpin d.QW) × ↥(GSpin d.QV)) (d.LeviQuot D.FW D.FV) :=
  (leviParQuot D).preEquiv d.pairEquiv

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
  obtain ⟨U, hU⟩ := ((leviParQuot D).comapCME_ind_isEquivalent d.pairEquiv D.σ).symm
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

`χ'` is determined by `σ'` (`LpiNeZero_parInd_iff_centralCharOf`).  The proof does not use that `P`
is proper (`hD.proper`).

Non-archimedean, because `LpiNeZero` is; the statement over `ℝ` and `ℂ` is the same. -/
theorem LpiNeZero_parInd_iff_leviFactor {χ : CentralCharOn d} {χ' : CentralCharOn d'}
    {σ' : UnitaryRep ↥d'.G} (hD : d.IsTempIndData χ D) (hσ' : IsTempered σ')
    (hχ' : d'.IsTemperedChi χ' σ') (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ')
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (IW' : d'.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) ↔ d'.LpiNeZero χ' ψ IW' σ' := by
  have hh := GSpin.isMulRightInvariant_haar_prod d.nondeg d.nondeg_QV
  have hσa := cartier_admissible_leviQuot d D.FW D.FV D.σ hD.tempered.1
  have : T2Space (d.LeviQuot D.FW D.FV) := d.t2Space_leviQuot D.FW D.FV
  have hπ : d.IsTemperedChi χ (d.parInd D) :=
    ⟨weaklyContainedIn_parInd D hD.tempered.2, hD.hasCentralChar_parInd⟩
  obtain ⟨hρ, e'⟩ := lpiNeZero_iff_pair hχ' (isEquivalent_comapCME_pairEquiv σ') ψ IW'
  have hρi := (UnitaryRep.isIrreducible_comapCME d'.pairEquiv σ').2 hσ'.1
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
central character of `σ'` is not a hypothesis.

A remark on the use in families (Thesis Thm. 9.2.1): twisting `σ` by an unramified character of `M`
which is trivial on the classical part does not change `σ'`, so by this theorem `𝓛 ≠ 0` does not
change either.  For the flags of a reduced Levi datum and `x ∈ (a_M^G)^*` the character
`e^{i⟨x, H_M(·)⟩}` is such a character (`ReducedLeviDatum.charQuot_eq_one_of_isLeviEmbedding`).

Non-archimedean, because `LpiNeZero` is; the statement over `ℝ` and `ℂ` is the same. -/
theorem LpiNeZero_parInd_iff_centralCharOf {χ : CentralCharOn d} {σ' : UnitaryRep ↥d'.G}
    (hD : d.IsTempIndData χ D) (hσ' : IsTempered σ') (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ')
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (IW' : d'.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) ↔
      d'.LpiNeZero (centralCharOf d' σ' hσ' (IsLeviFactor.isTrivialOn_AGH d hD hf)) ψ IW' σ' :=
  LpiNeZero_parInd_iff_leviFactor hD hσ'
    ⟨hσ'.2, (centralCharOf_spec d' σ' hσ' (IsLeviFactor.isTrivialOn_AGH d hD hf)).2⟩ hf ψ IW IW'

end GGPData

end GSpinGGP
