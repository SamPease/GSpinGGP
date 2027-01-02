/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.AlignedLeviDatum
import GSpinGGP.Sanity.AnisotropicCharacter
import GSpinGGP.Sanity.CodimOneInduction
import GSpinGGP.TraceFormula.InducedLpi

/-!
# Checks of `𝓛_{i_P(σ)} ≠ 0 ↔ 𝓛_{σ'} ≠ 0`

* `exists_isTempIndData_isLeviFactor`: every irreducible tempered `σ'` of `G̃(F)` that is trivial on
  `A_{G̃,H̃}(F)` is the factor of an irreducible tempered `σ` of a proper parabolic subgroup, with
  `σ = μ ⊠ σ'` for an irreducible tempered `μ`.  So the hypotheses of
  `GGPData.LpiNeZero_parInd_iff_centralCharOf` can be satisfied for every such `σ'`.
* `exists_LpiNeZero_parInd_true_and_false`: on one datum with `dim W̃ = 2`, `dim Ṽ = 3`, both sides
  of the theorem are true for one `σ` and both are false for another.  The value of `𝓛_{σ'}` is
  computed without the theorem; the conclusions on `i_P(σ)` are deduced from the theorem itself,
  showing that the statement is not one-sided.
* `hypW_LpiNeZero_and_leviFactor`: an agreement of two independent computations.  For `W` a
  hyperbolic plane, `dim V = 3` and a Borel subgroup of `GSpin(V)`, both sides are true for every
  `σ` and every factor `σ'`; neither proof uses the theorem.

Not covered: an infinite-dimensional `σ'`, and a computation of the left side for `r ≥ 1`
independent of the theorem.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Module GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Every `σ'` occurs -/

section Exists

variable {d : GGPData F}

/-- `μ ⊠ σ'` on the Levi quotient, for an isomorphism `Ψ` of `A × G̃(F)` with it: it is tempered if
`μ` and `σ'` are, and it contains `σ'` on the second factor. -/
private theorem exists_rep_leviQuot {d' : GGPData F} {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A] (Ψ : (A × ↥d'.G) ≃ₜ* d.LeviQuot FW FV) {μ : UnitaryRep A} (hμ : IsTempered μ)
    {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ') :
    ∃ σ : UnitaryRep (d.LeviQuot FW FV), IsTempered σ ∧
      (∀ g, σ'.ρ g = 1 → σ.ρ (Ψ (1, g)) = 1) ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] σ.H, ∀ g v, T (σ'.ρ g v) = σ.ρ (Ψ (1, g)) (T v) := by
  have : T2Space (d.LeviQuot FW FV) := d.t2Space_leviQuot FW FV
  have := subgroup_secondCountableTopology F d.ambient d.G
  have := subgroup_secondCountableTopology F d'.ambient d'.G
  have hB := isOuterTensor_outerTensor μ σ'
  have hτ : IsTempered (μ.outerTensor σ') :=
    ⟨hB.isIrreducible hμ.1 hσ'.1, hB.weaklyContainedIn hμ.2 hσ'.2⟩
  have hΨ : ∀ g, ((μ.outerTensor σ').comapCME Ψ.symm).ρ (Ψ (1, g)) =
      (μ.outerTensor σ').ρ (1, g) := fun g =>
    congrArg (μ.outerTensor σ').ρ (Ψ.symm_apply_apply (1, g))
  have := hμ.1.1
  obtain ⟨w, hw⟩ := exists_norm_eq (E := μ.H) zero_le_one
  refine ⟨(μ.outerTensor σ').comapCME Ψ.symm, (isTempered_comapCME_iff Ψ.symm _).2 hτ,
    fun g hg => ?_, ⟨(hB.left w).toLinearMap, fun v => ?_⟩, fun g v => ?_⟩
  · have h := hB.rho_eq_smul (a := 1) (c := g) (z := 1) (w := 1) (by rw [map_one, one_smul])
      (by rw [hg, one_smul])
    rw [hΨ]
    rwa [one_mul, one_smul] at h
  · exact (hB.norm_map w v).trans (by rw [hw, one_mul])
  · rw [hΨ]
    exact (hB.map_rho_one_left g w v).symm

/-- **Every irreducible tempered `σ'` of `G̃(F)` that is trivial on `A_{G̃,H̃}(F)` is the factor of
a tempered induction datum**, for the parabolic subgroup of the datum `(Ṽ, V₁)` with Levi factor
`GL_{r+1} × G̃`; it is proper if `V₁` is not a hyperbolic plane. -/
theorem exists_isTempIndData_isLeviFactor (d : GGPData F) (hd : ¬ IsHypPlane d.auxData.QV)
    {σ' : UnitaryRep ↥d.G} (hσ' : IsTempered σ') (h1 : IsTrivialOn σ' (d.AGH : Set ↥d.G)) :
    ∃ (D : d.auxData.ParIndData) (χ : CentralCharOn d.auxData), d.auxData.IsTempIndData χ D ∧
      d.auxData.IsLeviFactor D.FW D.FV d D.σ σ' := by
  let FW : IsotropicFlag d.auxData.QW := .bot _
  let FV := d.isHypFrame_aux.stepFlag
  obtain ⟨ι, hι, hp⟩ := exists_isLeviEmbedding_auxData (d := d)
  obtain ⟨_, _, _, _, _, _, _, _, Ψ, -, -, hΨ, -⟩ :=
    hι.exists_mulEquiv (Nat.zero_le _) d.isHypFrame_aux.stepFlag_len
  have i₁ := secondCountableTopology_GL F (Fin (finrank F ↥FW.top))
  have i₂ := secondCountableTopology_GL F (Fin (finrank F ↥FV.top))
  borelize (GL (Fin (finrank F ↥FW.top)) F) (GL (Fin (finrank F ↥FV.top)) F)
  obtain ⟨μ₁, hμ₁⟩ := exists_isTempered_gl (F := F) (finrank F ↥FW.top)
  obtain ⟨μ₂, hμ₂⟩ := exists_isTempered_gl (F := F) (finrank F ↥FV.top)
  have hB := isOuterTensor_outerTensor μ₁ μ₂
  obtain ⟨σ, hσ, hσ1, T, hT⟩ := exists_rep_leviQuot Ψ (μ := μ₁.outerTensor μ₂)
    ⟨hB.isIrreducible hμ₁.1 hμ₂.1, hB.weaklyContainedIn hμ₁.2 hμ₂.2⟩ hσ'
  obtain ⟨K, hK, hmul⟩ := d.auxData.exists_isCompact_mul_whittB FW FV
  let D : d.auxData.ParIndData := ⟨FW, FV, K, hK, hmul, σ⟩
  have hle := d.auxData.AG_le_whittB FW FV
  obtain ⟨z, hz⟩ := schur_central σ hσ.1
  have hc : ∀ a : ↥d.auxData.AG, (QuotientGroup.mk (⟨a, hle a.2⟩ : ↥(d.auxData.whittB FW FV)) :
      d.auxData.LeviQuot FW FV) ∈ Subgroup.center (d.auxData.LeviQuot FW FV) := fun a =>
    Subgroup.mem_center_iff.2 fun q => by
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg QuotientGroup.mk (Subtype.ext
        (Subgroup.mem_center_iff.1 (d.auxData.AG_le_center a.2) p))
  obtain ⟨χ, hχ⟩ := exists_centralCharOn_of_forall (σ.comap
    ((QuotientGroup.mk' ((d.auxData.whittU FW FV).subgroupOf (d.auxData.whittB FW FV))).comp
      (Subgroup.inclusion hle)) (QuotientGroup.continuous_mk.comp (continuous_inclusion hle)))
    (fun a => ⟨z ⟨_, hc a⟩, hz ⟨_, hc a⟩⟩) fun a ha => by
      obtain ⟨t, rfl⟩ := ha
      obtain ⟨p, hpt, hιp⟩ := hp (d.diag (scalarGSpin d.QW t))
      have h2 : (QuotientGroup.mk (⟨_, hle (d.auxData.AGH_le_AG ⟨t, rfl⟩)⟩ :
          ↥(d.auxData.whittB FW FV)) : d.auxData.LeviQuot FW FV) =
            Ψ (1, d.diag (scalarGSpin d.QW t)) := by
        rw [hΨ, hιp]
        refine congrArg QuotientGroup.mk (Subtype.ext (Eq.trans ?_ hpt.symm))
        rw [d.fst_diag, d.snd_diag, d.incl_scalarGSpin, map_scalarGSpin, map_scalarGSpin]
        change d.auxData.diag (scalarGSpin d.auxData.QW t) = _
        refine d.auxData.G_ext rfl ?_
        rw [d.auxData.snd_diag, d.auxData.incl_scalarGSpin]; rfl
      exact (congrArg σ.ρ h2).trans (hσ1 _ (h1 _ ⟨t, rfl⟩))
  exact ⟨D, χ, ⟨isProperFlagPair_stepFlag hd, hσ, hle, hχ⟩, ι, hι, T, fun g v =>
    (hT g v).trans (congrArg (fun q => σ.ρ q (T v)) (hΨ g))⟩

/-- **Both sides true, and both sides false**, on one datum `d` with a proper parabolic subgroup:
the factor of `D₀` is the trivial representation of `G̃(F)`, and that of `D₁` is a character
that is not trivial on `H̃(F)`.  The statements on `σ₀`, `σ₁` are proved without the theorem on
induction; those on `d.parInd D₀`, `d.parInd D₁` are deduced from
`LpiNeZero_parInd_iff_leviFactor`. -/
theorem exists_LpiNeZero_parInd_true_and_false (ψ : NontrivialAddChar F) :
    ∃ (d d' : GGPData F) (D₀ D₁ : d.ParIndData) (χ₀ χ₁ : CentralCharOn d)
      (σ₀ σ₁ : UnitaryRep ↥d'.G), d.IsTempIndData χ₀ D₀ ∧ d.IsTempIndData χ₁ D₁ ∧
      d.IsLeviFactor D₀.FW D₀.FV d' D₀.σ σ₀ ∧ d.IsLeviFactor D₁.FW D₁.FV d' D₁.σ σ₁ ∧
      (∀ χ IW, d'.IsTemperedChi χ σ₀ → d'.LpiNeZero χ ψ IW σ₀) ∧
      (∀ χ IW, d'.IsTemperedChi χ σ₁ → ¬ d'.LpiNeZero χ ψ IW σ₁) ∧
      (∀ IW, d.LpiNeZero χ₀ ψ IW (d.parInd D₀)) ∧ ∀ IW, ¬ d.LpiNeZero χ₁ ψ IW (d.parInd D₁) := by
  obtain ⟨d, σ₀, σ₁, hm, -, -, h₀, h₁, t₀, t₁, -, -, hL₀, hL₁⟩ := exists_isTempered_Lpi_eq_zero ψ
  have hd : ¬ IsHypPlane d.auxData.QV := fun h => by
    have h2 : finrank F (Fin d.auxData.m → F) = d.auxData.m := finrank_fin_fun F
    have h3 : d.auxData.m = d.m + (2 * d.r + 1) := rfl
    have h4 := d.auxData.finrank_V
    have h5 := h.1
    change finrank F d.auxData.V = 2 at h5
    omega
  obtain ⟨D₀, χ₀, hD₀, hf₀⟩ := exists_isTempIndData_isLeviFactor d hd h₀ t₀
  obtain ⟨D₁, χ₁, hD₁, hf₁⟩ := exists_isTempIndData_isLeviFactor d hd h₁ t₁
  obtain ⟨IW'⟩ := d.exists_iwasawaDatum
  have hs₀ := centralCharOf_spec d σ₀ h₀ t₀
  have hs₁ := centralCharOf_spec d σ₁ h₁ t₁
  exact ⟨_, d, D₀, D₁, χ₀, χ₁, σ₀, σ₁, hD₀, hD₁, hf₀, hf₁, hL₀, hL₁,
    fun IW => (LpiNeZero_parInd_iff_leviFactor hD₀ h₀.1 hs₀.isTemperedChi hf₀ ψ IW IW').2
      (hL₀ _ IW' hs₀.isTemperedChi),
    fun IW h => hL₁ _ IW' hs₁.isTemperedChi
      ((LpiNeZero_parInd_iff_leviFactor hD₁ h₁.1 hs₁.isTemperedChi hf₁ ψ IW IW').1 h)⟩

end Exists

/-! ## 2. Two independent computations -/

/-- **Both sides are true, by two independent computations**, for `W` a hyperbolic plane and
`dim V = 3`: `𝓛 ≠ 0` for every `π` induced from a Borel subgroup of `GSpin(V)`, and for every
representation of `G̃(F)` of every datum `d'` of the Levi pair.  Here `dim W̃ ≤ 1`, so `H̃(F)` is
the group of scalars. -/
theorem hypW_LpiNeZero_and_leviFactor {D : (hypWData (F := F)).ParIndData} (hV : D.FV.IsFull)
    {χ : CentralCharOn (hypWData (F := F))} (hD : (hypWData (F := F)).IsTempIndData χ D)
    (ψ : NontrivialAddChar F) :
    (∀ IW, (hypWData (F := F)).LpiNeZero χ ψ IW ((hypWData (F := F)).parInd D)) ∧
      ∀ (d' : GGPData F) (σ' : UnitaryRep ↥d'.G) (χ' : CentralCharOn d') (IW' : d'.IwasawaDatum),
        (hypWData (F := F)).IsLeviFactor D.FW D.FV d' D.σ σ' → IsTempered σ' →
          d'.IsTemperedChi χ' σ' → d'.LpiNeZero χ' ψ IW' σ' := by
  refine ⟨fun IW => ?_, fun d' σ' χ' IW' hf hσ' hχ' => ?_⟩
  · have := hD.tempered.1.1
    have h := hD.centralChar
    exact hypW_Lpi_parInd_ne_zero D hV hD.tempered.2 h ψ IW
  · obtain ⟨ι, hι, -⟩ := hf
    have h1 : 0 < finrank F ↥D.FV.top := by
      have h := (hV.2 (Fin.last _)).trans (hV.1.trans hypW_wittIndex_QV)
      exact Nat.lt_of_lt_of_eq one_pos h.symm
    have hd : d'.m ≤ 1 ∧ d'.r = 0 := by
      have e1 : (hypWData (F := F)).m = 2 := rfl
      have e2 : (hypWData (F := F)).r = 0 := rfl
      rcases hι with ⟨-, -, -, -, h2, h3, -⟩ | ⟨-, -, -, -, h2, h3, -⟩ <;> omega
    exact LpiNeZero_of_m_le_one hd.1 hd.2 hσ'.1 hχ' ψ IW'

end GSpinGGP.Sanity
