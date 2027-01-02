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
  computed without the theorem.
* `hypW_LpiNeZero_and_leviFactor`: an agreement of two independent computations.  For `W` a
  hyperbolic plane, `dim V = 3` and a Borel subgroup of `GSpin(V)`, both sides are true for every
  `σ` and every factor `σ'`; neither proof uses the theorem.
* `LpiNeZero_parInd_iff_of_common_leviFactor`, `LpiNeZero_unramTwist_iff`: two induction data with a
  common factor `σ'` have `𝓛 ≠ 0` together; in particular the twists by `ν + x` and by `ν`.
* `htwist_of_isTempIndData`: the theorem implies the hypothesis `htwist` of
  `GGPData.LpiNeZero_of_mult_ne_zero_of_twist_invariance`, given that the twists of a
  square-integrable `σ` with the right central character are tempered induction data.

Not covered: an infinite-dimensional `σ'`, and a computation of the left side for `r ≥ 1`
independent of the theorem.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Module GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Two data with a common factor -/

section Common

variable {d d' : GGPData F} {D D₁ : d.ParIndData} {χ : CentralCharOn d}

/-- **`𝓛 ≠ 0` depends only on the factor `σ'`**, for data with the same central character. -/
theorem LpiNeZero_parInd_iff_of_common_leviFactor {σ' : UnitaryRep ↥d'.G}
    (hD : d.IsTempIndData χ D) (hD₁ : d.IsTempIndData χ D₁) (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') (hf₁ : d.IsLeviFactor D₁.FW D₁.FV d' D₁.σ σ')
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) ↔ d.LpiNeZero χ ψ IW (d.parInd D₁) := by
  obtain ⟨IW'⟩ := d'.exists_iwasawaDatum
  exact (LpiNeZero_parInd_iff_centralCharOf hD hσ' hf ψ IW IW').trans
    (LpiNeZero_parInd_iff_centralCharOf hD₁ hσ' hf₁ ψ IW IW').symm

/-- The characters `χ_{i(ν + x)}` and `χ_{iν}` of `P/U` agree on the image of a Levi embedding, for
`x ∈ (a_M^G)^*`. -/
private theorem charQuot_add_apply (L : d.ReducedLeviDatum) {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} (hL : d.IsLevi FW FV L.M) (hFW : FW = L.FW) (hFV : FV = L.FV)
    (ν : L.aMDual) {x : L.aMDual} (hx : x ∈ L.aMGDual) {ι : ↥d'.G →* d.LeviQuot FW FV}
    (hι : d.IsLeviEmbedding FW FV d' ι) (g : ↥d'.G) :
    L.charQuot hL (ν + x) (ι g) = L.charQuot hL ν (ι g) := by
  subst hFW hFV
  have h2 := L.charQuot_eq_one_of_isLeviEmbedding hι hx g
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (ι g)
  rw [← hp, L.charQuot_mk] at h2 ⊢
  rw [L.charQuot_mk, L.unitaryUnramChar_apply, L.dualPair_add_left, Circle.exp_add,
    ← L.unitaryUnramChar_apply, ← L.unitaryUnramChar_apply, h2, mul_one]

/-- A factor of the twist of `σ` by `ν` is a factor of the twist by `ν + x`. -/
private theorem isLeviFactor_unramTwist_add (L : d.ReducedLeviDatum)
    (hL : d.IsLevi D.FW D.FV L.M) (hFW : D.FW = L.FW) (hFV : D.FV = L.FV) {ν : L.aMDual}
    {x : L.aMDual} (hx : x ∈ L.aMGDual) {ι : ↥d'.G →* d.LeviQuot D.FW D.FV}
    (hι : d.IsLeviEmbedding D.FW D.FV d' ι) {σ' : UnitaryRep ↥d'.G} (T : σ'.H →ₗᵢ[ℂ] D.σ.H)
    (hT : ∀ g v, T (σ'.ρ g v) = (D.σ.twist (L.charQuot hL ν)).ρ (ι g) (T v)) :
    d.IsLeviFactor D.FW D.FV d' (D.σ.twist (L.charQuot hL (ν + x))) σ' :=
  ⟨ι, hι, T, fun g v => (hT g v).trans (congrArg (fun z : Circle => (z : ℂ) • D.σ.ρ (ι g) (T v))
    (charQuot_add_apply L hL hFW hFV ν hx hι g).symm)⟩

/-- A tempered induction datum has a factor `σ'`, for some datum `d'` and some Levi embedding. -/
private theorem exists_leviEmbedding_factor (hD : d.IsTempIndData χ D) :
    ∃ (d' : GGPData F) (ι : ↥d'.G →* d.LeviQuot D.FW D.FV) (σ' : UnitaryRep ↥d'.G),
      d.IsLeviEmbedding D.FW D.FV d' ι ∧ IsTempered σ' ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] D.σ.H, ∀ g v, T (σ'.ρ g v) = D.σ.ρ (ι g) (T v) := by
  obtain ⟨d', hd'⟩ := d.exists_leviSpec D.FW D.FV
  obtain ⟨ι, hι⟩ := d.exists_isLeviEmbedding D.FW D.FV hd'
  obtain ⟨σ', hσ', h⟩ := exists_leviFactor d hD hι
  exact ⟨d', ι, σ', hι, hσ', h⟩

/-- **The condition is the same for the twists by `ν + x` and by `ν`**, `x ∈ (a_M^G)^*`, given that
both twists are tempered induction data: they have the same factor `σ'`. -/
theorem LpiNeZero_unramTwist_iff (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)
    (hFW : D.FW = L.FW) (hFV : D.FV = L.FV) {ν : L.aMDual} {x : L.aMDual} (hx : x ∈ L.aMGDual)
    (h₁ : d.IsTempIndData χ (D.unramTwist L hL (ν + x)))
    (h₀ : d.IsTempIndData χ (D.unramTwist L hL ν)) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) := by
  obtain ⟨d', ι, σ', hι, hσ', T, hT⟩ := exists_leviEmbedding_factor h₀
  have key := LpiNeZero_parInd_iff_of_common_leviFactor (D := D.unramTwist L hL (ν + x))
    (D₁ := D.unramTwist L hL ν) (d' := d') (σ' := σ') h₁ h₀ hσ'
  exact key (isLeviFactor_unramTwist_add L hL hFW hFV hx hι T hT) ⟨ι, hι, T, hT⟩ ψ IW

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

/-! ## 2. Every `σ'` occurs -/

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

/-- The Iwasawa decomposition `G(F) = P(F) K` for the stabilizer `P` of a pair of flags. -/
private theorem exists_isCompact_mul_whittB (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) : ∃ K : Subgroup ↥d.G, IsCompact (K : Set ↥d.G) ∧
      ∀ g, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k := by
  obtain ⟨K₁, h₁, k₁⟩ := exists_isCompact_mul_flagStab d.nondeg FW
  obtain ⟨K₂, h₂, k₂⟩ := exists_isCompact_mul_flagStab d.nondeg_QV FV
  refine ⟨(K₁.prod K₂).map d.pairEquiv.toMulEquiv.toMonoidHom, ?_, fun g => ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_prod]
    exact (h₁.prod h₂).image d.pairEquiv.continuous
  · obtain ⟨⟨a, b⟩, rfl⟩ := d.pairEquiv.surjective g
    obtain ⟨p, hp, k, hk, rfl⟩ := k₁ a
    obtain ⟨q, hq, l, hl, rfl⟩ := k₂ b
    exact ⟨d.pair (p, q), ⟨hp, hq⟩, d.pair (k, l), ⟨(k, l), ⟨hk, hl⟩, rfl⟩,
      map_mul d.pair (p, q) (k, l)⟩

/-- The stabilizer of `Z' ⊂ V₁` is a proper parabolic subgroup if `V₁` is not a hyperbolic
plane. -/
private theorem isProperFlagPair_stepFlag {d : GGPData F} (hd : ¬ IsHypPlane d.auxData.QV) :
    d.auxData.IsProperFlagPair (.bot _) d.isHypFrame_aux.stepFlag := fun h => by
  have hF := d.isHypFrame_aux
  have hQ := d.auxData.nondeg_QV
  obtain ⟨FL, hlen, htop, hs⟩ := hF.exists_flag_splitting hQ
  refine hs.flagStab_ne_top hQ (by omega) hd (eq_top_iff.2 fun g _ => ?_)
  have hg : d.auxData.pair (1, g) ∈ d.auxData.whittB (.bot _) hF.stepFlag := h ▸ trivial
  exact (mem_flagStab_iff_of_len_le_one (by omega) htop).2
    ((mem_flagStab_iff_of_len_le_one hF.stepFlag_len hF.stepFlag_top).1 hg.2)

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
  obtain ⟨K, hK, hmul⟩ := exists_isCompact_mul_whittB d.auxData FW FV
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
induction. -/
theorem exists_LpiNeZero_parInd_true_and_false (ψ : NontrivialAddChar F) :
    ∃ (d d' : GGPData F) (D₀ D₁ : d.ParIndData) (χ₀ χ₁ : CentralCharOn d)
      (σ₀ σ₁ : UnitaryRep ↥d'.G), d.IsTempIndData χ₀ D₀ ∧ d.IsTempIndData χ₁ D₁ ∧
      d.IsLeviFactor D₀.FW D₀.FV d' D₀.σ σ₀ ∧ d.IsLeviFactor D₁.FW D₁.FV d' D₁.σ σ₁ ∧
      (∀ χ IW, d'.IsTemperedChi χ σ₀ → d'.LpiNeZero χ ψ IW σ₀) ∧
      (∀ χ IW, d'.IsTemperedChi χ σ₁ → ¬ d'.LpiNeZero χ ψ IW σ₁) ∧
      (∀ IW, d.LpiNeZero χ₀ ψ IW (d.parInd D₀)) ∧ ∀ IW, ¬ d.LpiNeZero χ₁ ψ IW (d.parInd D₁) := by
  obtain ⟨d, σ₀, σ₁, hm, h₀, h₁, t₀, t₁, hL₀, hL₁⟩ := exists_isTempered_Lpi_eq_zero ψ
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
    fun IW => (LpiNeZero_parInd_iff_leviFactor hD₀ h₀ hs₀.isTemperedChi hf₀ ψ IW IW').2
      (hL₀ _ IW' hs₀.isTemperedChi),
    fun IW h => hL₁ _ IW' hs₁.isTemperedChi
      ((LpiNeZero_parInd_iff_leviFactor hD₁ h₁ hs₁.isTemperedChi hf₁ ψ IW IW').1 h)⟩

end Exists

/-! ## 3. Two independent computations -/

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
