/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FlagPair
import GSpinGGP.TraceFormula.FrameRemoval

/-!
# Induction from the stabilizer of a pair of flags

Let `P` be the stabilizer of isotropic flags of `X` and `Y` in `GSpin(X) × GSpin(Y)`, and let `X'`,
`Y'` be complements of the largest subspaces of the flags in their orthogonal spaces.
`pairLpiNeZero_ind_flag_iff`: for an irreducible tempered representation `σ` of the Levi quotient
and an irreducible representation `ρ` of `GSpin(X') × GSpin(Y')` contained in `σ`,
`𝓛 ≠ 0` for `i_P(σ)` if and only if `𝓛 ≠ 0` for `ρ` (Thesis §9.3; Beuzart-Plessis, Astérisque 418,
Prop. 7.4.1).

The proof removes the first steps of the flags one after the other.  Let `Z₁` be the first step of
the flag of `Y`.  The Levi quotient is `GL(Z₁) × M₁`, so `σ = μ ⊠ σ₁`, and
`i_P(σ) = i(μ ⊠ i_{P₁}(σ₁))` by induction in stages; `pairLpiNeZero_ind_iff` removes `μ`.

Non-archimedean, because `PairLpiNeZero` is; over `ℝ` and `ℂ` the statement and the argument are
the same.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Module QuadraticMap

namespace GSpinGGP

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {X X' Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup X'] [Module F X'] [FiniteDimensional F X']
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
  {QX : QuadraticForm F X} {QX' : QuadraticForm F X'} {QY : QuadraticForm F Y}
  {QY' : QuadraticForm F Y'}

/-- The hypotheses of `pairLpiNeZero_ind_flag_iff`. -/
private structure FlagHyp (hQX' : IsNondeg QX') (hQY' : IsNondeg QY') (jX : QX' →qᵢ QX)
    (jY : QY' →qᵢ QY) (FX : IsotropicFlag QX) (FY : IsotropicFlag QY) {M : Type} [Group M]
    [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M)
    (σ : UnitaryRep M) (ρ : UnitaryRep (↥(GSpin QX') × ↥(GSpin QY'))) (T : ρ.H →ₗᵢ[ℂ] σ.H) :
    Prop where
  isNondegX : IsNondeg QX
  isNondegY : IsNondeg QY
  proj : IsFlagProj FX FY R
  orthX : ∀ x, ∀ z ∈ FX.top, polar QX (jX x) z = 0
  orthY : ∀ y, ∀ z ∈ FY.top, polar QY (jY y) z = 0
  dimX : finrank F X' + 2 * finrank F ↥FX.top = finrank F X
  dimY : finrank F Y' + 2 * finrank F ↥FY.top = finrank F Y
  tempered : IsTempered σ
  admissible : (smoothRep σ).IsAdmissible
  irreducible : ρ.IsIrreducible
  pairTempered : PairTempered QX' QY' ρ
  intertwines : ∀ (g : ↥(GSpin QX') × ↥(GSpin QY')) (p : ↥R.P),
    (p : ↥(GSpin QX) × ↥(GSpin QY)) = (GSpin.map jX hQX' g.1, GSpin.map jY hQY' g.2) →
      ∀ v, T (ρ.ρ g v) = σ.ρ (R.q p) (T v)

/-- The conclusion of `pairLpiNeZero_ind_flag_iff`, together with the temperedness of `i_P(σ)`. -/
private def FlagConcl (ψ : NontrivialAddChar F)
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant] {M : Type} [Group M]
    [TopologicalSpace M] (R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M) (σ : UnitaryRep M)
    (ρ : UnitaryRep (↥(GSpin QX') × ↥(GSpin QY'))) : Prop :=
  PairTempered QX QY (R.ind σ) ∧
    (PairLpiNeZero ψ QX QY (R.ind σ) ↔ PairLpiNeZero ψ QX' QY' ρ)

section Steps

variable {hQX' : IsNondeg QX'} {hQY' : IsNondeg QY'} {jX : QX' →qᵢ QX} {jY : QY' →qᵢ QY}
  {FX : IsotropicFlag QX} {FY : IsotropicFlag QY} {M : Type} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M} {σ : UnitaryRep M}
  {ρ : UnitaryRep (↥(GSpin QX') × ↥(GSpin QY'))} {T : ρ.H →ₗᵢ[ℂ] σ.H}

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- Exchange of the two spaces. -/
private theorem FlagHyp.swap (D : FlagHyp hQX' hQY' jX jY FX FY R σ ρ T) :
    FlagHyp hQY' hQX' jY jX FY FX (R.preEquiv (swapCME ↥(GSpin QY) ↥(GSpin QX))) σ ρ.swap T where
  isNondegX := D.isNondegY
  isNondegY := D.isNondegX
  proj := D.proj.swap
  orthX := D.orthY
  orthY := D.orthX
  dimX := D.dimY
  dimY := D.dimX
  tempered := D.tempered
  admissible := D.admissible
  irreducible := (UnitaryRep.isIrreducible_comapCME _ ρ).2 D.irreducible
  pairTempered := D.pairTempered.swap
  intertwines g p hp := D.intertwines (g.2, g.1) ⟨(p.val.2, p.val.1), p.2⟩ (congrArg Prod.swap hp)

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] in
private theorem FlagConcl.of_swap (ψ : NontrivialAddChar F)
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    [(haar : Measure (↥(GSpin QY) × ↥(GSpin QX))).IsMulRightInvariant]
    (h : FlagConcl ψ (R.preEquiv (swapCME ↥(GSpin QY) ↥(GSpin QX))) σ ρ.swap) :
    FlagConcl ψ R σ ρ := by
  have E := R.comapCME_ind_isEquivalent (swapCME ↥(GSpin QY) ↥(GSpin QX)) σ
  exact ⟨pairTempered_swap_iff.1 (h.1.congr E.symm), pairLpiNeZero_swap_iff.symm.trans
    ((pairLpiNeZero_congr E).trans (h.2.trans pairLpiNeZero_swap_iff))⟩

omit [PAdicField F] [FiniteDimensional F X'] in
/-- An isometric embedding of a nondegenerate space of the same dimension is an isometry. -/
private theorem exists_isometryEquiv_of_finrank_eq [LocalField F] (hQX' : IsNondeg QX')
    (j : QX' →qᵢ QX) (h : finrank F X' = finrank F X) [FiniteDimensional F X'] :
    ∃ a : QX'.IsometryEquiv QX, a.toIsometry = j := by
  have hi := injective_of_isNondeg j hQX'
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := j.toLinearMap)).1 hi
  exact ⟨{ LinearEquiv.ofBijective j.toLinearMap ⟨hi, hs⟩ with map_app' := j.map_app' }, rfl⟩

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- `ρ` is all of `σ` if both flags are empty. -/
private theorem FlagHyp.surjective (D : FlagHyp hQX' hQY' jX jY FX FY R σ ρ T)
    (h : ∀ p, ∃ g : ↥(GSpin QX') × ↥(GSpin QY'),
      p = (GSpin.map jX hQX' g.1, GSpin.map jY hQY' g.2)) : Function.Surjective T := by
  have := D.irreducible.1
  refine LinearMap.range_eq_top.1 ((D.tempered.1.2 (LinearMap.range T.toLinearMap)
    T.isometry.isClosedEmbedding.isClosed_range ?_).resolve_left fun h0 => ?_)
  · rintro m _ ⟨v, rfl⟩
    obtain ⟨p, rfl⟩ := R.isOpenQuotientMap_q.surjective m
    obtain ⟨g, hg⟩ := h p
    exact ⟨_, D.intertwines g p hg v⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : ρ.H)
    refine hv (T.injective (((Submodule.mem_bot ℂ).1 (h0 ▸ ⟨v, rfl⟩)).trans (map_zero T).symm))

/-- **Both flags empty.** -/
private theorem FlagHyp.concl_of_len_eq_zero (D : FlagHyp hQX' hQY' jX jY FX FY R σ ρ T)
    (ψ : NontrivialAddChar F) [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    (hX : FX.len = 0) (hY : FY.len = 0) : FlagConcl ψ R σ ρ := by
  have hX0 := FX.len_eq_zero_iff.1 hX
  have hY0 := FY.len_eq_zero_iff.1 hY
  have dX := D.dimX
  have dY := D.dimY
  rw [hX0, finrank_bot] at dX
  rw [hY0, finrank_bot] at dY
  obtain ⟨a, rfl⟩ := exists_isometryEquiv_of_finrank_eq hQX' jX dX
  obtain ⟨b, rfl⟩ := exists_isometryEquiv_of_finrank_eq hQY' jY dY
  let θ := pairMapCME hQX' hQY' a b
  have hP : R.P = ⊤ := eq_top_iff.2 fun g _ => (D.proj.mem_P g).2 (by
    rw [flagStab_eq_top_of_len_eq_zero FX hX, flagStab_eq_top_of_len_eq_zero FY hY]
    exact ⟨trivial, trivial⟩)
  have hs : Function.Surjective T := D.surjective fun p => ⟨θ.symm p, (θ.apply_symm_apply p).symm⟩
  have E := R.isEquivalent_ind_of_P_eq_top hP (π := ρ.comapCME θ.symm)
    (LinearIsometryEquiv.ofSurjective T hs) fun g h v =>
      D.intertwines (θ.symm g) ⟨g, h⟩ (θ.apply_symm_apply g).symm v
  have e0 : ρ.IsEquivalent ((ρ.comapCME θ.symm).comapCME θ) :=
    ⟨.refl ℂ ρ.H, fun g v => congrArg (fun x => ρ.ρ x v) (θ.symm_apply_apply g).symm⟩
  have hπ := D.pairTempered.congr e0
  exact ⟨hπ.of_comapCME.congr E, (pairLpiNeZero_congr E).symm.trans
    ((pairLpiNeZero_comapCME_iff hπ ψ).trans (pairLpiNeZero_congr e0).symm)⟩

/-! ### The first step of the flag of `Y` -/

variable {Y₁ : Type} [AddCommGroup Y₁] [Module F Y₁] [FiniteDimensional F Y₁]
  {Q₁ : QuadraticForm F Y₁} {hQ₁ : IsNondeg Q₁} {j₁ : Q₁ →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
  {hF : IsHypFrame QY (LinearMap.range j₁.toLinearMap) e f} {i₁ : Fin (FY.len + 1)}
  {M₁ : Type} [Group M₁] [TopologicalSpace M₁]
  {R₁ : ParQuot (↥(GSpin QX) × ↥(GSpin Q₁)) M₁} {j' : QY' →qᵢ Q₁}
  {RF : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin Q₁)))}

omit [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Y₁] in
/-- The vectors of `Y'` are orthogonal to the flag left in `Y₁`. -/
private theorem FlagHyp.orth_residual (D : FlagHyp hQX' hQY' jX (j₁.comp j') FX FY R σ ρ T) :
    ∀ y, ∀ z ∈ (residualFlag hQ₁ j₁ FY).top, polar Q₁ (j' y) z = 0 := fun y z hz => by
  rw [residualFlag_top] at hz
  rw [← polar_isometry j₁]
  exact D.orthY y _ hz

omit [FiniteDimensional F Y] in
/-- The elements of `GSpin(X') × GSpin(Y')` stabilize the flags of `X` and `Y₁`. -/
private theorem FlagHyp.map_mem_P (D : FlagHyp hQX' hQY' jX (j₁.comp j') FX FY R σ ρ T)
    (hR₁ : IsFlagProj FX (residualFlag hQ₁ j₁ FY) R₁) (g : ↥(GSpin QX') × ↥(GSpin QY')) :
    ((GSpin.map jX hQX').prodMap (GSpin.map j' hQY')) g ∈ R₁.P :=
  (hR₁.mem_P _).2 ⟨GSpin.map_mem_flagStab jX hQX' FX D.orthX _,
    GSpin.map_mem_flagStab j' hQY' _ D.orth_residual _⟩

/-- The homomorphism `GSpin(X') × GSpin(Y') → M₁`. -/
private def residualHom (D : FlagHyp hQX' hQY' jX (j₁.comp j') FX FY R σ ρ T)
    (hR₁ : IsFlagProj FX (residualFlag hQ₁ j₁ FY) R₁) : ↥(GSpin QX') × ↥(GSpin QY') →* M₁ :=
  R₁.q.comp (((GSpin.map jX hQX').prodMap (GSpin.map j' hQY')).codRestrict R₁.P (D.map_mem_P hR₁))

variable [IsTopologicalGroup M₁] [LocallyCompactSpace M₁] [T2Space M₁] [MeasurableSpace M₁]
  [BorelSpace M₁]

/-- **`σ = μ ⊠ π` on `M = GL(Z₁) × M₁`**, and `ρ` is contained in `π`. -/
private theorem FlagHyp.exists_factor (D : FlagHyp hQX' hQY' jX (j₁.comp j') FX FY R σ ρ T)
    (hR₁ : IsFlagProj FX (residualFlag hQ₁ j₁ FY) R₁) [MeasurableSpace (GL (Fin (n + 1)) F)]
    [BorelSpace (GL (Fin (n + 1)) F)] (θ : GL (Fin (n + 1)) F × M₁ ≃ₜ* M)
    (hθ : ∀ g v, T (ρ.ρ g v) = σ.ρ (θ (1, residualHom D hR₁ g)) (T v)) :
    ∃ (μ : UnitaryRep (GL (Fin (n + 1)) F)) (π : UnitaryRep M₁) (T' : ρ.H →ₗᵢ[ℂ] π.H),
      IsTempered μ ∧ IsTempered π ∧ (smoothRep π).IsAdmissible ∧
        (σ.comapCME θ).IsEquivalent (μ.outerTensor π) ∧
          ∀ g v, T' (ρ.ρ g v) = π.ρ (residualHom D hR₁ g) (T' v) := by
  have := secondCountableTopology_GL F (Fin (n + 1))
  have : TotallyDisconnectedSpace (GL (Fin (n + 1)) F) :=
    units_totallyDisconnectedSpace F (Matrix (Fin (n + 1)) (Fin (n + 1)) F)
  have := totallyDisconnectedSpace_subgroup F _ (GSpin QX)
  have := totallyDisconnectedSpace_subgroup F _ (GSpin Q₁)
  have := R.secondCountableTopology
  have := R₁.secondCountableTopology
  obtain ⟨μ, π, B, hμ, hπ, ha, hB⟩ := exists_isOuterTensor_isTempered
    exists_compactOpenSubgroup_subset R₁.exists_compactOpenSubgroup_subset
    ((isTempered_comapCME_iff θ σ).2 D.tempered)
    ((isAdmissible_smoothRep_comapCME_iff θ σ).2 D.admissible)
  obtain ⟨T', hT'⟩ := hB.exists_isometry_right D.irreducible (residualHom D hR₁) T hθ
  exact ⟨μ, π, T', hμ, hπ, ha, hB.isEquivalent Function.surjective_id
    (isOuterTensor_outerTensor μ π) (.refl _) (.refl _), hT'⟩

/-- **The first step of the flag of `Y`**: `i_P(σ) = i(μ ⊠ i_{P₁}(π))`, where `P₁` is the stabilizer
of the flags of `X` and `Y₁`, and the hypotheses hold for `P₁` and `π`. -/
private theorem FlagHyp.exists_residual (D : FlagHyp hQX' hQY' jX (j₁.comp j') FX FY R σ ρ T)
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin Q₁))).IsMulRightInvariant]
    (hRF : IsFrameProj hQ₁ hF RF) (hR₁ : IsFlagProj FX (residualFlag hQ₁ j₁ FY) R₁)
    (h₁ : (i₁ : ℕ) = 1) (he : FY.sub i₁ = Submodule.span F (Set.range e))
    [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)] :
    ∃ (μ : UnitaryRep (GL (Fin (n + 1)) F)) (π : UnitaryRep M₁) (T' : ρ.H →ₗᵢ[ℂ] π.H),
      IsTempered μ ∧ FlagHyp hQX' hQY' jX j' FX (residualFlag hQ₁ j₁ FY) R₁ π ρ T' ∧
        (R.ind σ).IsEquivalent (RF.ind (μ.outerTensor (R₁.ind π))) := by
  have := secondCountableTopology_GL F (Fin (n + 1))
  have hGL : (haar : Measure (GL (Fin (n + 1)) F)).IsMulRightInvariant :=
    isMulRightInvariant_haar_GL
  obtain ⟨θ, hθ⟩ := D.proj.exists_comp_equiv hRF hR₁ h₁ he
  obtain ⟨μ, π, T', hμ, hπ, ha, hE, hT'⟩ := D.exists_factor hR₁ θ fun g v => by
    have hp : (GSpin.map jX hQX' g.1, GSpin.map j₁ hQ₁ (GSpin.map j' hQY' g.2)) ∈ R.P := by
      rw [← GSpin.map_comp]
      exact (D.proj.mem_P _).2 ⟨GSpin.map_mem_flagStab jX hQX' FX D.orthX _,
        GSpin.map_mem_flagStab _ hQY' FY D.orthY _⟩
    rw [D.intertwines g ⟨_, hp⟩ (Prod.ext rfl (GSpin.map_comp j₁ j' hQY' hQ₁ g.2).symm), ← hθ]
    exact congrArg (fun m => σ.ρ (θ m) (T v))
      (D.proj.comp_q_map hRF hR₁ h₁ he _ _ hp (D.map_mem_P hR₁ g))
  have h1 := hF.finrank_add
  rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg j₁ hQ₁)] at h1
  have h2 := finrank_top_residual hQ₁ hF he
  have h3 := D.dimY
  refine ⟨μ, π, T', hμ, ⟨D.isNondegX, hQ₁, hR₁, D.orthX, D.orth_residual, D.dimX, by omega, hπ, ha,
    D.irreducible, D.pairTempered, fun g p hp v => ?_⟩, ?_⟩
  · rw [hT']
    exact congrArg (fun x => π.ρ (R₁.q x) (T' v)) (Subtype.ext hp.symm)
  · let S := RF.comp (R₁.prodLeft (GL (Fin (n + 1)) F)) R.toIwasawaDecomp
      (D.proj.mem_P_iff_exists hRF hR₁ h₁ he)
    have e1 : (R.ind σ).IsEquivalent (S.ind (σ.comapCME θ)) :=
      R.ind_isEquivalent S rfl (τ' := σ.comapCME θ) (.refl ℂ σ.H) fun g h h' v =>
        congrArg (fun m => σ.ρ m v) (hθ ⟨g, h⟩).symm
    exact e1.trans ((S.ind_congr hE).trans
      (RF.ind_outerTensor_ind_isEquivalent_comp R₁ _ _ μ π).symm)

end Steps

/-- The theorem for flags whose largest subspaces have dimensions with sum `N`. -/
private def FlagRemoval (ψ : NontrivialAddChar F) (N : ℕ) : Prop :=
  ∀ {X X' Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup X'] [Module F X'] [FiniteDimensional F X']
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
    {QX : QuadraticForm F X} {QX' : QuadraticForm F X'} {QY : QuadraticForm F Y}
    {QY' : QuadraticForm F Y'} {hQX' : IsNondeg QX'} {hQY' : IsNondeg QY'} {jX : QX' →qᵢ QX}
    {jY : QY' →qᵢ QY} {FX : IsotropicFlag QX} {FY : IsotropicFlag QY} {M : Type} [Group M]
    [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M}
    {σ : UnitaryRep M} {ρ : UnitaryRep (↥(GSpin QX') × ↥(GSpin QY'))} {T : ρ.H →ₗᵢ[ℂ] σ.H}
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    (_ : FlagHyp hQX' hQY' jX jY FX FY R σ ρ T),
    finrank F ↥FX.top + finrank F ↥FY.top = N → FlagConcl ψ R σ ρ

section Main

variable {hQX' : IsNondeg QX'} {hQY' : IsNondeg QY'} {jX : QX' →qᵢ QX} {jY : QY' →qᵢ QY}
  {FX : IsotropicFlag QX} {FY : IsotropicFlag QY} {M : Type} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M} {σ : UnitaryRep M}
  {ρ : UnitaryRep (↥(GSpin QX') × ↥(GSpin QY'))} {T : ρ.H →ₗᵢ[ℂ] σ.H}

/-- **The flag of `Y` is not empty**: remove its first step. -/
private theorem FlagHyp.concl_of_len_ne_zero (D : FlagHyp hQX' hQY' jX jY FX FY R σ ρ T)
    (ψ : NontrivialAddChar F) [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    (hY : FY.len ≠ 0)
    (IH : ∀ N < finrank F ↥FX.top + finrank F ↥FY.top, FlagRemoval ψ N) : FlagConcl ψ R σ ρ := by
  obtain ⟨n, e, f, hF, he, j', rfl⟩ := exists_isHypFrame_sub D.isNondegY hQY' jY FY
    (i₁ := ⟨1, by omega⟩) rfl D.orthY
  have hQ₁ := hF.isNondeg_comp_subtype D.isNondegY
  have hF' := hF.range_isometry
  obtain ⟨M₁, _, _, _, _, _, R₁, hR₁⟩ := exists_isFlagProj D.isNondegX hQ₁ FX
    (residualFlag hQ₁ (inclIsometry QY (orthFrame QY e f)) FY)
  obtain ⟨RF, hRF⟩ := exists_isFrameProj QX hQ₁ hF'
  borelize M₁ (GL (Fin (n + 1)) F)
  have := GSpin.isMulRightInvariant_haar_prod D.isNondegX hQ₁
  obtain ⟨μ, π, T', hμ, D', E⟩ := D.exists_residual hRF hR₁ rfl he
  have h := finrank_top_residual hQ₁ hF' he
  have hlt : finrank F ↥FX.top +
      finrank F ↥(residualFlag hQ₁ (inclIsometry QY (orthFrame QY e f)) FY).top <
        finrank F ↥FX.top + finrank F ↥FY.top :=
    Nat.add_lt_add_left (h ▸ Nat.lt_add_of_pos_right n.succ_pos) _
  have C := IH _ hlt D' rfl
  exact ⟨(pairTempered_ind hRF hμ C.1).congr E.symm,
    (pairLpiNeZero_congr E).trans ((pairLpiNeZero_ind_iff hRF hμ C.1 ψ).trans C.2)⟩

private theorem flagRemoval (ψ : NontrivialAddChar F) (N : ℕ) : FlagRemoval ψ N := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro X X' Y Y' _ _ _ _ _ _ _ _ _ _ _ _ QX QX' QY QY' hQX' hQY' jX jY FX FY M _ _ _ _ _ _ _
      R σ ρ T _ D hN
    subst hN
    by_cases hY : FY.len = 0
    · by_cases hX : FX.len = 0
      · exact D.concl_of_len_eq_zero ψ hX hY
      · have := GSpin.isMulRightInvariant_haar_prod D.isNondegY D.isNondegX
        exact .of_swap ψ (D.swap.concl_of_len_ne_zero ψ hX fun N hN => IH N (by omega))
    · exact D.concl_of_len_ne_zero ψ hY IH

/-- **Induction from the stabilizer of a pair of flags** (Thesis §9.3; Beuzart-Plessis,
Astérisque 418, Prop. 7.4.1).  Let `P = M U` be the stabilizer of isotropic flags `F_X`, `F_Y` of
nondegenerate spaces, with a projection `P → M`.  Let `j_X : X' → X` and `j_Y : Y' → Y` be isometric
embeddings onto complements of the largest subspaces of the flags in their orthogonal spaces.  If
`σ` is an irreducible tempered representation of `M` and `ρ` is an irreducible representation of
`GSpin(X') × GSpin(Y')` which embeds into `σ`, then `𝓛 ≠ 0` for `i_P(σ)` if and only if `𝓛 ≠ 0` for
`ρ`.

The irreducibility of `σ` is used to write it as a tensor product, and that of `ρ` for Schur's
lemma.
The admissibility of `σ` gives an irreducible representation of the second factor in `σ`; it holds
for every irreducible unitary representation of a reductive `p`-adic group, but here `M` is any
group with a projection `P → M`.  The smaller spaces are not assumed to form a datum:
`PairTempered` contains this.

Non-archimedean, because `PairLpiNeZero` is; the statement over `ℝ` and `ℂ` is the same. -/
theorem pairLpiNeZero_ind_flag_iff
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant] (hQX : IsNondeg QX)
    (hQY : IsNondeg QY) (hR : IsFlagProj FX FY R) (hQX' : IsNondeg QX') (hQY' : IsNondeg QY')
    (jX : QX' →qᵢ QX) (jY : QY' →qᵢ QY) (hjX : ∀ x, ∀ z ∈ FX.top, polar QX (jX x) z = 0)
    (hjY : ∀ y, ∀ z ∈ FY.top, polar QY (jY y) z = 0)
    (hdX : finrank F X' + 2 * finrank F ↥FX.top = finrank F X)
    (hdY : finrank F Y' + 2 * finrank F ↥FY.top = finrank F Y) (hσ : IsTempered σ)
    (hσa : (smoothRep σ).IsAdmissible) (hρi : ρ.IsIrreducible) (hρ : PairTempered QX' QY' ρ)
    (T : ρ.H →ₗᵢ[ℂ] σ.H)
    (hT : ∀ (g : ↥(GSpin QX') × ↥(GSpin QY')) (p : ↥R.P),
      (p : ↥(GSpin QX) × ↥(GSpin QY)) = (GSpin.map jX hQX' g.1, GSpin.map jY hQY' g.2) →
        ∀ v, T (ρ.ρ g v) = σ.ρ (R.q p) (T v)) (ψ : NontrivialAddChar F) :
    PairLpiNeZero ψ QX QY (R.ind σ) ↔ PairLpiNeZero ψ QX' QY' ρ :=
  (flagRemoval ψ _ (⟨hQX, hQY, hR, hjX, hjY, hdX, hdY, hσ, hσa, hρi, hρ, hT⟩ :
    FlagHyp hQX' hQY' jX jY FX FY R σ ρ T) rfl).2

end Main

end GSpinGGP
