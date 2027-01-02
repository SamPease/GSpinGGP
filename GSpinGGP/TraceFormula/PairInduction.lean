/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.PairLpi
import GSpinGGP.GGP.ParabolicQuotientTempered
import GSpinGGP.GGP.ParIndRegular
import GSpinGGP.HarmonicAnalysis.GLParabolic
import GSpinGGP.GGP.FrameIsometry
import GSpinGGP.TraceFormula.MirabolicInduction

/-!
# Induction from the stabilizer of a frame, for a pair of quadratic spaces

Let `Y = Y' ⊥ H^{n+1}` with a hyperbolic frame `e`, `f`, let `P` be the stabilizer of `⟨e⟩` in
`GSpin(X) × GSpin(Y)`, `μ` a representation of `GL_{n+1}(F)` and `ρ` one of
`GSpin(X) × GSpin(Y')`.

* `pairTempered_ind`: `i_P(μ ⊠ ρ)` is tempered with a central character if `μ` is irreducible
  tempered and `ρ` is tempered with a central character (`F` non-archimedean).
* `pairLpiNeZero_ind_iff_of_finrank_eq`: if `dim Y = dim X + 1`, then `𝓛 ≠ 0` for `i_P(μ ⊠ ρ)` if
  and only if `𝓛 ≠ 0` for `ρ` (`F` `p`-adic).
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix Filter Module

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F]
variable {X Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
  {QX : QuadraticForm F X} {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'}
  {j : QY' →qᵢ QY} {n : ℕ}

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

/-- Elements acting by scalars on `μ` and on `π` act by the product on `μ ⊠ π`. -/
theorem IsOuterTensor.rho_eq_smul {A C L : Type*} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] [Group L] [TopologicalSpace L] {j : A × C →* L} {μ : UnitaryRep A}
    {π : UnitaryRep C} {σ : UnitaryRep L} {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H}
    (hB : IsOuterTensor j μ π σ B) {a : A} {c : C} {z w : ℂ} (ha : μ.ρ a = z • 1)
    (hc : π.ρ c = w • 1) : σ.ρ (j (a, c)) = (z * w) • 1 :=
  hB.clm_ext fun x v => by
    rw [hB.map_rho, ha, hc]
    change B (z • x) (w • v) = (z * w) • B x v
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm w z]

/-- Transport of an outer tensor product along `C' ≃ C` and the corresponding `N ≃ L`. -/
theorem IsOuterTensor.comapCME_right.{u, v, w} {A : Type u} {C C' : Type v} {L N : Type w} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] [Group C'] [TopologicalSpace C'] [Group L] [TopologicalSpace L] [Group N]
    [TopologicalSpace N] {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C} {σ : UnitaryRep L}
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} (hB : IsOuterTensor j μ π σ B) {i : C' ≃ₜ* C} {T : N ≃ₜ* L}
    {Θ : A × C' →* N} (hT : ∀ x, T (Θ x) = j (x.1, i x.2)) :
    IsOuterTensor Θ μ (π.comapCME i) (σ.comapCME T) B :=
  ⟨hB.inner_map, hB.dense, fun a c w v =>
    (congrArg (fun m => σ.ρ m (B w v)) (hT (a, c))).trans (hB.map_rho a (i c) w v)⟩

/-! ## 1. The split centre under the standard projection -/

section Frame

variable [LocalField F] (hQY : IsNondeg QY) (hQY' : IsNondeg QY') {e f : Fin n → Y}
  (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f) {FL : IsotropicFlag QY}
  (hlen : FL.len ≤ 1) (htop : FL.top = Submodule.span F (Set.range e))

/-- The standard projection of `P` fixes the scalars. -/
theorem flagProj_scalarGSpin (t : Fˣ) (h : scalarGSpin QY t ∈ flagStab FL) :
    flagProj hQY hQY' hF hlen htop ⟨scalarGSpin QY t, h⟩ = (1, scalarGSpin QY' t) := by
  rw [flagProj_eq_iff, glLeviHom_apply, map_one, one_mul, map_scalarGSpin, inv_mul_cancel]
  exact one_mem _

/-- The standard projection `P → GL(Z') × GSpin(V')` carries the split centre of `GSpin(V)` to the
centre of `GL(Z')` times the split centre of `GSpin(V')`. -/
theorem flagProj_mem_of_mem_splitCentral [NeZero n] {y : ↥(GSpin QY)}
    (hy : y ∈ splitCentralGSpin QY)
    (h : y ∈ flagStab FL) : (flagProj hQY hQY' hF hlen htop ⟨y, h⟩).1 ∈ Subgroup.center _ ∧
      (flagProj hQY hQY' hF hlen htop ⟨y, h⟩).2 ∈ splitCentralGSpin QY' := by
  have hc := Subgroup.mem_center_iff.1 (splitCentralGSpin_le_center QY hy)
  refine ⟨Subgroup.mem_center_iff.2 fun A => ?_, ?_⟩
  · have h1 := flagProj_glLeviHom hQY hQY' hF hlen htop (A, 1)
    set a := (⟨_, glLeviHom_mem_flagStab hQY hQY' hF hlen htop (A, 1)⟩ : ↥(flagStab FL))
    have h2 : a * ⟨y, h⟩ = ⟨y, h⟩ * a := Subtype.ext (hc a)
    have h3 := congrArg (fun p => (flagProj hQY hQY' hF hlen htop p).1) h2
    simp only [map_mul, h1, Prod.fst_mul] at h3
    exact h3
  · by_cases hP : IsHypPlane QY
    · -- `V' = 0`, and `GSpin(V')` consists of scalars
      have hd := hF.finrank_add
      rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQY'), hP.1] at hd
      have hn := NeZero.pos n
      have h0 : finrank F Y' = 0 := by omega
      have := finrank_zero_iff.1 h0
      obtain ⟨c, hc⟩ := GSpin.exists_eq_scalarGSpin_of_specP_map_eq j hQY'
        (flagProj hQY hQY' hF hlen htop ⟨y, h⟩).2 fun v => by
          rw [Subsingleton.elim v 0, map_zero, map_zero]
      rw [hc]
      exact scalarGSpin_mem_splitCentralGSpin QY' c
    · unfold splitCentralGSpin at hy
      rw [ite_eq_right hP] at hy
      obtain ⟨t, rfl⟩ := hy
      rw [flagProj_scalarGSpin]
      exact scalarGSpin_mem_splitCentralGSpin QY' t

end Frame

/-! ## 2. Induction from the stabilizer of a frame -/

section Ind

variable [LocalField F] {e f : Fin (n + 1) → Y} {hQY : IsNondeg QY} {hQY' : IsNondeg QY'}
  {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}

omit [FiniteDimensional F X] in
/-- The kernel of the standard projection is the unipotent radical. -/
theorem IsFrameProj.q_eq_one_iff
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) (p : ↥R.P) : R.q p = 1 ↔
      (p : ↥(GSpin QX) × ↥(GSpin QY)) ∈ (⊥ : Subgroup ↥(GSpin QX)).prod (flagUnip hF.stepFlag) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  have hy := (hR.mem_P (x, y)).1 hp
  rw [hR.q_eq x y hy, Subgroup.mem_prod, Subgroup.mem_bot,
    ← flagProj_eq_one_iff hQY hQY' hF hF.stepFlag_len hF.stepFlag_top (p := ⟨y, hy⟩)]
  simp only [Prod.ext_iff, Prod.fst_one, Prod.snd_one]
  tauto

omit [FiniteDimensional F X] in
/-- The split centre of `GSpin(X) × GSpin(Y)` acts by scalars on `μ ⊠ ρ` through the projection of
the stabilizer of a frame, if `μ` is irreducible and the split centre acts on `ρ` by scalars. -/
theorem IsFrameProj.exists_rho_q_eq_smul
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : μ.IsIrreducible)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))}
    (hs : ∀ x ∈ splitCentralGSpin QX, ∀ y ∈ splitCentralGSpin QY', ∃ z : ℂ, ρ.ρ (x, y) = z • 1)
    {x : ↥(GSpin QX)} (hx : x ∈ splitCentralGSpin QX) {y : ↥(GSpin QY)}
    (hy : y ∈ splitCentralGSpin QY) (h : (x, y) ∈ R.P) :
    ∃ z : ℂ, (μ.outerTensor ρ).ρ (R.q ⟨(x, y), h⟩) = z • 1 := by
  have hB := isOuterTensor_outerTensor μ ρ
  have hy' := (hR.mem_P (x, y)).1 h
  obtain ⟨h1, h2⟩ := flagProj_mem_of_mem_splitCentral hQY hQY' hF hF.stepFlag_len
    hF.stepFlag_top hy hy'
  obtain ⟨z, hz⟩ := schur_central μ hμ
  obtain ⟨w, hw⟩ := hs x hx _ h2
  refine ⟨z ⟨_, h1⟩ * w, ?_⟩
  rw [hR.q_eq x y hy']
  exact hB.rho_eq_smul (hz ⟨_, h1⟩) hw

omit [FiniteDimensional F X] in
/-- The scalars `(t, t)` act trivially on `μ ⊠ ρ` through the projection of the stabilizer of a
frame, if they act trivially on `ρ`. -/
theorem IsFrameProj.rho_q_scalarGSpin
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) (μ : UnitaryRep (GL (Fin (n + 1)) F))
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} {t : Fˣ}
    (ht : ρ.ρ (scalarGSpin QX t, scalarGSpin QY' t) = 1)
    (h : (scalarGSpin QX t, scalarGSpin QY t) ∈ R.P) :
    (μ.outerTensor ρ).ρ (R.q ⟨(scalarGSpin QX t, scalarGSpin QY t), h⟩) = 1 := by
  have hB := isOuterTensor_outerTensor μ ρ
  rw [hR.q_eq _ _ ((hR.mem_P (_, _)).1 h), flagProj_scalarGSpin]
  have h := hB.rho_eq_smul (a := 1) (c := (scalarGSpin QX t, scalarGSpin QY' t)) (z := 1)
    (w := 1) (by rw [map_one, one_smul]) (by rw [ht, one_smul])
  rwa [one_mul, one_smul] at h

variable [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]

/-- Induction from the stabilizer of a frame preserves weak containment in the regular
representation.  Non-archimedean; over `ℝ` and `ℂ` the statement is the same, since the unipotent
radical is amenable. -/
theorem IsFrameProj.weaklyContainedIn_ind [IsUltrametricDist F]
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) [MeasurableSpace (GL (Fin (n + 1)) F)]
    [BorelSpace (GL (Fin (n + 1)) F)]
    {τ : UnitaryRep (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hτ : WeaklyContainedIn τ (leftRegular _)) :
    WeaklyContainedIn (R.ind τ) (leftRegular (↥(GSpin QX) × ↥(GSpin QY))) := by
  have := secondCountableTopology_GL F (Fin (n + 1))
  have := totallyDisconnectedSpace_subgroup F _ (GSpin QX)
  have := totallyDisconnectedSpace_subgroup F _ (GSpin QY)
  obtain ⟨T, hT⟩ := exists_tendsto_conj_pow_flagStab hQY hF.stepFlag
  obtain ⟨L, hL⟩ := hT 1 (one_mem _)
  have h1 : L = 1 := tendsto_nhds_unique (hL 1 (one_mem _)) (by simp)
  have hc : IsClosed (((⊥ : Subgroup ↥(GSpin QX)).prod (flagUnip hF.stepFlag) :
      Subgroup _) : Set (↥(GSpin QX) × ↥(GSpin QY))) := by
    rw [Subgroup.coe_prod]
    exact isClosed_singleton.prod (isClosed_flagUnip _)
  refine R.weaklyContainedIn_ind hR.q_eq_one_iff hc ?_ hτ
  intro _
  refine isCoeffLimit_one_of_tendsto_conj (c := (1, T)) hc (fun g hg => ?_) ?_
  · exact (hR.mem_P g).2 (flagUnip_le_flagStab _ hg.2)
  · rintro ⟨x, u⟩ ⟨hx, hu⟩
    obtain rfl : x = 1 := hx
    have h2 := hL u hu
    rw [h1] at h2
    refine (tendsto_const_nhds (x := (1 : ↥(GSpin QX)))).prodMk_nhds h2 |>.congr fun k => ?_
    simp

/-- **The representation induced from `μ ⊠ ρ` is tempered with a central character**, if `μ` is
irreducible tempered and `ρ` is tempered with a central character.  Non-archimedean, because the
amenability of the unipotent radical is used in that form (`IsFrameProj.weaklyContainedIn_ind`);
over `ℝ` and `ℂ` the statement is the same. -/
theorem pairTempered_ind [IsUltrametricDist F]
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) [MeasurableSpace (GL (Fin (n + 1)) F)]
    [BorelSpace (GL (Fin (n + 1)) F)] {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (hρ : PairTempered QX QY' ρ) :
    PairTempered QX QY (R.ind (μ.outerTensor ρ)) := by
  have := secondCountableTopology_GL F (Fin (n + 1))
  obtain ⟨c', i', χ', hc', hχ'⟩ := hρ
  obtain ⟨hw, hs, ht⟩ := hc'.exists_isTemperedChi_iff.1 ⟨χ', hχ'⟩
  obtain ⟨c, i, hc⟩ := exists_presents_of_frame hF hc'
  have hB := isOuterTensor_outerTensor μ ρ
  have hcen : ∀ x ∈ splitCentralGSpin QX, ∀ y ∈ splitCentralGSpin QY,
      (x, y) ∈ Subgroup.center (↥(GSpin QX) × ↥(GSpin QY)) ∧ (x, y) ∈ R.P := fun x hx y hy =>
    ⟨Subgroup.mem_center_iff.2 fun g => Prod.ext
      (Subgroup.mem_center_iff.1 (splitCentralGSpin_le_center QX hx) g.1)
      (Subgroup.mem_center_iff.1 (splitCentralGSpin_le_center QY hy) g.2),
      (hR.mem_P (x, y)).2 (splitCentralGSpin_le_flagStab QY hF.stepFlag hy)⟩
  have hχ : ∃ χ : CentralCharOn c, c.IsTemperedChi χ ((R.ind (μ.outerTensor ρ)).comapCME i) := by
    refine hc.exists_isTemperedChi_iff.2
      ⟨hR.weaklyContainedIn_ind (hB.weaklyContainedIn hμ.2 hw), fun x hx y hy => ?_, fun t => ?_⟩
    · obtain ⟨h1, h2⟩ := hcen x hx y hy
      obtain ⟨z, hz⟩ := hR.exists_rho_q_eq_smul hμ.1 hs hx hy h2
      exact ⟨z, R.ind_rho_eq_smul_of_mem_center h1 h2 hz⟩
    · obtain ⟨h1, h2⟩ := hcen _ (scalarGSpin_mem_splitCentralGSpin QX t) _
        (scalarGSpin_mem_splitCentralGSpin QY t)
      exact (R.ind_rho_eq_smul_of_mem_center h1 h2
        ((hR.rho_q_scalarGSpin μ (ht t) h2).trans (one_smul ℂ _).symm)).trans (one_smul ℂ _)
  obtain ⟨χ, hχ⟩ := hχ
  exact ⟨c, i, χ, hc, hχ⟩

end Ind

/-! ## 3. Codimension one -/

section CodimOne

variable [PAdicField F] {QX : QuadraticForm F X} {d : GGPData F} {e f : Fin (d.r + 1) → Y}
  {hQY : IsNondeg QY} {hQY' : IsNondeg QY'}
  {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}

/-- The quotient map of a parabolic induction datum to its Levi quotient. -/
private abbrev GGPData.ParIndData.toParQuot {d : GGPData F} (D : d.ParIndData) :
    ParQuot ↥d.G (d.LeviQuot D.FW D.FV) :=
  { D.toIwasawaDecomp with
    q := QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf (d.whittB D.FW D.FV))
    isOpenQuotientMap_q := QuotientGroup.isOpenQuotientMap_mk
      (N := (d.whittU D.FW D.FV).subgroupOf (d.whittB D.FW D.FV)) }

section Transport

variable {c : GGPData F} {E : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)} {FW : IsotropicFlag c.QW}
  {FV : IsotropicFlag c.QV}

/-- The induction datum of `c` that corresponds under `E` to induction of `τ` along `R`, where `T`
is the isomorphism of the Levi quotients. -/
private def transportData {M : Type} [Group M] [TopologicalSpace M]
    (R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M)
    (hP : ∀ g, g ∈ c.whittB FW FV ↔ E g ∈ R.P) (T : c.LeviQuot FW FV ≃ₜ* M) (τ : UnitaryRep M) :
    c.ParIndData where
  FW := FW
  FV := FV
  K := R.K.comap E.toMonoidHom
  isCompact_K := E.toHomeomorph.isCompact_preimage.2 R.isCompact_K
  mul_eq g := by
    obtain ⟨p, hp, k, hk, h⟩ := R.mul_eq (E g)
    refine ⟨E.symm p, (hP _).2 (by rwa [E.apply_symm_apply]), E.symm k, ?_, ?_⟩
    · change E (E.symm k) ∈ R.K
      rwa [E.apply_symm_apply]
    · rw [← map_mul, ← h, E.symm_apply_apply]
  σ := τ.comapCME T

private theorem parInd_transportData_isEquivalent
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    {M : Type} [Group M] [TopologicalSpace M] (R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M)
    (hP : ∀ g, g ∈ c.whittB FW FV ↔ E g ∈ R.P) (T : c.LeviQuot FW FV ≃ₜ* M) (τ : UnitaryRep M)
    (hq : ∀ (p : ↥(c.whittB FW FV)) (h : E p ∈ R.P), R.q ⟨E p, h⟩ = T (QuotientGroup.mk p)) :
    (c.parInd (transportData R hP T τ)).IsEquivalent ((R.ind τ).comapCME E) :=
  (transportData R hP T τ).toParQuot.ind_comap_isEquivalent R E hP (.refl ℂ τ.H)
    fun g h h' v => congrArg (fun m => τ.ρ m v) (hq ⟨g, h⟩ h').symm

/-- The centre `A_G` acts on the transported datum by a character. -/
private theorem exists_centralCharOn_transportData
    {e f : Fin (n + 1) → Y} {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) (hE : Presents c QX QY E)
    (hP : ∀ g, g ∈ c.whittB FW FV ↔ E g ∈ R.P)
    (T : c.LeviQuot FW FV ≃ₜ* GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))
    (hq : ∀ (p : ↥(c.whittB FW FV)) (h : E p ∈ R.P), R.q ⟨E p, h⟩ = T (QuotientGroup.mk p))
    {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : μ.IsIrreducible)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))}
    (hs : ∀ x ∈ splitCentralGSpin QX, ∀ y ∈ splitCentralGSpin QY', ∃ z : ℂ, ρ.ρ (x, y) = z • 1)
    (ht : ∀ t, ρ.ρ (scalarGSpin QX t, scalarGSpin QY' t) = 1) :
    ∃ χ : CentralCharOn c, ∀ g : ↥c.AG, (μ.outerTensor ρ).ρ
      (T (QuotientGroup.mk ⟨g, c.AG_le_whittB FW FV g.2⟩)) = (χ.toHom g : ℂ) • 1 := by
  have hAG : ∀ g : ↥c.AG, E g ∈ R.P := fun g => (hP _).1 (c.AG_le_whittB _ _ g.2)
  refine exists_centralCharOn_of_forall (((μ.outerTensor ρ).comapCME T).comap
    ((QuotientGroup.mk' ((c.whittU FW FV).subgroupOf (c.whittB FW FV))).comp
      (Subgroup.inclusion (c.AG_le_whittB FW FV)))
    (QuotientGroup.continuous_mk.comp (continuous_inclusion (c.AG_le_whittB FW FV)))) (fun g => ?_) fun g hg => ?_
  · obtain ⟨z, hz⟩ := hR.exists_rho_q_eq_smul hμ hs ((hE.mem_AG_iff _).1 g.2).1
      ((hE.mem_AG_iff _).1 g.2).2 (hAG g)
    exact ⟨z, (congrArg (μ.outerTensor ρ).ρ (hq ⟨g, c.AG_le_whittB FW FV g.2⟩ (hAG g)).symm).trans hz⟩
  · obtain ⟨t, htg⟩ := (hE.mem_AGH_iff g).1 hg
    have hg' := hAG ⟨g, c.AGH_le_AG hg⟩
    refine (congrArg (μ.outerTensor ρ).ρ ((hq ⟨g, c.AG_le_whittB FW FV (c.AGH_le_AG hg)⟩ hg').symm.trans ?_)).trans
      (hR.rho_q_scalarGSpin μ (ht t) (htg ▸ hg'))
    exact congrArg R.q (Subtype.ext htg)

set_option maxHeartbeats 400000 in
/-- **The transported datum**: an induction datum of `c` with flags `FW`, `FV`, whose inducing
representation is `μ ⊠ ρ` (along the map `Θ`) and whose induced representation is `R.ind (μ ⊠ ρ)`, tempered with a
central character.  That `D` has the flags `FW`, `FV` and `Θ'` is `Θ` is said by the first
property, so that `D` can stay opaque. -/
private theorem exists_transportData
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]
    {e f : Fin (n + 1) → Y} {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) (hE : Presents c QX QY E)
    (hP : ∀ g, g ∈ c.whittB FW FV ↔ E g ∈ R.P)
    (T : c.LeviQuot FW FV ≃ₜ* GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))
    (hq : ∀ (p : ↥(c.whittB FW FV)) (h : E p ∈ R.P), R.q ⟨E p, h⟩ = T (QuotientGroup.mk p))
    {L : Type} [Group L] [TopologicalSpace L] {i : L ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY')}
    {Θ : GL (Fin (n + 1)) F × L →* c.LeviQuot FW FV} (hT : ∀ x, T (Θ x) = (x.1, i x.2))
    {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (hρ : PairTempered QX QY' ρ) :
    ∃ (D : c.ParIndData) (Θ' : GL (Fin (n + 1)) F × L →* c.LeviQuot D.FW D.FV)
      (B : μ.H →ₗ[ℂ] (ρ.comapCME i).H →ₗ[ℂ] D.σ.H) (χ : CentralCharOn c),
      (∀ p : ∀ FW FV, (GL (Fin (n + 1)) F × L →* c.LeviQuot FW FV) → Prop,
        p FW FV Θ → p D.FW D.FV Θ') ∧
      IsOuterTensor Θ' μ (ρ.comapCME i) D.σ B ∧ D.AGActsBy χ ∧
      c.IsTemperedChi χ ((R.ind (μ.outerTensor ρ)).comapCME E) ∧
      (c.parInd D).IsEquivalent ((R.ind (μ.outerTensor ρ)).comapCME E) := by
  obtain ⟨c', i', χ', hc', hχ'⟩ := id hρ
  obtain ⟨-, hs, ht⟩ := hc'.exists_isTemperedChi_iff.1 ⟨χ', hχ'⟩
  obtain ⟨χ, hχ⟩ := exists_centralCharOn_transportData hR hE hP T hq hμ.1 hs ht
  have hind := parInd_transportData_isEquivalent R hP T (μ.outerTensor ρ) hq
  have hcc := GGPData.ParIndData.hasCentralChar_parInd_of_sigma
    (D := transportData R hP T (μ.outerTensor ρ)) (χ := fun g => (χ.toHom g : ℂ)) hχ
  obtain ⟨χ₂, hχ₂⟩ := (pairTempered_ind hR hμ hρ).exists_isTemperedChi hE
  exact ⟨transportData R hP T (μ.outerTensor ρ), Θ, _, χ, fun _ h => h,
    (isOuterTensor_outerTensor μ ρ).comapCME_right hT, hχ,
    ⟨hχ₂.weaklyContainedIn, hcc.of_equiv hind⟩, hind⟩

end Transport

/-- **The mirabolic Levi map is the standard projection.**  Let `E` be the isomorphism of the group
of `d.auxData` with `GSpin(X) × GSpin(Y)` given by isometries `a : V(d) ≅ X` and `γ`, where `γ`
carries the frame `auxE`, `auxF` and its complement `W(d)` to `e`, `f` and `Y'` (through `b`).  Then
the projection of the stabilizer of `⟨e⟩`, composed with `E`, is the quotient map by the unipotent
radical followed by the inverse of the mirabolic Levi map, up to `a` and `b`.  The two factors of
`GSpin(W) × GSpin(V)` change places. -/
private theorem q_eq_of_isMirabolicLeviMap
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
      (GL (Fin (d.r + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))} (hR : IsFrameProj hQY hQY' hF R)
    {a : d.QV.IsometryEquiv QX} {b : d.QW.IsometryEquiv QY'}
    {γ : d.auxData.QV.IsometryEquiv QY} (hγj : ∀ w, γ (d.auxEmbW w) = j (b w))
    (hγe : ∀ k, γ (d.auxE k) = e k) (hγf : ∀ k, γ (d.auxF k) = f k)
    {E : ↥d.auxData.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)}
    (hE : ∀ g, E g = (GSpin.map (d.auxIso.symm.trans a).toIsometry d.auxData.nondeg
      (d.auxData.fst g), GSpin.map γ.toIsometry d.auxData.nondeg_QV (d.auxData.snd g)))
    {FW : IsotropicFlag d.auxData.QW} (hFW : FW.len = 0)
    {Θ : (GL (Fin (d.r + 1)) F × ↥d.G) ≃ₜ* d.auxData.LeviQuot FW d.isHypFrame_aux.stepFlag}
    (hΘ : GGPData.IsMirabolicLeviMap Θ.toMulEquiv.toMonoidHom)
    (p : ↥(d.auxData.whittB FW d.isHypFrame_aux.stepFlag)) (h : E p ∈ R.P) :
    R.q ⟨E p, h⟩ = ((Θ.symm (QuotientGroup.mk p)).1,
      GSpin.map a.toIsometry d.nondeg_QV (d.snd (Θ.symm (QuotientGroup.mk p)).2),
      GSpin.map b.toIsometry d.nondeg (d.fst (Θ.symm (QuotientGroup.mk p)).2)) := by
  have hflag := d.isHypFrame_aux.stepFlag_map hF γ hγe
  set A := (Θ.symm (QuotientGroup.mk p)).1
  set g := (Θ.symm (QuotientGroup.mk p)).2
  obtain ⟨p', hp', hmk⟩ := hΘ A g
  have hab : (d.auxIso.symm.trans a).toIsometry.comp d.auxIso.toIsometry = a.toIsometry :=
    QuadraticMap.Isometry.ext fun v => congrArg a (d.auxIso.symm_apply_apply v)
  -- `E p' = (a g_V, (A, b g_W))`
  have hE' : E p' = (GSpin.map a.toIsometry d.nondeg_QV (d.snd g),
      glLeviHom hQY hQY' hF (A, GSpin.map b.toIsometry d.nondeg (d.fst g))) := by
    rw [hE, hp', GGPData.fst_pair, GGPData.snd_pair,
      map_glLeviHom d.auxData.nondeg_QV d.nondeg hQY hQY' d.isHypFrame_aux hF b γ hγj hγe hγf,
      ← hab, GSpin.map_comp]
  have hs := glLeviHom_mem_flagStab hQY hQY' hF hF.stepFlag_len hF.stepFlag_top
    (A, GSpin.map b.toIsometry d.nondeg (d.fst g))
  have hP' : E p' ∈ R.P := (hR.mem_P _).2 (by rw [hE']; exact hs)
  -- `p` and `p'` differ by the unipotent radical
  have hU : (p'⁻¹ * p : ↥(d.auxData.whittB FW d.isHypFrame_aux.stepFlag)) ∈
      (d.auxData.whittU FW d.isHypFrame_aux.stepFlag).subgroupOf _ :=
    QuotientGroup.eq.1 (hmk.symm.trans (Θ.apply_symm_apply _))
  have h1 : R.q (⟨E p', hP'⟩⁻¹ * ⟨E p, h⟩) = 1 := by
    rw [hR.q_eq_one_iff]
    have h2 : ((⟨E p', hP'⟩⁻¹ * ⟨E p, h⟩ : ↥R.P) : ↥(GSpin QX) × ↥(GSpin QY)) =
        E ((p' : ↥d.auxData.G)⁻¹ * p) := by
      rw [map_mul, map_inv]; rfl
    rw [h2, hE]
    obtain ⟨hU1, hU2⟩ := hU
    refine ⟨?_, ?_⟩
    · have h3 : d.auxData.fst ((p' : ↥d.auxData.G)⁻¹ * p) = 1 := by
        rw [flagUnip_of_len_eq_zero d.auxData.nondeg FW hFW] at hU1
        exact hU1
      change GSpin.map _ _ _ = 1
      rw [h3, map_one]
    · rw [← hflag]
      exact (mapEquiv_mem_flagUnip_map_iff d.auxData.nondeg_QV hQY γ _ _).2 hU2
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [← h1]
  have h4 : R.q ⟨E p', hP'⟩ = R.q ⟨(_, _), (hR.mem_P (_, _)).2 hs⟩ :=
    congrArg R.q (Subtype.ext hE')
  rw [h4, hR.q_eq _ _ hs, flagProj_glLeviHom]

/-- The isomorphism `E` of the group of `d.auxData` with `GSpin(X) × GSpin(Y)`, and the isomorphism
of the Levi quotients, for `V(d) ≅ X`, `W(d) ≅ Y'` and a frame of `d.r + 1` pairs. -/
private theorem exists_presents_auxData
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
      (GL (Fin (d.r + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))} (hR : IsFrameProj hQY hQY' hF R)
    (a : d.QV.IsometryEquiv QX) (b : d.QW.IsometryEquiv QY')
    {i : ↥d.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY')}
    (hi : ∀ g, i g = (GSpin.map a.toIsometry d.nondeg_QV (d.snd g),
      GSpin.map b.toIsometry d.nondeg (d.fst g))) :
    ∃ (E : ↥d.auxData.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY))
      (Θ : (GL (Fin (d.r + 1)) F × ↥d.G) ≃ₜ*
        d.auxData.LeviQuot (.bot _) d.isHypFrame_aux.stepFlag)
      (T : d.auxData.LeviQuot (.bot _) d.isHypFrame_aux.stepFlag ≃ₜ*
        GL (Fin (d.r + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'))),
      Presents d.auxData QX QY E ∧ GGPData.IsMirabolicLeviMap Θ.toMulEquiv.toMonoidHom ∧
      (∀ x, T (Θ x) = (x.1, i x.2)) ∧
      (∀ g, g ∈ d.auxData.whittB (.bot _) d.isHypFrame_aux.stepFlag ↔ E g ∈ R.P) ∧
      ∀ (p : ↥(d.auxData.whittB (.bot _) d.isHypFrame_aux.stepFlag)) (h : E p ∈ R.P),
        R.q ⟨E p, h⟩ = T (QuotientGroup.mk p) := by
  obtain ⟨γ, hγj, hγe, hγf⟩ :=
    d.isHypFrame_aux.exists_isometryEquiv_extend d.nondeg hQY' hF b
  obtain ⟨E, hE⟩ := exists_continuousMulEquiv_of_isometryEquiv d.auxData
    (d.auxIso.symm.trans a) γ
  have hflag := d.isHypFrame_aux.stepFlag_map hF γ hγe
  obtain ⟨Θ, hΘ⟩ := GGPData.exists_isMirabolicLeviMap (d := d) (FW := .bot _)
    (FV := d.isHypFrame_aux.stepFlag) rfl d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top
  refine ⟨E, Θ, Θ.symm.trans ((ContinuousMulEquiv.refl _).prodCongr i), .inl ⟨_, γ, hE⟩, hΘ,
    fun x => congrArg ((ContinuousMulEquiv.refl _).prodCongr i) (Θ.symm_apply_apply x),
    fun g => ?_, fun p h => ?_⟩
  · rw [hR.mem_P, hE, ← hflag]
    exact ⟨fun h => (mapEquiv_mem_flagStab_map_iff d.auxData.nondeg_QV hQY γ _ _).2 h.2,
      fun h => ⟨by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial,
        (mapEquiv_mem_flagStab_map_iff d.auxData.nondeg_QV hQY γ _ _).1 h⟩⟩
  · rw [q_eq_of_isMirabolicLeviMap hR hγj hγe hγf hE rfl hΘ p h]
    exact Prod.ext rfl (hi _).symm

set_option maxHeartbeats 400000 in
/-- **Removing one frame in codimension one**, for a datum `d` with `V(d) ≅ X`, `W(d) ≅ Y'` and a
frame of `d.r + 1` pairs. -/
private theorem pairLpiNeZero_ind_iff_aux
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
      (GL (Fin (d.r + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))} (hR : IsFrameProj hQY hQY' hF R)
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (hρ : PairTempered QX QY' ρ)
    (a : d.QV.IsometryEquiv QX) (b : d.QW.IsometryEquiv QY')
    {i : ↥d.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY')}
    (hi : ∀ g, i g = (GSpin.map a.toIsometry d.nondeg_QV (d.snd g),
      GSpin.map b.toIsometry d.nondeg (d.fst g))) (ψ : NontrivialAddChar F) :
    PairLpiNeZero ψ QX QY (R.ind (μ.outerTensor ρ)) ↔ PairLpiNeZero ψ QX QY' ρ := by
  have hd : Presents d QX QY' i := .inr ⟨a, b, hi⟩
  obtain ⟨χ, hχ⟩ := hρ.exists_isTemperedChi hd
  obtain ⟨IW₁⟩ := d.auxData.exists_iwasawaDatum
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  obtain ⟨E, Θ, T, hE, hΘ, hT, hP, hq⟩ :=
    exists_presents_auxData (d := d) (hQY := hQY) (hQY' := hQY') (hF := hF) (R := R) hR a b (i := i) hi
  obtain ⟨D, Θ', B, χ₁, hD, hB, hχ₁, hT₁, hind⟩ := exists_transportData (c := d.auxData)
    (E := E) (FW := .bot _) (FV := d.isHypFrame_aux.stepFlag) (hQY := hQY) (hQY' := hQY')
    (hF := hF) (R := R) hR hE hP T hq (L := ↥d.G) (i := i) (Θ := Θ.toMulEquiv.toMonoidHom) hT
    (μ := μ) hμ (ρ := ρ) hρ
  obtain ⟨h1, h2, h3, h4⟩ := hD (fun FW FV j => FW.top = ⊥ ∧ FV.len ≤ 1 ∧
    FV.top = Submodule.span F (Set.range d.auxE) ∧ GGPData.IsMirabolicLeviMap j)
    ⟨rfl, d.isHypFrame_aux.stepFlag_len, d.isHypFrame_aux.stepFlag_top, hΘ⟩
  rw [pairLpiNeZero_iff hE hT₁ IW₁, pairLpiNeZero_iff hd hχ IW,
    ← GGPData.lpiNeZero_parInd_iff_of_isOuterTensor h1 h2 h3 hχ₁ hμ hχ h4 hB ψ IW₁ IW]
  exact (GGPData.exists_Lpi_ne_zero_iff_of_isEquivalent χ₁ ψ IW₁ hind).symm

end CodimOne

/-- **Removing one frame in codimension one** (Thesis §9.3; Beuzart-Plessis, Astérisque 418,
pp. 172–180): for `Y = Y' ⊥ H^{n+1}` with `dim Y = dim X + 1`, `μ` irreducible tempered on
`GL_{n+1}` and `ρ` tempered with a central character on `GSpin(X) × GSpin(Y')`,
`𝓛_{i(μ ⊠ ρ)} ≠ 0` if and only if `𝓛_ρ ≠ 0`.  In the pair `{X, Y'}` the larger space is `X`, in
`{X, Y}` it is `Y`.  It is stated over a `p`-adic field because `PairLpiNeZero` is; the statement
over `ℝ` and `ℂ` is the same. -/
theorem pairLpiNeZero_ind_iff_of_finrank_eq [PAdicField F]
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant] {e f : Fin (n + 1) → Y}
    {hQY : IsNondeg QY} {hQY' : IsNondeg QY'}
    {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R) (hd : finrank F Y = finrank F X + 1)
    [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]
    {μ : UnitaryRep (GL (Fin (n + 1)) F)} (hμ : IsTempered μ)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY'))} (hρ : PairTempered QX QY' ρ)
    (ψ : NontrivialAddChar F) :
    PairLpiNeZero ψ QX QY (R.ind (μ.outerTensor ρ)) ↔ PairLpiNeZero ψ QX QY' ρ := by
  obtain ⟨d, i, χ, hc, -⟩ := id hρ
  have hdY := hF.finrank_add
  rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQY')] at hdY
  have hdV : finrank F d.V = finrank F (Fin d.m → F) + (2 * d.r + 1) := by
    change finrank F ((Fin d.m → F) × (Fin (2 * d.r + 1) → F)) = _
    rw [finrank_prod, finrank_fin_fun F (n := 2 * d.r + 1)]
  rcases hc with ⟨a, b, -⟩ | ⟨a, b, hi⟩
  · have h1 := a.toLinearEquiv.finrank_eq
    have h2 := b.toLinearEquiv.finrank_eq
    omega
  · have h1 := a.toLinearEquiv.finrank_eq
    have h2 := b.toLinearEquiv.finrank_eq
    obtain rfl : d.r = n := by omega
    exact pairLpiNeZero_ind_iff_aux hR hμ hρ a b hi ψ

end GSpinGGP
