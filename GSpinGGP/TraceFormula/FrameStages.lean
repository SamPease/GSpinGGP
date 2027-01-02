/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.GGP.FrameQuotient
import GSpinGGP.GGP.GLLiftStages
import GSpinGGP.HarmonicAnalysis.GLBlock
import GSpinGGP.HarmonicAnalysis.ParabolicStages
import GSpinGGP.TraceFormula.Basic

/-!
# Induction in stages for two successive frames

Let `Y = Y' ⊥ H^{n+1}` and `Y' = Y'' ⊥ H^{k+1}`, with hyperbolic frames `e, f` and `e', f'`.  The
glued frame `e, e'` has `GL_{n+k+2}` in its Levi quotient, and

`i(μ' ⊠ i(μ ⊠ ρ)) = i((μ' × μ) ⊠ ρ)`,

where `μ' × μ` is induced from the block upper triangular matrices.

* `GSpin.modularCharacter_eq_one`: `GSpin(Q)` is unimodular, for every nondegenerate `Q`;
* `ind_ind_frame_isEquivalent_of_isCompact`: the formula over every local field, given a compact
  `K` with `GSpin(Y) = (P ∩ P'') K`, where `P`, `P''` are the stabilizers of `⟨e⟩`, `⟨e, e'⟩`;
* `ind_ind_frame_isEquivalent`: the formula over a `p`-adic field, where `K` exists.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F]
variable {X Y Y' Y'' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
  [AddCommGroup Y''] [Module F Y''] [FiniteDimensional F Y'']

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

/-! ## 1. Unimodularity -/

/-- **`GSpin(Q)` is unimodular** for a nondegenerate `Q`.  Unified: every local field. -/
theorem GSpin.modularCharacter_eq_one [LocalField F] {Q : QuadraticForm F X} (hQ : IsNondeg Q)
    (g : ↥(GSpin Q)) : modularCharacter g = 1 := by
  -- the datum with `W = X` in coordinates
  let t := LeviAux.transportIso Q (Module.finBasis F X).equivFun
  let d : GGPData F := ⟨_, _, LeviAux.isNondeg_of_isometryEquiv t hQ, 0, 1⟩
  let E : ↥(GSpin Q) ≃ₜ* ↥(GSpin d.QW) :=
    { GSpin.mapEquiv hQ d.nondeg t with
      continuous_toFun := GSpin.continuous_map t.toIsometry hQ
      continuous_invFun := GSpin.continuous_map t.symm.toIsometry d.nondeg }
  exact (E.modularCharacter_apply g).symm.trans (d.modularCharacter_GSpin_eq_one _)

/-! ## 2. Stages over a local field -/

section Stages

variable [LocalField F] {QX : QuadraticForm F X} {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'}
  {QY'' : QuadraticForm F Y''} {hQY : IsNondeg QY} {hQY' : IsNondeg QY'} {hQY'' : IsNondeg QY''}
  {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
  {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}
  {j' : QY'' →qᵢ QY'} {k : ℕ} {e' f' : Fin (k + 1) → Y'}
  {hF' : IsHypFrame QY' (LinearMap.range j'.toLinearMap) e' f'}

omit [LocalField F] [FiniteDimensional F Y] [FiniteDimensional F Y'] [FiniteDimensional F Y''] in
/-- The glued frame `e, j ∘ e'`, with its size `(n + 1) + (k + 1)` written as `(n + 1 + k) + 1`. -/
theorem isHypFrame_append_succ (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f)
    (hF' : IsHypFrame QY' (LinearMap.range j'.toLinearMap) e' f') :
    IsHypFrame (n := n + 1 + k + 1) QY (LinearMap.range (j.comp j').toLinearMap)
      (Fin.append (n := k + 1) e (j ∘ e')) (Fin.append (n := k + 1) f (j ∘ f')) :=
  isHypFrame_append (n := n + 1) (k := k + 1) hF hF'

/-- If `GSpin(X) × GSpin(Y)` is unimodular and `QY''` is nondegenerate, then
`GSpin(X) × GSpin(Y'')` is unimodular. -/
private theorem modularCharacter_prod_eq_one
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant] (hQY'' : IsNondeg QY'')
    (g : ↥(GSpin QX) × ↥(GSpin QY'')) : modularCharacter g = 1 := by
  have h : modularCharacter ((g.1, 1) : ↥(GSpin QX) × ↥(GSpin QY)) = 1 :=
    DFunLike.congr_fun (modularCharacter_eq_one_of_isMulRightInvariant haar) _
  rw [modularCharacter_prod, map_one, mul_one] at h
  rw [modularCharacter_prod, h, GSpin.modularCharacter_eq_one hQY'', one_mul]

variable
  {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
  {R' : ParQuot (↥(GSpin QX) × ↥(GSpin QY'))
    (GL (Fin (k + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'')))}
  {R'' : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
    (GL (Fin (n + 1 + k + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'')))}
  {B : ParQuot (GL (Fin (n + 1 + k + 1)) F) (GL (Fin (n + 1)) F × GL (Fin (k + 1)) F)}

omit [FiniteDimensional F X] in
/-- The two projections `P ∩ P'' → GL_{n+1} × GL_{k+1} × (GSpin(X) × GSpin(Y''))` agree. -/
private theorem frame_q_eq (hR : IsFrameProj hQY hQY' hF R) (hR' : IsFrameProj hQY' hQY'' hF' R')
    (hR'' : IsFrameProj (n := n + 1 + k) hQY hQY'' (isHypFrame_append_succ hF hF') R'')
    (hB : IsBlockProj (a := n + 1) (c := k + 1) B) (g : ↥(GSpin QX) × ↥(GSpin QY)) (h : g ∈ R.P)
    (h' : (R.q ⟨g, h⟩).2 ∈ R'.P) (h'' : g ∈ R''.P) :
    (R''.q ⟨g, h''⟩).2 = (R'.q ⟨_, h'⟩).2 ∧
      ∀ hb : (R''.q ⟨g, h''⟩).1 ∈ B.P,
        B.q ⟨_, hb⟩ = ((R.q ⟨g, h⟩).1, (R'.q ⟨_, h'⟩).1) := by
  obtain ⟨x, y⟩ := g
  have hy := (hR.mem_P (x, y)).1 h
  have hy'' := (hR''.mem_P (x, y)).1 h''
  have e1 := hR.q_eq x y hy
  have hy' : (flagProj hQY hQY' hF hF.stepFlag_len hF.stepFlag_top ⟨y, hy⟩).2 ∈
      flagStab hF'.stepFlag := by
    have := (hR'.mem_P _).1 h'
    rwa [e1] at this
  have e2 : R'.q ⟨(R.q ⟨(x, y), h⟩).2, h'⟩ = _ :=
    (congrArg R'.q (Subtype.ext (congrArg Prod.snd e1))).trans (hR'.q_eq x _ hy')
  have e3 := hR''.q_eq x y hy''
  have hs := flagProj_append_snd hQY hQY' hQY'' hF hF' hF.stepFlag_len hF.stepFlag_top
    hF'.stepFlag_len hF'.stepFlag_top (isHypFrame_append_succ hF hF').stepFlag_len
    (isHypFrame_append_succ hF hF').stepFlag_top ⟨y, hy⟩ hy' hy''
  obtain ⟨ha, -, hd⟩ := flagProj_append_fst hQY hQY' hQY'' hF hF' hF.stepFlag_len hF.stepFlag_top
    hF'.stepFlag_len hF'.stepFlag_top (isHypFrame_append_succ hF hF').stepFlag_len
    (isHypFrame_append_succ hF hF').stepFlag_top ⟨y, hy⟩ hy' hy''
  refine ⟨?_, fun hb => ?_⟩
  · rw [e2, e3]
    exact Prod.ext rfl hs
  · refine Eq.trans ?_ (congrArg₂ Prod.mk (congrArg Prod.fst e1) (congrArg Prod.fst e2)).symm
    refine Prod.ext (Units.ext (Matrix.ext fun i l => ?_)) (Units.ext (Matrix.ext fun i l => ?_))
    · refine (hB.q_fst ⟨_, hb⟩ i l).trans (Eq.trans ?_ (ha i l))
      exact congrArg (fun z => z.1 (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) l)) e3
    · refine (hB.q_snd ⟨_, hb⟩ i l).trans (Eq.trans ?_ (hd i l))
      exact congrArg (fun z => z.1 (Fin.natAdd (n + 1) i) (Fin.natAdd (n + 1) l)) e3

omit [FiniteDimensional F X] in
/-- The two descriptions of `P ∩ P''`. -/
private theorem frame_mem_iff (hR : IsFrameProj hQY hQY' hF R) (hR' : IsFrameProj hQY' hQY'' hF' R')
    (hR'' : IsFrameProj (n := n + 1 + k) hQY hQY'' (isHypFrame_append_succ hF hF') R'')
    (hB : IsBlockProj (a := n + 1) (c := k + 1) B) (g : ↥(GSpin QX) × ↥(GSpin QY)) :
    (g ∈ R.P ∧ g ∈ R''.P ↔ ∃ h : g ∈ R.P, (R.q ⟨g, h⟩).2 ∈ R'.P) ∧
      (g ∈ R.P ∧ g ∈ R''.P ↔ ∃ h : g ∈ R''.P, (R''.q ⟨g, h⟩).1 ∈ B.P) := by
  obtain ⟨x, y⟩ := g
  have hiff := fun hy => mem_flagStab_append_iff hQY hQY' hF hF.stepFlag_len hF.stepFlag_top
    hF'.stepFlag_len hF'.stepFlag_top (isHypFrame_append_succ hF hF').stepFlag_len
    (isHypFrame_append_succ hF hF').stepFlag_top ⟨y, hy⟩
  have h1 : ∀ h : (x, y) ∈ R.P, ((R.q ⟨(x, y), h⟩).2 ∈ R'.P ↔ (x, y) ∈ R''.P) := fun h => by
    rw [hR'.mem_P, hR''.mem_P, hR.q_eq x y ((hR.mem_P (x, y)).1 h)]
    exact (hiff _).symm
  refine ⟨⟨fun h => ⟨h.1, (h1 h.1).2 h.2⟩, fun ⟨h, h'⟩ => ⟨h, (h1 h).1 h'⟩⟩, fun h => ⟨h.2, ?_⟩,
    fun ⟨h, h'⟩ => ⟨(hR.mem_P _).2 ?_, h⟩⟩
  · have hy := (hR.mem_P (x, y)).1 h.1
    have hy'' := (hR''.mem_P (x, y)).1 h.2
    refine (hB.mem_P _).2 fun i l => ?_
    rw [hR''.q_eq x y hy'']
    exact (flagProj_append_fst hQY hQY' hQY'' hF hF' hF.stepFlag_len hF.stepFlag_top
      hF'.stepFlag_len hF'.stepFlag_top (isHypFrame_append_succ hF hF').stepFlag_len
      (isHypFrame_append_succ hF hF').stepFlag_top ⟨y, hy⟩ ((hiff hy).1 hy'') hy'').2.1 i l
  · have hy'' := (hR''.mem_P (x, y)).1 h
    have hb := (hB.mem_P _).1 h'
    rw [hR''.q_eq x y hy''] at hb
    exact mem_flagStab_of_append hQY hQY'' hF hF' hF.stepFlag_len hF.stepFlag_top
      (isHypFrame_append_succ hF hF').stepFlag_len (isHypFrame_append_succ hF hF').stepFlag_top
      ⟨y, hy''⟩ hb

/-- **Stages on one side**: `i(μ' ⊠ i(μ ⊠ ρ)) = i((μ' × μ) ⊠ ρ)`, given a compact subgroup `K` with
`GSpin(Y) = (P ∩ P'') K`.  Unified: every local field. -/
theorem ind_ind_frame_isEquivalent_of_isCompact
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY'))).IsMulRightInvariant]
    [MeasurableSpace (GL (Fin (n + 1 + k + 1)) F)] [BorelSpace (GL (Fin (n + 1 + k + 1)) F)]
    [SecondCountableTopology (GL (Fin (n + 1 + k + 1)) F)]
    [(haar : Measure (GL (Fin (n + 1 + k + 1)) F)).IsMulRightInvariant]
    (hR : IsFrameProj hQY hQY' hF R) (hR' : IsFrameProj hQY' hQY'' hF' R')
    (hR'' : IsFrameProj (n := n + 1 + k) hQY hQY'' (isHypFrame_append_succ hF hF') R'')
    (hB : IsBlockProj (a := n + 1) (c := k + 1) B) {K : Subgroup ↥(GSpin QY)}
    (hK : IsCompact (K : Set ↥(GSpin QY)))
    (hdec : ∀ g, ∃ p ∈ flagStab hF.stepFlag ⊓
      flagStab (isHypFrame_append_succ hF hF').stepFlag, ∃ k ∈ K, g = p * k)
    (μ' : UnitaryRep (GL (Fin (n + 1)) F)) (μ : UnitaryRep (GL (Fin (k + 1)) F))
    (ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY''))) :
    (R.ind (μ'.outerTensor (R'.ind (μ.outerTensor ρ)))).IsEquivalent
      (R''.ind ((B.ind (μ'.outerTensor μ)).outerTensor ρ)) := by
  have hsc := secondCountableTopology_GL F (Fin (n + 1))
  borelize (GL (Fin (n + 1)) F)
  have hGL : (haar : Measure (GL (Fin (n + 1)) F)).IsMulRightInvariant :=
    isMulRightInvariant_haar_GL
  have h1 : (haar : Measure (↥(GSpin QX) × ↥(GSpin QY''))).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one_of_regular _
      (modularCharacter_prod_eq_one (QY := QY) hQY'')
  have h2 : (haar : Measure (GL (Fin (n + 1)) F ×
      (↥(GSpin QX) × ↥(GSpin QY')))).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun g => by
      rw [modularCharacter_prod, modularCharacter_GL_eq_one,
        modularCharacter_prod_eq_one (QY := QY) hQY', one_mul]
  have h3 : (haar : Measure ((↥(GSpin QX) × ↥(GSpin QY'')) ×
      GL (Fin (n + 1 + k + 1)) F)).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun g => by
      rw [modularCharacter_prod, modularCharacter_GL_eq_one,
        modularCharacter_prod_eq_one (QY := QY) hQY'', one_mul]
  let I : IwasawaDecomp (↥(GSpin QX) × ↥(GSpin QY)) :=
    { P := R.P ⊓ R''.P
      K := (⊥ : Subgroup _).prod K
      isClosed_P := R.isClosed_P.inter R''.isClosed_P
      isCompact_K := by
        rw [Subgroup.coe_prod, Subgroup.coe_bot]
        exact isCompact_singleton.prod hK
      mul_eq := fun g => by
        obtain ⟨p, hp, k, hk, h⟩ := hdec g.2
        exact ⟨(g.1, p), ⟨(hR.mem_P _).2 hp.1, (hR''.mem_P _).2 hp.2⟩, (1, k), ⟨rfl, hk⟩,
          Prod.ext (mul_one _).symm h⟩ }
  exact ParQuot.ind_outerTensor_ind_isEquivalent R R' R'' B I
    (fun g => (frame_mem_iff hR hR' hR'' hB g).1) (fun g => (frame_mem_iff hR hR' hR'' hB g).2)
    (fun g h h' h'' hb => (frame_q_eq hR hR' hR'' hB g h h' h'').2 hb)
    (fun g h h' h'' => (frame_q_eq hR hR' hR'' hB g h h' h'').1) μ' μ ρ

end Stages

/-! ## 3. The formula over a `p`-adic field -/

section PAdic

variable [PAdicField F] {QX : QuadraticForm F X} {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'}
  {QY'' : QuadraticForm F Y''} {hQY : IsNondeg QY} {hQY' : IsNondeg QY'} {hQY'' : IsNondeg QY''}
  {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
  {hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f}
  {j' : QY'' →qᵢ QY'} {k : ℕ} {e' f' : Fin (k + 1) → Y'}
  {hF' : IsHypFrame QY' (LinearMap.range j'.toLinearMap) e' f'}

omit [FiniteDimensional F Y'] [FiniteDimensional F Y''] in
/-- `GSpin(Y) = (P ∩ P'') K` with `K` compact, because the stabilizer of the full flag of the glued
frame lies in `P ∩ P''`.  Non-archimedean, as `exists_isCompact_mul_flagStab`. -/
private theorem exists_isCompact_mul_inf (hQY : IsNondeg QY)
    (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f)
    (hF' : IsHypFrame QY' (LinearMap.range j'.toLinearMap) e' f') :
    ∃ K : Subgroup ↥(GSpin QY), IsCompact (K : Set ↥(GSpin QY)) ∧
      ∀ g, ∃ p ∈ flagStab hF.stepFlag ⊓ flagStab (isHypFrame_append_succ hF hF').stepFlag,
        ∃ k ∈ K, g = p * k := by
  set hG := isHypFrame_append_succ hF hF'
  obtain ⟨K, hK, hdec⟩ := exists_isCompact_mul_flagStab hQY hG.fullFlag
  have hlen : hG.fullFlag.len = n + 1 + k + 1 := rfl
  have h0 : hG.fullFlag.sub 0 = ⊥ := hG.fullFlag.sub_zero
  have h1 : hG.fullFlag.Refines hF.stepFlag := fun i => by
    induction i using Fin.cases with
    | zero => exact ⟨0, h0.symm⟩
    | succ i =>
      refine ⟨⟨n + 1, by omega⟩, ?_⟩
      obtain rfl : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
      rw [hG.fullFlag_sub]
      change Submodule.span F (Set.range e) = _
      congr 1
      ext v
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨Fin.castAdd (k + 1) l, l.2, Fin.append_left _ _ l⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨⟨l, hl⟩, (Fin.append_left (n := k + 1) e (j ∘ e') ⟨l, hl⟩).symm⟩
  have h2 : hG.fullFlag.Refines hG.stepFlag := fun i => by
    induction i using Fin.cases with
    | zero => exact ⟨0, h0.symm⟩
    | succ i =>
      obtain rfl : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
      exact ⟨Fin.last _, hG.fullFlag_top.symm⟩
  refine ⟨K, hK, fun g => ?_⟩
  obtain ⟨p, hp, h⟩ := hdec g
  exact ⟨p, ⟨flagStab_le_of_refines h1 hp, flagStab_le_of_refines h2 hp⟩, h⟩

/-- **Stages on one side**: `i(μ' ⊠ i(μ ⊠ ρ)) = i((μ' × μ) ⊠ ρ)`.  Non-archimedean, because the
compact subgroup of `ind_ind_frame_isEquivalent_of_isCompact` comes from
`exists_isCompact_mul_flagStab`; over `ℝ` and `ℂ` the statement is the same, with a maximal compact
subgroup from the archimedean Iwasawa decomposition (not proved here). -/
theorem ind_ind_frame_isEquivalent
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY'))).IsMulRightInvariant]
    [MeasurableSpace (GL (Fin (n + 1 + k + 1)) F)] [BorelSpace (GL (Fin (n + 1 + k + 1)) F)]
    [SecondCountableTopology (GL (Fin (n + 1 + k + 1)) F)]
    [(haar : Measure (GL (Fin (n + 1 + k + 1)) F)).IsMulRightInvariant]
    {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hR : IsFrameProj hQY hQY' hF R)
    {R' : ParQuot (↥(GSpin QX) × ↥(GSpin QY'))
      (GL (Fin (k + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'')))} (hR' : IsFrameProj hQY' hQY'' hF' R')
    {R'' : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
      (GL (Fin (n + 1 + k + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'')))}
    (hR'' : IsFrameProj (n := n + 1 + k) hQY hQY'' (isHypFrame_append_succ hF hF') R'')
    {B : ParQuot (GL (Fin (n + 1 + k + 1)) F) (GL (Fin (n + 1)) F × GL (Fin (k + 1)) F)}
    (hB : IsBlockProj (a := n + 1) (c := k + 1) B)
    (μ' : UnitaryRep (GL (Fin (n + 1)) F)) (μ : UnitaryRep (GL (Fin (k + 1)) F))
    (ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY''))) :
    (R.ind (μ'.outerTensor (R'.ind (μ.outerTensor ρ)))).IsEquivalent
      (R''.ind ((B.ind (μ'.outerTensor μ)).outerTensor ρ)) :=
  let ⟨_, hK, hdec⟩ := exists_isCompact_mul_inf hQY hF hF'
  ind_ind_frame_isEquivalent_of_isCompact hR hR' hR'' hB hK hdec μ' μ ρ

end PAdic

end GSpinGGP
