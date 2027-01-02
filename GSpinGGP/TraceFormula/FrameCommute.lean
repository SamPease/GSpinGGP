/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.GGP.FrameQuotient
import GSpinGGP.HarmonicAnalysis.ParabolicCommute
import GSpinGGP.TraceFormula.Basic

/-!
# Inductions along frames of the two spaces commute

Let `X = X' ⊥ H^{m+1}` and `Y = Y' ⊥ H^{n+1}`, with hyperbolic frames.  The induction from the
stabilizer of the frame of `X` and that from the stabilizer of the frame of `Y` commute:

`i_Y(μ ⊠ i_X(μ' ⊠ ρ)) = i_X(μ' ⊠ i_Y(μ ⊠ ρ))`

on `GSpin(X) × GSpin(Y)`, for `μ` on `GL_{n+1}`, `μ'` on `GL_{m+1}` and `ρ` on
`GSpin(X') × GSpin(Y')` (`ind_frame_comm`).  In `IsFrameProj` the frame is in the second space, so
the order of the two spaces is exchanged by `UnitaryRep.swap` where necessary.

Unified: every local field.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {X X' Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup X'] [Module F X'] [FiniteDimensional F X']
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

variable {QX : QuadraticForm F X} {QX' : QuadraticForm F X'} {QY : QuadraticForm F Y}
  {QY' : QuadraticForm F Y'} {hQX' : IsNondeg QX'} {hQY' : IsNondeg QY'}
  {jX : QX' →qᵢ QX} {m : ℕ} {eX fX : Fin (m + 1) → X}
  {hFX : IsHypFrame QX (LinearMap.range jX.toLinearMap) eX fX}
  {jY : QY' →qᵢ QY} {n : ℕ} {eY fY : Fin (n + 1) → Y}
  {hFY : IsHypFrame QY (LinearMap.range jY.toLinearMap) eY fY}

omit [FiniteDimensional F X'] [FiniteDimensional F Y'] in
/-- `GSpin(X) × GSpin(Y)` is unimodular, for nondegenerate `X` and `Y`. -/
theorem GSpin.isMulRightInvariant_haar_prod (hQX : IsNondeg QX) (hQY : IsNondeg QY) :
    (haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant :=
  isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun g => by
    rw [modularCharacter_prod, GSpin.modularCharacter_eq_one hQX,
      GSpin.modularCharacter_eq_one hQY, one_mul]

/-- The second factor of an Iwasawa decomposition of `G₁ × G₂` with `P = G₁ × P₂`. -/
private theorem exists_isCompact_snd {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] (I : IwasawaDecomp (G₁ × G₂)) {P₂ : Subgroup G₂}
    (hP : ∀ g, g ∈ I.P ↔ g.2 ∈ P₂) :
    ∃ K : Subgroup G₂, IsCompact (K : Set G₂) ∧ ∀ g, ∃ p ∈ P₂, ∃ k ∈ K, g = p * k := by
  refine ⟨I.K.map (MonoidHom.snd G₁ G₂), ?_, fun g => ?_⟩
  · rw [Subgroup.coe_map]
    exact I.isCompact_K.image continuous_snd
  · obtain ⟨p, hp, k, hk, h⟩ := I.mul_eq (1, g)
    exact ⟨p.2, (hP p).1 hp, k.2, ⟨k, hk, rfl⟩, congrArg Prod.snd h⟩

section Tower

variable {RY : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
    (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
  {RX' : ParQuot (↥(GSpin QY') × ↥(GSpin QX))
    (GL (Fin (m + 1)) F × (↥(GSpin QY') × ↥(GSpin QX')))}

/-- The subgroup of the tower "first the frame of `Y`, then the frame of `X`". -/
private theorem mem_tower_iff (hRY : IsFrameProj hQY' hFY RY) (hRX' : IsFrameProj hQX' hFX RX')
    (g : ↥(GSpin QX) × ↥(GSpin QY)) :
    g.1 ∈ flagStab hFX.stepFlag ∧ g.2 ∈ flagStab hFY.stepFlag ↔
      ∃ h : g ∈ RY.P, ((RY.q ⟨g, h⟩).2.2, (RY.q ⟨g, h⟩).2.1) ∈ RX'.P := by
  have key : ∀ h : g ∈ RY.P, (RY.q ⟨g, h⟩).2.1 = g.1 := fun h =>
    congrArg (fun x => x.2.1) (hRY.q_eq g.1 g.2 ((hRY.mem_P g).1 h))
  refine ⟨fun h => ⟨(hRY.mem_P g).2 h.2, (hRX'.mem_P _).2 ?_⟩, fun ⟨h, h'⟩ =>
    ⟨?_, (hRY.mem_P g).1 h⟩⟩
  · rw [key]
    exact h.1
  · have h2 := (hRX'.mem_P _).1 h'
    rwa [key] at h2

/-- The projection of the tower "first the frame of `Y`, then the frame of `X`". -/
private theorem tower_q_eq (hRY : IsFrameProj hQY' hFY RY) (hRX' : IsFrameProj hQX' hFX RX')
    (g : ↥(GSpin QX) × ↥(GSpin QY)) (hx : g.1 ∈ flagStab hFX.stepFlag)
    (hy : g.2 ∈ flagStab hFY.stepFlag) (h : g ∈ RY.P)
    (h' : ((RY.q ⟨g, h⟩).2.2, (RY.q ⟨g, h⟩).2.1) ∈ RX'.P) :
    (RY.q ⟨g, h⟩).1 =
        (flagProj (hFY.isNondeg hQY') hQY' hFY hFY.stepFlag_len hFY.stepFlag_top ⟨g.2, hy⟩).1 ∧
      RX'.q ⟨_, h'⟩ =
        ((flagProj (hFX.isNondeg hQX') hQX' hFX hFX.stepFlag_len hFX.stepFlag_top ⟨g.1, hx⟩).1,
          (flagProj (hFY.isNondeg hQY') hQY' hFY hFY.stepFlag_len hFY.stepFlag_top ⟨g.2, hy⟩).2,
          (flagProj (hFX.isNondeg hQX') hQX' hFX hFX.stepFlag_len hFX.stepFlag_top
            ⟨g.1, hx⟩).2) := by
  have e := hRY.q_eq g.1 g.2 hy
  exact ⟨congrArg Prod.fst e, (congrArg RX'.q (Subtype.ext
    (congrArg (fun x => (x.2.2, x.2.1)) e))).trans (hRX'.q_eq _ g.1 hx)⟩

end Tower

omit [FiniteDimensional F X'] [FiniteDimensional F Y'] in
/-- An Iwasawa decomposition for the product of the two stabilizers. -/
private theorem exists_iwasawaDecomp_prod {M₁ M₂ : Type} [Group M₁] [TopologicalSpace M₁]
    [Group M₂] [TopologicalSpace M₂] (RY : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M₁)
    (RX : ParQuot (↥(GSpin QY) × ↥(GSpin QX)) M₂)
    (hRY : ∀ g, g ∈ RY.P ↔ g.2 ∈ flagStab hFY.stepFlag)
    (hRX : ∀ g, g ∈ RX.P ↔ g.2 ∈ flagStab hFX.stepFlag) :
    ∃ I : IwasawaDecomp (↥(GSpin QX) × ↥(GSpin QY)),
      I.P = (flagStab hFX.stepFlag).prod (flagStab hFY.stepFlag) := by
  obtain ⟨KX, hKX, hdX⟩ := exists_isCompact_snd RX.toIwasawaDecomp hRX
  obtain ⟨KY, hKY, hdY⟩ := exists_isCompact_snd RY.toIwasawaDecomp hRY
  refine ⟨{ P := (flagStab hFX.stepFlag).prod (flagStab hFY.stepFlag)
            K := KX.prod KY
            isClosed_P := ?_
            isCompact_K := ?_
            mul_eq := fun g => ?_ }, rfl⟩
  · rw [Subgroup.coe_prod]
    exact (isClosed_flagStab _).prod (isClosed_flagStab _)
  · rw [Subgroup.coe_prod]
    exact hKX.prod hKY
  · obtain ⟨p, hp, k, hk, h⟩ := hdX g.1
    obtain ⟨p', hp', k', hk', h'⟩ := hdY g.2
    exact ⟨(p, p'), ⟨hp, hp'⟩, (k, k'), ⟨hk, hk'⟩, Prod.ext h h'⟩

/-- **Inductions along frames of the two spaces commute.**  Neither temperedness nor irreducibility
is needed.  Unified: every local field. -/
theorem ind_frame_comm
    [(haar : Measure (↥(GSpin QX) × ↥(GSpin QY))).IsMulRightInvariant]
    [(haar : Measure (↥(GSpin QY) × ↥(GSpin QX))).IsMulRightInvariant]
    [(haar : Measure (↥(GSpin QY') × ↥(GSpin QX))).IsMulRightInvariant]
    [(haar : Measure (↥(GSpin QX') × ↥(GSpin QY))).IsMulRightInvariant]
    {RY : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))}
    (hRY : IsFrameProj hQY' hFY RY)
    {RX' : ParQuot (↥(GSpin QY') × ↥(GSpin QX))
      (GL (Fin (m + 1)) F × (↥(GSpin QY') × ↥(GSpin QX')))} (hRX' : IsFrameProj hQX' hFX RX')
    {RX : ParQuot (↥(GSpin QY) × ↥(GSpin QX)) (GL (Fin (m + 1)) F × (↥(GSpin QY) × ↥(GSpin QX')))}
    (hRX : IsFrameProj hQX' hFX RX)
    {RY' : ParQuot (↥(GSpin QX') × ↥(GSpin QY))
      (GL (Fin (n + 1)) F × (↥(GSpin QX') × ↥(GSpin QY')))} (hRY' : IsFrameProj hQY' hFY RY')
    (μ : UnitaryRep (GL (Fin (n + 1)) F)) (μ' : UnitaryRep (GL (Fin (m + 1)) F))
    (ρ : UnitaryRep (↥(GSpin QX') × ↥(GSpin QY'))) :
    (RY.ind (μ.outerTensor (RX'.ind (μ'.outerTensor ρ.swap)).swap)).IsEquivalent
      (RX.ind (μ'.outerTensor (RY'.ind (μ.outerTensor ρ)).swap)).swap := by
  have hs₁ := secondCountableTopology_GL F (Fin (n + 1))
  have hs₂ := secondCountableTopology_GL F (Fin (m + 1))
  borelize (GL (Fin (n + 1)) F) (GL (Fin (m + 1)) F)
  have hGL₁ : (haar : Measure (GL (Fin (n + 1)) F)).IsMulRightInvariant := isMulRightInvariant_haar_GL
  have hGL₂ : (haar : Measure (GL (Fin (m + 1)) F)).IsMulRightInvariant := isMulRightInvariant_haar_GL
  have hQX := hFX.isNondeg hQX'
  have hQY := hFY.isNondeg hQY'
  have hX := GSpin.isMulRightInvariant_haar_prod hQX hQY'
  have hY := GSpin.isMulRightInvariant_haar_prod hQY hQX'
  obtain ⟨I, hI⟩ := exists_iwasawaDecomp_prod RY RX hRY.mem_P hRX.mem_P
  -- the two inner inductions on `GSpin(X) × GSpin(Y')` and on `GSpin(Y) × GSpin(X')`
  let R' := RX'.preEquiv (swapCME ↥(GSpin QX) ↥(GSpin QY'))
  let S := RX.preEquiv (swapCME ↥(GSpin QX) ↥(GSpin QY))
  let S' := RY'.preEquiv (swapCME ↥(GSpin QY) ↥(GSpin QX'))
  have e1 := RY.ind_congr (UnitaryRep.outerTensor_congr (.refl μ)
    (RX'.comapCME_ind_isEquivalent (swapCME ↥(GSpin QX) ↥(GSpin QY')) (μ'.outerTensor ρ.swap)))
  have e2 := (RX.comapCME_ind_isEquivalent (swapCME ↥(GSpin QX) ↥(GSpin QY))
      (μ'.outerTensor (RY'.ind (μ.outerTensor ρ)).swap)).trans
    (S.ind_congr (UnitaryRep.outerTensor_congr (.refl μ')
      (RY'.comapCME_ind_isEquivalent (swapCME ↥(GSpin QY) ↥(GSpin QX')) (μ.outerTensor ρ))))
  refine e1.trans (UnitaryRep.IsEquivalent.trans ?_ e2.symm)
  refine ParQuot.ind_outerTensor_ind_comm RY R' S S' (swapCME ↥(GSpin QY') ↥(GSpin QX')) I
    (fun g => (by rw [hI]; exact Iff.rfl : g ∈ I.P ↔ _ ∧ _).trans (mem_tower_iff hRY hRX' g))
    (fun g => (by rw [hI]; exact and_comm : g ∈ I.P ↔ _ ∧ _).trans
      (mem_tower_iff hRX hRY' (g.2, g.1)))
    (fun g h h' k k' => ?_) μ μ' ρ
  have hy := (hRY.mem_P g).1 h
  have hx := (hRX.mem_P (g.2, g.1)).1 k
  obtain ⟨a1, a2⟩ := tower_q_eq hRY hRX' g hx hy h h'
  obtain ⟨b1, b2⟩ := tower_q_eq hRX hRY' (g.2, g.1) hy hx k k'
  exact ⟨b1.trans (congrArg Prod.fst a2).symm, b2.trans
    (Prod.ext a1 (congrArg (fun x => (x.2.2, x.2.1)) a2)).symm⟩

end GSpinGGP
