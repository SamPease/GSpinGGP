/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.EmptyFlag
import GSpinGGP.GGP.FlagResidual
import GSpinGGP.GGP.OuterTensorFactor
import GSpinGGP.HarmonicAnalysis.ParabolicCommute
import GSpinGGP.HarmonicAnalysis.ParabolicTop
import GSpinGGP.TraceFormula.FrameCommute
import GSpinGGP.TraceFormula.PairLpi

/-!
# The parabolic subgroup of a pair of flags

For isotropic flags `F_X` of `X` and `F_Y` of `Y`, the product `P` of their stabilizers is a
parabolic subgroup of `GSpin(X) × GSpin(Y)`.

* `IsFlagProj`, `exists_isFlagProj`: `P` with a projection whose kernel is the unipotent radical.
  The quotient group is not fixed.
* `IsFlagProj.exists_comp_equiv`: for the first step `Z₁` of `F_Y` and a complement `Y₁` of `Z₁` in
  `Z₁^⊥`, the Levi quotient is `GL(Z₁) × M₁`, where `M₁` is the one for `F_X` and the flag left in
  `Y₁`.
* `PairTempered.of_comapCME`, `pairLpiNeZero_comapCME_iff`: transport of temperedness and of `𝓛 ≠ 0`
  along isometries of the two spaces.

The first two items are unified except for the existence, which rests on the Iwasawa decomposition
over a `p`-adic field; over `ℝ` and `ℂ` it is the same statement.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Module

namespace GSpinGGP

open LeviAux

variable {F : Type} [NontriviallyNormedField F]
variable {X X' Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup X'] [Module F X'] [FiniteDimensional F X']
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']
  {QX : QuadraticForm F X} {QX' : QuadraticForm F X'} {QY : QuadraticForm F Y}
  {QY' : QuadraticForm F Y'}

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

/-! ## 1. The parabolic subgroup of a pair of flags -/

section FlagProj

variable [LocalField F]

/-- `R` is the product of the stabilizers of the flags `F_X` and `F_Y`, with a projection whose
kernel is the unipotent radical.  Unified: every local field. -/
structure IsFlagProj (FX : IsotropicFlag QX) (FY : IsotropicFlag QY) {M : Type} [Group M]
    [TopologicalSpace M] (R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M) : Prop where
  mem_P (g : ↥(GSpin QX) × ↥(GSpin QY)) : g ∈ R.P ↔ g.1 ∈ flagStab FX ∧ g.2 ∈ flagStab FY
  q_eq_one (p : ↥R.P) : R.q p = 1 ↔ p.val.1 ∈ flagUnip FX ∧ p.val.2 ∈ flagUnip FY

variable {FX : IsotropicFlag QX} {FY : IsotropicFlag QY} {M : Type} [Group M] [TopologicalSpace M]

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- The order of the two spaces does not matter. -/
theorem IsFlagProj.swap {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M} (hR : IsFlagProj FX FY R) :
    IsFlagProj FY FX (R.preEquiv (swapCME ↥(GSpin QY) ↥(GSpin QX))) where
  mem_P g := (hR.mem_P (g.2, g.1)).trans and_comm
  q_eq_one p := (hR.q_eq_one ⟨(p.val.2, p.val.1), p.2⟩).trans and_comm

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- The unipotent radical is normal in the stabilizer of a pair of flags. -/
private theorem normal_flagUnip_prod (FX : IsotropicFlag QX) (FY : IsotropicFlag QY) :
    (((flagUnip FX).prod (flagUnip FY)).subgroupOf ((flagStab FX).prod (flagStab FY))).Normal where
  conj_mem n hn g :=
    have h₁ : ((flagUnip FX).subgroupOf (flagStab FX)).Normal := inferInstance
    have h₂ : ((flagUnip FY).subgroupOf (flagStab FY)).Normal := inferInstance
    ⟨h₁.conj_mem ⟨n.1.1, n.2.1⟩ hn.1 ⟨g.1.1, g.2.1⟩, h₂.conj_mem ⟨n.1.2, n.2.2⟩ hn.2 ⟨g.1.2, g.2.2⟩⟩

/-- **The stabilizer of a pair of flags with a projection to a Levi quotient**, for nondegenerate
spaces.  The quotient is a locally compact Hausdorff group.  Non-archimedean, because the Iwasawa
decomposition is (`exists_isCompact_mul_flagStab`); over `ℝ` and `ℂ` the statement is the same. -/
theorem exists_isFlagProj {F : Type} [NontriviallyNormedField F] [PAdicField F] [Module F X]
    [FiniteDimensional F X] [Module F Y] [FiniteDimensional F Y] {QX : QuadraticForm F X}
    {QY : QuadraticForm F Y} (hQX : IsNondeg QX) (hQY : IsNondeg QY) (FX : IsotropicFlag QX)
    (FY : IsotropicFlag QY) :
    ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (_ : IsTopologicalGroup M)
      (_ : LocallyCompactSpace M) (_ : T2Space M) (R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M),
      IsFlagProj FX FY R := by
  obtain ⟨KX, hKX, hdX⟩ := exists_isCompact_mul_flagStab hQX FX
  obtain ⟨KY, hKY, hdY⟩ := exists_isCompact_mul_flagStab hQY FY
  let I : IwasawaDecomp (↥(GSpin QX) × ↥(GSpin QY)) :=
    IwasawaDecomp.prod ⟨_, KX, isClosed_flagStab FX, hKX, hdX⟩
      ⟨_, KY, isClosed_flagStab FY, hKY, hdY⟩
  have hNc : IsClosed (((flagUnip FX).prod (flagUnip FY)).subgroupOf I.P : Set ↥I.P) := by
    refine IsClosed.preimage continuous_subtypeVal ?_
    rw [Subgroup.coe_prod]
    exact (isClosed_flagUnip FX).prod (isClosed_flagUnip FY)
  obtain ⟨M, _, _, _, _, _, R, hP, hq⟩ :=
    ParQuot.exists_q_eq_one_iff I (normal_flagUnip_prod FX FY) hNc
  exact ⟨M, _, _, ‹_›, ‹_›, ‹_›, R, fun g => hP ▸ Iff.rfl, hq⟩

end FlagProj

/-! ## 2. The first step of the flag of `Y` -/

section FirstStep

variable [LocalField F] {Y₁ : Type} [AddCommGroup Y₁] [Module F Y₁] [FiniteDimensional F Y₁]
  {Q₁ : QuadraticForm F Y₁} {hQ₁ : IsNondeg Q₁} {j₁ : Q₁ →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
  {hF : IsHypFrame QY (LinearMap.range j₁.toLinearMap) e f}
  {FX : IsotropicFlag QX} {FY : IsotropicFlag QY} {i₁ : Fin (FY.len + 1)}
  {M M₁ : Type} [Group M] [TopologicalSpace M] [Group M₁] [TopologicalSpace M₁]
  {R : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) M} {R₁ : ParQuot (↥(GSpin QX) × ↥(GSpin Q₁)) M₁}
  {RF : ParQuot (↥(GSpin QX) × ↥(GSpin QY)) (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin Q₁)))}

omit [FiniteDimensional F X] in
/-- The stabilizer of the pair of flags inside the stabilizer of the first step. -/
theorem IsFlagProj.mem_P_iff_exists (hR : IsFlagProj FX FY R) (hRF : IsFrameProj hQ₁ hF RF)
    (hR₁ : IsFlagProj FX (residualFlag hQ₁ j₁ FY) R₁) (h₁ : (i₁ : ℕ) = 1)
    (he : FY.sub i₁ = Submodule.span F (Set.range e)) (g : ↥(GSpin QX) × ↥(GSpin QY)) :
    g ∈ R.P ↔ ∃ h : g ∈ RF.P, RF.q ⟨g, h⟩ ∈ (R₁.prodLeft (GL (Fin (n + 1)) F)).P := by
  have hle := flagStab_le_of_sub_eq hF.stepFlag_len hF.stepFlag_top he
  have key : ∀ h : g.2 ∈ flagStab hF.stepFlag,
      (RF.q ⟨g, (hRF.mem_P g).2 h⟩).2 ∈ R₁.P ↔ g ∈ R.P := fun h => by
    rw [hRF.q_eq g.1 g.2 h, hR₁.mem_P, hR.mem_P]
    exact and_congr_right fun _ => (mem_flagStab_iff_residual (hF.isNondeg hQ₁) hQ₁ hF
      hF.stepFlag_len hF.stepFlag_top h₁ he ⟨g.2, h⟩).symm
  constructor
  · intro h
    have h2 := hle ((hR.mem_P g).1 h).2
    exact ⟨(hRF.mem_P g).2 h2, trivial, (key h2).2 h⟩
  · rintro ⟨h, -, h'⟩
    exact (key ((hRF.mem_P g).1 h)).1 h'

omit [FiniteDimensional F X] in
/-- **The Levi quotient of a pair of flags is `GL(Z₁) × M₁`**, compatibly with the projections. -/
theorem IsFlagProj.exists_comp_equiv (hR : IsFlagProj FX FY R) (hRF : IsFrameProj hQ₁ hF RF)
    (hR₁ : IsFlagProj FX (residualFlag hQ₁ j₁ FY) R₁) (h₁ : (i₁ : ℕ) = 1)
    (he : FY.sub i₁ = Submodule.span F (Set.range e)) :
    ∃ θ : GL (Fin (n + 1)) F × M₁ ≃ₜ* M, ∀ a : ↥R.P,
      θ ((RF.comp (R₁.prodLeft (GL (Fin (n + 1)) F)) R.toIwasawaDecomp
        (hR.mem_P_iff_exists hRF hR₁ h₁ he)).q a) = R.q a := by
  set S := RF.comp (R₁.prodLeft (GL (Fin (n + 1)) F)) R.toIwasawaDecomp
    (hR.mem_P_iff_exists hRF hR₁ h₁ he)
  have key : ∀ a : ↥R.P, S.q a = 1 ↔ R.q a = 1 := fun a => by
    obtain ⟨h, h'⟩ := (hR.mem_P_iff_exists hRF hR₁ h₁ he a.1).1 a.2
    have h2 := (hRF.mem_P _).1 h
    have e1 : RF.q ⟨a, h⟩ = _ := hRF.q_eq a.1.1 a.1.2 h2
    have e2 : S.q a = ((RF.q ⟨a, h⟩).1, R₁.q ⟨(RF.q ⟨a, h⟩).2, (Subgroup.mem_prod.1 h').2⟩) := rfl
    rw [e2, hR.q_eq_one, Prod.mk_eq_one, hR₁.q_eq_one, mem_flagUnip_iff_residual
      (hF.isNondeg hQ₁) hQ₁ hF hF.stepFlag_len hF.stepFlag_top h₁ he ⟨a.1.2, h2⟩]
    change (RF.q ⟨a, h⟩).1 = 1 ∧ (RF.q ⟨a, h⟩).2.1 ∈ _ ∧ (RF.q ⟨a, h⟩).2.2 ∈ _ ↔ _
    rw [e1]
    tauto
  exact exists_continuousMulEquiv_of_isOpenQuotientMap S.isOpenQuotientMap_q
    R.isOpenQuotientMap_q key

omit [FiniteDimensional F X] in
/-- The projection `P → GL(Z₁) × M₁` on the elements of `GSpin(X) × GSpin(Y₁)`. -/
theorem IsFlagProj.comp_q_map (hR : IsFlagProj FX FY R) (hRF : IsFrameProj hQ₁ hF RF)
    (hR₁ : IsFlagProj FX (residualFlag hQ₁ j₁ FY) R₁) (h₁ : (i₁ : ℕ) = 1)
    (he : FY.sub i₁ = Submodule.span F (Set.range e)) (x : ↥(GSpin QX)) (y : ↥(GSpin Q₁))
    (h : (x, GSpin.map j₁ hQ₁ y) ∈ R.P) (h' : (x, y) ∈ R₁.P) :
    (RF.comp (R₁.prodLeft (GL (Fin (n + 1)) F)) R.toIwasawaDecomp
      (hR.mem_P_iff_exists hRF hR₁ h₁ he)).q ⟨_, h⟩ = (1, R₁.q ⟨(x, y), h'⟩) := by
  obtain ⟨k, k'⟩ := (hR.mem_P_iff_exists hRF hR₁ h₁ he _).1 h
  have h2 := (hRF.mem_P _).1 k
  have e0 : GSpin.map j₁ hQ₁ y = glLeviHom (hF.isNondeg hQ₁) hQ₁ hF (1, y) := by
    rw [glLeviHom_apply, map_one, one_mul]
  have e1 : flagProj (hF.isNondeg hQ₁) hQ₁ hF hF.stepFlag_len hF.stepFlag_top ⟨_, h2⟩ = (1, y) :=
    (congrArg _ (Subtype.ext e0)).trans (flagProj_glLeviHom (hF.isNondeg hQ₁) hQ₁ hF
      hF.stepFlag_len hF.stepFlag_top (1, y))
  have e2 : RF.q ⟨_, k⟩ = (1, x, y) := by rw [hRF.q_eq x _ h2, e1]
  change ((RF.q ⟨_, k⟩).1, R₁.q ⟨(RF.q ⟨_, k⟩).2, (Subgroup.mem_prod.1 k').2⟩) = _
  exact Prod.ext (congrArg Prod.fst e2 :) (congrArg R₁.q (Subtype.ext (congrArg Prod.snd e2 :)))

end FirstStep

/-! ## 3. Transport along isometries of the two spaces -/

section Isometry

variable [LocalField F] {c : GGPData F} {e : ↥c.G ≃ₜ* ↥(GSpin QX') × ↥(GSpin QY')}

/-- The isomorphism of `GSpin(X') × GSpin(Y')` and `GSpin(X) × GSpin(Y)` given by isometries. -/
def pairMapCME (hQX' : IsNondeg QX') (hQY' : IsNondeg QY') (a : QX'.IsometryEquiv QX)
    (b : QY'.IsometryEquiv QY) :
    ↥(GSpin QX') × ↥(GSpin QY') ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY) :=
  (GSpin.mapCME hQX' (isNondeg_of_isometryEquiv a hQX') a).prodCongr
    (GSpin.mapCME hQY' (isNondeg_of_isometryEquiv b hQY') b)

/-- A datum which presents `{X', Y'}` presents every pair of isometric spaces. -/
theorem Presents.trans_pairMapCME (h : Presents c QX' QY' e) (hQX' : IsNondeg QX')
    (hQY' : IsNondeg QY') (a : QX'.IsometryEquiv QX) (b : QY'.IsometryEquiv QY) :
    Presents c QX QY (e.trans (pairMapCME hQX' hQY' a b)) := by
  rcases h with ⟨a₀, b₀, h⟩ | ⟨a₀, b₀, h⟩
  · refine .inl ⟨a₀.trans a, b₀.trans b, fun g => ?_⟩
    change pairMapCME hQX' hQY' a b (e g) = _
    rw [h]
    exact Prod.ext (GSpin.map_comp a.toIsometry a₀.toIsometry c.nondeg hQX' _).symm
      (GSpin.map_comp b.toIsometry b₀.toIsometry c.nondeg_QV hQY' _).symm
  · refine .inr ⟨a₀.trans a, b₀.trans b, fun g => ?_⟩
    change pairMapCME hQX' hQY' a b (e g) = _
    rw [h]
    exact Prod.ext (GSpin.map_comp a.toIsometry a₀.toIsometry c.nondeg_QV hQX' _).symm
      (GSpin.map_comp b.toIsometry b₀.toIsometry c.nondeg hQY' _).symm

variable {hQX' : IsNondeg QX'} {hQY' : IsNondeg QY'} {a : QX'.IsometryEquiv QX}
  {b : QY'.IsometryEquiv QY} {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))}

/-- Temperedness is transported along isometries of the two spaces.  Unified. -/
theorem PairTempered.of_comapCME
    (h : PairTempered QX' QY' (ρ.comapCME (pairMapCME hQX' hQY' a b))) :
    PairTempered QX QY ρ :=
  let ⟨c, _, χ, he, hχ⟩ := h
  ⟨c, _, χ, he.trans_pairMapCME hQX' hQY' a b, hχ⟩

end Isometry

/-- `𝓛 ≠ 0` is transported along isometries of the two spaces.  Non-archimedean, because
`PairLpiNeZero` is. -/
theorem pairLpiNeZero_comapCME_iff [PAdicField F] {hQX' : IsNondeg QX'} {hQY' : IsNondeg QY'}
    {a : QX'.IsometryEquiv QX} {b : QY'.IsometryEquiv QY}
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))}
    (h : PairTempered QX' QY' (ρ.comapCME (pairMapCME hQX' hQY' a b))) (ψ : NontrivialAddChar F) :
    PairLpiNeZero ψ QX QY ρ ↔
      PairLpiNeZero ψ QX' QY' (ρ.comapCME (pairMapCME hQX' hQY' a b)) := by
  obtain ⟨c, e, χ, he, hχ⟩ := h
  obtain ⟨IW⟩ := c.exists_iwasawaDatum
  exact (pairLpiNeZero_iff (he.trans_pairMapCME hQX' hQY' a b) hχ IW).trans
    (pairLpiNeZero_iff he hχ IW).symm

end GSpinGGP
