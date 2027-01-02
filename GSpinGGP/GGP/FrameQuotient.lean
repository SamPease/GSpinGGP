/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.GGP.GLLiftTopology
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.HarmonicAnalysis.ParabolicQuotient
import GSpinGGP.Literature.Tits

/-!
# The stabilizer of a hyperbolic frame as a parabolic subgroup

Let `Y = Y' ⊥ H^{n+1}`, given by a hyperbolic frame `e, f` of `Y` with complement `Y'`.  The
stabilizer of `⟨e⟩` in `GSpin(X) × GSpin(Y)` is a parabolic subgroup with Levi quotient
`GL_{n+1} × (GSpin(X) × GSpin(Y'))`.

* `IsFrameProj`, `exists_isFrameProj_of_isCompact`: the parabolic subgroup above with its standard
  projection, as a `ParQuot`, if `GSpin(Y) = P K` for a compact subgroup `K`;
* `exists_isCompact_mul_flagStab`, `exists_isFrameProj`: over a `p`-adic field such a `K` exists,
  for the stabilizer `P` of any isotropic flag of a nondegenerate space;
* `GGPData.exists_isCompact_mul_whittB`: the same for a pair of flags of the spaces of a datum.

Unified except for the last two items, which rest on the Iwasawa decomposition `tits_iwasawa`.  Its
counterpart over `ℝ` and `ℂ` is the same statement with `K` a maximal compact subgroup.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F]
variable {X Y Y' : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Y'] [Module F Y'] [FiniteDimensional F Y']

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

/-! ## 1. Cocompactness of the stabilizer of a flag -/

/-- **`GSpin(Q) = P K` with `K` compact**, for the stabilizer `P` of an isotropic flag of a
nondegenerate space (Tits, Corvallis 1979, §3.3.2, `tits_iwasawa`, for a full flag refining the
given one).  Non-archimedean, because `tits_iwasawa` is; over `ℝ` and `ℂ` the same statement is the
archimedean Iwasawa decomposition, with `K` a maximal compact subgroup; it is not proved here. -/
theorem exists_isCompact_mul_flagStab [PAdicField F] {Q : QuadraticForm F X} (hQ : IsNondeg Q)
    (FL : IsotropicFlag Q) : ∃ K : Subgroup ↥(GSpin Q), IsCompact (K : Set ↥(GSpin Q)) ∧
      ∀ g, ∃ p ∈ flagStab FL, ∃ k ∈ K, g = p * k := by
  -- the datum with `W = X` in coordinates
  let t := LeviAux.transportIso Q (Module.finBasis F X).equivFun
  let d : GGPData F := ⟨_, _, LeviAux.isNondeg_of_isometryEquiv t hQ, 0, 1⟩
  let E := GSpin.mapEquiv hQ d.nondeg t
  obtain ⟨FW, hW, hWr⟩ := (FL.map t).exists_isFull_refines d.nondeg
  obtain ⟨FV, hV⟩ := IsotropicFlag.exists_isFull d.QV
  obtain ⟨K, hK, hdec⟩ := tits_iwasawa d FW FV hW hV
  refine ⟨K.map (E.symm.toMonoidHom.comp d.fst), ?_, fun g => ?_⟩
  · rw [Subgroup.coe_map]
    exact hK.image ((GSpin.continuous_map t.symm.toIsometry d.nondeg).comp d.continuous_fst)
  · obtain ⟨k, hk, p, hp, h⟩ := hdec (d.pair (E g⁻¹, 1))
    have h1 : E g⁻¹ = d.fst k * d.fst p := (congrArg d.fst h).trans (map_mul d.fst k p)
    refine ⟨E.symm (d.fst p)⁻¹, ?_, E.symm (d.fst k)⁻¹, ⟨k⁻¹, inv_mem hk, rfl⟩, ?_⟩
    · rw [← mapEquiv_mem_flagStab_map_iff hQ d.nondeg t]
      change E (E.symm _) ∈ _
      rw [E.apply_symm_apply]
      exact inv_mem (flagStab_le_of_refines hWr hp.1)
    · rw [← map_mul, ← _root_.mul_inv_rev, ← h1, ← map_inv, inv_inv, E.symm_apply_apply]

/-- The Iwasawa decomposition `G(F) = P(F) K` for the stabilizer `P` of a pair of flags.
Its counterpart over `ℝ` and `ℂ` is the same statement. -/
theorem GGPData.exists_isCompact_mul_whittB [PAdicField F] (d : GGPData F) (FW : IsotropicFlag d.QW)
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

/-! ## 2. The stabilizer of a frame in the second factor -/

/-- `R` is the stabilizer of `⟨e⟩` in the second factor, with its standard projection to
`GL(⟨e⟩) × (GSpin(X) × GSpin(Y'))`.  Unified: every local field. -/
structure IsFrameProj [LocalField F] {QX : QuadraticForm F X} {QY : QuadraticForm F Y}
    {QY' : QuadraticForm F Y'} (hQY' : IsNondeg QY') {j : QY' →qᵢ QY} {n : ℕ}
    {e f : Fin (n + 1) → Y} (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f)
    (R : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
      (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY')))) : Prop where
  mem_P (g : ↥(GSpin QX) × ↥(GSpin QY)) : g ∈ R.P ↔ g.2 ∈ flagStab hF.stepFlag
  q_eq (x : ↥(GSpin QX)) (y : ↥(GSpin QY)) (h : y ∈ flagStab hF.stepFlag) :
    R.q ⟨(x, y), (mem_P (x, y)).2 h⟩ =
      ((flagProj (hF.isNondeg hQY') hQY' hF hF.stepFlag_len hF.stepFlag_top ⟨y, h⟩).1, x,
        (flagProj (hF.isNondeg hQY') hQY' hF hF.stepFlag_len hF.stepFlag_top ⟨y, h⟩).2)

omit [FiniteDimensional F X] in
/-- **The stabilizer of a frame is a parabolic subgroup with the standard Levi quotient**, given a
compact subgroup `K` with `GSpin(Y) = P K`.  Unified: every local field. -/
theorem exists_isFrameProj_of_isCompact [LocalField F] (QX : QuadraticForm F X)
    {QY : QuadraticForm F Y} {QY' : QuadraticForm F Y'} (hQY' : IsNondeg QY')
    {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
    (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f) {K : Subgroup ↥(GSpin QY)}
    (hK : IsCompact (K : Set ↥(GSpin QY)))
    (hdec : ∀ g, ∃ p ∈ flagStab hF.stepFlag, ∃ k ∈ K, g = p * k) :
    ∃ R : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
      (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'))), IsFrameProj hQY' hF R := by
  let R₀ : ParQuot ↥(GSpin QY) (GL (Fin (n + 1)) F × ↥(GSpin QY')) :=
    { P := flagStab hF.stepFlag
      K := K
      isClosed_P := isClosed_flagStab _
      isCompact_K := hK
      mul_eq := hdec
      q := flagProj (hF.isNondeg hQY') hQY' hF hF.stepFlag_len hF.stepFlag_top
      isOpenQuotientMap_q := isOpenQuotientMap_flagProj (hF.isNondeg hQY') hQY' hF _ _ }
  let R₁ := R₀.prodLeft ↥(GSpin QX)
  -- the shuffle `X × (GL × Y') ≃ GL × (X × Y')`
  let s : (↥(GSpin QX) × (GL (Fin (n + 1)) F × ↥(GSpin QY'))) ≃ₜ*
      (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'))) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2)
      invFun := fun x => (x.2.1, x.1, x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨R₁.postEquiv s, ?_, fun _ _ _ => rfl⟩
  exact fun g => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

omit [FiniteDimensional F X] in
/-- **The stabilizer of a frame is a parabolic subgroup with the standard Levi quotient**:
`exists_isFrameProj_of_isCompact` with `K` from `exists_isCompact_mul_flagStab`.  Non-archimedean;
over `ℝ` and `ℂ` the statement is the same, with `K` a maximal compact subgroup from the archimedean
Iwasawa decomposition, which is not proved here. -/
theorem exists_isFrameProj [PAdicField F] (QX : QuadraticForm F X) {QY : QuadraticForm F Y}
    {QY' : QuadraticForm F Y'} (hQY' : IsNondeg QY')
    {j : QY' →qᵢ QY} {n : ℕ} {e f : Fin (n + 1) → Y}
    (hF : IsHypFrame QY (LinearMap.range j.toLinearMap) e f) :
    ∃ R : ParQuot (↥(GSpin QX) × ↥(GSpin QY))
      (GL (Fin (n + 1)) F × (↥(GSpin QX) × ↥(GSpin QY'))), IsFrameProj hQY' hF R :=
  let ⟨_, hK, hdec⟩ := exists_isCompact_mul_flagStab (hF.isNondeg hQY') hF.stepFlag
  exists_isFrameProj_of_isCompact QX hQY' hF hK hdec

end GSpinGGP
