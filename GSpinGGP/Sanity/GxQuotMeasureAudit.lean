/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxQuotMeasure

/-!
# Sanity checks for the measure on `Ḡ_x̄(F)` (`TraceFormula/GxQuotMeasure.lean`)

* `eq_gxbMeasure_of_isWeilSES`: Weil's formula in `isWeilSES_gxbMeasure` determines the measure on
  `Ḡ_x̄(F)`, so the constant `1` there is not a convention;
* `not_isWeilSES_smul_gxbMeasure`: the formula fails for `c • gxbMeasure`, `c ≠ 1`;
* `exists_isWeilMeasure_gxbMeasure`: the quotient measure that `integral_alpha_eq_one` assumes
  exists.
-/

open MeasureTheory Topology
open scoped ENNReal

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
  (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
  (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
  (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)

/-- `1 → A_G(F) → G_x(F) → Ḡ_x̄(F) → 1` is exact. -/
private theorem isSES_centralizer : TopologicalGroup.IsSES
    (Subgroup.inclusion (d.AG_le_center.trans (Subgroup.center_le_centralizer {d.diag x})))
    ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})) where
  isClosedEmbedding := (IsClosedEmbedding.of_comp_iff
    (Set.isClosed_centralizer {d.diag x}).isClosedEmbedding_subtypeVal).1
      d.isClosed_AG.isClosedEmbedding_subtypeVal
  isOpenQuotientMap := by
    have hs := (QuotientGroup.mk' d.AG).subgroupMap_surjective (Subgroup.centralizer {d.diag x})
    have hc : Continuous ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})) :=
      continuous_induced_rng.2 (QuotientGroup.continuous_mk.comp continuous_subtypeVal)
    have : LocallyCompactSpace
        ↥((Subgroup.centralizer {d.diag x}).map (QuotientGroup.mk' d.AG)) :=
      d.locallyCompactSpace_GxbSub x
    have : LocallyCompactSpace ↥(Subgroup.centralizer {d.diag x}) :=
      (Set.isClosed_centralizer _).isClosedEmbedding_subtypeVal.locallyCompactSpace
    have : SigmaCompactSpace ↥(Subgroup.centralizer {d.diag x}) :=
      sigmaCompactSpace_of_locallyCompact_secondCountable
    exact ⟨hs, hc, MonoidHom.isOpenMap_of_sigmaCompact _ hs hc⟩
  mulExact z := by
    constructor
    · intro h
      exact ⟨⟨z, (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val h)⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext ((QuotientGroup.eq_one_iff _).2 a.2)

/-- `gxbMeasure` is the only Haar measure on `Ḡ_x̄(F)` that is `gxFactorMeasure / d_c a`. -/
theorem eq_gxbMeasure_of_isWeilSES {μ : Measure ↥(d.GxbSub x)} [μ.IsHaarMeasure]
    (h : IsWeilSES (Subgroup.inclusion (d.AG_le_center.trans (Subgroup.center_le_centralizer
        {d.diag x})))
      ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})) d.dcA
      (d.gxFactorMeasure hx hss) μ) : μ = d.gxbMeasure hx hss hW hV hW' hV' :=
  have : LocallyCompactSpace
      ↥((Subgroup.centralizer {d.diag x}).map (QuotientGroup.mk' d.AG)) :=
    d.locallyCompactSpace_GxbSub x
  h.unique_right d.isSES_centralizer (d.isWeilSES_gxbMeasure hx hss hW hV hW' hV')

/-- The formula of `isWeilSES_gxbMeasure` fails for every multiple of `gxbMeasure` other than
itself. -/
theorem not_isWeilSES_smul_gxbMeasure {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) (h1 : c ≠ 1) :
    ¬ IsWeilSES (Subgroup.inclusion (d.AG_le_center.trans (Subgroup.center_le_centralizer
        {d.diag x})))
      ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})) d.dcA
      (d.gxFactorMeasure hx hss) (c • d.gxbMeasure hx hss hW hV hW' hV') := fun h => by
  have := Measure.IsHaarMeasure.smul (d.gxbMeasure hx hss hW hV hW' hV') h0 ht
  have e := d.eq_gxbMeasure_of_isWeilSES hx hss hW hV hW' hV' h
  -- compare on a compact neighbourhood of `1`
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : ↥(d.GxbSub x))
  have hpos := (Measure.measure_pos_of_mem_nhds (d.gxbMeasure hx hss hW hV hW' hV') hK1).ne'
  have e' := congrArg (· K) e
  simp only [smul_apply, smul_eq_mul] at e'
  exact h1 ((ENNReal.mul_eq_right hpos hK.measure_lt_top.ne).1 e')

include hx hss in
/-- The quotient measure on `Ḡ_x̄(F)\Ḡ(F)` in `integral_alpha_eq_one` exists. -/
theorem exists_isWeilMeasure_gxbMeasure :
    ∃ m₂, IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG
      (d.gxbMeasure hx hss hW hV hW' hV') m₂ := by
  have := isMulRightInvariant_GxbSub hss (d.gxbMeasure hx hss hW hV hW' hV')
  have hcl := (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal
  exact (weil_quotient (d.GxbSub x).subtype hcl.continuous hcl _ _).exists

end GSpinGGP.GGPData
