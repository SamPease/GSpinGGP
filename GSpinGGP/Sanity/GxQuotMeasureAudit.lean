/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.TxTensorSplitAudit
import GSpinGGP.TraceFormula.GxQuotMeasure

/-!
# Sanity checks for the measure on `Ḡ_x̄(F)` (`TraceFormula/GxQuotMeasure.lean`)

* `eq_gxbMeasure_of_isWeilSES`: Weil's formula in `isWeilSES_gxbMeasure` determines the measure on
  `Ḡ_x̄(F)`, so the constant `1` there is not a convention;
* `not_isWeilSES_smul_gxbMeasure`: the formula fails for `c • gxbMeasure`, `c ≠ 1`;
* `exists_isWeilMeasure_gxbMeasure`, `exists_integral_out_centralizer_eq_one`,
  `exists_isWeilMeasure_hxbToGxb`: the quotient measures and the function `α` that
  `integral_alpha_eq_one` and `integral_out_hxbToGxb` assume exist;
* `exists_datum_gxbMeasure`: all the hypotheses hold together for `W = F⁴` split and
  `P(x₀) = −1`.
-/

open MeasureTheory Topology
open scoped ENNReal

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
  (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
  (hW : ¬ IsHypPlane d.QW) (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
  (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)

attribute [local instance 1100] normal_AGHinH_restrictFix locallyCompactSpace_HmodAGH_restrictFix
  secondCountableTopology_HmodAGH_restrictFix borelSpace_HmodAGH_restrictFix
  measurableSpace_HmodAGH_restrictFix

include hx hss in
/-- `1 → A_G(F) → G_x(F) → Ḡ_x̄(F) → 1` is exact. -/
private theorem isSES_centralizer : TopologicalGroup.IsSES
    (Subgroup.inclusion (d.AG_le_center.trans (Subgroup.center_le_centralizer {d.diag x})))
    ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})) where
  isClosedEmbedding := (IsClosedEmbedding.of_comp_iff
    (Set.isClosed_centralizer {d.diag x}).isClosedEmbedding_subtypeVal).1
      d.isClosed_AG.isClosedEmbedding_subtypeVal
  isOpenQuotientMap := .of_comp ((d.continuous_centProd hx).subtype_mk _)
    (d.surjective_centProdCent hx hss)
    (continuous_induced_rng.2 (QuotientGroup.continuous_mk.comp continuous_subtypeVal))
    (d.isOpenQuotientMap_gxbProd hx hss)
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
      (d.gxFactorMeasure hx hss) μ) : μ = d.gxbMeasure hx hss hW hW' hV' :=
  have : LocallyCompactSpace
      ↥((Subgroup.centralizer {d.diag x}).map (QuotientGroup.mk' d.AG)) :=
    d.locallyCompactSpace_GxbSub x
  h.unique_right (d.isSES_centralizer hx hss).isOpenQuotientMap.surjective
    (d.isWeilSES_gxbMeasure hx hss hW hW' hV')

/-- The formula of `isWeilSES_gxbMeasure` fails for every multiple of `gxbMeasure` other than
itself (`c = 0` and `c = ∞` included). -/
theorem not_isWeilSES_smul_gxbMeasure {c : ℝ≥0∞} (h1 : c ≠ 1) :
    ¬ IsWeilSES (Subgroup.inclusion (d.AG_le_center.trans (Subgroup.center_le_centralizer
        {d.diag x})))
      ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})) d.dcA
      (d.gxFactorMeasure hx hss) (c • d.gxbMeasure hx hss hW hW' hV') := fun h => by
  obtain ⟨f, hf, hfc, h0⟩ := exists_integral_pos_of_isOpenPosMeasure (d.gxFactorMeasure hx hss)
  have hs := Function.surjInv_eq
    ((QuotientGroup.mk' d.AG).subgroupMap_surjective (Subgroup.centralizer {d.diag x}))
  have e := h _ hs f hf hfc
  rw [integral_smul_measure, ← d.isWeilSES_gxbMeasure hx hss hW hW' hV' _ hs f hf hfc,
    smul_eq_mul, eq_comm, mul_eq_right₀ h0.ne'] at e
  exact h1 ((ENNReal.toReal_eq_one_iff c).1 e)

include hx hss in
/-- The quotient measure on `Ḡ_x̄(F)\Ḡ(F)` in `integral_alpha_eq_one` exists. -/
theorem exists_isWeilMeasure_gxbMeasure :
    ∃ m₂, IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG
      (d.gxbMeasure hx hss hW hW' hV') m₂ := by
  have := isMulRightInvariant_GxbSub hss (d.gxbMeasure hx hss hW hW' hV')
  have hcl := (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal
  exact (weil_quotient (d.GxbSub x).subtype hcl.continuous hcl _ _).exists

/-- The functions `α` that `integral_alpha_eq_one` assumes exist: the integral over `G_x(F)` of an
`f ∈ C_c(G(F))` with `∫ f = 1`. -/
theorem exists_integral_out_centralizer_eq_one :
    ∃ α : ↥d.G → ℂ, (∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g) ∧
      ∀ m : Measure (CosetSpace (Subgroup.centralizer {d.diag x}).subtype),
        IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar
          (d.gxFactorMeasure hx hss) m → ∫ q, α (CosetSpace.out _ q) ∂m = 1 := by
  have := d.isMulRightInvariant_gxFactorMeasure hx hss
  obtain ⟨f, hf, hfc, h0⟩ := exists_integral_pos_of_isOpenPosMeasure (Measure.haar : Measure ↥d.G)
  refine ⟨fun g => (((∫ y, f y ∂Measure.haar)⁻¹ *
    ∫ z : ↥(Subgroup.centralizer {d.diag x}), f (z * g) ∂d.gxFactorMeasure hx hss : ℝ) : ℂ),
    fun z hz g => ?_, fun m hm => ?_⟩
  · have h := integral_mul_right_eq_self (μ := d.gxFactorMeasure hx hss)
      (fun s : ↥(Subgroup.centralizer {d.diag x}) => f (s * g)) ⟨z, hz⟩
    simp only [Subgroup.coe_mul, mul_assoc] at h
    beta_reduce
    rw [h]
  · beta_reduce
    rw [integral_complex_ofReal, integral_const_mul]
    exact_mod_cast (congrArg ((∫ y, f y ∂Measure.haar)⁻¹ * ·) (hm f hf hfc).symm).trans
      (inv_mul_cancel₀ h0.ne')

/-- The quotient measure on `H̄_x̄(F)\Ḡ_x̄(F)` in `integral_out_hxbToGxb` exists. -/
theorem exists_isWeilMeasure_hxbToGxb :
    ∃ m₃, IsWeilMeasure (d.hxbToGxb x) (d.gxbMeasure hx hss hW hW' hV')
      (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
        (d.hxbEquiv hx hss)) m₃ := by
  have := d.isHaarMeasure_map_hxbEquiv hx hss Measure.haar (d.txQuotMeasure x)
  have := isMulRightInvariant_HxbSub hss
    (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
      (d.hxbEquiv hx hss))
  have := isMulRightInvariant_GxbSub hss (d.gxbMeasure hx hss hW hW' hV')
  have hcl := d.isClosedEmbedding_hxbToGxb x
  exact (weil_quotient (d.hxbToGxb x) hcl.continuous hcl _ _).exists

/-- The quotient measures and the function `α` of `integral_alpha_eq_one` and
`integral_out_hxbToGxb` exist together. -/
private theorem exists_measures_and_alpha :
    ∃ (m₂ : Measure (CosetSpace (d.GxbSub x).subtype)) (m₃ : Measure (CosetSpace (d.hxbToGxb x)))
    (α : ↥d.G → ℂ),
    IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG (d.gxbMeasure hx hss hW hW' hV') m₂ ∧
      IsWeilMeasure (d.hxbToGxb x) (d.gxbMeasure hx hss hW hW' hV')
        (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
          (d.hxbEquiv hx hss)) m₃ ∧
      ∀ w : ↥(d.centralizerModAG (d.diag x)), ∫ q, α ((w : ↥d.G)⁻¹ *
        Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG)) ∂m₂ = 1 := by
  obtain ⟨m₂, h₂⟩ := d.exists_isWeilMeasure_gxbMeasure hx hss hW hW' hV'
  obtain ⟨m₃, h₃⟩ := d.exists_isWeilMeasure_hxbToGxb hx hss hW hW' hV'
  obtain ⟨α, hαz, hα1⟩ := d.exists_integral_out_centralizer_eq_one hx hss
  exact ⟨m₂, m₃, α, h₂, h₃, d.integral_alpha_eq_one hx hss hW hW' hV' h₂ hαz hα1⟩

/-! ### A datum where all the hypotheses hold

`W = F⁴` split, `P(x₀) = −1`: then `W'_{x₀} = 0`, `V'_{x₀}` is a line and `T_{x₀} = GSpin(W)` is not
commutative. -/

section Split4

open Sanity

omit [IsUltrametricDist F] in
private theorem not_isHypPlane_split4_QW : ¬ IsHypPlane (split4Data (F := F)).QW := fun h => by
  have h2 := h.1
  simp [split4Data] at h2

/-- All the hypotheses of `isWeilSES_gxbMeasure`, `integral_alpha_eq_one` and
`integral_out_hxbToGxb` on the datum and the measures hold together, with a function `α` as in `integral_alpha_eq_one`:
for the datum `split4Data` and `x = negX`. -/
theorem exists_datum_gxbMeasure : ∃ (d : GGPData F) (x : ↥(GSpin d.QW))
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (m₂ : Measure (CosetSpace (d.GxbSub x).subtype)) (m₃ : Measure (CosetSpace (d.hxbToGxb x)))
    (α : ↥d.G → ℂ),
    IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG (d.gxbMeasure hx hss hW hW' hV') m₂ ∧
      IsWeilMeasure (d.hxbToGxb x) (d.gxbMeasure hx hss hW hW' hV')
        (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
          (d.hxbEquiv hx hss)) m₃ ∧
      ∀ w : ↥(d.centralizerModAG (d.diag x)), ∫ q, α ((w : ↥d.G)⁻¹ *
        Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG)) ∂m₂ = 1 := by
  exact ⟨split4Data, negX, isNondeg_fixedSub_negX, isSS_negX, not_isHypPlane_split4_QW,
    not_isHypPlane_split4.1, not_isHypPlane_split4.2, exists_measures_and_alpha _ _ _ _ _ _⟩

end Split4

end GSpinGGP.GGPData
