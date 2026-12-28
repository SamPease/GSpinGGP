/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescentProduct
import GSpinGGP.TraceFormula.HDescentCentralizer
import GSpinGGP.Foundations.WeilGraph

/-!
# `Ḡ_x̄(F)` as a product, and integrals over `H̄_x̄(F)\Ḡ_x̄(F)`

Let `x ∈ GSpin(W)(F)` be semisimple.  When none of `W`, `W'_x`, `V'_x` is a hyperbolic plane (then
`V` is not one either, `not_isHypPlane_QV_of_restrictFix`), the groups `A_G(F)` and `A_{G'_x}(F)`
consist of pairs of scalars, and `centProd` induces an isomorphism of topological groups

  `G'_x(F)/A_{G'_x}(F) × (T_x(F)/F^× × T_x(F)/F^×) ≃ Ḡ_x̄(F)`   (`gxbEquiv`).

With `hxbEquiv : H'_x(F)/A_{G'_x,H'_x}(F) × T_x(F)/F^× ≃ H̄_x̄(F)`, the inclusion `H̄_x̄ → Ḡ_x̄` is
`(h', t) ↦ (h', (t, t))` (`hxbToGxb_hxbEquiv`).  Hence

  `H̄_x̄(F)\Ḡ_x̄(F) ≃ (H'_x(F)\G'_x(F)/A_{G'_x}(F)) × T_x(F)/F^×`,   `(g', q) ↦ [g', (q, 1)]`

(`hxbGxbHomeomorph`), and for the product measures on `H̄_x̄(F)` and `Ḡ_x̄(F)` the quotient measure
is the product of `weilMeasureHG` for the datum of `G'_x` and the measure of `T_x(F)/F^×`
(`IsWeilMeasure.eq_map_hxbGxbHomeomorph`).  This separates the exterior integrals over `H'_x\G'_x`
and `A\G''` in Beuzart-Plessis, Astérisque 418, (11.6.3) and (11.6.2), pp. 251–252 (Thesis, proof
of Prop 12.3.1).

Three cases.  `not_isHypPlane_QV_of_restrictFix` and `centProd_mem_AG_iff` are unified: one
statement and one proof over `[LocalField F]`.  The other statements are given for ultrametric `F`
only because the groups `Ḡ_x̄(F)`, `H̄_x̄(F)` and the measures `measGmodAG`, `weilMeasureHG`,
`txQuotMeasure` are; their real and complex counterparts are the same statements for the
corresponding groups and measures.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
  (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

/-! Instances on the quotients for `restrictFix`, which instance search does not find there; local,
as in `HDescentProduct.lean`.  A file that integrates over these groups activates them with
`attribute [local instance 1100]`. -/

attribute [local instance 1100] normal_AGHinH_restrictFix locallyCompactSpace_HmodAGH_restrictFix
  secondCountableTopology_HmodAGH_restrictFix borelSpace_HmodAGH_restrictFix
  measurableSpace_HmodAGH_restrictFix

local instance (priority := 1100) normal_AG_restrictFix : (d.restrictFix x hx).AG.Normal :=
  (fun e : GGPData F => (inferInstance : e.AG.Normal)) _

local instance (priority := 1100) measurableSpace_GmodAG_restrictFix :
    MeasurableSpace (d.restrictFix x hx).GmodAG := measurableSpace_GmodAG _

local instance (priority := 1100) borelSpace_GmodAG_restrictFix :
    BorelSpace (d.restrictFix x hx).GmodAG := ⟨rfl⟩

local instance (priority := 1100) locallyCompactSpace_GmodAG_restrictFix :
    LocallyCompactSpace (d.restrictFix x hx).GmodAG :=
  (fun e : GGPData F => (inferInstance : LocallyCompactSpace e.GmodAG)) _

local instance (priority := 1100) secondCountableTopology_GmodAG_restrictFix :
    SecondCountableTopology (d.restrictFix x hx).GmodAG :=
  (fun e : GGPData F => (inferInstance : SecondCountableTopology e.GmodAG)) _

local instance (priority := 1100) t2Space_GmodAG_restrictFix :
    T2Space (d.restrictFix x hx).GmodAG :=
  (fun e : GGPData F => (inferInstance : T2Space e.GmodAG)) _

/-! ### The product decomposition of `Ḡ_x̄(F)` -/

/-- The product homomorphism `G'_x(F) × (T_x(F) × T_x(F)) → Ḡ_x̄(F)`,
`(g', (t₁, t₂)) ↦ [centProd (g', (t₁, t₂))]`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through `GxbSub`. -/
def gxbProd : d.CentProdDom hx →* ↥(d.GxbSub x) :=
  ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})).comp
    (d.centProdCent hx hss)

@[simp] theorem coe_gxbProd (p : d.CentProdDom hx) :
    (d.gxbProd hx hss p : d.GmodAG) = QuotientGroup.mk (d.centProd hx p) := rfl

theorem surjective_gxbProd : Function.Surjective (d.gxbProd hx hss) :=
  ((QuotientGroup.mk' d.AG).subgroupMap_surjective _).comp (d.surjective_centProdCent hx hss)

theorem continuous_gxbProd : Continuous (d.gxbProd hx hss) :=
  continuous_induced_rng.2 (QuotientGroup.continuous_mk.comp (d.continuous_centProd hx))

theorem isOpenQuotientMap_gxbProd : IsOpenQuotientMap (d.gxbProd hx hss) := by
  have : SigmaCompactSpace (d.CentProdDom hx) := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact ⟨d.surjective_gxbProd hx hss, d.continuous_gxbProd hx hss,
    (d.gxbProd hx hss).isOpenMap_of_sigmaCompact (d.surjective_gxbProd hx hss)
      (d.continuous_gxbProd hx hss)⟩

omit [IsUltrametricDist F] in
/-- If `V'_x` is not a hyperbolic plane, neither is `V`: if `V` is one, then `dim W = 1`, so
`GSpin(W)(F) = F^×`, `P(x) = 1` and `V'_x = V`.  Unified over `F` non-archimedean, `ℝ` and `ℂ`. -/
theorem not_isHypPlane_QV_of_restrictFix (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    ¬ IsHypPlane d.QV := fun hV => hV' <| by
  have h1 : Module.finrank F (Fin d.m → F) = 1 := by
    have h := hV.1
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨c, rfl⟩ := HypVAux.mem_range_scalarGSpin_of_scalar x
    (HypVAux.even_scalar_of_finrank_one h1 (mem_evenOdd_zero_of_mem_GSpin x))
  have hf : Function.Bijective (d.fixIsoV hx).toLinearMap :=
    ⟨injective_of_isNondeg _ (d.restrictFix _ hx).nondeg_QV, fun w =>
      (d.mem_fixedSub_incl_iff_exists_fixIsoV hx).1 ((d.mem_fixedSub_incl_iff _ w.1 w.2).2 (by
        rw [GSpinGGP.mem_fixedSub_iff, specP_scalarGSpin_eq_one]; rfl))⟩
  exact isHypPlane_of_isometryEquiv
    ({ LinearEquiv.ofBijective (d.fixIsoV hx).toLinearMap hf with
        map_app' := (d.fixIsoV hx).map_app } : (d.restrictFix _ hx).QV.IsometryEquiv d.QV).symm hV

variable (hW : ¬ IsHypPlane d.QW) (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
  (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)

omit [IsUltrametricDist F] in
include hW hW' hV' in
/-- **`centProd p` lies in `A_G(F)` iff `p` lies in `A_{G'_x}(F) × F^× × F^×`**: if
`centProd (g', (t₁, t₂)) = (c₁, c₂)` is a pair of scalars, then so is `g'`, and `t₁`, `t₂` are
scalars (`centProd_eq_centProd_iff`).  Unified over `F` non-archimedean, `ℝ` and `ℂ`. -/
theorem centProd_mem_AG_iff (p : d.CentProdDom hx) : d.centProd hx p ∈ d.AG ↔
    p ∈ (d.restrictFix x hx).AG.prod
      ((d.scalarsIn (d.torusOf x)).prod (d.scalarsIn (d.torusOf x))) := by
  constructor
  · intro hmem
    obtain ⟨c₁, c₂, hc⟩ := d.exists_eq_scalarPair_of_mem_AG hW
      (d.not_isHypPlane_QV_of_restrictFix hx hV') hmem
    -- `p = ((c₁, c₂), 1) · k` with `k` in the kernel of `centProd`
    obtain ⟨a, rfl⟩ := (centProd_eq_centProd_iff hx
      (q := ((d.restrictFix x hx).scalarPair c₁ c₂, 1))).1 (by
        rw [hc, ← fixEmbed_eq_centProd, fixEmbed_scalarPair])
    exact mul_mem ⟨(d.restrictFix x hx).scalarPair_mem_AG _ _, one_mem _, one_mem _⟩
      ⟨(d.restrictFix x hx).scalarPair_mem_AG _ _, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · obtain ⟨g', t₁, t₂⟩ := p
    rintro ⟨hg, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    have e : ((g', t₁, t₂) : d.CentProdDom hx) =
        (g', 1) * (1, (d.txScalar x a₁, d.txScalar x a₂)) :=
      Prod.ext (mul_one _).symm (Prod.ext ((Subtype.ext ha₁.symm).trans (one_mul _).symm)
        ((Subtype.ext ha₂.symm).trans (one_mul _).symm))
    rw [e, map_mul, ← fixEmbed_eq_centProd, centProd_one_txScalar]
    exact mul_mem (d.fixEmbed_mem_AG hx hW' hV' hg) (d.scalarPair_mem_AG _ _)

include hW hW' hV' in
/-- **The kernel of `G'_x(F) × T_x(F) × T_x(F) → Ḡ_x̄(F)`** is `A_{G'_x}(F) × F^× × F^×`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through `GxbSub`. -/
theorem ker_gxbProd : (d.gxbProd hx hss).ker =
    (d.restrictFix x hx).AG.prod
      ((d.scalarsIn (d.torusOf x)).prod (d.scalarsIn (d.torusOf x))) := by
  ext p
  rw [← d.centProd_mem_AG_iff hx hW hW' hV', MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff,
    ← Subtype.coe_inj]
  rfl

/-- **`G'_x(F)/A_{G'_x}(F) × (T_x(F)/F^× × T_x(F)/F^×) ≃ Ḡ_x̄(F)`**,
`([g'], ([t₁], [t₂])) ↦ [centProd (g', (t₁, t₂))]`, an isomorphism of topological groups for
semisimple `x`, if none of `W`, `W'_x`, `V'_x` is a hyperbolic plane
(`G_x = G'_x × G''_x`, `G''_x = T_x × T_x`: Beuzart-Plessis, Astérisque 418, (11.1.1)).

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through `GxbSub`. -/
def gxbEquiv : (d.restrictFix x hx).GmodAG ×
    (d.TorusQuot (d.torusOf x) × d.TorusQuot (d.torusOf x)) ≃ₜ* ↥(d.GxbSub x) :=
  ((ContinuousMulEquiv.refl _).prodCongr (prodQuotientEquivOfKer (QuotientGroup.mk'
    ((d.scalarsIn (d.torusOf x)).prod (d.scalarsIn (d.torusOf x))))
      QuotientGroup.isOpenQuotientMap_mk (QuotientGroup.ker_mk' _))).trans
        (prodQuotientEquivOfKer (d.gxbProd hx hss) (d.isOpenQuotientMap_gxbProd hx hss)
          (d.ker_gxbProd hx hss hW hW' hV'))

@[simp] theorem gxbEquiv_mk (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.gxbEquiv hx hss hW hW' hV'
      (QuotientGroup.mk g', (QuotientGroup.mk t₁, QuotientGroup.mk t₂)) =
        d.gxbProd hx hss (g', (t₁, t₂)) := rfl

/-- **The inclusion `H̄_x̄(F) ⊆ Ḡ_x̄(F)` is `(h', t) ↦ (h', (t, t))`** in the product decompositions
`hxbEquiv` and `gxbEquiv`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through `GxbSub` and `HxbSub`. -/
theorem hxbToGxb_hxbEquiv (p : (d.restrictFix x hx).HmodAGH × d.TorusQuot (d.torusOf x)) :
    d.hxbToGxb x (d.hxbEquiv hx hss p) =
      d.gxbEquiv hx hss hW hW' hV' ((d.restrictFix x hx).toGmodAG p.1, (p.2, p.2)) := by
  obtain ⟨h, t⟩ := p
  induction h using QuotientGroup.induction_on with | H h =>
  induction t using QuotientGroup.induction_on with | H t => rfl

/-! ### The product measure on `Ḡ_x̄(F)` -/

/-- **The product measure on `Ḡ_x̄(F)`**: the image under `gxbEquiv` of `measGmodAG` for the datum
of `G'_x` and `txQuotMeasure` on each factor `T_x(F)/F^×`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through `measGmodAG` and
`txQuotMeasure`. -/
def gxbMeasure : Measure ↥(d.GxbSub x) :=
  ((d.restrictFix x hx).measGmodAG.prod ((d.txQuotMeasure x).prod (d.txQuotMeasure x))).map
    (d.gxbEquiv hx hss hW hW' hV')

instance isHaarMeasure_gxbMeasure :
    (d.gxbMeasure hx hss hW hW' hV').IsHaarMeasure := by
  have := Measure.prod.instIsHaarMeasure (d.txQuotMeasure x) (d.txQuotMeasure x)
  have := (d.restrictFix x hx).isHaarMeasure_measGmodAG
  have := Measure.prod.instIsHaarMeasure (d.restrictFix x hx).measGmodAG
    ((d.txQuotMeasure x).prod (d.txQuotMeasure x))
  exact (d.gxbEquiv hx hss hW hW' hV').isHaarMeasure_map _

/-! ### The quotient `H̄_x̄(F)\Ḡ_x̄(F)` -/

/-- **`(H'_x(F)\G'_x(F)/A_{G'_x}(F)) × T_x(F)/F^× ≃ H̄_x̄(F)\Ḡ_x̄(F)`**, `([g'], q) ↦ [g', (q, 1)]`:
the quotient of `T_x × T_x` by the diagonal is `T_x`, through `(t₁, t₂) ↦ t₂⁻¹ t₁`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through `GxbSub` and `HxbSub`. -/
def hxbGxbHomeomorph : CosetSpace (d.restrictFix x hx).toGmodAG × d.TorusQuot (d.torusOf x) ≃ₜ
    CosetSpace (d.hxbToGxb x) :=
  ((Homeomorph.refl _).prodCongr
    (CosetSpace.graphHomeomorph (ρ := MonoidHom.id (d.TorusQuot (d.torusOf x)))
      continuous_id)).trans
    ((CosetSpace.prodHomeomorph _ _).trans
      (CosetSpace.mapHomeomorph _ _ (d.hxbEquiv hx hss).toMulEquiv
        (d.gxbEquiv hx hss hW hW' hV') (d.hxbToGxb_hxbEquiv hx hss hW hW' hV')))

theorem hxbGxbHomeomorph_mk (u : (d.restrictFix x hx).GmodAG)
    (q : d.TorusQuot (d.torusOf x)) :
    d.hxbGxbHomeomorph hx hss hW hW' hV' (CosetSpace.mk _ u, q) =
      CosetSpace.mk _ (d.gxbEquiv hx hss hW hW' hV' (u, (q, 1))) := by
  have h : CosetSpace.prodHomeomorph (d.restrictFix x hx).toGmodAG
      ((MonoidHom.id (d.TorusQuot (d.torusOf x))).prod (MonoidHom.id _))
      (CosetSpace.mk _ u, CosetSpace.graphHomeomorph continuous_id q) =
        CosetSpace.mk _ (u, (q, 1)) := CosetSpace.prodHomeomorph_mk _ _ _ _
  rw [hxbGxbHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  exact congrArg (CosetSpace.mapHomeomorph _ (d.hxbToGxb x) _ _ _) h

/-- **The quotient measure on `H̄_x̄(F)\Ḡ_x̄(F)` is a product**, for the product measures on
`H̄_x̄(F)` and `Ḡ_x̄(F)`: it is the image of `weilMeasureHG` for the datum of `G'_x` times the
measure of `T_x(F)/F^×`, with constant `1`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through the groups and measures,
and the unimodularity of `T_x(F)`. -/
theorem _root_.GSpinGGP.IsWeilMeasure.eq_map_hxbGxbHomeomorph
    {m₃ : Measure (CosetSpace (d.hxbToGxb x))}
    (hm₃ : IsWeilMeasure (d.hxbToGxb x) (d.gxbMeasure hx hss hW hW' hV')
      (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
        (d.hxbEquiv hx hss)) m₃) :
    m₃ = ((d.restrictFix x hx).weilMeasureHG.prod (d.txQuotMeasure x)).map
      (d.hxbGxbHomeomorph hx hss hW hW' hV') := by
  have := isMulRightInvariant_txQuotMeasure hss
  have := (d.restrictFix x hx).isMulRightInvariant_haar_HmodAGH
  have := (d.restrictFix x hx).isHaarMeasure_measGmodAG
  have := (d.restrictFix x hx).isFiniteMeasureOnCompacts_weilMeasureHG
  have := d.isHaarMeasure_map_hxbEquiv hx hss Measure.haar (d.txQuotMeasure x)
  have : ((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod
    (d.txQuotMeasure x)).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  have := isMulRightInvariant_HxbSub hss
    (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
      (d.hxbEquiv hx hss))
  have := isMulRightInvariant_GxbSub hss (d.gxbMeasure hx hss hW hW' hV')
  have hid : Continuous (MonoidHom.id (d.TorusQuot (d.torusOf x))) := continuous_id
  -- the Weil measure for `(h', t) ↦ (h', (t, t))`, transported by `hxbEquiv` and `gxbEquiv`
  have h := (isWeilMeasure_prod (d.restrictFix x hx).isClosedEmbedding_toGmodAG
    (isClosedEmbedding_prod_id hid) (d.restrictFix x hx).weilMeasureHG_spec
    (isWeilMeasure_graph hid (d.txQuotMeasure x) (d.txQuotMeasure x))
    (CosetSpace.prodHomeomorph _ _) (CosetSpace.prodHomeomorph_mk _ _)).map (d.hxbEquiv hx hss)
      (d.gxbEquiv hx hss hW hW' hV') (d.hxbToGxb_hxbEquiv hx hss hW hW' hV')
  rw [hm₃.unique (d.isClosedEmbedding_hxbToGxb x).continuous (d.isClosedEmbedding_hxbToGxb x) h]
  have hg : Measurable (CosetSpace.graphHomeomorph hid) :=
    (CosetSpace.graphHomeomorph hid).continuous.measurable
  have e := Measure.map_prod_map (d.restrictFix x hx).weilMeasureHG (d.txQuotMeasure x)
    measurable_id hg
  rw [Measure.map_id] at e
  rw [e, Measure.map_map (Homeomorph.continuous _).measurable (measurable_id.prodMap hg),
    Measure.map_map (Homeomorph.continuous _).measurable
      ((Homeomorph.continuous _).measurable.comp (measurable_id.prodMap hg))]
  rfl

/-! ### Integrals over `H̄_x̄(F)\Ḡ_x̄(F)` -/

omit hx x in
/-- The measure `weilMeasureHG` on `H(F)\G(F)/A_G(F)` is s-finite.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through `weilMeasureHG`. -/
theorem sFinite_weilMeasureHG : SFinite d.weilMeasureHG := by
  have := d.isFiniteMeasureOnCompacts_weilMeasureHG
  have : IsClosed (d.toGmodAG.range : Set d.GmodAG) := by
    rw [MonoidHom.coe_range]; exact d.isClosedEmbedding_toGmodAG.isClosed_range
  have : SigmaCompactSpace d.HGQuot := sigmaCompactSpace_of_locallyCompact_secondCountable
  infer_instance

section Integral

variable {E : Type*} [NormedAddCommGroup E]
  {m₃ : Measure (CosetSpace (d.hxbToGxb x))}
  (hm₃ : IsWeilMeasure (d.hxbToGxb x) (d.gxbMeasure hx hss hW hW' hV')
    (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
      (d.hxbEquiv hx hss)) m₃)
  {K : ↥(d.GxbSub x) → E} (hK : ∀ s y, K (d.hxbToGxb x s * y) = K y)

omit [NormedAddCommGroup E] in
include hK in
/-- A left `H̄_x̄(F)`-invariant function at the representative of the class of `([g'], q)`. -/
private theorem apply_out_hxbGxbHomeomorph
    (p : CosetSpace (d.restrictFix x hx).toGmodAG × d.TorusQuot (d.torusOf x)) :
    K (CosetSpace.out _ (d.hxbGxbHomeomorph hx hss hW hW' hV' p)) =
      K (d.gxbEquiv hx hss hW hW' hV' (CosetSpace.out _ p.1, (p.2, 1))) := by
  conv_lhs => rw [show p = (CosetSpace.mk _ (CosetSpace.out _ p.1), p.2) from
    Prod.ext (CosetSpace.mk_out _ p.1).symm rfl, hxbGxbHomeomorph_mk]
  exact CosetSpace.apply_out_mk _ hK _

include hm₃ hK in
/-- Integrability over `H̄_x̄(F)\Ḡ_x̄(F)` is integrability over
`(H'_x(F)\G'_x(F)/A_{G'_x}(F)) × T_x(F)/F^×`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through the groups and measures. -/
theorem integrable_out_hxbToGxb_iff :
    Integrable (fun q => K (CosetSpace.out (d.hxbToGxb x) q)) m₃ ↔
      Integrable (fun p : CosetSpace (d.restrictFix x hx).toGmodAG × d.TorusQuot (d.torusOf x) =>
        K (d.gxbEquiv hx hss hW hW' hV' (CosetSpace.out _ p.1, (p.2, 1))))
        ((d.restrictFix x hx).weilMeasureHG.prod (d.txQuotMeasure x)) := by
  rw [hm₃.eq_map_hxbGxbHomeomorph d hx hss hW hW' hV',
    (d.hxbGxbHomeomorph hx hss hW hW' hV').measurableEmbedding.integrable_map_iff]
  exact iff_of_eq (congrArg (Integrable · _)
    (funext (d.apply_out_hxbGxbHomeomorph hx hss hW hW' hV' hK)))

variable [NormedSpace ℝ E]

include hm₃ hK in
/-- **The integral over `H̄_x̄(F)\Ḡ_x̄(F)` as an integral over the product**
`(H'_x(F)\G'_x(F)/A_{G'_x}(F)) × T_x(F)/F^×`, at the representatives `(g', (q, 1))`.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through the groups and measures. -/
theorem integral_out_hxbToGxb_eq_integral_prod :
    ∫ q, K (CosetSpace.out (d.hxbToGxb x) q) ∂m₃ =
      ∫ p : CosetSpace (d.restrictFix x hx).toGmodAG × d.TorusQuot (d.torusOf x),
        K (d.gxbEquiv hx hss hW hW' hV' (CosetSpace.out _ p.1, (p.2, 1)))
          ∂((d.restrictFix x hx).weilMeasureHG.prod (d.txQuotMeasure x)) := by
  rw [hm₃.eq_map_hxbGxbHomeomorph d hx hss hW hW' hV',
    (d.hxbGxbHomeomorph hx hss hW hW' hV').measurableEmbedding.integral_map]
  exact integral_congr_ae
    (.of_forall (d.apply_out_hxbGxbHomeomorph hx hss hW hW' hV' hK))

include hm₃ hK in
/-- **`∫_{H̄_x̄\Ḡ_x̄} K = ∫_{H'_x\G'_x/A_{G'_x}} ∫_{T_x/F^×} K(g', (q, 1)) dq dg'`** for
integrable `K` (Beuzart-Plessis, Astérisque 418, (11.6.3), p. 251: the exterior integrals).

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through the groups and measures. -/
theorem integral_out_hxbToGxb
    (hKi : Integrable (fun q => K (CosetSpace.out (d.hxbToGxb x) q)) m₃) :
    ∫ q, K (CosetSpace.out (d.hxbToGxb x) q) ∂m₃ =
      ∫ u, ∫ q, K (d.gxbEquiv hx hss hW hW' hV' (CosetSpace.out _ u, (q, 1)))
        ∂d.txQuotMeasure x ∂(d.restrictFix x hx).weilMeasureHG := by
  have := (d.restrictFix x hx).sFinite_weilMeasureHG
  rw [d.integral_out_hxbToGxb_eq_integral_prod hx hss hW hW' hV' hm₃ hK]
  exact integral_prod _
    ((d.integrable_out_hxbToGxb_iff hx hss hW hW' hV' hm₃ hK).1 hKi)

include hm₃ in
/-- **The integral over `H̄_x̄(F)\Ḡ_x̄(F)` of a function that is a product `k(g') t(q)` at the
representatives `(g', (q, 1))`**: it converges absolutely if `k` and `t` are integrable, and is
`∫ k ∫ t` (Beuzart-Plessis, Astérisque 418, (11.6.3), p. 251).

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through the groups and measures. -/
theorem integral_out_hxbToGxb_of_eq_mul {K : ↥(d.GxbSub x) → ℂ}
    (hK : ∀ s y, K (d.hxbToGxb x s * y) = K y)
    {k : CosetSpace (d.restrictFix x hx).toGmodAG → ℂ} {t : d.TorusQuot (d.torusOf x) → ℂ}
    (hkt : ∀ u q, K (d.gxbEquiv hx hss hW hW' hV' (CosetSpace.out _ u, (q, 1))) = k u * t q)
    (hk : Integrable k (d.restrictFix x hx).weilMeasureHG)
    (ht : Integrable t (d.txQuotMeasure x)) :
    Integrable (fun p => K (CosetSpace.out (d.hxbToGxb x) p)) m₃ ∧
      ∫ p, K (CosetSpace.out (d.hxbToGxb x) p) ∂m₃ =
        (∫ u, k u ∂(d.restrictFix x hx).weilMeasureHG) * ∫ q, t q ∂(d.txQuotMeasure x) := by
  have := (d.restrictFix x hx).sFinite_weilMeasureHG
  rw [d.integrable_out_hxbToGxb_iff hx hss hW hW' hV' hm₃ hK,
    d.integral_out_hxbToGxb_eq_integral_prod hx hss hW hW' hV' hm₃ hK]
  simp only [hkt]
  exact ⟨hk.mul_prod ht, integral_prod_mul _ _⟩

end Integral

end GGPData

end GSpinGGP
