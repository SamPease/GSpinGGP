/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxQuotProduct
import GSpinGGP.TraceFormula.DcQuotient
import GSpinGGP.TraceFormula.DxTransport
import GSpinGGP.TraceFormula.TxSlices
import GSpinGGP.Foundations.HaarConjFinite
import GSpinGGP.Foundations.WeilSESStages

/-!
# The product measure on `Ḡ_x̄(F)` is `gxFactorMeasure / d_c a`

The descent formula for `J` uses the measure `gxbMeasure` on `Ḡ_x̄(F) = G_x(F)/A_G(F)`: the image of
the product of the measures `dg'/d_c a` and `dt/d_c a` (twice) under `gxbEquiv`.  The lift from
`G_x(F)` to `G(F)` uses `gxFactorMeasure` on `G_x(F)`: the quotient of `dg' ⊗ dt ⊗ dt` by the
measure `d_c k` on the kernel of `centProd`.  This file proves that they correspond, with
constant `1`:

* `isWeilSES_gxbMeasure`: `gxbMeasure` is the quotient of `gxFactorMeasure` by the measure `d_c a`
  on `A_G(F)`.  Indeed `A_{G'_x}(F) × F^× × F^× → A_G(F)`, with kernel that of `centProd`, maps the
  maximal compact subgroup onto the maximal compact subgroup, so the measures giving these groups
  mass `1` are compatible (`isWeilSES_dcA_kerDc`);
* `isWeilMeasure_GxbSub`: a quotient measure on `G_x(F)\G(F)` for `gxFactorMeasure` is one on
  `Ḡ_x̄(F)\Ḡ(F)` for `gxbMeasure` and `measGmodAG`;
* `map_conj_gxFactorMeasure`: conjugation by an element of `Z̃_G(diag x)` preserves
  `gxFactorMeasure`;
* `integral_alpha_eq_one`: hence the functions `α(w⁻¹ ·)` of the descent of `J` have integral `1`
  over `Ḡ_x̄(F)\Ḡ(F)` when `α` has integral `1` over `G_x(F)\G(F)`.

This is the comparison of measures implicit in Beuzart-Plessis, Astérisque 418, (11.6.3), p. 251,
where `∫ α = 1` is used on `G_x(F)\G(F)`; there the centre is trivial and `Z_G(x) = G_x`.

The statements are the same for `F = ℝ` and `F = ℂ`, with the measures on split tori fixed there.
The proof of `isWeilSES_dcA_kerDc` uses the compact open subgroups of an ultrametric field.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-! ### The quotients by `A_G(F)` and `F^×` -/

/-- `measGmodAG` is the quotient of `dg` by `d_c a`, for every section of `G(F) → G(F)/A_G(F)`. -/
theorem isWeilSES_measGmodAG (d : GGPData F) :
    IsWeilSES d.AG.subtype (QuotientGroup.mk' d.AG) d.dcA Measure.haar d.measGmodAG := by
  obtain ⟨μ, hμ, h⟩ := d.isDcQuotientAG_measGmodAG
  obtain rfl := IsDcMeasureAG.unique d hμ d.isDcMeasureAG_dcA
  obtain ⟨f, hf, hfc, h0⟩ :=
    exists_integral_pos_of_isOpenPosMeasure (Measure.haar : Measure ↥d.G)
  exact .of_integral_eq (TopologicalGroup.IsSES.ofClosedSubgroup d.AG d.isClosed_AG)
    QuotientGroup.out_eq' hf hfc h0.ne' (h f hf hfc)

variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- `txQuotMeasure` is the quotient of `dt` by `d_c a`, for every section of
`T_x(F) → T_x(F)/F^×`. -/
theorem isWeilSES_txQuotMeasure :
    IsWeilSES (d.scalarsIn (d.torusOf x)).subtype (QuotientGroup.mk' (d.scalarsIn (d.torusOf x)))
      (d.txDcA x) Measure.haar (d.txQuotMeasure x) := by
  obtain ⟨μ, hμ, h⟩ := d.isTxDcQuotient_txQuotMeasure x
  obtain rfl := hμ.unique (d.isTxDcMeasure_txDcA x)
  obtain ⟨f, hf, hfc, h0⟩ :=
    exists_integral_pos_of_isOpenPosMeasure (Measure.haar : Measure ↥(d.torusOf x))
  exact .of_integral_eq (TopologicalGroup.IsSES.ofClosedSubgroup _ (d.isClosed_scalarsIn_torusOf x))
    QuotientGroup.out_eq' hf hfc h0.ne' (h f hf hfc)

/-- `scalarPair c₁ c₂` lies in the maximal compact subgroup of `A_G(F)` iff `‖c₁‖ = ‖c₂‖ = 1`. -/
theorem scalarPair_mem_ker_hcA_iff (d : GGPData F) (c₁ c₂ : Fˣ) :
    (⟨d.scalarPair c₁ c₂, d.scalarPair_mem_AG c₁ c₂⟩ : ↥d.AG) ∈ d.hcA.ker ↔
      ‖(c₁ : F)‖ = 1 ∧ ‖(c₂ : F)‖ = 1 := by
  have hs : Continuous d.scalarPairHom := d.continuous_scalarPair.subtype_mk _
  have hnorm : ∀ {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (Q : QuadraticForm F V) (p : ↥d.AG →* ↥(GSpin Q)), Continuous p → ∀ c : Fˣ,
      ∀ a ∈ d.hcA.ker, p a = scalarGSpin Q c → ‖(c : F)‖ = 1 := fun Q p hp c a ha hac => by
    have h := norm_char_eq_one_of_zpow_mem_compact ((detChar Q).comp p)
      ((continuous_detChar Q).comp hp) d.isCompact_ker_hcA (u := a)
      fun n => d.hcA.ker.zpow_mem ha n
    rw [MonoidHom.comp_apply, hac, detChar_scalarGSpin, norm_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (finrank_cliffordAlgebra_ne_zero Q)).1 h
  constructor
  · intro h
    exact ⟨hnorm d.QW (d.fst.comp d.AG.subtype) (d.continuous_fst.comp continuous_subtypeVal)
        c₁ _ h rfl,
      hnorm d.QV (d.snd.comp d.AG.subtype) (d.continuous_snd.comp continuous_subtypeVal)
        c₂ _ h rfl⟩
  · -- the pairs of units form a compact group, so their image lies in the maximal compact subgroup
    rintro ⟨h₁, h₂⟩
    let U : Subgroup Fˣ := (Units.map (normHom (α := F) : F →* ℝ)).ker
    have hU : ∀ c : Fˣ, c ∈ U ↔ ‖(c : F)‖ = 1 := fun c => by
      rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
    have hUc : IsCompact (U : Set Fˣ) := by
      convert isCompact_unitSphere (F := F) using 1
      ext c; exact hU c
    refine d.isMaxCompact_ker_hcA ((U.prod U).map d.scalarPairHom) ?_
      ⟨(c₁, c₂), ⟨(hU _).2 h₁, (hU _).2 h₂⟩, rfl⟩
    rw [Subgroup.coe_map, Subgroup.coe_prod]
    exact (hUc.prod hUc).image hs

/-! ### The torus `A_{G'_x}(F) × F^× × F^×` and its quotient `A_G(F)` -/

attribute [local instance 1100] normal_AG_restrictFix measurableSpace_GmodAG_restrictFix
  borelSpace_GmodAG_restrictFix locallyCompactSpace_GmodAG_restrictFix
  secondCountableTopology_GmodAG_restrictFix t2Space_GmodAG_restrictFix

variable {x} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
  (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
  (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
  (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)

/-- `A_{G'_x}(F) × (F^× × F^×)`, the kernel of `gxbProd` (`ker_gxbProd`) as a product of groups. -/
private abbrev CentreDom : Type :=
  ↥(d.restrictFix x hx).AG × (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x)))

/-- The inclusion `A_{G'_x}(F) × (F^× × F^×) → G'_x(F) × (T_x(F) × T_x(F))`. -/
private def centreIncl : d.CentreDom hx →* d.CentProdDom hx :=
  (d.restrictFix x hx).AG.subtype.prodMap
    ((d.scalarsIn (d.torusOf x)).subtype.prodMap (d.scalarsIn (d.torusOf x)).subtype)

private theorem isClosedEmbedding_centreIncl : IsClosedEmbedding (d.centreIncl hx) :=
  (d.restrictFix x hx).isClosed_AG.isClosedEmbedding_subtypeVal.prodMap
    ((d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal.prodMap
      (d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal)

private theorem locallyCompactSpace_centreDom : LocallyCompactSpace (d.CentreDom hx) :=
  (d.isClosedEmbedding_centreIncl hx).locallyCompactSpace

/-- The map `A_{G'_x}(F) × (F^× × F^×) → A_G(F)` induced by `centProd`. -/
private def centreProd : d.CentreDom hx →* ↥d.AG :=
  ((d.centProd hx).comp (d.centreIncl hx)).codRestrict d.AG fun e =>
    (d.centProd_mem_AG_iff hx hW hV hW' hV' _).2 ⟨e.1.2, e.2.1.2, e.2.2.2⟩

/-- The kernel of `centProd` lies in `A_{G'_x}(F) × (F^× × F^×)`. -/
private def kerToCentre : ↥(d.kerCentProd hx) →* d.CentreDom hx :=
  have h : ∀ k : ↥(d.kerCentProd hx), (k : d.CentProdDom hx) ∈ (d.restrictFix x hx).AG.prod
      ((d.scalarsIn (d.torusOf x)).prod (d.scalarsIn (d.torusOf x))) := fun k =>
    (d.centProd_mem_AG_iff hx hW hV hW' hV' _).1 (by
      rw [show d.centProd hx k = 1 from k.2]; exact one_mem _)
  (((MonoidHom.fst _ _).comp (d.kerCentProd hx).subtype).codRestrict _ fun k => (h k).1).prod
    ((((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp
        (d.kerCentProd hx).subtype)).codRestrict _ fun k => (h k).2.1).prod
      (((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp
        (d.kerCentProd hx).subtype)).codRestrict _ fun k => (h k).2.2))

private theorem isSES_centreProd :
    TopologicalGroup.IsSES (d.kerToCentre hx hW hV hW' hV') (d.centreProd hx hW hV hW' hV') where
  isClosedEmbedding := (IsClosedEmbedding.of_comp_iff (d.isClosedEmbedding_centreIncl hx)).1
    (d.isClosed_kerCentProd hx).isClosedEmbedding_subtypeVal
  isOpenQuotientMap := by
    have hs : Function.Surjective (d.centreProd hx hW hV hW' hV') := fun a => by
      obtain ⟨c₁, c₂, h⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV a.2
      exact ⟨(1, (d.txScalarsMk x c₁, d.txScalarsMk x c₂)),
        Subtype.ext ((d.centProd_one_txScalar hx c₁ c₂).trans h.symm)⟩
    have hc : Continuous (d.centreProd hx hW hV hW' hV') :=
      ((d.continuous_centProd hx).comp (d.isClosedEmbedding_centreIncl hx).continuous).subtype_mk _
    have := d.locallyCompactSpace_centreDom hx
    have : SecondCountableTopology (d.CentreDom hx) :=
      (d.isClosedEmbedding_centreIncl hx).isEmbedding.secondCountableTopology
    have : SigmaCompactSpace (d.CentreDom hx) :=
      sigmaCompactSpace_of_locallyCompact_secondCountable
    exact ⟨hs, hc, (d.centreProd hx hW hV hW' hV').isOpenMap_of_sigmaCompact hs hc⟩
  mulExact e := by
    constructor
    · intro h
      exact ⟨⟨d.centreIncl hx e, congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact Subtype.ext k.2

/-- **The measures on the split tori are compatible**: the quotient of
`d_c a' ⊗ d_c t₁ ⊗ d_c t₂` on `A_{G'_x}(F) × F^× × F^×` by `d_c k` on the kernel of `centProd` is
`d_c a` on `A_G(F)`.  The maximal compact subgroup of `A_{G'_x}(F) × F^× × F^×` meets the kernel in
its maximal compact subgroup and maps onto that of `A_G(F)`. -/
private theorem isWeilSES_dcA_kerDc :
    IsWeilSES (d.kerToCentre hx hW hV hW' hV') (d.centreProd hx hW hV hW' hV') (d.kerDc hx)
      ((d.restrictFix x hx).dcA.prod ((d.txDcA x).prod (d.txDcA x))) d.dcA := by
  have H := d.isSES_centreProd hx hW hV hW' hV'
  have hT := d.mem_txUnitScalars_iff x
  have : SecondCountableTopology ↥(d.scalarsIn (d.torusOf x)) := inferInstance
  have := (d.restrictFix x hx).isHaarMeasure_dcA
  have := d.locallyCompactSpace_centreDom hx
  have := Measure.prod.instIsHaarMeasure (d.txDcA x) (d.txDcA x)
  have := Measure.prod.instIsHaarMeasure (d.restrictFix x hx).dcA ((d.txDcA x).prod (d.txDcA x))
  let U : Subgroup (d.CentreDom hx) :=
    (d.restrictFix x hx).hcA.ker.prod ((d.txUnitScalars x).prod (d.txUnitScalars x))
  have hUcoe : (U : Set (d.CentreDom hx)) = ((d.restrictFix x hx).hcA.ker : Set _) ×ˢ
      ((d.txUnitScalars x : Set _) ×ˢ (d.txUnitScalars x : Set _)) := rfl
  have hUc : IsCompact (U : Set (d.CentreDom hx)) := (d.restrictFix x hx).isCompact_ker_hcA.prod
    ((d.isCompact_txUnitScalars x).prod (d.isCompact_txUnitScalars x))
  have hUo : IsOpen (U : Set (d.CentreDom hx)) := (d.restrictFix x hx).isOpen_ker_hcA.prod
    ((d.isOpen_txUnitScalars x).prod (d.isOpen_txUnitScalars x))
  -- the maximal compact subgroup meets the kernel in the pairs of units
  have hA : d.kerToCentre hx hW hV hW' hV' ⁻¹' U = d.kerUnits hx := by
    ext k
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_kerUnits_iff]
    constructor
    · intro h
      obtain ⟨c, rfl⟩ := d.surjective_kerMk hx k
      have h' := ((d.restrictFix x hx).scalarPair_mem_ker_hcA_iff c.1 c.2).1 h.1
      exact ⟨c, h'.1, h'.2, rfl⟩
    · rintro ⟨c, h₁, h₂, rfl⟩
      refine ⟨((d.restrictFix x hx).scalarPair_mem_ker_hcA_iff c.1 c.2).2 ⟨h₁, h₂⟩,
        (hT _).2 ⟨c.1⁻¹, ?_, rfl⟩, (hT _).2 ⟨c.2⁻¹, ?_, rfl⟩⟩
      · rw [Units.val_inv_eq_inv_val, norm_inv, h₁, inv_one]
      · rw [Units.val_inv_eq_inv_val, norm_inv, h₂, inv_one]
  -- and maps onto the maximal compact subgroup of `A_G(F)`
  have hC : d.centreProd hx hW hV hW' hV' '' U = d.hcA.ker := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · have h := d.isMaxCompact_ker_hcA (U.map (d.centreProd hx hW hV hW' hV'))
        (by rw [Subgroup.coe_map]; exact hUc.image H.isOpenQuotientMap.continuous)
      exact fun a ha => h ha
    · obtain ⟨c₁, c₂, h⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV a.2
      obtain rfl : a = ⟨d.scalarPair c₁ c₂, d.scalarPair_mem_AG c₁ c₂⟩ := Subtype.ext h
      obtain ⟨h₁, h₂⟩ := (d.scalarPair_mem_ker_hcA_iff c₁ c₂).1 ha
      exact ⟨(1, (d.txScalarsMk x c₁, d.txScalarsMk x c₂)),
        ⟨one_mem _, (hT _).2 ⟨c₁, h₁, rfl⟩, (hT _).2 ⟨c₂, h₂, rfl⟩⟩,
        Subtype.ext (d.centProd_one_txScalar hx c₁ c₂)⟩
  refine .of_isCompact_isOpen H U hUc hUo ?_ ?_ ?_
  · rw [hA]; exact d.kerDc_kerUnits hx
  · rw [hUcoe, Measure.prod_prod, Measure.prod_prod, dcA_ker, txDcA_txUnitScalars, one_mul, one_mul]
  · rw [hC]; exact d.dcA_ker

/-- **`gxbMeasure = gxFactorMeasure / d_c a`, with constant `1`**: Weil's formula
`∫_{G_x(F)} f dμ = ∫_{Ḡ_x̄(F)} ∫_{A_G(F)} f(s(y) a) d_c a dy` holds for `μ = gxFactorMeasure` on
`G_x(F)` and the product measure `dy = gxbMeasure` on `Ḡ_x̄(F)`.  Both are quotients of
`dg' ⊗ dt₁ ⊗ dt₂` on `G'_x(F) × T_x(F) × T_x(F)`, and the measures on the kernels are compatible
(`isWeilSES_dcA_kerDc`). -/
theorem isWeilSES_gxbMeasure :
    IsWeilSES (Subgroup.inclusion (d.AG_le_center.trans (Subgroup.center_le_centralizer
        {d.diag x})))
      ((QuotientGroup.mk' d.AG).subgroupMap (Subgroup.centralizer {d.diag x})) d.dcA
      (d.gxFactorMeasure hx hss) (d.gxbMeasure hx hss hW hV hW' hV') := by
  have := (d.restrictFix x hx).isHaarMeasure_dcA
  have := (d.restrictFix x hx).isHaarMeasure_measGmodAG
  have := Measure.prod.instIsHaarMeasure (d.txDcA x) (d.txDcA x)
  have := Measure.prod.instIsHaarMeasure (d.txQuotMeasure x) (d.txQuotMeasure x)
  have := Measure.prod.instIsHaarMeasure (Measure.haar : Measure ↥(d.torusOf x))
    (Measure.haar : Measure ↥(d.torusOf x))
  have hT := TopologicalGroup.IsSES.ofClosedSubgroup _ (d.isClosed_scalarsIn_torusOf x)
  have hQ := ((d.restrictFix x hx).isWeilSES_measGmodAG.prod
    (.ofClosedSubgroup _ (d.restrictFix x hx).isClosed_AG) (hT.prodMap hT)
    ((d.isWeilSES_txQuotMeasure x).prod hT hT (d.isWeilSES_txQuotMeasure x))).map_right
      (d.gxbEquiv hx hss hW hV hW' hV') (ψ' := d.gxbProd hx hss) fun _ => rfl
  exact .stages (d.isSES_centProdCent hx hss) (d.isClosedEmbedding_centreIncl hx)
    (d.isSES_centreProd hx hW hV hW' hV').isOpenQuotientMap.surjective (fun _ => rfl)
    (fun _ => rfl)
    (fun s hs f hf hfc =>
      (d.isGxFactorMeasure_gxFactorMeasure hx hss).integral_eq s hs f hf hfc)
    hQ (d.isWeilSES_dcA_kerDc hx hW hV hW' hV')

/-! ### The quotients `G_x(F)\G(F)` and `Ḡ_x̄(F)\Ḡ(F)` -/

variable (x) in
/-- `G_x(F)` is the preimage of `Ḡ_x̄(F)` in `G(F)` (`comap_mk_GxbSub`), as topological groups. -/
private def centralizerEquivComap : ↥(Subgroup.centralizer {d.diag x}) ≃ₜ*
    ↥((d.GxbSub x).comap (QuotientGroup.mk' d.AG)) :=
  (ContinuousMulEquiv.refl ↥d.G).ofSubgroups _ _
    ((Subgroup.map_id _).trans (d.comap_mk_GxbSub x).symm)

private theorem coe_centralizerEquivComap (z : ↥(Subgroup.centralizer {d.diag x})) :
    (d.centralizerEquivComap x z : ↥d.G) = z := ContinuousMulEquiv.coe_ofSubgroups_apply _ _ z

variable (x) in
/-- **`G_x(F)\G(F) ≃ Ḡ_x̄(F)\Ḡ(F)`**, `[g] ↦ [ḡ]`. -/
def gxCosetHomeomorph : CosetSpace (Subgroup.centralizer {d.diag x}).subtype ≃ₜ
    CosetSpace (d.GxbSub x).subtype :=
  (CosetSpace.mapHomeomorph _ _ (d.centralizerEquivComap x).toMulEquiv
    (ContinuousMulEquiv.refl ↥d.G) d.coe_centralizerEquivComap).trans
      (CosetSpace.quotHomeomorphOfSES (.ofClosedSubgroup d.AG d.isClosed_AG) (d.GxbSub x))

theorem gxCosetHomeomorph_mk (g : ↥d.G) :
    d.gxCosetHomeomorph x (CosetSpace.mk _ g) = CosetSpace.mk _ (QuotientGroup.mk g) := rfl

/-- **Quotient measures on `G_x(F)\G(F)` and `Ḡ_x̄(F)\Ḡ(F)`**: a quotient measure for `dg` and
`gxFactorMeasure` is one for `measGmodAG` and `gxbMeasure`, with constant `1`. -/
theorem isWeilMeasure_GxbSub
    {m : Measure (CosetSpace (Subgroup.centralizer {d.diag x}).subtype)}
    (hm : IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar
      (d.gxFactorMeasure hx hss) m) :
    IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG (d.gxbMeasure hx hss hW hV hW' hV')
      (m.map (d.gxCosetHomeomorph x)) := by
  have := d.isMulRightInvariant_gxFactorMeasure hx hss
  have := isMulRightInvariant_GxbSub hss (d.gxbMeasure hx hss hW hV hW' hV')
  have H := TopologicalGroup.IsSES.ofClosedSubgroup d.AG d.isClosed_AG
  have h := hm.map (ι' := ((d.GxbSub x).comap (QuotientGroup.mk' d.AG)).subtype)
    (d.centralizerEquivComap x) (ContinuousMulEquiv.refl ↥d.G) d.coe_centralizerEquivComap
  rw [show (⇑(ContinuousMulEquiv.refl ↥d.G) : _ → _) = id from rfl, Measure.map_id] at h
  have hS : IsWeilSES (H.comapIncl (d.GxbSub x))
      ((QuotientGroup.mk' d.AG).subgroupComap (d.GxbSub x)) d.dcA
      ((d.gxFactorMeasure hx hss).map (d.centralizerEquivComap x))
      (d.gxbMeasure hx hss hW hV hW' hV') :=
    (d.isWeilSES_gxbMeasure hx hss hW hV hW' hV').map_middle (d.centralizerEquivComap x)
      (fun a => Subtype.ext (by rw [coe_centralizerEquivComap]; rfl)) fun z =>
        Subtype.ext (congrArg QuotientGroup.mk (d.coe_centralizerEquivComap z))
  have h' := isWeilMeasure_map_of_isSES_central H
    (fun k g => (Subgroup.mem_center_iff.1 (d.AG_le_center k.2) g).symm) (d.isClosed_GxbSub x)
    d.isWeilSES_measGmodAG hS h (CosetSpace.quotHomeomorphOfSES H (d.GxbSub x)) fun _ => rfl
  rwa [Measure.map_map (Homeomorph.continuous _).measurable
    (Homeomorph.continuous _).measurable] at h'

/-! ### Conjugation by `Z̃_G(diag x)` -/

/-- Conjugation by `w ∈ Z̃_G(diag x)`, as an automorphism of `G_x(F)`. -/
private def conjCentralizer {w : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x)) :
    ↥(Subgroup.centralizer {d.diag x}) ≃ₜ* ↥(Subgroup.centralizer {d.diag x}) :=
  (d.conjG w).ofSubgroups _ _ (Subgroup.ext fun z => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact d.conj_mem_centralizer_of_mem_centralizerModAG hw hy
    · intro hz
      refine ⟨w⁻¹ * z * w, ?_, ?_⟩
      · simpa using d.conj_mem_centralizer_of_mem_centralizerModAG (inv_mem hw) hz
      · change w * (w⁻¹ * z * w) * w⁻¹ = z
        group)

private theorem coe_conjCentralizer {w : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x))
    (z : ↥(Subgroup.centralizer {d.diag x})) :
    (d.conjCentralizer hw z : ↥d.G) = w * z * w⁻¹ :=
  ContinuousMulEquiv.coe_ofSubgroups_apply _ _ z

/-- **Conjugation by an element of `Z̃_G(diag x)` preserves `gxFactorMeasure`**: `w²` lies in the
unimodular group `G_x(F)`. -/
theorem map_conj_gxFactorMeasure {w : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x))
    (φ : ↥(Subgroup.centralizer {d.diag x}) ≃ₜ* ↥(Subgroup.centralizer {d.diag x}))
    (hφ : ∀ z, (φ z : ↥d.G) = w * z * w⁻¹) :
    (d.gxFactorMeasure hx hss).map φ = d.gxFactorMeasure hx hss := by
  have := d.isMulRightInvariant_gxFactorMeasure hx hss
  have : (d.gxFactorMeasure hx hss).Regular := Measure.Regular.smul (d.gxFactorScale_ne_top hx hss)
  refine map_eq_self_of_conj_of_pow_mem _ φ hφ two_ne_zero ?_
  have h2 : ∀ ζ : rootsOfUnity 2 F, ζ ^ 2 = 1 := fun ζ =>
    Subtype.ext ((mem_rootsOfUnity 2 _).1 ζ.2)
  have h : (⟨w, hw⟩ : ↥(d.centralizerModAG (d.diag x))) ^ 2 ∈ (d.dxSignHom x).ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact Prod.ext (h2 _) (h2 _)
  rw [ker_dxSignHom] at h
  exact h

/-! ### The normalization of `α` -/

/-- Left translation by `w⁻¹`, `w ∈ Z̃_G(diag x)`, does not change the integral over
`G_x(F)\G(F)` of a left `G_x(F)`-invariant function. -/
theorem integral_inv_mul_out_centralizer
    {m : Measure (CosetSpace (Subgroup.centralizer {d.diag x}).subtype)}
    (hm : IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar
      (d.gxFactorMeasure hx hss) m)
    {α : ↥d.G → ℂ} (hαz : ∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g)
    {w : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x)) :
    ∫ q, α (w⁻¹ * CosetSpace.out (Subgroup.centralizer {d.diag x}).subtype q) ∂m =
      ∫ q, α (CosetSpace.out (Subgroup.centralizer {d.diag x}).subtype q) ∂m := by
  have := d.isMulRightInvariant_gxFactorMeasure hx hss
  have hcl : IsClosedEmbedding (Subgroup.centralizer {d.diag x}).subtype :=
    (Set.isClosed_centralizer _).isClosedEmbedding_subtypeVal
  -- conjugation by `w⁻¹` preserves `m`
  have h := hm.map (ι' := (Subgroup.centralizer {d.diag x}).subtype)
    (d.conjCentralizer (inv_mem hw)) (d.conjG w⁻¹) (d.coe_conjCentralizer _)
  rw [d.map_conjG_haar, d.map_conj_gxFactorMeasure hx hss (inv_mem hw) _
    (d.coe_conjCentralizer _)] at h
  have e := hm.unique hcl.continuous hcl h
  -- `α(w⁻¹ g) = K(w⁻¹ g w)` with `K(g) = α(g w⁻¹)`
  have h1 := integral_map_mapHomeomorph (ι := (Subgroup.centralizer {d.diag x}).subtype)
    (ι' := (Subgroup.centralizer {d.diag x}).subtype) (d.conjCentralizer (inv_mem hw)).toMulEquiv
    (d.conjG w⁻¹) (d.coe_conjCentralizer _) m (fun g => α (g * w⁻¹)) fun s g => by
      rw [mul_assoc]; exact hαz _ s.2 _
  rw [← e] at h1
  calc ∫ q, α (w⁻¹ * CosetSpace.out (Subgroup.centralizer {d.diag x}).subtype q) ∂m
      = ∫ q, α (CosetSpace.out (Subgroup.centralizer {d.diag x}).subtype q * w⁻¹) ∂m := by
        rw [h1]
        refine integral_congr_ae (.of_forall fun q => ?_)
        simp only [conjG_apply, inv_inv, mul_inv_cancel_right]
    _ = ∫ q, α (CosetSpace.out (Subgroup.centralizer {d.diag x}).subtype
          (CosetSpace.mulRight _ w⁻¹ q)) ∂m := by
        refine integral_congr_ae (.of_forall fun q => ?_)
        conv_rhs => rw [← CosetSpace.mk_out _ q]
        exact (CosetSpace.apply_out_mk _ (fun s g => hαz _ s.2 g) _).symm
    _ = _ := (hm.measurePreserving_mulRight hcl w⁻¹).integral_comp
        (CosetSpace.mulRight _ w⁻¹).measurableEmbedding
          fun q => α (CosetSpace.out (Subgroup.centralizer {d.diag x}).subtype q)

/-- **`∫ α_w = 1`**: if the left `G_x(F)`-invariant function `α` has integral `1` over `G_x(F)\G(F)`
for `dg` and `gxFactorMeasure`, then for every `w ∈ Z̃_G(diag x)` the function `α(w⁻¹ ·)` has
integral `1` over `Ḡ_x̄(F)\Ḡ(F)` for `measGmodAG` and the product measure `gxbMeasure`
(Beuzart-Plessis, Astérisque 418, (11.6.3), p. 251, where `∫ α = 1`). -/
theorem integral_alpha_eq_one
    {m₂ : Measure (CosetSpace (d.GxbSub x).subtype)}
    (hm₂ : IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG
      (d.gxbMeasure hx hss hW hV hW' hV') m₂)
    {α : ↥d.G → ℂ} (hαz : ∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g)
    (hα1 : ∀ m : Measure (CosetSpace (Subgroup.centralizer {d.diag x}).subtype),
      IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar
        (d.gxFactorMeasure hx hss) m → ∫ q, α (CosetSpace.out _ q) ∂m = 1)
    (w : ↥(d.centralizerModAG (d.diag x))) :
    ∫ q, α ((w : ↥d.G)⁻¹ *
      Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG)) ∂m₂ = 1 := by
  have := d.isMulRightInvariant_gxFactorMeasure hx hss
  have := isMulRightInvariant_GxbSub hss (d.gxbMeasure hx hss hW hV hW' hV')
  have hcl : IsClosedEmbedding (Subgroup.centralizer {d.diag x}).subtype :=
    (Set.isClosed_centralizer _).isClosedEmbedding_subtypeVal
  have hcl' : IsClosedEmbedding (d.GxbSub x).subtype :=
    (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal
  obtain ⟨m, hm, -⟩ := weil_quotient_radon _ hcl.continuous hcl
    (Measure.haar : Measure ↥d.G) (d.gxFactorMeasure hx hss)
  obtain rfl := hm₂.unique hcl'.continuous hcl' (d.isWeilMeasure_GxbSub hx hss hW hV hW' hV' hm)
  rw [(d.gxCosetHomeomorph x).measurableEmbedding.integral_map]
  refine Eq.trans ?_ ((d.integral_inv_mul_out_centralizer hx hss hm hαz w.2).trans (hα1 m hm))
  refine integral_congr_ae (.of_forall fun q => ?_)
  -- both sides are the value at a representative of a function on `G_x(F)\G(F)`
  have hinv : ∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g,
      α ((w : ↥d.G)⁻¹ * (z * g)) = α ((w : ↥d.G)⁻¹ * g) := fun z hz g => by
    have h := d.conj_mem_centralizer_of_mem_centralizerModAG (inv_mem w.2) hz
    rw [← hαz _ h ((w : ↥d.G)⁻¹ * g)]
    congr 1
    group
  have hout : ∀ g : ↥d.G, α ((w : ↥d.G)⁻¹ * Quotient.out (QuotientGroup.mk g : d.GmodAG)) =
      α ((w : ↥d.G)⁻¹ * g) := fun g => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul d.AG g
    have hc := Subgroup.mem_center_iff.1 (d.AG_le_center a.2) g
    change α (_ * Quotient.out (QuotientGroup.mk g : ↥d.G ⧸ d.AG)) = _
    rw [ha, hc]
    exact hinv _ (Subgroup.center_le_centralizer _ (d.AG_le_center a.2)) g
  induction q using CosetSpace.ind with | h g =>
  beta_reduce
  rw [gxCosetHomeomorph_mk, CosetSpace.apply_out_mk (d.GxbSub x).subtype
      (Φ := fun u : d.GmodAG => α ((w : ↥d.G)⁻¹ * Quotient.out u)) ?_ (QuotientGroup.mk g), hout,
    CosetSpace.apply_out_mk (Subgroup.centralizer {d.diag x}).subtype
      (Φ := fun g => α ((w : ↥d.G)⁻¹ * g)) (fun s g => hinv _ s.2 g) g]
  rintro ⟨_, z, hz, rfl⟩ u
  induction u using QuotientGroup.induction_on with | H u =>
  exact (hout (z * u)).trans ((hinv z hz u).trans (hout u).symm)

end GGPData

end GSpinGGP
