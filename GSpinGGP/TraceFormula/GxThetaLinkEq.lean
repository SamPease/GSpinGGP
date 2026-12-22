/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaLinkMeasure
import GSpinGGP.TraceFormula.GoodNhdNonEll

/-!
# Equality of `θ^{G_x}_φ` (`thetaGxBP`) and `gxThetaRead` at regular read points

For semisimple `x ∈ GSpin(W)(F)` with `W'_x` nondegenerate, `W` and `V` not hyperbolic planes,
and `diag x ∈ closure G_ell,reg(F)`, let `y = centProd (g', s₁, s₂)` be a regular read point
(`g' ∈ G'_{x,reg}(F)`, `s₁, s₂ ∈ txEllRegSet x`, `y ∈ G_reg(F)`).  For every `φ : G(F) → ℂ` with
compact support in `G(F)` whose restriction to `G_x(F)` is locally constant, there exist a
presentation `L` of `M(y)` (`L.IsMx y`) and an admissible compact subgroup `K_x`
(`K_x.IsSpecialVia hx`) such that, for `μ = d.gxFactorMeasure hx hxss`,

`L.thetaGxBP K_x (d.gxFactorMeasure hx hxss) φ y = d.gxThetaRead hx φ y`

(`thetaGxBP_eq_gxThetaRead`).  The proof takes `L = extendFix L'` (`isMx_extendFix_thetaPres`) and
`K_x = gxIwasawaKOfFix K'` (`isSpecialVia_gxIwasawaKOfFix_thetaPres`) for the special presentation
`(L', K')` used by `thetaF` for `G'_x` at `g'` (`thetaPres`); the statement records only `IsMx`
and `IsSpecialVia` (for `φ` not strongly cuspidal the left side may depend on `K_x`).

This file binds `[NontriviallyNormedField F] [PAdicField F]` to match the `extendFix` and
`gxIwasawaKOfFix` sections of `TraceFormula/GxThetaLink.lean` and avoid cross-binder typeclass
overhead.

The proof combines:
* weight and sign comparison (`vMGx_gxIwasawaKOfFix_centProd`, `finrank_aMG_extendFix`,
  `TraceFormula/GxThetaLink.lean`), which also yields continuity of `v^{G_x}_{M ∩ G_x}` on
  `G_x(F)` (`continuous_vMGx_gxIwasawaKOfFix`);
* orbital quotient measure comparison with constant `1` (`gxOrbQuot_gxFactorMeasure_eq`,
  `TraceFormula/GxThetaLinkMeasure.lean`);
* properness of `T_x/F^× → Z_{T_x}(s)\T_x` for `s ∈ txEllRegSet x`
  (`exists_isCompact_preimage_txQuotToCentQuot`, from `exists_isCompact_of_mem_txEllRegSet`),
  which together with `centProdOrbHomeomorph` gives properness of `centProdOrbMap`
  (`exists_isCompact_preimage_centProdOrbMap`), so a compact-orbit bound on `y` makes the
  pulled-back triple integrand on `G'_{g'}\G'_x × (T_x/F^× × T_x/F^×)` continuous and compactly
  supported;
* Fubini's theorem (`MeasureTheory.integral_prod`), `thetaFBP_eq_integral`, and
  `gxThetaRead_centProd`.

The compact-orbit hypothesis is factored out explicitly in
`thetaGxBP_eq_gxThetaRead_of_compact_orbit` (which is `sorry`-free); `thetaGxBP_eq_gxThetaRead`
discharges it via `exists_isCompact_conj_mem` (`TraceFormula/WeightedOrbital.lean`).
-/

noncomputable section

open MeasureTheory Topology Module
open scoped Pointwise

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Helpers

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **Continuity of `v^{G_x}_{M ∩ G_x}` on `G_x(F)`** for `L = extendFix L'` and
`K_x = gxIwasawaKOfFix K'` (`K'` a `GoodK` of `G'_x`): `centProdCent` is an open quotient map and
its composition with `L.vMGx K_x` is `(h, t) ↦ L'.vM K' h` (`vMGx_gxIwasawaKOfFix_centProd`,
`ReducedLeviDatum.continuous_vM`). -/
theorem continuous_vMGx_gxIwasawaKOfFix (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype)}
    (K' : (d.restrictFix x hx).GoodK L'.toFlagLeviDatum)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) =>
      (d.extendFix hx L'.toFlagLeviDatum rW rV).vMGx
        (gxIwasawaKOfFix (rW := rW) (rV := rV) K'.toIwasawaK hxss) z := by
  refine (d.isSES_centProdCent hx hxss).isOpenQuotientMap.continuous_comp_iff.1 ?_
  have hcomp :
      (fun z : ↥(Subgroup.centralizer {d.diag x}) =>
        (d.extendFix hx L'.toFlagLeviDatum rW rV).vMGx
          (gxIwasawaKOfFix (rW := rW) (rV := rV) K'.toIwasawaK hxss) z) ∘
        d.centProdCent hx hxss =
      fun p : d.CentProdDom hx => L'.vM K' p.1 := by
    funext ⟨h, t⟩
    exact vMGx_gxIwasawaKOfFix_centProd (rW := rW) (rV := rV) hW hV hW' hV'
      K'.toIwasawaK hxss h t
  rw [hcomp]
  exact (L'.continuous_vM K').comp _root_.continuous_fst

/-- **Properness of `T_x/F^× → Z_{T_x}(s)\T_x`** for `s ∈ txEllRegSet x`: the preimage of every
compact set is contained in a compact set (`CosetSpace.exists_isCompact_image_superset`,
`exists_isCompact_of_mem_txEllRegSet`). -/
theorem exists_isCompact_preimage_txQuotToCentQuot {s : ↥(d.torusOf x)}
    (hs : s ∈ d.txEllRegSet x)
    {K : Set (CosetSpace (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype)}
    (hK : IsCompact K) :
    ∃ L : Set (d.TorusQuot (d.torusOf x)), IsCompact L ∧
      d.txQuotToCentQuot x s ⁻¹' K ⊆ L := by
  obtain ⟨L', hL'c, hKL'⟩ :=
    CosetSpace.exists_isCompact_image_superset
      (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype hK
  obtain ⟨D, hDc, hDcov⟩ := exists_isCompact_of_mem_txEllRegSet hs
  refine ⟨QuotientGroup.mk '' (D * L'),
    (hDc.mul hL'c).image QuotientGroup.continuous_mk, fun q hq => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H t =>
    have hmk : CosetSpace.mk (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype t ∈ K := hq
    obtain ⟨l, hlL', htl⟩ := hKL' hmk
    obtain ⟨z, hz⟩ := (CosetSpace.rel_iff _ _ _).1 ((CosetSpace.mk_eq_mk_iff _ _ _).1 htl)
    obtain ⟨k, hkD, c, hkc⟩ := hDcov z.val (Subgroup.mem_centralizer_singleton_iff.1 z.property)
    have hzc : z.val = k * d.txScalar x c := Subtype.ext hkc
    have hkl : QuotientGroup.mk (s := d.scalarsIn (d.torusOf x)) (k * l) =
        QuotientGroup.mk (s := d.scalarsIn (d.torusOf x)) t := by
      refine Quotient.sound ?_
      change QuotientGroup.leftRel (d.scalarsIn (d.torusOf x)) (k * l) t
      rw [QuotientGroup.leftRel_apply]
      have hcomm : d.txScalar x c * l = l * d.txScalar x c :=
        Subtype.ext (by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_txScalar]
          exact (scalarGSpin_commute d.QW c (l : ↥(GSpin d.QW))).eq)
      have ht_eq : t = (k * l) * d.txScalar x c := by
        change t = (z : ↥(d.torusOf x)) * l at hz
        rw [hz, hzc, mul_assoc, hcomm, ← mul_assoc]
      have hinv : (k * l)⁻¹ * t = d.txScalar x c := by rw [ht_eq, inv_mul_cancel_left]
      rw [hinv]
      exact Subgroup.mem_subgroupOf.2 ⟨c, rfl⟩
    exact ⟨k * l, Set.mul_mem_mul hkD hlL', hkl⟩

/-- Pure topology helper: pulling a compact set back along a map factoring as a homeomorphism
composed with `id × (f₁ × f₂)`, when `f₁` and `f₂` pull compact sets into compact sets. -/
private theorem exists_isCompact_preimage_prod_factor
    {X Y₁ Y₂ Z₁ Z₂ W : Type*} [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] [TopologicalSpace W]
    {f₁ : Y₁ → Z₁} {f₂ : Y₂ → Z₂} (e : X × (Z₁ × Z₂) ≃ₜ W)
    {π : X × (Y₁ × Y₂) → W} (hcomp : (e : _ → _) ∘ Prod.map id (Prod.map f₁ f₂) = π)
    (hf₁ : ∀ K : Set Z₁, IsCompact K → ∃ L : Set Y₁, IsCompact L ∧ f₁ ⁻¹' K ⊆ L)
    (hf₂ : ∀ K : Set Z₂, IsCompact K → ∃ L : Set Y₂, IsCompact L ∧ f₂ ⁻¹' K ⊆ L)
    {K : Set W} (hK : IsCompact K) :
    ∃ (KX : Set X) (L₁ : Set Y₁) (L₂ : Set Y₂),
      IsCompact KX ∧ IsCompact L₁ ∧ IsCompact L₂ ∧ π ⁻¹' K ⊆ KX ×ˢ (L₁ ×ˢ L₂) := by
  let Kmid := e ⁻¹' K
  have hKmid : IsCompact Kmid := e.isCompact_preimage.2 hK
  obtain ⟨L₁, hL₁, hsub₁⟩ := hf₁ _ (hKmid.image (_root_.continuous_fst.comp _root_.continuous_snd))
  obtain ⟨L₂, hL₂, hsub₂⟩ := hf₂ _ (hKmid.image (_root_.continuous_snd.comp _root_.continuous_snd))
  refine ⟨Prod.fst '' Kmid, L₁, L₂, hKmid.image _root_.continuous_fst, hL₁, hL₂, ?_⟩
  rintro ⟨q', q₁, q₂⟩ hmem
  have hmem_mid : (q', (f₁ q₁, f₂ q₂)) ∈ Kmid := by
    have heq : e (q', (f₁ q₁, f₂ q₂)) = π (q', (q₁, q₂)) := congrFun hcomp (q', (q₁, q₂))
    change e (q', (f₁ q₁, f₂ q₂)) ∈ K
    rw [heq]
    exact hmem
  exact ⟨⟨_, hmem_mid, rfl⟩, hsub₁ ⟨_, hmem_mid, rfl⟩, hsub₂ ⟨_, hmem_mid, rfl⟩⟩

/-- **Properness of `centProdOrbMap`** at a regular read point: the preimage of any compact set
`Korb ⊆ G_y\G_x` lies in a compact product `K' × (L₁ × L₂)` (`centProdOrbHomeomorph`,
`exists_isCompact_preimage_txQuotToCentQuot`). -/
theorem exists_isCompact_preimage_centProdOrbMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    {Korb : Set (CosetSpace (centGIncl hGyGx))} (hKorb : IsCompact Korb) :
    ∃ (K' : Set ((d.restrictFix x hx).CentQuot g'))
      (L₁ L₂ : Set (d.TorusQuot (d.torusOf x))),
      IsCompact K' ∧ IsCompact L₁ ∧ IsCompact L₂ ∧
        d.centProdOrbMap hx hxss hGyGx ⁻¹' Korb ⊆ K' ×ˢ (L₁ ×ˢ L₂) :=
  exists_isCompact_preimage_prod_factor
    (centProdOrbHomeomorph hxss hyreg hGyGx)
    (centProdOrbHomeomorph_comp_eq hxss hyreg hGyGx)
    (fun _ hK => exists_isCompact_preimage_txQuotToCentQuot hs₁ hK)
    (fun _ hK => exists_isCompact_preimage_txQuotToCentQuot hs₂ hK) hKorb

/-- Helper: evaluation, continuity, and compact support of the `G_y\G_x` integrand
`q ↦ φ((out q)⁻¹ y (out q)) v^{G_x}_{M_x}(out q)` for an abstract `L : d.ReducedLeviDatum`. -/
private theorem gxIntegrand_props {L : d.ReducedLeviDatum} (Kx : d.GxIwasawaK x L.M)
    {φ : ↥d.G → ℂ} (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    {y : ↥d.G} (hyGx : y ∈ Subgroup.centralizer {d.diag x})
    (hGyGx : d.centG y ≤ Subgroup.centralizer {d.diag x}) (hGyM : d.centG y ≤ L.M)
    (hv_cont : Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => L.vMGx Kx z)
    (hcomp : ∃ C' : Set ↥d.G, IsCompact C' ∧
      ∀ g : ↥d.G, g⁻¹ * y * g ∈ tsupport φ →
        ∃ c ∈ d.centG y, ∃ c' ∈ C', g = c * c') :
    let Fq : CosetSpace (centGIncl hGyGx) → ℂ := fun q =>
      φ (((CosetSpace.out (centGIncl hGyGx) q : ↥(Subgroup.centralizer {d.diag x})) : ↥d.G)⁻¹ *
          y * (CosetSpace.out (centGIncl hGyGx) q : ↥(Subgroup.centralizer {d.diag x}))) *
        (L.vMGx Kx (CosetSpace.out (centGIncl hGyGx) q : ↥(Subgroup.centralizer {d.diag x})) : ℂ)
    (∀ z : ↥(Subgroup.centralizer {d.diag x}),
      Fq (CosetSpace.mk (centGIncl hGyGx) z) =
        φ ((z : ↥d.G)⁻¹ * y * (z : ↥d.G)) * (L.vMGx Kx z : ℂ)) ∧
    Continuous Fq ∧
    ∃ Korb : Set (CosetSpace (centGIncl hGyGx)), IsCompact Korb ∧
      ∀ q, q ∉ Korb → Fq q = 0 := by
  intro Fq
  have hFq_mk : ∀ z : ↥(Subgroup.centralizer {d.diag x}),
      Fq (CosetSpace.mk (centGIncl hGyGx) z) =
        φ ((z : ↥d.G)⁻¹ * y * (z : ↥d.G)) * (L.vMGx Kx z : ℂ) := fun z => by
    obtain ⟨c, hc⟩ := CosetSpace.exists_out_mk (centGIncl hGyGx) z
    let z₀ : ↥(Subgroup.centralizer {d.diag x}) :=
      CosetSpace.out (centGIncl hGyGx) (CosetSpace.mk (centGIncl hGyGx) z)
    have hzeq : (z : ↥d.G) = (c : ↥d.G) * (z₀ : ↥d.G) := congrArg Subtype.val hc
    change φ ((z₀ : ↥d.G)⁻¹ * y * (z₀ : ↥d.G)) * (L.vMGx Kx z₀ : ℂ) = _
    rw [hzeq, d.conj_mul_of_mem_centG y c.property z₀,
      L.vMGx_mul_left Kx (hGyM c.property) z₀.property]
  have hFq_cont : Continuous Fq := by
    refine CosetSpace.continuous_of_comp_mk (centGIncl hGyGx) ?_
    have hcomp_eq : Fq ∘ CosetSpace.mk (centGIncl hGyGx) =
        fun z : ↥(Subgroup.centralizer {d.diag x}) =>
          φ (((z⁻¹ * ⟨y, hyGx⟩ * z : ↥(Subgroup.centralizer {d.diag x})) : ↥d.G)) *
            (L.vMGx Kx z : ℂ) := by
      funext z; exact hFq_mk z
    rw [hcomp_eq]
    have hconj : Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) =>
        z⁻¹ * ⟨y, hyGx⟩ * z := (continuous_inv.mul continuous_const).mul continuous_id
    exact (hφlc.continuous.comp hconj).mul (Complex.continuous_ofReal.comp hv_cont)
  obtain ⟨C', hC', hsub⟩ := hcomp
  let Cgx : Set ↥(Subgroup.centralizer {d.diag x}) := Subtype.val ⁻¹' C'
  have hCgx : IsCompact Cgx :=
    (Set.isClosed_centralizer {d.diag x}).isClosedEmbedding_subtypeVal.isCompact_preimage hC'
  refine ⟨hFq_mk, hFq_cont, CosetSpace.mk (centGIncl hGyGx) '' Cgx,
    hCgx.image (CosetSpace.continuous_mk _), fun q hq => ?_⟩
  by_contra hne
  have hφne : φ (((CosetSpace.out (centGIncl hGyGx) q : ↥(Subgroup.centralizer {d.diag x})) :
      ↥d.G)⁻¹ * y *
      (CosetSpace.out (centGIncl hGyGx) q : ↥(Subgroup.centralizer {d.diag x}))) ≠ 0 :=
    left_ne_zero_of_mul hne
  obtain ⟨c, hc, c', hc'C, hce⟩ := hsub _ (subset_tsupport φ hφne)
  have hc'Gx : c' ∈ Subgroup.centralizer {d.diag x} := by
    have : c' = c⁻¹ * (CosetSpace.out (centGIncl hGyGx) q :
        ↥(Subgroup.centralizer {d.diag x})) := by
      rw [hce, inv_mul_cancel_left]
    rw [this]
    exact (Subgroup.centralizer {d.diag x}).mul_mem
      ((Subgroup.centralizer {d.diag x}).inv_mem (hGyGx hc))
      (CosetSpace.out (centGIncl hGyGx) q).property
  refine hq ⟨⟨c', hc'Gx⟩, hc'C, ?_⟩
  rw [← CosetSpace.mk_out (centGIncl hGyGx) q, CosetSpace.mk_eq_mk_iff, CosetSpace.rel_iff]
  exact ⟨⟨c, hc⟩, Subtype.ext hce⟩

/-- Helper: Fubini reduction of the `G_y\G_x` integral to `d'.weightedIntegrand` given the
quotient-measure identity, weight identity, and a compact box containing the pulled-back support. -/
private theorem integral_gxOrbQuot_eq_weightedIntegrand
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (K' : (d.restrictFix x hx).GoodK L'.toFlagLeviDatum) (Kx : d.GxIwasawaK x L.M)
    {φ : ↥d.G → ℂ} {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)}
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    (hv_eq : ∀ (h : ↥(d.restrictFix x hx).G) (t : ↥(d.torusOf x) × ↥(d.torusOf x)),
      L.vMGx Kx (d.centProd hx (h, t)) = L'.vM K'.toIwasawaK h)
    (hmeas : gxOrbQuot (d.gxFactorMeasure hx hxss) hGyGx
        (L.dcMeasure (d.centProd hx (g', (s₁, s₂)))) =
      (((d.restrictFix x hx).orbQuotMeasure g' (L'.dcMeasure g')).prod
        ((d.txQuotMeasure x).prod (d.txQuotMeasure x))).map
          (d.centProdOrbMap hx hxss hGyGx))
    {Fq : CosetSpace (centGIncl hGyGx) → ℂ}
    (hFq_mk : ∀ z : ↥(Subgroup.centralizer {d.diag x}),
      Fq (CosetSpace.mk (centGIncl hGyGx) z) =
        φ ((z : ↥d.G)⁻¹ * d.centProd hx (g', (s₁, s₂)) * (z : ↥d.G)) * (L.vMGx Kx z : ℂ))
    (hFq_cont : Continuous Fq)
    {K'_set : Set ((d.restrictFix x hx).CentQuot g')} (hK'_set : IsCompact K'_set)
    {L₁ L₂ : Set (d.TorusQuot (d.torusOf x))} (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂)
    (hG_supp : ∀ p, p ∉ K'_set ×ˢ (L₁ ×ˢ L₂) → Fq (d.centProdOrbMap hx hxss hGyGx p) = 0) :
    ∫ q, Fq q ∂gxOrbQuot (d.gxFactorMeasure hx hxss) hGyGx
        (L.dcMeasure (d.centProd hx (g', (s₁, s₂)))) =
      ∫ q', (d.restrictFix x hx).weightedIntegrand L' K'.toIwasawaK g'
        (d.txPartialOrbital hx φ s₁ s₂) (CosetSpace.out _ q')
        ∂(d.restrictFix x hx).orbQuotMeasure g' (L'.dcMeasure g') := by
  let d' := d.restrictFix x hx
  let y := d.centProd hx (g', (s₁, s₂))
  let m' : Measure (d'.CentQuot g') := d'.orbQuotMeasure g' (L'.dcMeasure g')
  let mT : Measure (d.TorusQuot (d.torusOf x)) := d.txQuotMeasure x
  let μProd := m'.prod (mT.prod mT)
  let G : (d'.CentQuot g' × (d.TorusQuot (d.torusOf x) × d.TorusQuot (d.torusOf x))) → ℂ :=
    Fq ∘ d.centProdOrbMap hx hxss hGyGx
  have hG_cont : Continuous G := hFq_cont.comp (continuous_centProdOrbMap hxss hGyGx)
  -- Finiteness instances for `integral_prod`.
  have : MeasurableMul ↥(d'.centG g') :=
    ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have hdc' : L'.IsDcMeasure g' (L'.dcMeasure g') :=
    ReducedLeviDatum.isDcMeasure_dcMeasure hL'.exists_isDcMeasure
  have : (L'.dcMeasure g').IsHaarMeasure := hdc'.1
  have : (L'.dcMeasure g').IsMulRightInvariant :=
    isMulRightInvariant_of_mem_regularSet hL'.regular _
  have : LocallyCompactSpace (d'.CentQuot g') :=
    (CosetSpace.isOpenQuotientMap_mk _).locallyCompactSpace
  have : SecondCountableTopology (d'.CentQuot g') :=
    (CosetSpace.isOpenQuotientMap_mk _).secondCountableTopology
  have : IsClosed ((d'.centG g').subtype.range : Set ↥d'.G) := d'.isClosed_range_centG g'
  have : T2Space (d'.CentQuot g') := inferInstance
  have : IsFiniteMeasureOnCompacts m' :=
    d'.isFiniteMeasureOnCompacts_orbQuotMeasure (L'.dcMeasure g')
  have : SigmaFinite m' := inferInstance
  have : LocallyCompactSpace (d.TorusQuot (d.torusOf x)) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := d.scalarsIn (d.torusOf x))).locallyCompactSpace
  have : SecondCountableTopology (d.TorusQuot (d.torusOf x)) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := d.scalarsIn (d.torusOf x))).secondCountableTopology
  have : IsClosed (d.scalarsIn (d.torusOf x) : Set ↥(d.torusOf x)) :=
    d.isClosed_scalarsIn_torusOf x
  have : T2Space (d.TorusQuot (d.torusOf x)) := inferInstance
  have : SigmaFinite mT := inferInstance
  have : IsFiniteMeasureOnCompacts (mT.prod mT) := inferInstance
  have : IsFiniteMeasureOnCompacts μProd := inferInstance
  have hG_int : Integrable G μProd :=
    hG_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hK'_set.prod (hL₁.prod hL₂)) hG_supp)
  have hG_slice_int : ∀ q' : d'.CentQuot g', Integrable (fun q12 => G (q', q12)) (mT.prod mT) :=
    fun q' => (hG_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hL₁.prod hL₂) fun q12 hq12 =>
        hG_supp (q', q12) fun h => hq12 h.2)
  -- Evaluate the inner `T_x/F^× × T_x/F^×` integral at each `q'`.
  have hinner : ∀ q' : d'.CentQuot g',
      ∫ q12, G (q', q12) ∂(mT.prod mT) =
        d'.weightedIntegrand L' K'.toIwasawaK g' (d.txPartialOrbital hx φ s₁ s₂)
          (CosetSpace.out _ q') := fun q' => by
    let h : ↥d'.G := CosetSpace.out (d'.centG g').subtype q'
    have hG_pt : ∀ (t₁ t₂ : ↥(d.torusOf x)),
        G (q', (QuotientGroup.mk t₁, QuotientGroup.mk t₂)) =
          φ (d.centProd hx (h⁻¹ * g' * h, (t₁⁻¹ * s₁ * t₁, t₂⁻¹ * s₂ * t₂))) *
            (L'.vM K'.toIwasawaK h : ℂ) := fun t₁ t₂ => by
      change Fq (d.centProdOrbMap hx hxss hGyGx
          (q', (QuotientGroup.mk t₁, QuotientGroup.mk t₂))) = _
      conv_lhs => rw [← CosetSpace.mk_out (d'.centG g').subtype q']
      rw [centProdOrbMap_mk, hFq_mk, coe_centProdCent]
      have hconj : (d.centProd hx (h, (t₁, t₂)))⁻¹ * y * d.centProd hx (h, (t₁, t₂)) =
          d.centProd hx (h⁻¹ * g' * h, (t₁⁻¹ * s₁ * t₁, t₂⁻¹ * s₂ * t₂)) := by
        change (d.centProd hx (h, (t₁, t₂)))⁻¹ * d.centProd hx (g', (s₁, s₂)) *
            d.centProd hx (h, (t₁, t₂)) = _
        rw [← map_inv, ← map_mul, ← map_mul]
        rfl
      rw [hconj, hv_eq h (t₁, t₂)]
    rw [integral_prod (fun q12 => G (q', q12)) (hG_slice_int q')]
    have hq1 : ∀ q₁ : d.TorusQuot (d.torusOf x),
        ∫ q₂, G (q', (q₁, q₂)) ∂mT =
          d.txOrbitFn x (fun a => ∫ q₂, d.txOrbitFn x
            (fun b => φ (d.centProd hx (h⁻¹ * g' * h, (a, b)))) s₂ q₂ ∂mT) s₁ q₁ *
            (L'.vM K'.toIwasawaK h : ℂ) := fun q₁ => by
      induction q₁ using QuotientGroup.induction_on with
      | H t₁ =>
        have hq2 : ∀ q₂ : d.TorusQuot (d.torusOf x),
            G (q', (QuotientGroup.mk t₁, q₂)) =
              d.txOrbitFn x (fun b => φ (d.centProd hx (h⁻¹ * g' * h, (t₁⁻¹ * s₁ * t₁, b)))) s₂ q₂ *
                (L'.vM K'.toIwasawaK h : ℂ) := fun q₂ => by
          induction q₂ using QuotientGroup.induction_on with
          | H t₂ =>
            rw [txOrbitFn_mk]
            exact hG_pt t₁ t₂
        simp_rw [hq2, integral_mul_const]
        rw [txOrbitFn_mk]
    simp_rw [hq1, integral_mul_const]
    rfl
  rw [hmeas, MeasureTheory.integral_map (continuous_centProdOrbMap hxss hGyGx).aemeasurable
      hFq_cont.aestronglyMeasurable]
  change ∫ p, G p ∂μProd = _
  rw [MeasureTheory.integral_prod G hG_int]
  simp_rw [hinner]
  rfl

end Helpers

section MainEquality

/-- **`θ^{G_x}_φ`, computed with a suitable presentation `L` of `M(y)` and a suitable admissible
`K_x`, equals `gxThetaRead φ`**, for `μ = gxFactorMeasure` and a regular read point
`y = centProd (g', s₁, s₂)`, given a compact-orbit bound `hcomp` (the proof takes
`L = extendFix L'`, `K_x = gxIwasawaKOfFix K'` for `(L', K') = thetaPres (G'_{g'})`; the statement
records only `IsMx` and `IsSpecialVia`; for `φ` not strongly cuspidal the left side may depend on
`K_x`).  This theorem is `sorry`-free; `thetaGxBP_eq_gxThetaRead` discharges `hcomp` via
`exists_isCompact_conj_mem`. -/
theorem thetaGxBP_eq_gxThetaRead_of_compact_orbit (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {φ : ↥d.G → ℂ}
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    {g' : ↥(d.restrictFix x hx).G}
    (hg' : g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie)
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hcomp : ∃ C' : Set ↥d.G, IsCompact C' ∧
      ∀ g : ↥d.G, g⁻¹ * d.centProd hx (g', (s₁, s₂)) * g ∈ tsupport φ →
        ∃ c ∈ d.centG (d.centProd hx (g', (s₁, s₂))), ∃ c' ∈ C', g = c * c') :
    ∃ (L : d.ReducedLeviDatum) (Kx : d.GxIwasawaK x L.M),
      L.IsMx (d.centProd hx (g', (s₁, s₂))) ∧ Kx.IsSpecialVia hx ∧
      L.thetaGxBP Kx (d.gxFactorMeasure hx hxss) φ (d.centProd hx (g', (s₁, s₂))) =
        d.gxThetaRead hx φ (d.centProd hx (g', (s₁, s₂))) := by
  let d' := d.restrictFix x hx
  let y := d.centProd hx (g', (s₁, s₂))
  have hW' : ¬ IsHypPlane d'.QW :=
    not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet d hW hxss hx hell
  have hV' : ¬ IsHypPlane d'.QV :=
    not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet d hV hxss hx hell
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1
    (GGPData.thetaPres_isSome (GGPData.hasThetaPres_centG hg'))
  let L' : d'.ReducedLeviDatum := p.1
  let K' : d'.GoodK L'.toFlagLeviDatum := p.2
  have hL' : L'.IsMx g' := (GGPData.thetaPres_spec hp).2 g' hg' rfl
  have rW := d.not_isHypPlane_extBW hx L' hxss ⟨s₁, hs₁⟩
  have rV := d.not_isHypPlane_extBV hx L' hxss ⟨s₁, hs₁⟩
  let L : d.ReducedLeviDatum := d.extendFix hx L'.toFlagLeviDatum rW rV
  let Kx : d.GxIwasawaK x L.M := gxIwasawaKOfFix (rW := rW) (rV := rV) K'.toIwasawaK hxss
  have hL : L.IsMx y := isMx_extendFix_thetaPres hx hxss hg' hp hs₁ hs₂ hyreg
  have hKx : Kx.IsSpecialVia hx := isSpecialVia_gxIwasawaKOfFix_thetaPres hx hp hxss
  refine ⟨L, Kx, hL, hKx, ?_⟩
  have hyGx : y ∈ Subgroup.centralizer {d.diag x} :=
    (d.centProdCent hx hxss (g', (s₁, s₂))).property
  have hGyGx : d.centG y ≤ Subgroup.centralizer {d.diag x} := centG_le_centG_of_mem hyreg hyGx
  obtain ⟨hFq_mk, hFq_cont, Korb, hKorb, hFq_supp⟩ := gxIntegrand_props Kx hφlc hyGx hGyGx
    hL.centG_le (continuous_vMGx_gxIwasawaKOfFix (rW := rW) (rV := rV) hW hV hW' hV' K' hxss) hcomp
  obtain ⟨K'_set, L₁, L₂, hK'_set, hL₁, hL₂, hpre⟩ :=
    exists_isCompact_preimage_centProdOrbMap hxss hs₁ hs₂ hyreg hGyGx hKorb
  have hG_supp : ∀ p, p ∉ K'_set ×ˢ (L₁ ×ˢ L₂) →
      (fun q => φ (((CosetSpace.out (centGIncl hGyGx) q :
            ↥(Subgroup.centralizer {d.diag x})) : ↥d.G)⁻¹ * y *
          (CosetSpace.out (centGIncl hGyGx) q : ↥(Subgroup.centralizer {d.diag x}))) *
        (L.vMGx Kx (CosetSpace.out (centGIncl hGyGx) q :
          ↥(Subgroup.centralizer {d.diag x})) : ℂ))
        (d.centProdOrbMap hx hxss hGyGx p) = 0 := fun p hp =>
    hFq_supp _ fun hmem => hp (hpre hmem)
  have hint := integral_gxOrbQuot_eq_weightedIntegrand hxss K' Kx hL' hGyGx
    (fun h t => vMGx_gxIwasawaKOfFix_centProd (rW := rW) (rV := rV) hW hV hW' hV'
      K'.toIwasawaK hxss h t)
    (gxOrbQuot_gxFactorMeasure_eq (rW := rW) (rV := rV) hxss hL' hs₁ hs₂ hyreg hGyGx)
    hFq_mk hFq_cont hK'_set hL₁ hL₂ hG_supp
  have hread : d.IsReadPoint hx y := ⟨(g', (s₁, s₂)), rfl, hg', hs₁, hs₂⟩
  rw [ReducedLeviDatum.thetaGxBP, dite_eq_left_of_eq_true (eq_true hGyGx), hint,
    finrank_aMG_extendFix (rW := rW) (rV := rV) hW hV hW' hV',
    ← L'.thetaFBP_eq_integral K'.toIwasawaK _ g',
    ← thetaF_of_thetaPres hg' hp,
    ← d.gxThetaRead_centProd φ (g', (s₁, s₂)) hread]

/-- **`θ^{G_x}_φ`, computed with a suitable presentation `L` of `M(y)` and a suitable admissible
`K_x`, equals `gxThetaRead φ`**: for `x ∈ GSpin(W)(F)` semisimple with `W'_x` nondegenerate, `W`
and `V` not hyperbolic planes, `diag x ∈ closure G_ell,reg(F)`, `φ : G(F) → ℂ` compactly supported
on `G(F)` and locally constant on `G_x(F)`, and a read point `y ∈ G_reg(F)`, there exist
`L : d.ReducedLeviDatum` with `L.IsMx y` and `Kx : d.GxIwasawaK x L.M` with `Kx.IsSpecialVia hx`
such that, for `μ = d.gxFactorMeasure hx hxss`,
`L.thetaGxBP Kx (d.gxFactorMeasure hx hxss) φ y = d.gxThetaRead hx φ y` (the proof takes
`L = extendFix L'`, `K_x = gxIwasawaKOfFix K'`; the statement records only `IsMx` and
`IsSpecialVia`; for `φ` not strongly cuspidal the left side may depend on `K_x`). -/
theorem thetaGxBP_eq_gxThetaRead (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {φ : ↥d.G → ℂ} (hφc : HasCompactSupport φ)
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    {y : ↥d.G} (hyreg : y ∈ regularSet d.G d.lie) (hy : d.IsReadPoint hx y) :
    ∃ (L : d.ReducedLeviDatum) (Kx : d.GxIwasawaK x L.M), L.IsMx y ∧ Kx.IsSpecialVia hx ∧
      L.thetaGxBP Kx (d.gxFactorMeasure hx hxss) φ y = d.gxThetaRead hx φ y := by
  obtain ⟨⟨g', s₁, s₂⟩, rfl, hg', hs₁, hs₂⟩ := hy
  exact thetaGxBP_eq_gxThetaRead_of_compact_orbit d hx hW hV hxss hell hφlc hg' hs₁ hs₂ hyreg
    (exists_isCompact_conj_mem hyreg.1 hφc)

end MainEquality

end GGPData

end GSpinGGP
