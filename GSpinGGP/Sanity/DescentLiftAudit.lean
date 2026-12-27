/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.GxLift
import GSpinGGP.TraceFormula.GxThetaReadProduct
import GSpinGGP.TraceFormula.HDescentTensor

/-!
# Sanity checks for the descent of `J` through `G_x`

Hypotheses of the theorems of `TraceFormula/DescentLift.lean`, `HDescentCentralizer.lean`,
`HDescentLift.lean` and `HDescentTensor.lean` can be satisfied.  Only the formula for a tensor
(`descentInner_descentTwist_centProd`) is applied to a concrete datum here; the theorems of
`HDescentLift.lean` and `HDescentCentralizer.lean` are not instantiated.

* `exists_isDescentLift_chiProj`: the lift of a tensor on `G'_x × T_x × T_x`, projected to a central
  character, descends to `Ω_x`.
* `exists_isWeilMeasure_GxbSub`: the quotient measures exist for every semisimple `x`.
* `disjoint_tsupport_frontier_descentDomainH`: the condition on the closed support in
  `integrable_descentInner` holds for functions with closed support in `Ω`.
* `exists_isDescentLift_toyD`, `descentInner_toyD`: for the datum `toyD` the hypotheses hold
  together for a function with `J(f) ≠ 0`, and the formula for a tensor applies to it.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance 1100]
  GSpinGGP.GGPData.normal_AGHinH_restrictFix
  GSpinGGP.GGPData.locallyCompactSpace_HmodAGH_restrictFix
  GSpinGGP.GGPData.secondCountableTopology_HmodAGH_restrictFix
  GSpinGGP.GGPData.borelSpace_HmodAGH_restrictFix
  GSpinGGP.GGPData.measurableSpace_HmodAGH_restrictFix

namespace GSpinGGP

namespace Sanity

open GGPData AxiomRedTeam.GxLiftCheck

section Wiring

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- The lift of a tensor (`exists_lift_indicator_prodFn`) satisfies the hypotheses of
`isDescentLift_chiProj`, on every product good domain. -/
theorem exists_isDescentLift_chiProj (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (χ : CentralCharOn d)
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (h₁ : f₁ ∈ d.TxScuspTestFn x χW)
    (h₂ : f₂ ∈ d.TxScuspTestFn x χV) :
    let Ωx := d.centProdSet hx Ω' Ω''
    let φ := Ωx.indicator (d.prodFn hx f' f₁ f₂)
    ∃ (ft α : ↥d.G → ℂ), d.IsDescentLift x Ωx (chiProj d χ ft)
      (fun (w : ↥(d.dxReps x)) g => α ((w : ↥d.G)⁻¹ * g))
      (fun w y => chiProj d χ φ ((w : ↥d.G)⁻¹ * y * w)) := by
  intro Ωx φ
  have hW' := not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet d hW hxss hx hell
  have hV' := not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet d hV hxss hx hell
  obtain ⟨ft, -, -, hftsupp, -, α, hαlc, hαinv, hαsupp, -, hαpt⟩ :=
    exists_lift_indicator_prodFn d hx hW hV hxss hell hP hc hχ hf' h₁ h₂
  refine ⟨ft, α, isDescentLift_chiProj hW hV χ hP.isGoodDomain hP.mem_centralizerModAG
    (fun g hg => hftsupp g hg)
    (isLocallyConstant_indicator_prodFn_centralizer hxss hP.isGoodDomain.isOpen
      hP.isGoodDomain.isClosed hf'.2.1 h₁.2.1 h₂.2.1 hχ hf'.1 h₁.1 h₂.1).continuous
    (fun _ hg => (Set.indicator_apply_ne_zero.1 hg).1)
    (hP.hasCompactSupport_indicator_prodFn_of_mem hW' hV' hf' h₁ h₂)
    hαlc.continuous hαinv hαsupp hαpt⟩

end Wiring

section WeilExist

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- The Weil measures on `Ḡ_x̄(F)\Ḡ(F)` and `H̄_x̄(F)\Ḡ_x̄(F)` exist for every semisimple `x`. -/
theorem exists_isWeilMeasure_GxbSub (d : GGPData F) (x : ↥(GSpin d.QW))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    (μG : Measure ↥(d.GxbSub x)) [μG.IsHaarMeasure] :
    (∃ m₂ : Measure (CosetSpace (d.GxbSub x).subtype),
      IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG μG m₂) ∧
    (∃ m₃ : Measure (CosetSpace (d.hxbToGxb x)),
      IsWeilMeasure (d.hxbToGxb x) μG μx m₃) := by
  have := isMulRightInvariant_HxbSub hss μx
  have := isMulRightInvariant_GxbSub hss μG
  obtain ⟨m₂, hm₂, -⟩ := weil_quotient_radon (d.GxbSub x).subtype
    continuous_subtypeVal (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal d.measGmodAG μG
  obtain ⟨m₃, hm₃, -⟩ := weil_quotient_radon (d.hxbToGxb x)
    (d.isClosedEmbedding_hxbToGxb x).continuous (d.isClosedEmbedding_hxbToGxb x) μG μx
  exact ⟨⟨m₂, hm₂⟩, ⟨m₃, hm₃⟩⟩

/-- The condition of `integrable_descentInner` on the boundary of `Ω` holds for functions whose
conjugates have support in `Ω` on `H_x(F)`; `Ω` need not be closed. -/
theorem disjoint_tsupport_frontier_descentDomainH {d : GGPData F} {x : ↥(GSpin d.QW)}
    {Ωx : Set ↥d.G} (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) {φ : ↥(d.HxSub x) → ℂ}
    (h : tsupport φ ⊆ Subtype.val ⁻¹' d.descentDomainH Ωx) :
    Disjoint (tsupport φ) (frontier (Subtype.val ⁻¹' d.descentDomainH Ωx)) :=
  Set.disjoint_of_subset_left h
    (Set.disjoint_iff_inter_eq_empty.2 (isOpen_descentDomainH hΩ).inter_frontier_eq)

end WeilExist

section ToyTensor

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- For `toyD`, `x = 1` and `f = 1`: the conjugates of `f` under `G_x(F)` vanish on `H_x(F)` outside
`Ω`, because `Ω = H_x(F)`. -/
private theorem mem_descentDomainH_toyD {Ωx : Set ↥(𝕋).G} (h1 : (1 : ↥(𝕋).G) ∈ Ωx) (h : ↥(𝕋).H) :
    h ∈ (𝕋).descentDomainH Ωx :=
  ⟨(h : ↥(𝕋).G), toyD_mem_AGH_of_mem_H h.2, 1, ⟨h1, one_mem _⟩, (mul_one _).symm⟩

private theorem isDescentLift_toyD (Ωx : Set ↥(𝕋).G) :
    (𝕋).IsDescentLift 1 Ωx (fun _ => 1) (fun (_ : Unit) _ => 1) (fun _ _ => 1) where
  continuous _ := continuous_const
  mul_left _ _ _ _ := rfl
  exists_isCompact _ := ⟨{1}, isCompact_singleton, fun g _ =>
    ⟨g, Subgroup.mem_centralizer_singleton_iff.2 (toyD_G_comm g _), 1, rfl, mul_one g⟩⟩
  exists_translate _ := ⟨fun _ => 1, fun _ => one_mem _, fun _ _ y _ => by
    simp only [mul_one, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [toyD_descentJac_one y, Real.sqrt_one, Complex.ofReal_one]⟩

/-- The trivial central character of `toyD`. -/
private def toyChi : CentralCharOn (𝕋) where
  toHom := 1
  continuous := continuous_const
  trivial_AGH _ _ := rfl

private theorem isChiEquivariant_toyD : IsChiEquivariant (𝕋) toyChi fun _ => 1 := fun a _ => by
  simp [toyChi]

/-- For the datum `toyD`, `x = 1` and `f = 1`: `J(f) ≠ 0`, and `f` descends to a product good domain
`Ω_x` on which the hypothesis of `descentInner_descentTwist_centProd` on the support holds. -/
theorem exists_isDescentLift_toyD (ψ : NontrivialAddChar F) :
    distribJ (𝕋) ψ (fun _ => 1) ≠ 0 ∧
      ∃ (Ω' : Set ↥((𝕋).restrictFix 1 (isNondeg_fixedSub_one (𝕋))).G)
        (Ω'' : Set ↥((𝕋).torusOf 1)),
        IsGoodDomain (𝕋).G (𝕋).lie ((𝕋).diag 1)
          ((𝕋).centProdSet (isNondeg_fixedSub_one (𝕋)) Ω' Ω'') ∧
        (𝕋).IsDescentLift 1 ((𝕋).centProdSet (isNondeg_fixedSub_one (𝕋)) Ω' Ω'') (fun _ => 1)
          (fun (_ : Unit) _ => 1) (fun _ _ => 1) ∧
        ∀ h, h ∈ (𝕋).descentDomainH ((𝕋).centProdSet (isNondeg_fixedSub_one (𝕋)) Ω' Ω'') := by
  obtain ⟨_, Ω', Ω'', hp, -, -, -⟩ :=
    exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag (d := 𝕋)
      (hx := isNondeg_fixedSub_one (𝕋)) (isSS_one_W (𝕋))
      Filter.univ_mem Filter.univ_mem Filter.univ_mem
  refine ⟨?_, Ω', Ω'', hp.isGoodDomain, isDescentLift_toyD _,
    mem_descentDomainH_toyD (map_one (𝕋).diag ▸ hp.diag_mem)⟩
  rw [toyD_distribJ toyChi ψ isChiEquivariant_toyD]
  simp only [mul_one, ne_eq, Complex.ofReal_eq_zero]
  exact (𝕋).dcScaleAG_toReal_pos.ne'

/-- `descentInner_descentTwist_centProd` applies to the function and the domains of
`exists_isDescentLift_toyD`. -/
theorem descentInner_toyD (ψ : NontrivialAddChar F) {Ωx : Set ↥(𝕋).G}
    (hΩ : IsGoodDomain (𝕋).G (𝕋).lie ((𝕋).diag 1) Ωx) (hΩH : ∀ h, h ∈ (𝕋).descentDomainH Ωx)
    (μT : Measure ((𝕋).TorusQuot ((𝕋).torusOf 1))) [μT.IsHaarMeasure] :
    (𝕋).descentInner 1 Ωx ψ ((𝕋).descentTwist 1 fun _ => 1)
        (((Measure.haar :
          Measure ((𝕋).restrictFix 1 (isNondeg_fixedSub_one (𝕋))).HmodAGH).prod μT).map
          ((𝕋).hxbEquiv (isNondeg_fixedSub_one (𝕋)) (isSS_one_W (𝕋))))
        (QuotientGroup.mk ((𝕋).centProd (isNondeg_fixedSub_one (𝕋)) (1, (1, 1)))) =
      kernelK ((𝕋).restrictFix 1 (isNondeg_fixedSub_one (𝕋))) ψ (fun _ => 1) 1 *
        ∫ t : (𝕋).TorusQuot ((𝕋).torusOf 1),
          txDescentIntegrand (fun _ => 1) (fun _ => 1) 1 1 (Quotient.out t) ∂μT :=
  descentInner_descentTwist_centProd (isSS_one_W (𝕋)) hΩ isChiEquivariant_toyD
    (fun _ => by simp) (fun h _ _ _ _ => hΩH h) μT 1 1 1

end ToyTensor

end Sanity

end GSpinGGP
