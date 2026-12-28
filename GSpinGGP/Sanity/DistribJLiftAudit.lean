/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.DescentLiftAudit
import GSpinGGP.Sanity.TxChiAudit
import GSpinGGP.TraceFormula.DistribJLift

/-!
# Sanity checks for the value of `J` on the averaged lift

* `exists_domain_distribJ_chiProj`: the hypotheses on the domain in `distribJ_chiProj_lift_prodFn`
  hold together at every semisimple `x`, for arbitrarily small `Ω'` and `Ω''`: `Ω_x` is a product
  good domain, stable under `D_x`, `C × C` and `g' ↦ diag (fst g')`, `Δ = Δ(x)` on `F^× Ω''`, and
  `vol(C × C) > 0`.
* `distribJ_chiProj_toyD`: `exists_lift_distribJ_chiProj` applies to `toyD`, `x = 1`, `χ = 1` on
  such a domain, and `J` of the lift of the tensor `1 ⊗ 1 ⊗ 1` is not `0`.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

open GGPData AxiomRedTeam.GxLiftCheck

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- The hypotheses on the domain in `distribJ_chiProj_lift_prodFn` hold together. -/
theorem exists_domain_distribJ_chiProj (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {M' : Set ↥(d.restrictFix x hx).G} (hM' : M' ∈ 𝓝 1)
    {M'' : Set ↥(d.torusOf x)} (hM'' : M'' ∈ 𝓝 ⟨x, d.self_mem_torusOf x⟩) :
    ∃ (C : Subgroup Fˣ) (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x)),
      d.IsDiagProductDomain hx Set.univ M' M'' Ω' Ω'' ∧ d.IsDiagSignDomain hx Ω' Ω'' ∧
      d.IsDiagScalarDomain hx C Ω' Ω'' ∧
      (∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω') ∧
      (∀ t : ↥(d.torusOf x), (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' →
        deltaGGP d (t : ↥(GSpin d.QW)) = deltaGGP d x) ∧
      0 < d.agVol C := by
  obtain ⟨N', hN', N'', hN'', hgeom⟩ := d.exists_nhds_isGeomDescentDomain_sat hx hxss hW
  obtain ⟨C, Ω', Ω'', hp, hs, hc, hP⟩ :=
    exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag (d := d) (hx := hx) hxss
      univ_mem (inter_mem hM' hN') (inter_mem hM'' hN'')
  have hg := hgeom (hp.mono subset_rfl Set.inter_subset_right Set.inter_subset_right) hs hc hP
  exact ⟨C, Ω', Ω'', hp.mono subset_rfl Set.inter_subset_left Set.inter_subset_left, hs, hc, hP,
    fun t ht => (hg.fix t ht t.2).2, agVol_pos hW hV hc.isOpen_scalars hc.isCompact_scalars⟩

/-! ### A nonzero value -/

section One

attribute [local instance 1100] normal_AGHinH_restrictFix locallyCompactSpace_HmodAGH_restrictFix
  secondCountableTopology_HmodAGH_restrictFix borelSpace_HmodAGH_restrictFix
  measurableSpace_HmodAGH_restrictFix normal_AG_restrictFix measurableSpace_GmodAG_restrictFix
  borelSpace_GmodAG_restrictFix locallyCompactSpace_GmodAG_restrictFix
  secondCountableTopology_GmodAG_restrictFix t2Space_GmodAG_restrictFix

/-- `1` is a strongly cuspidal test function for the trivial central character if `G = A_G`. -/
private theorem one_mem_scuspTestFn {d : GGPData F} {χ : CentralCharOn d} (hχ : ∀ a, χ.toHom a = 1)
    (hG : ∀ g : ↥d.G, g ∈ d.AG) : (fun _ => (1 : ℂ)) ∈ ScuspTestFn d χ := by
  refine ⟨IsLocallyConstant.const 1, fun a _ => ?_,
    ⟨{1}, isCompact_singleton, fun g _ => ⟨g, hG g, 1, rfl, mul_one g⟩⟩, fun FW FV hP => ?_⟩
  · rw [hχ, inv_one, Circle.coe_one, one_mul]
  · exact absurd (top_le_iff.1 fun g _ => d.AG_le_whittB FW FV (hG g)) hP

/-- `J(1) = vol(H(F)\G(F)/A_G(F)) vol(H(F)/A_{G,H}(F)) ≠ 0` if `G = A_G` and `H = A_{G,H}`. -/
private theorem distribJ_one_ne_zero {d : GGPData F} (ψ : NontrivialAddChar F)
    (hG : ∀ g : ↥d.G, g ∈ d.AG) (hH : ∀ h : ↥d.H, (h : ↥d.G) ∈ d.AGH) :
    distribJ d ψ (fun _ => 1) ≠ 0 := by
  have : Subsingleton d.HmodAGH := ⟨fun a b => by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (hH _))⟩
  have : Subsingleton d.GmodAG := ⟨fun a b => by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    exact QuotientGroup.eq.2 (hG _)⟩
  have : Subsingleton d.HGQuot := ⟨fun a b => by
    induction a using CosetSpace.ind with | h a =>
    induction b using CosetSpace.ind with | h b =>
    rw [Subsingleton.elim a b]⟩
  have : CompactSpace d.HmodAGH := Finite.compactSpace
  have : CompactSpace d.GmodAG := Finite.compactSpace
  have : CompactSpace d.HGQuot := Finite.compactSpace
  have hJ : distribJ d ψ (fun _ => 1) = (d.weilMeasureHG.real Set.univ : ℂ) *
      ((Measure.haar : Measure d.HmodAGH).real Set.univ : ℂ) := by
    simp [distribJ, kernelK, kernelIntegrand, d.xi_eq_one_of_mem_AGH' ψ.toAddChar _ (hH _),
      integral_const, Complex.real_smul]
  have hpos : 0 < (Measure.haar : Measure d.HmodAGH).real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
      isCompact_univ.measure_lt_top.ne
  -- the measure on `H(F)\G(F)/A_G(F)` is not `0`, by Weil's formula for the function `1`
  have hne : d.weilMeasureHG.real Set.univ ≠ 0 := fun h0 => by
    have h := d.weilMeasureHG_spec (fun _ => (1 : ℝ)) continuous_const
      (HasCompactSupport.of_compactSpace _)
    have := d.isHaarMeasure_measGmodAG
    have hG' : 0 < d.measGmodAG.real Set.univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
        isCompact_univ.measure_lt_top.ne
    simp only [integral_const, h0, smul_eq_mul, mul_one, zero_mul] at h
    exact hG'.ne' h
  rw [hJ]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hne) (Complex.ofReal_ne_zero.2 hpos.ne')

/-- **`J(P_χ f̃) ≠ 0`** for the lift of `1 ⊗ 1 ⊗ 1` at `x = 1`, `χ = 1`, if `G = A_G` and
`H = A_{G,H}`: every factor of the formula in `exists_lift_distribJ_chiProj` is nonzero, and the
terms of the sum over `D_x` are equal. -/
private theorem exists_lift_distribJ_ne_zero (d : GGPData F) (ψ : NontrivialAddChar F)
    (hx : IsNondeg (d.QW.comp (fixedSub (1 : ↥(GSpin d.QW))).subtype))
    (hell : d.diag 1 ∈ closure d.ellRegSet) (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) (hχ : ∀ a, χ.toHom a = 1)
    (hG : ∀ g : ↥d.G, g ∈ d.AG) (hH : ∀ h : ↥d.H, (h : ↥d.G) ∈ d.AGH) :
    ∃ (C : Subgroup Fˣ) (Ω' : Set ↥(d.restrictFix 1 hx).G) (Ω'' : Set ↥(d.torusOf 1)),
      d.IsDiagProductDomain hx Set.univ Set.univ Set.univ Ω' Ω'' ∧ 0 < d.agVol C ∧
      ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
        (∀ g, ft g ≠ 0 → g ∈ d.conjSat (d.centProdSet hx Ω' Ω'')) ∧
        distribJ d ψ (chiProj d χ ft) ≠ 0 := by
  have hss := isSS_one_W d
  have hW' := not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet d hW hss hx hell
  have hV' := not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet d hV hss hx hell
  -- `G'_1 = A_{G'_1}` and `H'_1 = A_{G'_1,H'_1}`
  have hG' : ∀ g : ↥(d.restrictFix 1 hx).G, g ∈ (d.restrictFix 1 hx).AG := fun g =>
    ((d.centProd_mem_AG_iff hx hW hW' hV' (g, (1, 1))).1 (hG _)).1
  have hH' : ∀ h : ↥(d.restrictFix 1 hx).H,
      (h : ↥(d.restrictFix 1 hx).G) ∈ (d.restrictFix 1 hx).AGH := fun h => by
    obtain ⟨c, hc⟩ := exists_eq_diag_scalar_of_mem_AGH (hH (d.fixEmbedH hx h))
    exact ⟨c, (d.fixEmbed_injective hx (hc.trans (d.fixEmbed_scalarPair hx c c).symm)).symm⟩
  obtain ⟨C, Ω', Ω'', hp, hs, hc, hP, hΔ, hv⟩ :=
    exists_domain_distribJ_chiProj d hx hss hW hV univ_mem univ_mem
  have hsT : ∀ t : ↥(d.torusOf 1), (1 : ℂ) ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat 1 Ω'' :=
    fun t _ => coe_mem_txSat_one d hp.self_mem_right t
  obtain ⟨ft, hft, hsc, hfts, -, hJ⟩ := exists_lift_distribJ_chiProj hss hell hW hW' hV' hp hs hc
    hP χ ψ (f' := fun _ => 1) (f₁ := fun _ => 1) (f₂ := fun _ => 1)
    (one_mem_scuspTestFn (fun _ => hχ _) hG') (one_mem_txScuspTestFn_one d fun _ => hχ _)
    (one_mem_txScuspTestFn_one d fun _ => hχ _)
    (fun g _ => ⟨g, hG' g, 1, hp.one_mem_left, mul_one g⟩) hsT hsT hΔ
  refine ⟨C, Ω', Ω'', hp, hv, ft, hft, hsc, hfts, ?_⟩
  -- the term of every `w` is `J^{G'_1}(1) m²`, `m = vol(T_1(F)/F^×)`
  have hterm : distribJ (d.restrictFix 1 hx) ψ (fun _ => 1) *
      ∫ q, d.txKernelChi 1 (fun _ => 1) (fun _ => 1) q ∂(d.txQuotMeasure 1) ≠ 0 := by
    simp only [txKernelChi_one, integral_const, Complex.real_smul]
    have hm := Complex.ofReal_ne_zero.2 (txQuotMeasure_one_univ_pos d).ne'
    exact mul_ne_zero (distribJ_one_ne_zero ψ hG' hH') (mul_ne_zero hm hm)
  have : Finite (d.pmQuot 1) := Finite.of_injective _ (d.injective_pmQuotToDxQuot 1)
  rw [hJ, deltaGGP_one, Real.sqrt_one, Complex.ofReal_one, inv_one, mul_one]
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
    (Complex.ofReal_ne_zero.2 hv.ne')) ?_
  have hsum : ∑ _w : ↥(d.dxReps 1), distribJ (d.restrictFix 1 hx) ψ (fun _ => 1) *
      ∫ q, d.txKernelChi 1 (fun _ => 1) (fun _ => 1) q ∂(d.txQuotMeasure 1) ≠ 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe]
    exact smul_ne_zero (d.card_dxReps_pos 1).ne' hterm
  exact ne_of_eq_of_ne (Finset.sum_congr rfl fun _ _ => rfl) hsum

end One

local notation "𝕋" => (toyD (F := F))

/-- `exists_lift_distribJ_chiProj` applies to `toyD`, `x = 1`, `χ = 1` and `f' = f₁ = f₂ = 1`, and
gives `J(P_χ f̃) ≠ 0`.  Here `|C_x| = |D_x| = Δ(x) = 1`, so these factors are not tested. -/
theorem distribJ_chiProj_toyD (ψ : NontrivialAddChar F) :
    let hx := isNondeg_fixedSub_one (𝕋)
    ∃ (C : Subgroup Fˣ) (Ω' : Set ↥((𝕋).restrictFix 1 hx).G) (Ω'' : Set ↥((𝕋).torusOf 1)),
      (𝕋).IsDiagProductDomain hx Set.univ Set.univ Set.univ Ω' Ω'' ∧ 0 < (𝕋).agVol C ∧
      ∃ ft ∈ testFunctions ↥(𝕋).G, IsStronglyCuspidal (𝕋) ft ∧
        (∀ g, ft g ≠ 0 → g ∈ (𝕋).conjSat ((𝕋).centProdSet hx Ω' Ω'')) ∧
        distribJ (𝕋) ψ (chiProj (𝕋) toyChi ft) ≠ 0 :=
  exists_lift_distribJ_ne_zero (𝕋) ψ _ toyD_hell toyD_not_isHypPlane_QW toyD_not_isHypPlane_QV
    toyChi (fun _ => rfl) (fun _ => by rw [toyD_AG_eq_top]; exact Subgroup.mem_top _)
    fun h => toyD_mem_AGH_of_mem_H h.property

end Sanity

end GSpinGGP
