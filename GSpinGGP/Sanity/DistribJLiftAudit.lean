/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.DescentLiftAudit
import GSpinGGP.TraceFormula.DistribJLift

/-!
# Sanity checks for the value of `J` on the averaged lift

* `exists_domain_distribJ_chiProj`: the hypotheses on the domain in `distribJ_chiProj_lift_prodFn`
  hold together at every semisimple `x`, for arbitrarily small `Ω'` and `Ω''`: `Ω_x` is a product
  good domain, stable under `D_x`, `C × C` and `g' ↦ diag (fst g')`, `Δ = Δ(x)` on `F^× Ω''`, and
  `vol(C × C) > 0`.
* `distribJ_chiProj_toyD`: `exists_lift_distribJ_chiProj` applies to `toyD`, `x = 1`, `χ = 1` on
  such a domain, and `J` of the lift of the zero tensor is `0`.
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

local notation "𝕋" => (toyD (F := F))

/-- `exists_lift_distribJ_chiProj` applies to `toyD`, `x = 1`, `χ = 1` and the zero tensor, and
gives `J(P_χ f̃) = 0`. -/
theorem distribJ_chiProj_toyD (ψ : NontrivialAddChar F) :
    let hx := isNondeg_fixedSub_one (𝕋)
    ∃ (C : Subgroup Fˣ) (Ω' : Set ↥((𝕋).restrictFix 1 hx).G) (Ω'' : Set ↥((𝕋).torusOf 1)),
      (𝕋).IsDiagProductDomain hx Set.univ Set.univ Set.univ Ω' Ω'' ∧ 0 < (𝕋).agVol C ∧
      ∃ ft ∈ testFunctions ↥(𝕋).G, IsStronglyCuspidal (𝕋) ft ∧
        (∀ g, ft g ≠ 0 → g ∈ (𝕋).conjSat ((𝕋).centProdSet hx Ω' Ω'')) ∧
        distribJ (𝕋) ψ (chiProj (𝕋) toyChi ft) = 0 := by
  intro hx
  have hW : ¬ IsHypPlane (𝕋).QW := toyD_not_isHypPlane_QW
  have hV : ¬ IsHypPlane (𝕋).QV := toyD_not_isHypPlane_QV
  have hss := isSS_one_W (𝕋)
  have hell : (𝕋).diag 1 ∈ closure (𝕋).ellRegSet := toyD_hell
  have hW' := not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet (𝕋) hW hss hx hell
  have hV' := not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet (𝕋) hV hss hx hell
  obtain ⟨C, Ω', Ω'', hp, hs, hc, hP, hΔ, hv⟩ :=
    exists_domain_distribJ_chiProj (𝕋) hx hss hW hV univ_mem univ_mem
  obtain ⟨ft, hft, hsc, hfts, -, hJ⟩ := exists_lift_distribJ_chiProj hss hell hW hW' hV' hp hs hc hP
    toyChi ψ (f' := 0) (f₁ := 0) (f₂ := 0) (zero_mem_scuspTestFn _ _) (zero_mem_txScuspTestFn _)
    (zero_mem_txScuspTestFn _) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ h => absurd rfl h) hΔ
  refine ⟨C, Ω', Ω'', hp, hv, ft, hft, hsc, hfts, hJ.trans ?_⟩
  simp [txKernelChi]

end Sanity

end GSpinGGP
