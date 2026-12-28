/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.TxGammaSumAudit
import GSpinGGP.TraceFormula.GeomTensor

/-!
# Sanity checks for the geometric side on sums of products (`TraceFormula/GeomTensor.lean`)

On the split space `W = F⁴` (`split4Data`), the hypotheses of `exists_nhds_mGeom_eq_sum_tensor` can
be satisfied together:

* `mGeom_eq_sum_tensor_split4_negX`: at `negX`, `P(negX) = −1`, where `T_{negX} = GSpin(W)` is not
  commutative.  This checks the hypotheses on `x` and on the domains; the sum is empty.
* `mGeom_eq_sum_tensor_split4_one`: at `x = 1`, where `G'_1 = G` and `T_1 = F^×`, with one term,
  `a = b = 1` and `θ = θ' = 0`.  This checks the hypotheses on `a` and `b` at nonzero functions.
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

local notation "𝐝" => split4Data (F := F)

private theorem finrank_fixedSub_negX : Module.finrank F ↥(fixedSub (negX (F := F))) = 0 := by
  rw [Submodule.finrank_eq_zero]
  ext v
  simp only [GSpinGGP.mem_fixedSub_iff, Submodule.mem_bot]
  constructor
  · intro hv
    have hneg : specP (𝐝).QW negX v = -v := specP_negX v
    rw [show (specP (𝐝).QW negX : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) v = specP (𝐝).QW negX v from rfl,
      hneg] at hv
    exact self_eq_neg.mp hv.symm
  · rintro rfl; simp

/-- `dim W'_{negX} = 0`, so `W'_{negX}` is not a hyperbolic plane. -/
private theorem not_isHypPlane_restrictFix_negX_W :
    ¬ IsHypPlane ((𝐝).restrictFix negX isNondeg_fixedSub_negX).QW := fun h => by
  have h2 := h.1
  rw [Module.finrank_fin_fun] at h2
  change Module.finrank F ↥(fixedSub (negX (F := F))) = 2 at h2
  rw [finrank_fixedSub_negX] at h2
  omega

/-- `dim V'_{negX} = 1`, so `V'_{negX}` is not a hyperbolic plane. -/
private theorem not_isHypPlane_restrictFix_negX_V :
    ¬ IsHypPlane ((𝐝).restrictFix negX isNondeg_fixedSub_negX).QV := fun h => by
  have h2 := h.1
  have hdim : Module.finrank F ((𝐝).restrictFix negX isNondeg_fixedSub_negX).V = 1 := by
    change Module.finrank F
      ((Fin (Module.finrank F ↥(fixedSub (negX (F := F)))) → F) × (Fin 1 → F)) = 1
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, finrank_fixedSub_negX]
  omega

variable [IsUltrametricDist F]

/-- **The hypotheses of `exists_nhds_mGeom_eq_sum_tensor` on `x`, `Ω'`, `Ω''` hold together** on
`split4Data` at `negX`, where `T_{negX} = GSpin(W)` is not commutative; the sum is empty. -/
theorem mGeom_eq_sum_tensor_split4_negX (ψ : NontrivialAddChar F) (χ : CentralCharOn (𝐝)) :
    ∃ (_Ω' : Set ↥((𝐝).restrictFix negX isNondeg_fixedSub_negX).G) (Ω'' : Set ↥((𝐝).torusOf negX)),
      negX ∈ (𝐝).txSat negX Ω'' ∧
      mGeom ψ (𝐝) 0 =
        (Nat.card ((𝐝).pmQuot negX) : ℂ)⁻¹ * (Real.sqrt (deltaGGP (𝐝) negX) : ℂ)⁻¹ *
          ∑ i : Fin 0, mGeom ψ ((𝐝).restrictFix negX isNondeg_fixedSub_negX) (Fin.elim0 i) *
            (𝐝).txEllInt negX (Fin.elim0 i) (Fin.elim0 i) := by
  let d := split4Data (F := F)
  obtain ⟨M, hM, M', hM', M'', hM'', hmain⟩ :=
    d.exists_nhds_mGeom_eq_sum_tensor ψ isNondeg_fixedSub_negX isSS_negX
      not_isHypPlane_split4_W not_isHypPlane_restrictFix_negX_W not_isHypPlane_restrictFix_negX_V
  obtain ⟨C, Ω', Ω'', hP, hS, hC, hdiag⟩ :=
    d.exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag
      (hx := isNondeg_fixedSub_negX) isSS_negX hM hM' hM''
  refine ⟨Ω', Ω'', coe_mem_txSat hP.self_mem_right,
    hmain hP hS hC hdiag (χ := χ) (QC d χ).zero_mem (fun _ _ _ => rfl)
      (ι := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun _ _ _ _ _ _ => by simp)⟩

/-- Every function on a point is integrable for a finite measure. -/
private theorem integrable_of_subsingleton {α : Type*} {_ : MeasurableSpace α} [Subsingleton α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℂ) : Integrable f μ :=
  have : MeasurableSingletonClass α := ⟨fun _ => Set.subsingleton_of_subsingleton.measurableSet⟩
  .of_finite

omit [IsUltrametricDist F] in
/-- `dim W'_1 = 4`. -/
private theorem finrank_fixedSub_one : Module.finrank F ↥(fixedSub (1 : ↥(GSpin (𝐝).QW))) = 4 := by
  have h : fixedSub (1 : ↥(GSpin (𝐝).QW)) = ⊤ := by
    ext v; simp
  rw [h, finrank_top]
  exact Module.finrank_fin_fun F

/-- **The hypotheses of `exists_nhds_mGeom_eq_sum_tensor` on `a_i`, `b_i` hold for nonzero
functions**: on `split4Data` at `x = 1`, where `T_1 = F^×`, take `χ` trivial, one term, `a = b = 1`
and `θ = θ' = 0`. -/
theorem mGeom_eq_sum_tensor_split4_one (ψ : NontrivialAddChar F) :
    let hx := isNondeg_fixedSub_of_isSS (𝐝).nondeg 1 (isSS_one F)
    mGeom ψ (𝐝) 0 =
      (Nat.card ((𝐝).pmQuot 1) : ℂ)⁻¹ * (Real.sqrt (deltaGGP (𝐝) 1) : ℂ)⁻¹ *
        ∑ _i : Fin 1, mGeom ψ ((𝐝).restrictFix 1 hx) 0 *
          (𝐝).txEllInt 1 (fun _ => 1) (fun _ => 1) := by
  intro hx
  have hW' : ¬ IsHypPlane ((𝐝).restrictFix 1 hx).QW := fun h => by
    have h2 := h.1
    rw [Module.finrank_fin_fun] at h2
    change Module.finrank F ↥(fixedSub (1 : ↥(GSpin (𝐝).QW))) = 2 at h2
    rw [finrank_fixedSub_one] at h2
    omega
  have hV' : ¬ IsHypPlane ((𝐝).restrictFix 1 hx).QV := fun h => by
    have h2 := h.1
    change Module.finrank F
      ((Fin (Module.finrank F ↥(fixedSub (1 : ↥(GSpin (𝐝).QW)))) → F) × (Fin 1 → F)) = 2 at h2
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      finrank_fixedSub_one] at h2
    omega
  obtain ⟨M, hM, M', hM', M'', hM'', hmain⟩ :=
    (𝐝).exists_nhds_mGeom_eq_sum_tensor ψ hx (isSS_one F) not_isHypPlane_split4_W hW' hV'
  obtain ⟨C, Ω', Ω'', hP, hS, hC, hdiag⟩ :=
    (𝐝).exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag
      (hx := hx) (isSS_one F) hM hM' hM''
  let χ : CentralCharOn (𝐝) := ⟨1, continuous_const, fun _ _ => rfl⟩
  have hsub : ∀ c : (𝐝).TxEllTorusClass 1, Subsingleton ((𝐝).TorusQuot (Quot.out c).val) :=
    fun c => subsingleton_torusQuot_of_le_torusOf_one (le_torusOf_of_txEllTorus _)
  have hcl : Subsingleton ((𝐝).TxEllTorusClass 1) := by
    -- every elliptic maximal torus of `T_1 = F^×` is `T_1`
    have hS : ∀ S : (𝐝).TxEllTorus 1, S.val = (𝐝).torusOf 1 := by
      rintro ⟨S, t, -, rfl⟩
      refine inf_eq_left.2 fun g hg => Subgroup.mem_centralizer_singleton_iff.2 ?_
      obtain ⟨c, rfl⟩ := exists_eq_scalarGSpin_of_mem_torusOf_one hg
      exact (scalarGSpin_commute (𝐝).QW c _).eq
    refine ⟨fun c₁ c₂ => ?_⟩
    induction c₁ using Quot.ind with | _ S₁ =>
    induction c₂ using Quot.ind with | _ S₂ =>
    rw [Subtype.ext ((hS S₁).trans (hS S₂).symm)]
  refine hmain hP hS hC hdiag (χ := χ) (QC (𝐝) χ).zero_mem (fun _ _ _ => rfl) (ι := Fin 1)
    (fun _ => 0) (fun _ _ => 1) (fun _ _ => 1) (fun _ => ⟨(QC _ _).zero_mem, fun _ _ => rfl⟩)
    (fun _ => ⟨fun c t => ?_, fun c t => ?_⟩) (fun _ t ht => (ht ?_).elim)
    (fun _ t ht => (ht (mem_txEllRegSet_split4_one t)).elim) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨fun c => ?_, ?_⟩) (fun _ _ _ _ _ _ => by simp)
  · change (1 : ℂ) = (((1 : Circle)⁻¹ : Circle) : ℂ) * 1
    simp
  · change (1 : ℂ) = (((1 : Circle)⁻¹ : Circle) : ℂ) * 1
    simp
  · obtain ⟨c, hc⟩ := exists_eq_scalarGSpin_of_mem_torusOf_one t.2
    exact ⟨c, _, hP.self_mem_right, by rw [hc]; simp⟩
  · have := hsub c
    exact integrable_of_subsingleton _ _
  · exact .of_finite

end Sanity

end GSpinGGP
