/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.DescentLiftAudit
import GSpinGGP.TraceFormula.GxThetaReadProduct
import GSpinGGP.TraceFormula.ThetaLift

/-!
# Sanity checks for the character of the averaged lift

* `exists_lift_thetaF_chiProj`: the lift of a tensor (`exists_lift_indicator_prodFn`) satisfies the
  hypotheses of `sqrt_descentJac_mul_thetaF_chiProj` on every product good domain, with the central
  characters `χ|_{A_{G'_x}(F)}`, `χ_W`, `χ_V`; the constant `vol(C × C)` in the conclusion is
  positive.
* `thetaLift_toyD`: for the datum `toyD`, `x = 1` and `χ = 1` the hypotheses on the domain hold
  together, and the three theorems apply on it: `chiProj_indicator_prodFn` to a tensor with value
  `1` at `1`, the other two to zero functions only.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

open GGPData AxiomRedTeam.GxLiftCheck

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- The hypotheses of `sqrt_descentJac_mul_thetaF_chiProj` hold for the lift of a tensor. -/
theorem exists_lift_thetaF_chiProj (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') (χ : CentralCharOn d)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
    (h₁ : f₁ ∈ d.TxScuspTestFn x χ.chiW) (h₂ : f₂ ∈ d.TxScuspTestFn x χ.chiV) :
    0 < d.agVol C ∧ ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
      ∀ y ∈ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'', y ∈ regularSet d.G d.lie →
        d.IsReadPoint hx y →
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
            thetaF d (chiProj d χ ft) y =
          (d.agVol C : ℂ) *
            ∑ w : ↥(d.dxReps x), d.thetaTensor hx f' f₁ f₂ ((w : ↥d.G)⁻¹ * y * w) := by
  obtain ⟨ft, hft, hcusp, hsupp, hlift, -⟩ := exists_lift_indicator_prodFn d hx hW hV hxss hell
    hP hc (χ.restrictFix_scalarPair hx hW' hV') hf' h₁ h₂
  exact ⟨agVol_pos hW hV hc.isOpen_scalars hc.isCompact_scalars, ft, hft, hcusp,
    fun y hy hreg hr => sqrt_descentJac_mul_thetaF_chiProj hW hV hxss hW' hV' hP hs hc χ
      hf'.2.1 h₁.2.1 h₂.2.1 hft hcusp hsupp hlift hy hreg hr⟩

section Toy

local notation "𝕋" => (toyD (F := F))

omit [IsUltrametricDist F] in
/-- The function `1_{F^× Ω''}` on `T_x(F)` is invariant under `F^×`. -/
private theorem isTxChiEquivariant_one_indicator (d : GGPData F) (x : ↥(GSpin d.QW))
    (Ω'' : Set ↥(d.torusOf x)) :
    d.IsTxChiEquivariant x 1
      ({t | ∃ c : Fˣ, d.txScalar x c * t ∈ Ω''}.indicator fun _ => (1 : ℂ)) := by
  intro c t
  have h : (∃ c' : Fˣ, d.txScalar x c' * (d.txScalar x c * t) ∈ Ω'') ↔
      ∃ c' : Fˣ, d.txScalar x c' * t ∈ Ω'' := by
    simp only [← mul_assoc, ← map_mul]
    exact (Equiv.mulRight c).exists_congr_left.trans (by simp)
  rw [MonoidHom.one_apply, inv_one, Circle.coe_one, one_mul]
  classical exact if_congr h rfl rfl

/-- The indicator of an invariant clopen set is `χ`-equivariant for `χ = 1`. -/
private theorem isChiEquivariant_indicator_one {d : GGPData F} {χ : CentralCharOn d}
    (hχ : ∀ a, χ.toHom a = 1) {S : Set ↥d.G} (hS : IsInvariantClopen d S) :
    IsChiEquivariant d χ (S.indicator fun _ => (1 : ℂ)) := by
  intro a g
  rw [hχ, inv_one, Circle.coe_one, one_mul]
  classical exact if_congr (hS.AG_mul_mem_iff a g) rfl rfl

/-- **The hypotheses hold together for `toyD`, `x = 1`, `χ = 1`**: there is a product good domain
with a group of scalars `C`, `vol(C × C) > 0`, on which `chiProj_indicator_prodFn` applies to a
tensor with value `1` at `1`, and `sqrt_descentJac_mul_thetaF_chiProj` and
`thetaF_average_eqOn_ellRegSet` apply to zero functions (one tensor). -/
theorem thetaLift_toyD :
    let hx := isNondeg_fixedSub_one (𝕋)
    ∃ (C : Subgroup Fˣ) (Ω' : Set ↥((𝕋).restrictFix 1 hx).G) (Ω'' : Set ↥((𝕋).torusOf 1)),
      (𝕋).IsDiagProductDomain hx Set.univ Set.univ Set.univ Ω' Ω'' ∧
      (𝕋).IsDiagSignDomain hx Ω' Ω'' ∧ (𝕋).IsDiagScalarDomain hx C Ω' Ω'' ∧ 0 < (𝕋).agVol C ∧
      (∃ (f' : ↥((𝕋).restrictFix 1 hx).G → ℂ) (f₁ f₂ : ↥((𝕋).torusOf 1) → ℂ),
        (𝕋).prodFn hx f' f₁ f₂ 1 = 1 ∧
        chiProj (𝕋) toyChi (((𝕋).centProdSet hx Ω' Ω'').indicator ((𝕋).prodFn hx f' f₁ f₂)) =
          ((𝕋).agVol C : ℂ) • (𝕋).prodFn hx f' f₁ f₂) ∧
      (∃ ft ∈ testFunctions ↥(𝕋).G, IsStronglyCuspidal (𝕋) ft ∧
        ∀ y ∈ ((𝕋).AG : Set ↥(𝕋).G) * (𝕋).centProdSet hx Ω' Ω'',
          y ∈ regularSet (𝕋).G (𝕋).lie → (𝕋).IsReadPoint hx y →
          (Real.sqrt (descentJac (𝕋).lie (((𝕋).diag 1 : ↥(𝕋).G) : (𝕋).ambientˣ)
              (y : (𝕋).ambientˣ)) : ℂ) * thetaF (𝕋) (chiProj (𝕋) toyChi ft) y =
            ((𝕋).agVol C : ℂ) * ∑ w : ↥((𝕋).dxReps 1),
              (𝕋).thetaTensor hx 0 0 0 ((w : ↥(𝕋).G)⁻¹ * y * w)) ∧
      ∃ ft : Unit → ↥(𝕋).G → ℂ,
        (((𝕋).agVol C : ℂ) * ((𝕋).dxReps 1).card)⁻¹ • ∑ i, chiProj (𝕋) toyChi (ft i) ∈
          ScuspTestFn (𝕋) toyChi ∧
        Set.EqOn (thetaF (𝕋) ((((𝕋).agVol C : ℂ) * ((𝕋).dxReps 1).card)⁻¹ •
          ∑ i, chiProj (𝕋) toyChi (ft i))) (thetaF (𝕋) 0) (𝕋).ellRegSet := by
  intro hx
  have hW : ¬ IsHypPlane (𝕋).QW := toyD_not_isHypPlane_QW
  have hV : ¬ IsHypPlane (𝕋).QV := toyD_not_isHypPlane_QV
  have hss := isSS_one_W (𝕋)
  have hell : (𝕋).diag 1 ∈ closure (𝕋).ellRegSet := toyD_hell
  have hW' := not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet (𝕋) hW hss hx hell
  have hV' := not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet (𝕋) hV hss hx hell
  obtain ⟨C, Ω', Ω'', hP, hs, hc⟩ :=
    exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain (d := 𝕋) hx hss
      Filter.univ_mem Filter.univ_mem Filter.univ_mem
  have hf' := isChiEquivariant_indicator_one (χ := toyChi.restrictFix hx hW' hV') (fun _ => rfl)
    ((𝕋).isInvariantClopen_AG_mul_left hx hP)
  have h₁ := isTxChiEquivariant_one_indicator (𝕋) 1 Ω''
  have hsupp : ∀ t, {t | ∃ c : Fˣ, (𝕋).txScalar 1 c * t ∈ Ω''}.indicator (fun _ => (1 : ℂ)) t ≠ 0 →
      ∃ c : Fˣ, (𝕋).txScalar 1 c * t ∈ Ω'' := fun t ht => (Set.indicator_apply_ne_zero.1 ht).1
  refine ⟨C, Ω', Ω'', hP, hs, hc, agVol_pos hW hV hc.isOpen_scalars hc.isCompact_scalars,
    ⟨_, _, _, ?_, chiProj_indicator_prodFn hW hV hW' hV' hc toyChi hf' h₁ h₁
      (fun g' hg' => (Set.indicator_apply_ne_zero.1 hg').1) hsupp hsupp⟩,
    (exists_lift_thetaF_chiProj (𝕋) hx hW hV hss hell hW' hV' hP hs hc toyChi
      (zero_mem_scuspTestFn _ _) (zero_mem_txScuspTestFn _) (zero_mem_txScuspTestFn _)).2,
    fun _ => 0, ?_⟩
  · have h1 : (𝕋).centProd hx (1, (1, 1)) = 1 := map_one _
    have h1' : (1 : ↥((𝕋).restrictFix 1 hx).G) ∈
        (((𝕋).restrictFix 1 hx).AG : Set ↥((𝕋).restrictFix 1 hx).G) * Ω' :=
      ⟨1, one_mem _, 1, hP.one_mem_left, one_mul 1⟩
    have h1'' : (1 : ↥((𝕋).torusOf 1)) ∈ {t | ∃ c : Fˣ, (𝕋).txScalar 1 c * t ∈ Ω''} :=
      ⟨1, by rw [map_one, one_mul]; exact hP.self_mem_right⟩
    rw [← h1, prodFn_centProd hf' h₁ h₁ (toyChi.restrictFix_scalarPair hx hW' hV')]
    simp only [Set.indicator_of_mem h1', Set.indicator_of_mem h1'', mul_one]
  · exact thetaF_average_eqOn_ellRegSet hW hV hss hW' hV' hP hs hc toyChi
      (zero_mem_scuspTestFn (𝕋) toyChi) (fun _ h => absurd rfl h) (ι := Unit)
      (f' := fun _ => 0) (f₁ := fun _ => 0) (f₂ := fun _ => 0)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun z _ _ => by simp [thetaF_zero_fun, thetaTensor, txThetaEll_zero, prodFn])
      (fun _ => ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩)
      (fun _ => isStronglyCuspidal_zero (𝕋)) (fun _ _ h => absurd rfl h)
      (fun _ p _ _ _ => by simp [thetaF_zero_fun, txThetaEll_zero])

end Toy

end Sanity

end GSpinGGP
