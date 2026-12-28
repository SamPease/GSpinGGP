/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ThetaLift

/-!
# Sanity check for the character of the averaged lift

`exists_lift_thetaF_chiProj`: the lift of a tensor (`exists_lift_indicator_prodFn`) satisfies the
hypotheses of `sqrt_descentJac_mul_thetaF_chiProj` on every product good domain, with the central
characters `χ|_{A_{G'_x}(F)}`, `χ_W`, `χ_V`; the constant `vol(C × C)` in the conclusion is
positive.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

open GGPData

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

end Sanity

end GSpinGGP
