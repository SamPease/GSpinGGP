/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxScuspProdFn
import GSpinGGP.Literature.GxLift

/-!
# Check: `1_{Ω_x} · (f' ⊗ f₁ ⊗ f₂)` meets the hypotheses of `bp_prop_5_7_1_diag`

For `f' ∈ 𝒞_scusp(G'_x)`, `f₁`, `f₂` strongly cuspidal on `T_x(F)` with matching central
characters, and `φ = 1_{Ω_x} · prodFn f' f₁ f₂` compactly supported, the hypotheses `hφΩ`,
`hφlc` and `hφsc` of `bp_prop_5_7_1_diag` hold (`hφsc` given the saturation `hsat` of `Ω_x`
along the unipotent radicals of the parabolic subgroups of `G_x`), so its conclusion is available.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP.GxScuspProdFnCheck

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

example (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    (hsat : ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.diag x ∈ d.whittB FW FV →
      ¬ Subgroup.centralizer {d.diag x} ≤ d.whittB FW FV →
      ∀ p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x},
        ∀ u ∈ d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}, p * u ∈ Ωx ↔ p ∈ Ωx)
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (h₁ : f₁ ∈ d.TxScuspTestFn x χW)
    (h₂ : f₂ ∈ d.TxScuspTestFn x χV)
    (hφc : HasCompactSupport (Ωx.indicator (d.prodFn hx f' f₁ f₂)))
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure] :
    ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
      (∀ g, ft g ≠ 0 → ∃ h y, y ∈ Ωx ∧ g = h * y * h⁻¹) := by
  obtain ⟨ft, hft, hsc, hsupp, -⟩ := bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc
    (φ := Ωx.indicator (d.prodFn hx f' f₁ f₂)) (fun g hg => Set.support_indicator_subset hg) hφc
    (isLocallyConstant_indicator_prodFn_centralizer hxss hgood.isOpen hgood.isClosed hf'.2.1
      h₁.2.1 h₂.2.1 hχ hf'.1 h₁.1 h₂.1)
    (isGxStronglyCuspidal_indicator_prodFn d hx hxss hgood hsat hχ hf' h₁ h₂ hφc) μ
  exact ⟨ft, hft, hsc, hsupp⟩

end GSpinGGP.GxScuspProdFnCheck
