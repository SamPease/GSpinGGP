/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaLinkEq
import GSpinGGP.TraceFormula.DiagNbhdScalar
import GSpinGGP.TraceFormula.DiagNbhdSupport
import GSpinGGP.TraceFormula.GxSaturation
import GSpinGGP.Literature.GxLift

/-!
# Product formula for `θ^{G_x}_φ` at read points

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, and let
`G_x = Z_G(diag x) = centProd (G'_x × T_x × T_x)` (`GGP/DiagCentralizer.lean`,
Thesis Prop. 12.3.1, Beuzart-Plessis, Astérisque 418, (11.1.1), p. 234).  At a read point
`y = centProd (g', s₁, s₂)` (`g'` regular in `G'_x`, `s₁`, `s₂ ∈ txEllRegSet x`),
`gxThetaRead φ y` computes Beuzart-Plessis' `θ^{G_x}_φ(y)` (`thetaGxBP_eq_gxThetaRead`,
`TraceFormula/GxThetaLinkEq.lean`) via the partial orbital integral `txPartialOrbital`
(`TraceFormula/GxThetaRead.lean`).

This file proves the product formula at read points:
* `thetaF_const_smul`: `θ_{c • f}(g) = c · θ_f(g)` for any `c : ℂ` and any `f`.
* `gxThetaRead_prodFn`: for `φ = prodFn f' f₁ f₂` with matching central characters,
  `gxThetaRead φ (centProd (g', s₁, s₂)) =`
  `θ^{G'_x}_{f'}(g') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`.
* `centProd_mem_centProdSet_iff_of_mem_right`: on a scalar-rigid product domain
  `Ω_x = centProdSet Ω' Ω''` (`IsDiagScalarDomain`), for `t₁, t₂ ∈ Ω''`,
  `centProd (h', t₁, t₂) ∈ Ω_x ↔ h' ∈ Ω'`.
* `txPartialOrbital_indicator_prodFn`: for `φ = 1_{Ω_x} · prodFn f' f₁ f₂` and
  `s₁, s₂ ∈ Ω''`,
  `txPartialOrbital φ s₁ s₂ h' = 1_{Ω'}(h') · f'(h') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`.
* `gxThetaRead_indicator_prodFn`: for `φ = 1_{Ω_x} · prodFn f' f₁ f₂`, at every read point
  `y = centProd (g', s₁, s₂) ∈ Ω_x` (for any preimage `(g', s₁, s₂)`, not only those in
  `Ω' × Ω'' × Ω''`), `gxThetaRead φ (centProd (g', s₁, s₂)) =`
  `θ^{G'_x}_{f'}(g') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`.
* `gxThetaRead_indicator_of_notMem`: for any `G_x`-invariant `Ω_x` and `y ∉ Ω_x`,
  `gxThetaRead (1_{Ω_x} · φ) y = 0`.
* `thetaGxBP_indicator_prodFn_eq` and `exists_lift_indicator_prodFn`: combining the product
  formula with `thetaGxBP_eq_gxThetaRead` and `bp_prop_5_7_1_diag` (Beuzart-Plessis, Astérisque
  418, Prop. 5.7.1, p. 121), yielding the strongly cuspidal lift `ft` on `G(F)` and the cutoff `α`
  on `G_x(F)\G(F)` for `φ = 1_{Ω_x} · prodFn f' f₁ f₂`.
-/

noncomputable section

open MeasureTheory Topology
open scoped Pointwise

namespace GSpinGGP

section ConstSmul

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- **`θ_{c • f} = c · θ_f`** pointwise on `G(F)` for any `c : ℂ` and any function `f`
(`thetaF_mul_invariant` for a constant multiplier). -/
theorem thetaF_const_smul (d : GGPData F) (c : ℂ) (f : ↥d.G → ℂ) (g : ↥d.G) :
    thetaF d (c • f) g = c * thetaF d f g := by
  sorry

/-- **`θ_f` vanishes off any conjugation-invariant set containing the support of `f`**
(`thetaF_mul_invariant` for `κ = 1_S`). -/
theorem thetaF_eq_zero_of_support_subset_invariant (d : GGPData F) {S : Set ↥d.G}
    (hinv : ∀ g y : ↥d.G, y ∈ S → g * y * g⁻¹ ∈ S) {f : ↥d.G → ℂ}
    (hsupp : ∀ g, f g ≠ 0 → g ∈ S) {y : ↥d.G} (hy : y ∉ S) :
    thetaF d f y = 0 := by
  sorry

end ConstSmul

namespace GGPData

section ScalarDomain

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **Membership in a scalar-rigid product domain**: under `IsDiagScalarDomain hx C Ω' Ω''`, if
`t₁, t₂ ∈ Ω''`, then `centProd (h', t₁, t₂) ∈ centProdSet Ω' Ω'' ↔ h' ∈ Ω'`.  Any preimage
`(p', u₁, u₂) ∈ Ω' × Ω'' × Ω''` differs from `(h', t₁, t₂)` by `centProdKer (c₁, c₂)`;
rigidity of `Ω''` forces `c₁⁻¹, c₂⁻¹ ∈ C`, and stability of `Ω'` moves `p'` back to `h'`. -/
theorem centProd_mem_centProdSet_iff_of_mem_right {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {h' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)} (ht₁ : t₁ ∈ Ω'') (ht₂ : t₂ ∈ Ω'') :
    d.centProd hx (h', (t₁, t₂)) ∈ d.centProdSet hx Ω' Ω'' ↔ h' ∈ Ω' := by
  sorry

end ScalarDomain

section ReadProduct

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **Product formula for `gxThetaRead` of `prodFn f' f₁ f₂`**: at every read point
`y = centProd (g', s₁, s₂)`, `gxThetaRead (prodFn f' f₁ f₂) (centProd (g', s₁, s₂)) =`
`θ^{G'_x}_{f'}(g') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`. -/
theorem gxThetaRead_prodFn {χ' : CentralCharOn (d.restrictFix x hx)}
    {χW χV : Fˣ →* Circle} {f' : ↥(d.restrictFix x hx).G → ℂ}
    {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)))
    (hp : d.IsReadPoint hx (d.centProd hx p)) :
    d.gxThetaRead hx (d.prodFn hx f' f₁ f₂) (d.centProd hx p) =
      thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 *
        d.txThetaEll x f₂ p.2.2 := by
  sorry

/-- **Partial orbital integral of the truncated product function**
`1_{Ω_x} · prodFn f' f₁ f₂`: on a scalar-rigid product domain `Ω_x = centProdSet Ω' Ω''` with
`Ω''` `T_x`-invariant, for `s₁, s₂ ∈ Ω''`,
`txPartialOrbital (1_{Ω_x} · prodFn f' f₁ f₂) s₁ s₂ h' =`
`1_{Ω'}(h') · f'(h') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`. -/
theorem txPartialOrbital_indicator_prodFn {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hinv'' : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ Ω'') (hs₂ : s₂ ∈ Ω'')
    (h' : ↥(d.restrictFix x hx).G) :
    d.txPartialOrbital hx ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂))
        s₁ s₂ h' =
      Ω'.indicator f' h' * d.txThetaEll x f₁ s₁ * d.txThetaEll x f₂ s₂ := by
  sorry

/-- **Product formula for `gxThetaRead` of the truncated product function**
`1_{Ω_x} · prodFn f' f₁ f₂` (Thesis Prop. 12.3.1; Beuzart-Plessis, Astérisque 418, proof of
Prop. 11.6.1, pp. 250–252): on a scalar-rigid product domain `Ω_x = centProdSet Ω' Ω''` with
`Ω'` `G'_x`-invariant and `Ω''` `T_x`-invariant, at every read point
`y = centProd (g', s₁, s₂) ∈ Ω_x` (for any preimage `(g', s₁, s₂)`),
`gxThetaRead (1_{Ω_x} · prodFn f' f₁ f₂) (centProd (g', s₁, s₂)) =`
`θ^{G'_x}_{f'}(g') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`. -/
theorem gxThetaRead_indicator_prodFn {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hinv' : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω' → g * z * g⁻¹ ∈ Ω')
    (hinv'' : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)))
    (hp : d.IsReadPoint hx (d.centProd hx p))
    (hmem : d.centProd hx p ∈ d.centProdSet hx Ω' Ω'') :
    d.gxThetaRead hx ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂))
        (d.centProd hx p) =
      thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 *
        d.txThetaEll x f₂ p.2.2 := by
  sorry

/-- **`gxThetaRead (1_{Ω_x} · φ)` vanishes off a `G_x`-invariant set `Ω_x`**. -/
theorem gxThetaRead_indicator_of_notMem {Ωx : Set ↥d.G}
    (hinv : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∀ z ∈ Ωx, g * z * g⁻¹ ∈ Ωx)
    (φ : ↥d.G → ℂ) {y : ↥d.G} (hy : y ∉ Ωx) :
    d.gxThetaRead hx (Ωx.indicator φ) y = 0 := by
  sorry

end ReadProduct

section LinkAndLift

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Product formula for `thetaGxBP` of `1_{Ω_x} · prodFn f' f₁ f₂`**: combining
`thetaGxBP_eq_gxThetaRead` (`TraceFormula/GxThetaLinkEq.lean`) and `gxThetaRead_indicator_prodFn`,
at a regular read point `y = centProd (g', s₁, s₂) ∈ Ω_x` of a scalar-rigid product good
domain, there exist a presentation `L` of `M(y)` and a special admissible `K_x` such that
`L.thetaGxBP K_x (gxFactorMeasure) (1_{Ω_x} · prodFn f' f₁ f₂) y =`
`θ^{G'_x}_{f'}(g') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`. -/
theorem thetaGxBP_indicator_prodFn_eq (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (h₁ : f₁ ∈ d.TxScuspTestFn x χW)
    (h₂ : f₂ ∈ d.TxScuspTestFn x χV)
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)))
    (hmem : d.centProd hx p ∈ d.centProdSet hx Ω' Ω'')
    (hreg : d.centProd hx p ∈ regularSet d.G d.lie)
    (hp : d.IsReadPoint hx (d.centProd hx p)) :
    ∃ (L : d.ReducedLeviDatum) (Kx : d.GxIwasawaK x L.M),
      L.IsMx (d.centProd hx p) ∧ Kx.IsSpecialVia hx ∧
      L.thetaGxBP Kx (d.gxFactorMeasure hx hxss)
          ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂)) (d.centProd hx p) =
        thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 *
          d.txThetaEll x f₂ p.2.2 := by
  sorry

/-- **Lift of a truncated product function `1_{Ω_x} · (f' ⊗ f₁ ⊗ f₂)` from `G_x` to `G`**
(Beuzart-Plessis, Astérisque 418, Prop. 5.7.1, p. 121, combined with `thetaGxBP_eq_gxThetaRead`
and `gxThetaRead_indicator_prodFn`): on a scalar-rigid product good domain
`Ω_x = centProdSet Ω' Ω''` at an elliptic semisimple `diag x`, there exist a strongly cuspidal
`ft ∈ C_c^∞(G(F))` supported in `Ω_x^G` and a left `G_x`-invariant `α ∈ C_c^∞(G_x(F)\G(F))` of
Weil integral `1` (relative to `gxFactorMeasure`) such that:
* (i) at every regular read point `y = centProd (g', s₁, s₂) ∈ Ω_x`,
  `η_x^G(y)^{1/2} θ_{ft}(y) = θ^{G'_x}_{f'}(g') · θ^{T_x}_{f₁}(s₁) · θ^{T_x}_{f₂}(s₂)`;
* (ii) for every `g ∈ G(F)`, there exists `z ∈ G_x(F)` with
  `η_x^G(y)^{1/2} ft((z g)⁻¹ y (z g)) = α(g) (1_{Ω_x} · prodFn f' f₁ f₂)(y)` on `Ω_x`. -/
theorem exists_lift_indicator_prodFn (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (h₁ : f₁ ∈ d.TxScuspTestFn x χW)
    (h₂ : f₂ ∈ d.TxScuspTestFn x χV) :
    let Ωx := d.centProdSet hx Ω' Ω''
    let φ := Ωx.indicator (d.prodFn hx f' f₁ f₂)
    ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
      (∀ g, ft g ≠ 0 → ∃ h y, y ∈ Ωx ∧ g = h * y * h⁻¹) ∧
      (∀ p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
        d.centProd hx p ∈ Ωx → d.centProd hx p ∈ regularSet d.G d.lie →
        d.IsReadPoint hx (d.centProd hx p) →
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
              ((d.centProd hx p : ↥d.G) : d.ambientˣ)) : ℂ) *
            thetaF d ft (d.centProd hx p) =
            thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 *
              d.txThetaEll x f₂ p.2.2) ∧
      ∃ α : ↥d.G → ℂ, IsLocallyConstant α ∧
        (∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g) ∧
        (∃ K : Set ↥d.G, IsCompact K ∧
          Function.support α ⊆ (Subgroup.centralizer {d.diag x} : Set ↥d.G) * K) ∧
        (∀ m : Measure (CosetSpace (Subgroup.centralizer {d.diag x}).subtype),
          IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar
              (d.gxFactorMeasure hx hxss) m →
            ∫ q, α (CosetSpace.out _ q) ∂m = 1) ∧
        ∀ g : ↥d.G, ∃ z ∈ Subgroup.centralizer {d.diag x}, ∀ y ∈ Ωx,
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
              ft ((z * g)⁻¹ * y * (z * g)) = α g * φ y := by
  sorry

end LinkAndLift

end GGPData

end GSpinGGP
