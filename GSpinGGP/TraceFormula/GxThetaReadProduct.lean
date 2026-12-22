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
    thetaF d (c • f) g = c * thetaF d f g :=
  thetaF_mul_invariant (κ := fun _ => c) (fun _ _ => rfl) f g

/-- **`θ_f` vanishes off any conjugation-invariant set containing the support of `f`**
(`thetaF_mul_invariant` for `κ = 1_S`). -/
theorem thetaF_eq_zero_of_support_subset_invariant (d : GGPData F) {S : Set ↥d.G}
    (hinv : ∀ g y : ↥d.G, y ∈ S → g * y * g⁻¹ ∈ S) {f : ↥d.G → ℂ}
    (hsupp : ∀ g, f g ≠ 0 → g ∈ S) {y : ↥d.G} (hy : y ∉ S) :
    thetaF d f y = 0 := by
  classical
  let κ : ↥d.G → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hκ : ∀ g z : ↥d.G, κ (g⁻¹ * z * g) = κ z := fun g z => by
    have hiff : g⁻¹ * z * g ∈ S ↔ z ∈ S :=
      ⟨fun h => by
        have h' := hinv g _ h
        rwa [show g * (g⁻¹ * z * g) * g⁻¹ = z by group] at h',
      fun h => by simpa using hinv g⁻¹ z h⟩
    by_cases hz : z ∈ S
    · simp only [κ, Set.indicator_of_mem (hiff.2 hz), Set.indicator_of_mem hz]
    · simp only [κ, Set.indicator_of_notMem (mt hiff.1 hz), Set.indicator_of_notMem hz]
  have hmul : κ * f = f := by
    funext z
    by_cases hz : z ∈ S
    · simp [κ, Set.indicator_of_mem hz]
    · have hf0 : f z = 0 := by_contra fun hne => hz (hsupp z hne)
      simp [κ, Set.indicator_of_notMem hz, hf0]
  rw [← hmul, thetaF_mul_invariant hκ f y]
  simp [κ, Set.indicator_of_notMem hy]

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
  refine ⟨?_, fun hh' => ⟨(h', (t₁, t₂)), ⟨hh', ht₁, ht₂⟩, rfl⟩⟩
  rintro ⟨⟨p', u₁, u₂⟩, ⟨hp', hu₁, hu₂⟩, heq⟩
  have hk : d.centProd hx ((h', (t₁, t₂))⁻¹ * (p', (u₁, u₂))) = 1 := by
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  obtain ⟨⟨c₁, c₂⟩, hker⟩ := d.exists_eq_centProdKer hx hk
  have hpeq : (p', (u₁, u₂)) = (h', (t₁, t₂)) * d.centProdKer hx (c₁, c₂) := by
    rw [← hker]; group
  have hp'eq : p' = h' * (d.restrictFix x hx).scalarPair c₁ c₂ := congrArg Prod.fst hpeq
  have hu₁eq : u₁ = t₁ * d.txScalar x c₁⁻¹ := congrArg (fun q => q.2.1) hpeq
  have hu₂eq : u₂ = t₂ * d.txScalar x c₂⁻¹ := congrArg (fun q => q.2.2) hpeq
  have hcommT : ∀ (c : Fˣ) (t : ↥(d.torusOf x)), t * d.txScalar x c = d.txScalar x c * t :=
    fun c t => Subtype.ext (by
      simp only [Subgroup.coe_mul, coe_txScalar]
      exact Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) _)
  rw [hcommT] at hu₁eq hu₂eq
  have hc₁ : c₁⁻¹ ∈ C := hc.mem_of_txScalar_mul_mem_right c₁⁻¹ t₁ ht₁ (hu₁eq ▸ hu₁)
  have hc₂ : c₂⁻¹ ∈ C := hc.mem_of_txScalar_mul_mem_right c₂⁻¹ t₂ ht₂ (hu₂eq ▸ hu₂)
  have hh'eq : (d.restrictFix x hx).scalarPair c₁⁻¹ c₂⁻¹ * p' = h' := by
    rw [hp'eq, ← mul_assoc,
      (Subgroup.mem_center_iff.mp ((d.restrictFix x hx).AG_le_center
        ((d.restrictFix x hx).scalarPair_mem_AG c₁⁻¹ c₂⁻¹)) h').symm,
      mul_assoc, (d.restrictFix x hx).scalarPair_mul_scalarPair, inv_mul_cancel, inv_mul_cancel]
    have h1 : (d.restrictFix x hx).scalarPair 1 1 = 1 := by
      simp only [scalarPair, map_one, Prod.mk_one_one]
    rw [h1, mul_one]
  rw [← hh'eq]
  exact hc.scalarPair_mul_mem_left c₁⁻¹ hc₁ c₂⁻¹ hc₂ p' hp'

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
  rw [d.gxThetaRead_centProd _ p hp]
  have hΦ : d.txPartialOrbital hx (d.prodFn hx f' f₁ f₂) p.2.1 p.2.2 =
      (d.txThetaEll x f₁ p.2.1 * d.txThetaEll x f₂ p.2.2) • f' := by
    funext h'
    rw [txPartialOrbital_prodFn hf' h₁ h₂ hχ p.2.1 p.2.2 h', Pi.smul_apply, smul_eq_mul]
    ring
  rw [hΦ, thetaF_const_smul]
  ring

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
  have hmem'' : ∀ {s : ↥(d.torusOf x)}, s ∈ Ω'' → ∀ y : ↥(d.torusOf x), y⁻¹ * s * y ∈ Ω'' :=
    fun hs y => by simpa using hinv'' y⁻¹ _ hs
  have hind : ∀ {a b : ↥(d.torusOf x)}, a ∈ Ω'' → b ∈ Ω'' →
      (d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂) (d.centProd hx (h', (a, b))) =
        Ω'.indicator f' h' * f₁ a * f₂ b := fun {a b} ha hb => by
    by_cases hh' : h' ∈ Ω'
    · rw [Set.indicator_of_mem ((centProd_mem_centProdSet_iff_of_mem_right hc ha hb).2 hh'),
        Set.indicator_of_mem hh', prodFn_centProd hf' h₁ h₂ hχ]
    · rw [Set.indicator_of_notMem (mt (centProd_mem_centProdSet_iff_of_mem_right hc ha hb).1 hh'),
        Set.indicator_of_notMem hh', zero_mul, zero_mul]
  unfold txPartialOrbital txThetaEll
  have houter : ∀ q₁ : d.TorusQuot (d.torusOf x),
      d.txOrbitFn x (fun a => ∫ q₂, d.txOrbitFn x
        (fun b => (d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂)
          (d.centProd hx (h', (a, b)))) s₂ q₂ ∂d.txQuotMeasure x) s₁ q₁ =
      Ω'.indicator f' h' * d.txOrbitFn x f₁ s₁ q₁ *
        (∫ q₂, d.txOrbitFn x f₂ s₂ q₂ ∂d.txQuotMeasure x) := fun q₁ => by
    induction q₁ using QuotientGroup.induction_on with
    | H y₁ =>
      have ha : y₁⁻¹ * s₁ * y₁ ∈ Ω'' := hmem'' hs₁ y₁
      rw [txOrbitFn_mk, txOrbitFn_mk]
      have hinner : ∀ q₂ : d.TorusQuot (d.torusOf x),
          d.txOrbitFn x (fun b => (d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂)
            (d.centProd hx (h', (y₁⁻¹ * s₁ * y₁, b)))) s₂ q₂ =
          (Ω'.indicator f' h' * f₁ (y₁⁻¹ * s₁ * y₁)) * d.txOrbitFn x f₂ s₂ q₂ := fun q₂ => by
        induction q₂ using QuotientGroup.induction_on with
        | H y₂ =>
          rw [txOrbitFn_mk, txOrbitFn_mk]
          exact hind ha (hmem'' hs₂ y₂)
      simp_rw [hinner, integral_const_mul]
  simp_rw [houter, integral_mul_const, integral_const_mul]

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
  classical
  obtain ⟨q, ⟨hq₁, hq₂, hq₃⟩, hq⟩ := hmem
  -- Step 1: evaluate at the preimage `q ∈ Ω' × Ω'' × Ω''`
  have hval_q : d.gxThetaRead hx ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂))
        (d.centProd hx q) =
      thetaF (d.restrictFix x hx) f' q.1 * d.txThetaEll x f₁ q.2.1 *
        d.txThetaEll x f₂ q.2.2 := by
    rw [d.gxThetaRead_centProd _ q (hq.symm ▸ hp)]
    have hΦ : d.txPartialOrbital hx ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂))
        q.2.1 q.2.2 = (d.txThetaEll x f₁ q.2.1 * d.txThetaEll x f₂ q.2.2) • Ω'.indicator f' := by
      funext h'
      rw [txPartialOrbital_indicator_prodFn hinv'' hc hf' h₁ h₂ hχ hq₂ hq₃ h',
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hΦ, thetaF_const_smul]
    let κ : ↥(d.restrictFix x hx).G → ℂ := Ω'.indicator (fun _ => (1 : ℂ))
    have hκ : ∀ g z : ↥(d.restrictFix x hx).G, κ (g⁻¹ * z * g) = κ z := fun g z => by
      have hiff : g⁻¹ * z * g ∈ Ω' ↔ z ∈ Ω' :=
        ⟨fun h => by
          have h' := hinv' g _ h
          rwa [show g * (g⁻¹ * z * g) * g⁻¹ = z by group] at h',
        fun h => by simpa using hinv' g⁻¹ z h⟩
      by_cases hz : z ∈ Ω'
      · simp only [κ, Set.indicator_of_mem (hiff.2 hz), Set.indicator_of_mem hz]
      · simp only [κ, Set.indicator_of_notMem (mt hiff.1 hz), Set.indicator_of_notMem hz]
    have hmul : Ω'.indicator f' = κ * f' := by
      funext z
      by_cases hz : z ∈ Ω'
      · simp [κ, Set.indicator_of_mem hz]
      · simp [κ, Set.indicator_of_notMem hz]
    rw [hmul, thetaF_mul_invariant hκ f' q.1]
    simp only [κ, Set.indicator_of_mem hq₁, one_mul]
    ring
  -- Step 2: transfer from `q` to the arbitrary preimage `p` via the kernel of `centProd`
  rw [← hq, hval_q]
  have hk : d.centProd hx (q⁻¹ * p) = 1 := by rw [map_mul, map_inv, hq, inv_mul_cancel]
  obtain ⟨⟨c₁, c₂⟩, hker⟩ := d.exists_eq_centProdKer hx hk
  have hpeq : p = q * d.centProdKer hx (c₁, c₂) := by rw [← hker]; group
  have hp1 : p.1 = (d.restrictFix x hx).scalarPair c₁ c₂ * q.1 := by
    have h := congrArg Prod.fst hpeq
    change p.1 = q.1 * (d.restrictFix x hx).scalarPair c₁ c₂ at h
    rw [h]
    exact Subgroup.mem_center_iff.mp ((d.restrictFix x hx).AG_le_center
      ((d.restrictFix x hx).scalarPair_mem_AG c₁ c₂)) q.1
  have hcommT : ∀ (c : Fˣ) (t : ↥(d.torusOf x)), t * d.txScalar x c = d.txScalar x c * t :=
    fun c t => Subtype.ext (by
      simp only [Subgroup.coe_mul, coe_txScalar]
      exact Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) _)
  have hp2 : p.2.1 = d.txScalar x c₁⁻¹ * q.2.1 := by
    have h := congrArg (fun r => r.2.1) hpeq
    change p.2.1 = q.2.1 * d.txScalar x c₁⁻¹ at h
    rw [h, hcommT]
  have hp3 : p.2.2 = d.txScalar x c₂⁻¹ * q.2.2 := by
    have h := congrArg (fun r => r.2.2) hpeq
    change p.2.2 = q.2.2 * d.txScalar x c₂⁻¹ at h
    rw [h, hcommT]
  rw [hp1, hp2, hp3,
    thetaF_mul_AG_of_isChiEquivariant χ' hf'
      ⟨(d.restrictFix x hx).scalarPair c₁ c₂, (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ q.1,
    txThetaEll_txScalar_mul h₁, txThetaEll_txScalar_mul h₂, hχ c₁ c₂,
    map_inv, inv_inv, map_inv, inv_inv]
  have hcancel : (((χW c₁ * χV c₂)⁻¹ : Circle) : ℂ) * ((χW c₁ : Circle) : ℂ) *
      ((χV c₂ : Circle) : ℂ) = 1 := by
    rw [mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  calc thetaF (d.restrictFix x hx) f' q.1 * d.txThetaEll x f₁ q.2.1 *
        d.txThetaEll x f₂ q.2.2
      = ((((χW c₁ * χV c₂)⁻¹ : Circle) : ℂ) * ((χW c₁ : Circle) : ℂ) *
          ((χV c₂ : Circle) : ℂ)) *
          (thetaF (d.restrictFix x hx) f' q.1 * d.txThetaEll x f₁ q.2.1 *
            d.txThetaEll x f₂ q.2.2) := by rw [hcancel, one_mul]
    _ = _ := by ring

/-- **`gxThetaRead (1_{Ω_x} · φ)` vanishes off a `G_x`-invariant set `Ω_x`**. -/
theorem gxThetaRead_indicator_of_notMem {Ωx : Set ↥d.G}
    (hinv : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∀ z ∈ Ωx, g * z * g⁻¹ ∈ Ωx)
    (φ : ↥d.G → ℂ) {y : ↥d.G} (hy : y ∉ Ωx) :
    d.gxThetaRead hx (Ωx.indicator φ) y = 0 := by
  by_cases hread : d.IsReadPoint hx y
  · rcases hread with ⟨p, rfl, hp1, hp2, hp3⟩
    rw [d.gxThetaRead_centProd _ p ⟨p, rfl, hp1, hp2, hp3⟩]
    -- Step 1: every `centProd q` commutes with `diag x`.
    have hcomm_diag : ∀ q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
        d.centProd hx q * d.diag x = d.diag x * d.centProd hx q := fun q => by
      set xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩
      have hdiag : d.diag x = d.centProd hx (1, (xT, xT)) := (d.centProd_one_torus hx xT).symm
      rw [hdiag, ← map_mul, ← map_mul]
      congr 1
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 q.2.1.property.1)
      · exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 q.2.2.property.1)
    -- Step 2: define the `G'_x`-invariant slice `S` supporting `txPartialOrbital`, with `p.1 ∉ S`.
    let S : Set ↥(d.restrictFix x hx).G :=
      {h' | ∃ s₁ s₂ : ↥(d.torusOf x),
        d.centProd hx (h', (s₁⁻¹ * p.2.1 * s₁, s₂⁻¹ * p.2.2 * s₂)) ∈ Ωx}
    have hSinv : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ S → g * z * g⁻¹ ∈ S := by
      rintro g z ⟨s₁, s₂, hmem⟩
      refine ⟨s₁, s₂, ?_⟩
      have hconj := hinv (d.centProd hx (g, (1, 1))) (hcomm_diag _) _ hmem
      have heq : d.centProd hx (g, (1, 1)) *
          d.centProd hx (z, (s₁⁻¹ * p.2.1 * s₁, s₂⁻¹ * p.2.2 * s₂)) *
          (d.centProd hx (g, (1, 1)))⁻¹ =
          d.centProd hx (g * z * g⁻¹, (s₁⁻¹ * p.2.1 * s₁, s₂⁻¹ * p.2.2 * s₂)) := by
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1
        exact Prod.ext rfl (Prod.ext (by simp) (by simp))
      rwa [heq] at hconj
    have hSsupp : ∀ h' : ↥(d.restrictFix x hx).G,
        d.txPartialOrbital hx (Ωx.indicator φ) p.2.1 p.2.2 h' ≠ 0 → h' ∈ S := by
      intro h' hne
      by_contra hnotS
      apply hne
      unfold txPartialOrbital
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q₁ => ?_)
      induction q₁ using QuotientGroup.induction_on with
      | H s₁ =>
        rw [txOrbitFn_mk]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q₂ => ?_)
        induction q₂ using QuotientGroup.induction_on with
        | H s₂ =>
          rw [txOrbitFn_mk]
          exact Set.indicator_of_notMem (fun hmem => hnotS ⟨s₁, s₂, hmem⟩) _
    have hp1_notS : p.1 ∉ S := by
      rintro ⟨s₁, s₂, hmem⟩
      have hconj := hinv (d.centProd hx (1, (s₁, s₂))) (hcomm_diag _) _ hmem
      have heq : d.centProd hx (1, (s₁, s₂)) *
          d.centProd hx (p.1, (s₁⁻¹ * p.2.1 * s₁, s₂⁻¹ * p.2.2 * s₂)) *
          (d.centProd hx (1, (s₁, s₂)))⁻¹ = d.centProd hx p := by
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1
        refine Prod.ext (by simp) (Prod.ext ?_ ?_)
        · change s₁ * (s₁⁻¹ * p.2.1 * s₁) * s₁⁻¹ = p.2.1; group
        · change s₂ * (s₂⁻¹ * p.2.2 * s₂) * s₂⁻¹ = p.2.2; group
      rw [heq] at hconj
      exact hy hconj
    exact thetaF_eq_zero_of_support_subset_invariant (d.restrictFix x hx) hSinv hSsupp hp1_notS
  · exact d.gxThetaRead_of_not_isReadPoint _ hread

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
  have hW' : ¬ IsHypPlane (d.restrictFix x hx).QW :=
    not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet d hW hxss hx hell
  have hV' : ¬ IsHypPlane (d.restrictFix x hx).QV :=
    not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet d hV hxss hx hell
  have hφc := hP.hasCompactSupport_indicator_prodFn_of_mem hW' hV' hf' h₁ h₂
  have hφlc := isLocallyConstant_indicator_prodFn_centralizer hxss
    hP.isGoodDomain.isOpen hP.isGoodDomain.isClosed hf'.2.1 h₁.2.1 h₂.2.1 hχ hf'.1 h₁.1 h₂.1
  obtain ⟨L, Kx, hL, hKx, hlink⟩ :=
    thetaGxBP_eq_gxThetaRead d hx hW hV hxss hell hφc hφlc hreg hp
  refine ⟨L, Kx, hL, hKx, hlink.trans ?_⟩
  exact gxThetaRead_indicator_prodFn hP.conj_mem_left hP.conj_mem_right hc
    hf'.2.1 h₁.2.1 h₂.2.1 hχ p hp hmem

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
  intro Ωx φ
  have hW' : ¬ IsHypPlane (d.restrictFix x hx).QW :=
    not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet d hW hxss hx hell
  have hV' : ¬ IsHypPlane (d.restrictFix x hx).QV :=
    not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet d hV hxss hx hell
  have hφc : HasCompactSupport φ :=
    hP.hasCompactSupport_indicator_prodFn_of_mem hW' hV' hf' h₁ h₂
  have hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z :=
    isLocallyConstant_indicator_prodFn_centralizer hxss
      hP.isGoodDomain.isOpen hP.isGoodDomain.isClosed hf'.2.1 h₁.2.1 h₂.2.1 hχ hf'.1 h₁.1 h₂.1
  have hφΩ : ∀ g, φ g ≠ 0 → g ∈ Ωx := fun _ hg => (Set.indicator_apply_ne_zero.1 hg).1
  have hφsc : d.IsGxStronglyCuspidal x φ :=
    isGxStronglyCuspidal_indicator_prodFn_of_isGoodDomain d hx hxss hP.isGoodDomain hχ
      hf' h₁ h₂ hφc
  obtain ⟨K, -, hKc, hKconj⟩ := hP.exists_isCompact hxss
  obtain ⟨ft, hft, hftsc, hftsupp, hfttheta, α, hαlc, hαinv, hαsupp, hαint, hαpt⟩ :=
    bp_prop_5_7_1_diag d hx hW hV hxss hell hP.isGoodDomain hP.diag_mem
      ⟨K, hKc, hKconj⟩ hφΩ hφc hφlc hφsc (d.gxFactorMeasure hx hxss)
  refine ⟨ft, hft, hftsc, hftsupp, fun p hmem hreg hp => ?_,
    α, hαlc, hαinv, hαsupp, hαint, hαpt⟩
  obtain ⟨L, Kx, hL, hKx, hval⟩ :=
    thetaGxBP_indicator_prodFn_eq d hx hW hV hxss hell hP hc hχ hf' h₁ h₂ p hmem hreg hp
  exact (hfttheta _ hmem hreg L Kx hL hKx).trans hval

end LinkAndLift

end GGPData

end GSpinGGP
