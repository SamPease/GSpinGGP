/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentJacobianRatio
import GSpinGGP.TraceFormula.HDescentLift
import GSpinGGP.TraceFormula.HDescentProduct

/-!
# The inner integral of the descent of `J`, for tensors on `G'_x × T_x × T_x`

Let `x ∈ GSpin(W)(F)` be semisimple.  `centProd` maps `G'_x(F) × T_x(F) × T_x(F)` onto `G_x(F)` and
`H'_x(F) × T_x(F)` onto `H_x(F)`, `(h', t) ↦ ι(h') diag(t)`.  If `φ` is a tensor `f' ⊗ f₁ ⊗ f₂`
through `centProd`, then, since `η^H_x (η^G_x)^{-1/2} = Δ^{-1/2}` on `H_x(F)`
(`sqrt_descentJac_lie_hxProd`), the integral over `H̄_x̄(F)` separates
(`descentInner_descentTwist_centProd`):

  `I_{φ'}(centProd (g', t₁, t₂))`
    `= K(f', g') ∫_{T_x(F)/F^×} Δ(t)^{-1/2} f₁(t₁⁻¹ t t₁) f₂(t₂⁻¹ t t₂) dt`,

where `φ' = (η^G_x)^{-1/2} φ` and `K(f', ·)` is the kernel of `J` for the datum of `G'_x`.  This is
Beuzart-Plessis, Astérisque 418, (11.6.3), last equality, p. 251, before the integration over
`H_x(F)\G_x(F)` (Thesis, proof of Prop 12.3.1).

The statements are the same for `F = ℝ` and `F = ℂ`.  Those about `G'_x` are given for
`[PAdicField F]` because `hxProd` and `sqrt_descentJac_lie_hxProd` are.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

attribute [local instance 1100] normal_AGHinH_restrictFix locallyCompactSpace_HmodAGH_restrictFix
  secondCountableTopology_HmodAGH_restrictFix borelSpace_HmodAGH_restrictFix
  measurableSpace_HmodAGH_restrictFix

/-- The factor of the descent of `J` on `T_x`:
`Δ(t)^{-1/2} f₁(t₁⁻¹ t t₁) f₂(t₂⁻¹ t t₂)`, `t ∈ T_x(F)`. -/
def txDescentIntegrand {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}
    {x : ↥(GSpin d.QW)} (f₁ f₂ : ↥(d.torusOf x) → ℂ) (t₁ t₂ t : ↥(d.torusOf x)) : ℂ :=
  (Real.sqrt (deltaGGP d t) : ℂ)⁻¹ * (f₁ (t₁⁻¹ * t * t₁) * f₂ (t₂⁻¹ * t * t₂))

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
  {Ωx : Set ↥d.G} {χ : CentralCharOn d} {ψ : NontrivialAddChar F} {φ : ↥d.G → ℂ}
  {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}

private theorem coe_hxProd_eq_centProd (h' : ↥(d.restrictFix x hx).H) (t : ↥(d.torusOf x)) :
    ((d.hxProd hx (h', t) : ↥d.H) : ↥d.G) =
      d.centProd hx ((h' : ↥(d.restrictFix x hx).G), (t, t)) := rfl

/-- `ξ` is trivial on the diagonal `GSpin(W)(F) ⊆ H(F)`. -/
theorem xi_diagToH (a : ↥(GSpin d.QW)) : d.xi ψ.toAddChar (d.diagToH a) = 1 := by
  rw [xi, d.lam_eq_zero_of_eq_diag (a := a) rfl, AddChar.map_zero_eq_one, Circle.coe_one]

/-- `ξ(ι(h') diag(t)) = ξ'(h')`. -/
private theorem xi_hxProd (h' : ↥(d.restrictFix x hx).H) (t : ↥(d.torusOf x)) :
    d.xi ψ.toAddChar (d.hxProd hx (h', t) : ↥d.H) =
      (d.restrictFix x hx).xi ψ.toAddChar h' := by
  have e : (d.hxProd hx (h', t) : ↥d.H) = d.fixEmbedH hx h' * d.diagToH t := rfl
  rw [e, d.xi_mul, d.fixEmbed_xi hx, xi_diagToH, mul_one]

/-- **The integrand of `I_{φ'}` at `centProd (g', t₁, t₂)` and `ι(h') diag(t)`** is the product of
the integrand of `K(f', g')` at `h'` and of `txDescentIntegrand` at `t`. -/
theorem descentIntegrand_descentTwist_hxProd
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hφ : ∀ p, φ (d.centProd hx p) = f' p.1 * f₁ p.2.1 * f₂ p.2.2)
    (hsupp : ∀ h ∈ d.HxSub x, ∀ g ∈ Subgroup.centralizer {d.diag x},
      φ (g⁻¹ * h * g) ≠ 0 → h ∈ d.descentDomainH Ωx)
    (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) (h' : ↥(d.restrictFix x hx).H)
    (t : ↥(d.torusOf x)) :
    d.descentIntegrand x Ωx ψ (d.descentTwist x φ) (d.centProd hx (g', (t₁, t₂)))
        (d.hxProd hx (h', t)) =
      kernelIntegrand (d.restrictFix x hx) ψ f' g' h' * txDescentIntegrand f₁ f₂ t₁ t₂ t := by
  set g := d.centProd hx (g', (t₁, t₂))
  have hg : g ∈ Subgroup.centralizer {d.diag x} := by
    rw [← d.range_centProd hx hss]; exact ⟨_, rfl⟩
  have hval : φ (g⁻¹ * ((d.hxProd hx (h', t) : ↥d.H) : ↥d.G) * g) =
      f' (g'⁻¹ * h' * g') * (f₁ (t₁⁻¹ * t * t₁) * f₂ (t₂⁻¹ * t * t₂)) := by
    rw [coe_hxProd_eq_centProd, ← map_inv, ← map_mul, ← map_mul, hφ, mul_assoc]
    rfl
  by_cases hh : (d.hxProd hx (h', t) : ↥d.H) ∈ d.descentDomainH Ωx
  · have h0 := descentJac_lie_ne_zero_of_mem_descentDomainH hΩ.descentJac_ne_zero hh
    have hη := descentJac_lieHZero_ne_zero_of_mem_descentDomainH hΩ.descentJac_ne_zero hh
    rw [descentIntegrand_of_mem hh, kernelIntegrand, descentTwist_conj hg, hval, xi_hxProd,
      kernelIntegrand, txDescentIntegrand]
    have hs := sqrt_descentJac_lie_hxProd hss hx h' t h0
    change √(descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      (((d.hxProd hx (h', t) : ↥d.H) : ↥d.G) : d.ambientˣ)) = _ at hs
    rw [hs]
    change (descentJac d.lieHZero ((d.diag x : ↥d.G) : d.ambientˣ) _ : ℂ) * _ = _
    have hη' : (descentJac d.lieHZero ((d.diag x : ↥d.G) : d.ambientˣ)
      (d.hUnit (d.hxProd hx (h', t))) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη
    push_cast
    rw [mul_inv]
    field_simp
  · have h0 : f' (g'⁻¹ * h' * g') * (f₁ (t₁⁻¹ * t * t₁) * f₂ (t₂⁻¹ * t * t₂)) = 0 := by
      rw [← hval]
      by_contra h
      exact hh (hsupp _ (d.hxProd hx (h', t)).2 g hg h)
    rw [descentIntegrand_of_notMem hh, kernelIntegrand, txDescentIntegrand]
    linear_combination (-(d.restrictFix x hx).xi ψ.toAddChar h' *
      (Real.sqrt (deltaGGP d t) : ℂ)⁻¹) * h0

/-- `hxbEquiv` at `([h'], [t])` is the class of `ι(h') diag(t)`. -/
private theorem coe_hxbEquiv
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (p : (d.restrictFix x hx).HmodAGH × d.TorusQuot (d.torusOf x)) :
    ((d.hxbEquiv hx hss p : ↥(d.HxbSub x)) : d.HmodAGH) =
      QuotientGroup.mk (d.hxProd hx (Quotient.out p.1, Quotient.out p.2) : ↥d.H) := by
  obtain ⟨q, s⟩ := p
  induction q using QuotientGroup.induction_on with | H h =>
  induction s using QuotientGroup.induction_on with | H t =>
  conv_lhs => rw [← QuotientGroup.out_eq' (QuotientGroup.mk h : (d.restrictFix x hx).HmodAGH),
    ← QuotientGroup.out_eq' (QuotientGroup.mk t : d.TorusQuot (d.torusOf x))]
  rfl

/-- For `g ∈ G_x(F)` the integrand of `I_{φ'}(g)` is `(η^G_x)^{-1/2}` times that of `I_φ(g)`. -/
private theorem descentIntegrand_descentTwist {g : ↥d.G}
    (hg : g ∈ Subgroup.centralizer {d.diag x}) (h : ↥d.H) :
    d.descentIntegrand x Ωx ψ (d.descentTwist x φ) g h =
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit h)) : ℂ)⁻¹ *
        d.descentIntegrand x Ωx ψ φ g h := by
  by_cases hh : h ∈ d.descentDomainH Ωx
  · rw [descentIntegrand_of_mem hh, descentIntegrand_of_mem hh, kernelIntegrand, kernelIntegrand,
      descentTwist_conj hg]
    ring
  · rw [descentIntegrand_of_notMem hh, descentIntegrand_of_notMem hh, mul_zero]

/-- For `g ∈ G_x(F)` the integrand of `I_{φ'}(g)` depends only on the class of `h` modulo
`A_{G,H}(F)`. -/
private theorem descentIntegrand_descentTwist_eq_of_mk_eq (hφχ : IsChiEquivariant d χ φ)
    {g : ↥d.G} (hg : g ∈ Subgroup.centralizer {d.diag x}) {h k : ↥d.H}
    (hhk : (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k) :
    d.descentIntegrand x Ωx ψ (d.descentTwist x φ) g h =
      d.descentIntegrand x Ωx ψ (d.descentTwist x φ) g k := by
  rw [descentIntegrand_descentTwist hg, descentIntegrand_descentTwist hg,
    descentIntegrand_eq_of_mk_eq hφχ g hhk]
  obtain ⟨a, ha, rfl⟩ := exists_eq_mul_of_mk_eq hhk
  obtain ⟨c, hc⟩ := exists_eq_diag_scalar_of_mem_AGH (Subgroup.mem_subgroupOf.1 ha)
  have e : d.hUnit (a * h) =
      ((d.diag (scalarGSpin d.QW c) : ↥d.G) : d.ambientˣ) * d.hUnit h := by
    simp only [hUnit, Subgroup.coe_mul, hc]
  rw [e, descentJac_central_mul d.lie (d.diag_scalarGSpin_commute c)]

/-- `descentIntegrand_descentTwist_hxProd` at a representative of the class of `ι(h') diag(t)`.
(This step and the next are kept apart: elaborating them as one is much slower.) -/
private theorem descentIntegrand_descentTwist_out
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hφχ : IsChiEquivariant d χ φ)
    (hφ : ∀ p, φ (d.centProd hx p) = f' p.1 * f₁ p.2.1 * f₂ p.2.2)
    (hsupp : ∀ h ∈ d.HxSub x, ∀ g ∈ Subgroup.centralizer {d.diag x},
      φ (g⁻¹ * h * g) ≠ 0 → h ∈ d.descentDomainH Ωx)
    (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) {y : d.HmodAGH}
    {h' : ↥(d.restrictFix x hx).H} {t : ↥(d.torusOf x)}
    (hy : y = QuotientGroup.mk (d.hxProd hx (h', t) : ↥d.H)) :
    d.descentIntegrand x Ωx ψ (d.descentTwist x φ) (d.centProd hx (g', (t₁, t₂)))
        (Quotient.out y) =
      kernelIntegrand (d.restrictFix x hx) ψ f' g' h' * txDescentIntegrand f₁ f₂ t₁ t₂ t := by
  rw [← descentIntegrand_descentTwist_hxProd hss hΩ hφ hsupp g' t₁ t₂ h' t]
  exact descentIntegrand_descentTwist_eq_of_mk_eq hφχ
    (by rw [← d.range_centProd hx hss]; exact ⟨_, rfl⟩) ((Quotient.out_eq y).trans hy)

/-- `descentIntegrand_descentTwist_hxProd` at a point of `H̄_x̄(F)` given by `hxbEquiv`. -/
private theorem descentIntegrand_descentTwist_hxbEquiv
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hφχ : IsChiEquivariant d χ φ)
    (hφ : ∀ p, φ (d.centProd hx p) = f' p.1 * f₁ p.2.1 * f₂ p.2.2)
    (hsupp : ∀ h ∈ d.HxSub x, ∀ g ∈ Subgroup.centralizer {d.diag x},
      φ (g⁻¹ * h * g) ≠ 0 → h ∈ d.descentDomainH Ωx)
    (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x))
    (p : (d.restrictFix x hx).HmodAGH × d.TorusQuot (d.torusOf x)) :
    d.descentIntegrand x Ωx ψ (d.descentTwist x φ) (d.centProd hx (g', (t₁, t₂)))
        (Quotient.out ((d.hxbEquiv hx hss p : ↥(d.HxbSub x)) : d.HmodAGH)) =
      kernelIntegrand (d.restrictFix x hx) ψ f' g' (Quotient.out p.1) *
        txDescentIntegrand f₁ f₂ t₁ t₂ (Quotient.out p.2) :=
  descentIntegrand_descentTwist_out hss hΩ hφχ hφ hsupp g' t₁ t₂ (coe_hxbEquiv hss p)

/-- **The integral over `H̄_x̄(F)` for a tensor** (Beuzart-Plessis, Astérisque 418, (11.6.3), last
equality, p. 251): if `φ` is `f' ⊗ f₁ ⊗ f₂` through `centProd`, and the conjugates of `φ` under
`G_x(F)` vanish on `H_x(F)` outside `Ω = A_{G,H}(F) (Ω_x ∩ H(F))`, then
`I_{φ'}(centProd (g', t₁, t₂)) = K(f', g') ∫_{T_x(F)/F^×} Δ(t)^{-1/2} f₁(t₁⁻¹tt₁) f₂(t₂⁻¹tt₂) dt`,
`φ' = (η^G_x)^{-1/2} φ`, for the measure on `H̄_x̄(F)` that is the image of the product of the Haar
measure of `H'_x(F)/A_{G'_x,H'_x}(F)` and `μT`.  No integrability is assumed. -/
theorem descentInner_descentTwist_centProd
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hφχ : IsChiEquivariant d χ φ)
    (hφ : ∀ p, φ (d.centProd hx p) = f' p.1 * f₁ p.2.1 * f₂ p.2.2)
    (hsupp : ∀ h ∈ d.HxSub x, ∀ g ∈ Subgroup.centralizer {d.diag x},
      φ (g⁻¹ * h * g) ≠ 0 → h ∈ d.descentDomainH Ωx)
    (μT : Measure (d.TorusQuot (d.torusOf x))) [μT.IsHaarMeasure]
    (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.descentInner x Ωx ψ (d.descentTwist x φ)
        (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod μT).map (d.hxbEquiv hx hss))
        (QuotientGroup.mk (d.centProd hx (g', (t₁, t₂)))) =
      kernelK (d.restrictFix x hx) ψ f' g' *
        ∫ t : d.TorusQuot (d.torusOf x), txDescentIntegrand f₁ f₂ t₁ t₂ (Quotient.out t) ∂μT := by
  have : SigmaCompactSpace (d.restrictFix x hx).HmodAGH :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite (Measure.haar : Measure (d.restrictFix x hx).HmodAGH) :=
    Measure.IsHaarMeasure.sigmaFinite _
  rw [descentInner_mk]
  refine ((d.hxbEquiv hx hss).toHomeomorph.measurableEmbedding.integral_map _).trans ?_
  rw [kernelK, ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  exact descentIntegrand_descentTwist_hxbEquiv hss hΩ hφχ hφ hsupp g' t₁ t₂ p

end GGPData

end GSpinGGP
