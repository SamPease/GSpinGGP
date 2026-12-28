/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ConeTorus
import GSpinGGP.TraceFormula.GxQuotProduct
import GSpinGGP.TraceFormula.HDescentTensor
import GSpinGGP.TraceFormula.ThetaLift
import GSpinGGP.TraceFormula.TxChiKernel

/-!
# The descent of `J` for a tensor: convergence and value

Let `x ∈ GSpin(W)(F)` be semisimple, `Ω_x = centProdSet Ω' Ω''` a product good domain at `diag x`,
and `Φ = f' ⊗ f₁ ⊗ f₂` a tensor on `G_x(F)` with central characters `χ' = χ|_{A_{G'_x}(F)}`, `χ_W`,
`χ_V`, supported in `A_{G'_x}(F) Ω'`, `F^× Ω''`, `F^× Ω''`.  With `Φ' = (η^G_x)^{-1/2} Φ` and
`I_{Φ'}` the inner integral of the descent of `J` (`descentInner`), this file proves that `I_{Φ'}`
is integrable on `H̄_x̄(F)\Ḡ_x̄(F)`, for the product measures, and that

  `∫ I_{Φ'} = Δ(x)^{-1/2} J^{G'_x}(f') ∫_{T_x/F^×} ∫_{T_x/F^×} f₁(q⁻¹ t q) f₂(t) dt dq`.

This is the second factor of Beuzart-Plessis, Astérisque 418, (11.6.2) and (11.6.3), pp. 251–252
(Thesis, proof of Prop. 12.3.1), with the convergence deduced there from Theorems 8.1.1(ii) and
5.5.1(ii).

* `hsupp_of_support_subset`: a function supported in `A_G(F) Ω_x` vanishes, with its conjugates
  under `G_x(F)`, on `H_x(F)` outside `A_{G,H}(F) (Ω_x ∩ H(F))`.
* `integral_descentInner_prodFn`: the formula with `Δ(t)^{-1/2}` under the integral over `t`.
* `integral_descentInner_tensor`: the formula above, for `Δ` constant on `F^× Ω''`.

Three cases: the formula of `integral_descentInner_prodFn` is the same over `ℝ` and `ℂ`;
`integral_descentInner_tensor` is non-archimedean by nature, as `Δ` is then locally constant.
-/

noncomputable section

open MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

attribute [local instance 1100] normal_AGHinH_restrictFix locallyCompactSpace_HmodAGH_restrictFix
  secondCountableTopology_HmodAGH_restrictFix borelSpace_HmodAGH_restrictFix
  measurableSpace_HmodAGH_restrictFix normal_AG_restrictFix measurableSpace_GmodAG_restrictFix
  borelSpace_GmodAG_restrictFix locallyCompactSpace_GmodAG_restrictFix
  secondCountableTopology_GmodAG_restrictFix t2Space_GmodAG_restrictFix

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
  {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
  {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

/-! ### The support condition -/

/-- `A_G(F) Ω_x ∩ H(F) ⊆ A_{G,H}(F) (Ω_x ∩ H(F))` for the product good domains `Ω_x` at `diag x`
stable under `Z̃_G(diag x)` up to signs (compare Beuzart-Plessis, Astérisque 418, p. 251,
`Ω ∩ H(F) = (Ω_x ∩ H_x(F))^H`).  Non-archimedean only through `IsDiagProductDomain`. -/
theorem mem_descentDomainH_of_mem_AG_mul (hW : ¬ IsHypPlane d.QW)
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    {h : ↥d.H} (hh : (h : ↥d.G) ∈ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'') :
    h ∈ d.descentDomainH (d.centProdSet hx Ω' Ω'') := by
  obtain ⟨a, ha, z, hz, haz⟩ := hh
  have hsat : (h : ↥d.G) ∈ ((d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'')) ∩
      (d.H : Set ↥d.G) :=
    ⟨⟨a, ha, z, ⟨1, z, hz, by simp⟩, haz⟩, h.property⟩
  rw [d.AG_mul_conjSat_inter_H_eq_centProdSet hW hp hP] at hsat
  obtain ⟨k, hk, c, hc, y, hy, e⟩ := hsat
  -- `k ∈ Z̃_G(diag x)` by rigidity, and the sign of `k ∈ H(F)` is diagonal
  have hcAG : c ∈ d.AG := d.AGH_le_AG hc
  have hcen : ∀ g : ↥d.G, c * g = g * c := fun g =>
    ((Subgroup.mem_center_iff.1 (d.AG_le_center hcAG)) g).symm
  have haz' : a * z = (h : ↥d.G) := haz
  have e1 : k * y * k⁻¹ = c⁻¹ * a * z := by
    have : k * (c * y) * k⁻¹ = c * (k * y * k⁻¹) := by
      rw [hcen y, ← mul_assoc, hcen (k * y * k⁻¹)]
      simp only [mul_assoc, hcen k⁻¹]
    rw [mul_assoc c⁻¹, haz', e, this, inv_mul_cancel_left]
  have hkmod := hp.mem_centralizerModAG k (c⁻¹ * a) (mul_mem (inv_mem hcAG) ha) y hy.1 z hz e1
  set w : ↥(d.centralizerModAG (d.diag x)) := ⟨k, hkmod⟩
  have hε := d.dxSignHom_spec x w
  have hεeq := sign_eq_of_mem_H (d := d) (x := x) (w := k) hk hε
  have hy' := hs.isDiagSignStable.inter_H hkmod hk hε hy
  refine ⟨c * d.scalarPair (d.dxSignHom x w).1 (d.dxSignHom x w).2, mul_mem hc ?_, _, hy', ?_⟩
  · rw [← hεeq]
    exact ⟨_, rfl⟩
  · rw [mul_assoc, mul_inv_cancel_left, e1, ← haz']
    simp only [mul_assoc, mul_inv_cancel_left]

/-- **The hypothesis on the support in `descentInner_descentTwist_centProd`** holds for every `φ`
supported in `A_G(F) Ω_x`.  Non-archimedean only through `IsDiagProductDomain`. -/
theorem hsupp_of_support_subset (hW : ¬ IsHypPlane d.QW)
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    {φ : ↥d.G → ℂ}
    (hφ : Function.support φ ⊆ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'') :
    ∀ h ∈ d.HxSub x, ∀ g ∈ Subgroup.centralizer {d.diag x},
      φ (g⁻¹ * h * g) ≠ 0 → h ∈ d.descentDomainH (d.centProdSet hx Ω' Ω'') := by
  intro h _ g hg hne
  obtain ⟨a, ha, z, hz, haz⟩ := hφ hne
  refine mem_descentDomainH_of_mem_AG_mul hW hp hs hP ⟨a, ha, g * z * g⁻¹,
    hp.isGoodDomain.conj_mem g (Subgroup.mem_centralizer_singleton_iff.1 hg) z hz, ?_⟩
  have haz' : a * z = g⁻¹ * h * g := haz
  have hc := (Subgroup.mem_center_iff.1 (d.AG_le_center ha)) g
  change a * (g * z * g⁻¹) = _
  calc a * (g * z * g⁻¹) = g * (a * z) * g⁻¹ := by simp only [← mul_assoc, hc]
    _ = h := by rw [haz']; group

/-! ### The integral over `H̄_x̄(F)\Ḡ_x̄(F)` -/

section Tensor

variable (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
  (hW : ¬ IsHypPlane d.QW) (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
  (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
  (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
  (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
  (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
  {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
  (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂)
  (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
  (hs₁ : ∀ t, f₁ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
  (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')

include hW hp hs hP h₁ h₂ hs' hs₁ hs₂ in
/-- `I_{Φ'}` at the point `([g'], ([t₁], 1))` of `Ḡ_x̄(F)`, for the tensor `Φ = f' ⊗ f₁ ⊗ f₂`. -/
private theorem descentInner_prodFn_gxbEquiv
    (hf' : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') f')
    (u : (d.restrictFix x hx).HGQuot) (q : d.TorusQuot (d.torusOf x)) :
    d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x (d.prodFn hx f' f₁ f₂))
        (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
          (d.hxbEquiv hx hxss))
        (d.gxbEquiv hx hxss hW hW' hV' (CosetSpace.out _ u, (q, 1)) : ↥(d.GxbSub x)) =
      kernelK (d.restrictFix x hx) ψ f' ((d.restrictFix x hx).repHG u) *
        ∫ t, txDescentIntegrand f₁ f₂ (Quotient.out q) 1 (Quotient.out t) ∂(d.txQuotMeasure x) := by
  have hV := d.not_isHypPlane_QV_of_restrictFix hx hV'
  have e : (CosetSpace.out (d.restrictFix x hx).toGmodAG u, (q, (1 : d.TorusQuot (d.torusOf x)))) =
      (QuotientGroup.mk ((d.restrictFix x hx).repHG u),
        (QuotientGroup.mk (Quotient.out q), QuotientGroup.mk 1)) :=
    Prod.ext (QuotientGroup.out_eq' _).symm (Prod.ext (QuotientGroup.out_eq' _).symm rfl)
  rw [e, gxbEquiv_mk, coe_gxbProd]
  have hφ := prodFn_centProd hf' h₁ h₂ (χ.restrictFix_scalarPair hx hW' hV')
  have hsupp := hsupp_of_support_subset hW hp hs hP (support_prodFn_subset_AG_mul hW' hV' hs'
    (fun t ht => coe_mem_txSat_iff.1 (hs₁ t ht)) fun t ht => coe_mem_txSat_iff.1 (hs₂ t ht))
  have hφχ := isChiEquivariant_prodFn_restrictFix hW hV hW' hV' hf' h₁ h₂
  refine Eq.trans ?_ (descentInner_descentTwist_centProd (ψ := ψ) hxss hp.isGoodDomain hφχ hφ hsupp
    (d.txQuotMeasure x) ((d.restrictFix x hx).repHG u) (Quotient.out q) 1)
  congr 1

variable (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
  {m₃ : Measure (CosetSpace (d.hxbToGxb x))}
  (hm₃ : IsWeilMeasure (d.hxbToGxb x) (d.gxbMeasure hx hxss hW hW' hV')
    (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
      (d.hxbEquiv hx hxss)) m₃)

include hp hs hP h₁ h₂ hs' hs₁ hs₂ hf' hm₃ in
/-- **The integral of `I_{Φ'}` over `H̄_x̄(F)\Ḡ_x̄(F)` for a tensor `Φ = f' ⊗ f₁ ⊗ f₂`**
(Beuzart-Plessis, Astérisque 418, (11.6.2) and (11.6.3), pp. 251–252; Thesis, proof of
Prop. 12.3.1): it converges absolutely, and equals
`J^{G'_x}(f') ∫_{T_x/F^×} ∫_{T_x/F^×} Δ(t)^{-1/2} f₁(q⁻¹ t q) f₂(t) dt dq`, if the integral over `q`
converges.  The convergence in `G'_x` is that of `J` (`distribJ_convergent`).

The formula is the same over `ℝ` and `ℂ`, where `Δ^{-1/2}` stays inside `J^A` as in (11.6.2);
non-archimedean here through the domains `IsDiagProductDomain` and the test functions. -/
theorem integral_descentInner_prodFn
    (hconv : Integrable (fun q : d.TorusQuot (d.torusOf x) => ∫ t : d.TorusQuot (d.torusOf x),
      txDescentIntegrand f₁ f₂ (Quotient.out q) 1 (Quotient.out t) ∂(d.txQuotMeasure x))
      (d.txQuotMeasure x)) :
    Integrable (fun p : CosetSpace (d.hxbToGxb x) =>
        d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x (d.prodFn hx f' f₁ f₂))
          (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
            (d.hxbEquiv hx hxss)) (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))) m₃ ∧
      ∫ p : CosetSpace (d.hxbToGxb x),
        d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x (d.prodFn hx f' f₁ f₂))
          (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
            (d.hxbEquiv hx hxss)) (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) ∂m₃ =
        distribJ (d.restrictFix x hx) ψ f' *
          ∫ q : d.TorusQuot (d.torusOf x), ∫ t : d.TorusQuot (d.torusOf x),
            txDescentIntegrand f₁ f₂ (Quotient.out q) 1 (Quotient.out t)
              ∂(d.txQuotMeasure x) ∂(d.txQuotMeasure x) := by
  have hV := d.not_isHypPlane_QV_of_restrictFix hx hV'
  have hφχ := (isChiEquivariant_prodFn_restrictFix hW hV hW' hV' hf'.2.1 h₁ h₂).descentTwist
    (x := x) hW hV
  have := d.isHaarMeasure_map_hxbEquiv hx hxss Measure.haar (d.txQuotMeasure x)
  exact d.integral_out_hxbToGxb_of_eq_mul hx hxss hW hW' hV' hm₃
    (K := fun y => d.descentInner x (d.centProdSet hx Ω' Ω'') ψ
      (d.descentTwist x (d.prodFn hx f' f₁ f₂))
      (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
        (d.hxbEquiv hx hxss)) (y : d.GmodAG))
    (fun s y => descentInner_mul_left hxss hp.isGoodDomain hφχ _ s y)
    (descentInner_prodFn_gxbEquiv hxss hW hW' hV' hp hs hP χ ψ h₁ h₂ hs' hs₁ hs₂ hf'.2.1)
    ((d.restrictFix x hx).distribJ_convergent (χ.restrictFix hx hW' hV') ψ f' hf') hconv

omit [IsUltrametricDist F] in
include hs₂ in
/-- `Δ(t)^{-1/2} f₁(t₁⁻¹ t t₁) f₂(t) = Δ(x)^{-1/2} f₁(t₁⁻¹ t t₁) f₂(t)` if `Δ = Δ(x)` on
`F^× Ω''`. -/
private theorem txDescentIntegrand_eq_of_deltaGGP_eq
    (hΔ : ∀ t : ↥(d.torusOf x), (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' →
      deltaGGP d (t : ↥(GSpin d.QW)) = deltaGGP d x) (t₁ t : ↥(d.torusOf x)) :
    txDescentIntegrand f₁ f₂ t₁ 1 t =
      (Real.sqrt (deltaGGP d x) : ℂ)⁻¹ * (f₁ (t₁⁻¹ * t * t₁) * f₂ t) := by
  rw [txDescentIntegrand, inv_one, one_mul, mul_one]
  by_cases ht : f₂ t = 0
  · simp only [ht, mul_zero]
  · rw [hΔ t (hs₂ t ht)]

include hp hs hP h₁ h₂ hs' hs₁ hs₂ hf' hm₃ in
/-- **The integral of `I_{Φ'}` over `H̄_x̄(F)\Ḡ_x̄(F)` for a tensor `Φ = f' ⊗ f₁ ⊗ f₂`, with
`Δ = Δ(x)` on `F^× Ω''`** (Beuzart-Plessis, Astérisque 418, (11.6.2) and (11.6.3), pp. 251–252;
Thesis, proof of Prop. 12.3.1): it converges absolutely and equals
`Δ(x)^{-1/2} J^{G'_x}(f') ∫_{T_x/F^×} ∫_{T_x/F^×} f₁(q⁻¹ t q) f₂(t) dt dq`.

Non-archimedean by nature: `Δ` is locally constant at `x`.  Real counterpart:
`integral_descentInner_prodFn`. -/
theorem integral_descentInner_tensor
    (hΔ : ∀ t : ↥(d.torusOf x), (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' →
      deltaGGP d (t : ↥(GSpin d.QW)) = deltaGGP d x)
    (hconv : Integrable (d.txKernelChi x f₁ f₂) (d.txQuotMeasure x)) :
    Integrable (fun p : CosetSpace (d.hxbToGxb x) =>
        d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x (d.prodFn hx f' f₁ f₂))
          (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
            (d.hxbEquiv hx hxss)) (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))) m₃ ∧
      ∫ p : CosetSpace (d.hxbToGxb x),
        d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x (d.prodFn hx f' f₁ f₂))
          (((Measure.haar : Measure (d.restrictFix x hx).HmodAGH).prod (d.txQuotMeasure x)).map
            (d.hxbEquiv hx hxss)) (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) ∂m₃ =
        (Real.sqrt (deltaGGP d x) : ℂ)⁻¹ * distribJ (d.restrictFix x hx) ψ f' *
          ∫ q, d.txKernelChi x f₁ f₂ q ∂(d.txQuotMeasure x) := by
  have e : (fun q : d.TorusQuot (d.torusOf x) => ∫ t : d.TorusQuot (d.torusOf x),
      txDescentIntegrand f₁ f₂ (Quotient.out q) 1 (Quotient.out t) ∂(d.txQuotMeasure x)) =
        fun q => (Real.sqrt (deltaGGP d x) : ℂ)⁻¹ * d.txKernelChi x f₁ f₂ q := funext fun q => by
    simp only [txDescentIntegrand_eq_of_deltaGGP_eq hs₂ hΔ, integral_const_mul, txKernelChi]
  obtain ⟨h, h'⟩ := integral_descentInner_prodFn hxss hW hW' hV' hp hs hP χ ψ h₁ h₂ hs' hs₁ hs₂ hf'
    hm₃ (by rw [e]; exact hconv.const_mul _)
  refine ⟨h, h'.trans ?_⟩
  rw [e, integral_const_mul]
  ring

end Tensor

end GGPData

end GSpinGGP
