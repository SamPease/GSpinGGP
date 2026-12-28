/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DxTransport
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.TraceFormula.TxEllTorus
import GSpinGGP.TraceFormula.TxOrbitIntegrable

/-!
# Convergence over the scalars of the elliptic integrand on `T_x`

Let `x ∈ GSpin(W)(F)`, `T_x = torusOf x` and `f₁, f₂ ∈ C_c^∞(T_x(F))`.  The integral of
`D^{T_x} θ_{f₁} θ_{f₂}` over an elliptic maximal torus `S` of `T_x` is an integral over
`S(F)/F^×` of integrals over `F^×` (Beuzart-Plessis, Astérisque 418, Theorem 5.5.1 (iv), p. 116).
The inner integrals converge for every class in `S(F)/F^×`:

* `isLocallyConstant_txThetaEll_scalar_mul`: `a ↦ θ_f(a t)` is locally constant on `F^×`.
* `hasCompactSupport_txThetaEll_scalar_mul`: it has compact support, since
  `‖N(a y⁻¹ t y)‖ = ‖a‖ⁿ ‖N(t)‖` is bounded above and below on the support of `f`.
* `integrable_txEllIntegrand_mul_scalar`, `integrable_txExt_txEllIntegrand_mul_scalar`: the
  integrals over `F^×` converge.
-/

noncomputable section

open Filter MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {d : GGPData F} {x : ↥(GSpin d.QW)} {f f₁ f₂ : ↥(d.torusOf x) → ℂ}

omit [IsUltrametricDist F] in
/-- `f(y⁻¹ (c t) y) = f(c y⁻¹ t y)` for a scalar `c`. -/
private theorem txOrbitFn_txScalar_mul (c : Fˣ) (t y : ↥(d.torusOf x)) :
    d.txOrbitFn x f (d.txScalar x c * t) (QuotientGroup.mk y) =
      f (d.txScalar x c * (y⁻¹ * t * y)) := by
  rw [txOrbitFn_mk, conj_mul_of_commute fun s => (d.txScalar_commute c s).eq]

/-- **`a ↦ θ_f(a t)` is locally constant on `F^×`** for `f ∈ C_c^∞(T_x(F))`: `f` is invariant under
translation by a neighbourhood of `1`, and the scalars are central.

Non-archimedean; the real counterpart is that the function is smooth. -/
theorem isLocallyConstant_txThetaEll_scalar_mul (hf : f ∈ testFunctions ↥(d.torusOf x))
    (t : ↥(d.torusOf x)) :
    IsLocallyConstant fun a : ↥(d.scalarsIn (d.torusOf x)) => d.txThetaEll x f (a * t) := by
  obtain ⟨U, hU, hUf⟩ := exists_nhds_one_mul_eq hf.1 hf.2
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have hcont : Continuous fun b : ↥(d.scalarsIn (d.torusOf x)) =>
      ((b * a⁻¹ : ↥(d.scalarsIn (d.torusOf x))) : ↥(d.torusOf x)) := by fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa using hU)] with b hb
  refine integral_congr_ae (.of_forall fun q => ?_)
  induction q using QuotientGroup.induction_on with | H y => ?_
  obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
  obtain ⟨c', rfl⟩ := d.surjective_txScalarsMk x b
  change d.txOrbitFn x f (d.txScalar x c' * t) _ = d.txOrbitFn x f (d.txScalar x c * t) _
  rw [txOrbitFn_txScalar_mul, txOrbitFn_txScalar_mul, ← hUf _ hb (d.txScalar x c * _)]
  refine congrArg f ?_
  change d.txScalar x c' * _ = d.txScalar x c' * (d.txScalar x c)⁻¹ * (d.txScalar x c * _)
  rw [mul_assoc (d.txScalar x c'), inv_mul_cancel_left]

/-- **`a ↦ θ_f(a t)` has compact support on `F^×`** for `f ∈ C_c^∞(T_x(F))`: if `θ_f(a t) ≠ 0`, then
`a y⁻¹ t y ∈ supp f` for some `y`, and `‖N(y⁻¹ t y)‖ = ‖N(t)‖`.

Proved for non-archimedean `F` (`txNormAbs`); the real counterpart is the same statement. -/
theorem hasCompactSupport_txThetaEll_scalar_mul (hf : HasCompactSupport f)
    (t : ↥(d.torusOf x)) :
    HasCompactSupport fun a : ↥(d.scalarsIn (d.torusOf x)) => d.txThetaEll x f (a * t) := by
  obtain ⟨A, hA, hmem⟩ := exists_isCompact_scalars_of_txNormAbs_eq hf.isCompact (txNormAbs_pos t)
  refine HasCompactSupport.intro (hA.inv.image (d.continuous_txScalarsMk x)) fun a ha => ?_
  obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
  refine integral_eq_zero_of_ae (.of_forall fun q => ?_)
  induction q using QuotientGroup.induction_on with | H y => ?_
  change d.txOrbitFn x f (d.txScalar x c * t) _ = 0
  rw [txOrbitFn_txScalar_mul]
  by_contra hne
  refine ha ⟨c, Set.mem_inv.2 (hmem c⁻¹ _ (subset_tsupport _ hne) ?_), rfl⟩
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simpa using txNormAbs_conj y⁻¹ t

/-- **`∫_{F^×} D^{T_x}(s a) θ_{f₁}(s a) θ_{f₂}(s a) d_c a` converges** for every `s ∈ T_x(F)` and
`f₁, f₂ ∈ C_c^∞(T_x(F))`: `D^{T_x}` and the elliptic regular set are invariant under `F^×`, and
`a ↦ θ_{f_i}(s a)` is locally constant with compact support.

Proved for non-archimedean `F`; the real counterpart is the same statement. -/
theorem integrable_txEllIntegrand_mul_scalar (h₁ : f₁ ∈ testFunctions ↥(d.torusOf x))
    (h₂ : f₂ ∈ testFunctions ↥(d.torusOf x)) (s : ↥(d.torusOf x)) :
    Integrable (fun a : ↥(d.scalarsIn (d.torusOf x)) => d.txEllIntegrand x f₁ f₂ (s * a))
      (d.txDcA x) := by
  have hcomm : ∀ a : ↥(d.scalarsIn (d.torusOf x)), s * (a : ↥(d.torusOf x)) = a * s := fun a =>
    Subgroup.mem_center_iff.1 (d.scalarsIn_le_center _ a.property) s
  have hmem : ∀ a : ↥(d.scalarsIn (d.torusOf x)),
      (a : ↥(d.torusOf x)) * s ∈ d.txEllRegSet x ↔ s ∈ d.txEllRegSet x := fun a => by
    obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
    exact d.txScalar_mul_mem_txEllRegSet_iff x c s
  simp only [hcomm, txEllIntegrand]
  by_cases hs : s ∈ d.txEllRegSet x
  swap
  · simp only [txEllProd_of_notMem _ _ (mt (hmem _).1 hs)]
    exact integrable_zero _ _ _
  have e : ∀ a : ↥(d.scalarsIn (d.torusOf x)),
      d.txEllProd x (d.txThetaEll x f₁) (d.txThetaEll x f₂) (a * s) =
        (weylDisc (d.lieTx x) ((d.txAmbEquiv x s : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℂ) *
          (d.txThetaEll x f₁ (a * s) * d.txThetaEll x f₂ (a * s)) := fun a => by
    rw [txEllProd_of_mem _ _ ((hmem a).2 hs), mul_assoc]
    obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
    rw [map_mul, Subgroup.coe_mul,
      weylDisc_units_central_mul (d.lieTx x) _ _ fun z => (Algebra.commutes (c : F) z)]
  simp only [e]
  exact (((isLocallyConstant_txThetaEll_scalar_mul h₁ s).continuous.mul
    (isLocallyConstant_txThetaEll_scalar_mul h₂ s).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_txThetaEll_scalar_mul h₁.2 s).mul_right).const_mul _

/-- **Convergence of the inner integrals in the elliptic expansion on `T_x`**: for every class `c`
of elliptic maximal tori of `T_x`, `S = Quot.out c`, and *every* `q ∈ S(F)/F^×`, the function
`a ↦ D^{T_x}(q a) θ_{f₁}(q a) θ_{f₂}(q a)` is integrable on `F^×` for `d_c a`; absolute convergence
of the integral over `S(F)` gives this for almost every `q`.

Proved for non-archimedean `F`; the real counterpart is the same statement. -/
theorem integrable_txExt_txEllIntegrand_mul_scalar (h₁ : f₁ ∈ testFunctions ↥(d.torusOf x))
    (h₂ : f₂ ∈ testFunctions ↥(d.torusOf x)) (c : d.TxEllTorusClass x)
    (q : d.TorusQuot (Quot.out c).val) :
    Integrable (fun a : ↥(d.scalarsIn (d.torusOf x)) =>
      d.txExt x (d.txEllIntegrand x f₁ f₂)
        (((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) *
          ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW)))) (d.txDcA x) := by
  let s : ↥(d.torusOf x) := ⟨_, le_torusOf_of_txEllTorus _ (Quotient.out q).property⟩
  exact (integrable_txEllIntegrand_mul_scalar h₁ h₂ s).congr
    (.of_forall fun a => (txExt_of_mem _ (s * (a : ↥(d.torusOf x)))).symm)

end GGPData

end GSpinGGP
