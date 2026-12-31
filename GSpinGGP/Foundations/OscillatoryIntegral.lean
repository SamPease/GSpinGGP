/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smoothness and derivative bounds for parametric oscillatory integrals

Let `E` be a real normed space, `(α, μ)` a measure space, `ℓ : α → (E →L[ℝ] ℝ)` a family of
continuous real linear functionals, and `φ : α → ℂ` an amplitude such that `a ↦ ‖ℓ a‖ ^ n * ‖φ a‖`
is `μ`-integrable for every `n : ℕ`.  Then the oscillatory integral
`ν ↦ ∫ a, exp (i ℓ(a)(ν)) * φ(a) dμ` is `C^∞` on `E` (`contDiff_integral_exp_linear`), and its
`n`-th iterated Fréchet derivative satisfies the uniform bound
`‖iteratedFDeriv ℝ n (fun ν => ∫ a, exp (i ℓ(a)(ν)) * φ(a) dμ) ν‖ ≤ ∫ a, ‖ℓ a‖ ^ n * ‖φ a‖ dμ`
(`norm_iteratedFDeriv_integral_exp_linear_le`).

The proof constructs the explicit formal Taylor series `expLinearTaylor` of `ν ↦ exp (i ℓ ν) * c`
and applies Mathlib's `hasFTaylorSeriesUpToOn_integral_of_le_bound`.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace GSpinGGP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The formal Taylor series of `ν ↦ Complex.exp ((ℓ ν : ℂ) * Complex.I) * c` for a continuous
real linear functional `ℓ : E →L[ℝ] ℝ` and a constant `c : ℂ`. -/
def expLinearTaylor (ℓ : E →L[ℝ] ℝ) (c : ℂ) (ν : E) : FormalMultilinearSeries ℝ E ℂ :=
  fun n =>
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin n)
      (Complex.I ^ n * Complex.exp ((ℓ ν : ℂ) * Complex.I) * c)).compContinuousLinearMap
      (fun _ => ℓ)

theorem expLinearTaylor_apply (ℓ : E →L[ℝ] ℝ) (c : ℂ) (ν : E) (n : ℕ) (v : Fin n → E) :
    expLinearTaylor ℓ c ν n v =
      (∏ i : Fin n, (ℓ (v i) : ℂ)) * (Complex.I ^ n * Complex.exp ((ℓ ν : ℂ) * Complex.I) * c) := by
  simp [expLinearTaylor, ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul]

/-- `‖expLinearTaylor ℓ c ν n‖ ≤ ‖c‖ * ‖ℓ‖ ^ n`, independent of `ν`. -/
theorem norm_expLinearTaylor_le (ℓ : E →L[ℝ] ℝ) (c : ℂ) (ν : E) (n : ℕ) :
    ‖expLinearTaylor ℓ c ν n‖ ≤ ‖c‖ * ‖ℓ‖ ^ n := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiRing, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexp : ‖Complex.exp ((ℓ ν : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, hexp, one_mul, one_mul]

/-- The `n`-th term of `expLinearTaylor` as a scalar multiple of a constant multilinear map. -/
private theorem expLinearTaylor_eq_smul (ℓ : E →L[ℝ] ℝ) (c : ℂ) (ν : E) (n : ℕ) :
    expLinearTaylor ℓ c ν n =
      (Complex.I ^ n * Complex.exp ((ℓ ν : ℂ) * Complex.I) * c) •
        ((ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℂ)).compContinuousLinearMap
          (fun _ => ℓ)) := by
  ext v
  simp only [expLinearTaylor_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul, smul_eq_mul, mul_one,
    Complex.ofReal_prod, smul_apply]
  ring

/-- `expLinearTaylor ℓ c` is the Taylor series of `ν ↦ Complex.exp ((ℓ ν : ℂ) * Complex.I) * c`
to every order on `Set.univ`. -/
theorem hasFTaylorSeriesUpToOn_exp_linear (ℓ : E →L[ℝ] ℝ) (c : ℂ) :
    HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω)
      (fun ν : E => Complex.exp ((ℓ ν : ℂ) * Complex.I) * c)
      (expLinearTaylor ℓ c) Set.univ := by
  let e : E →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM ∘L ℓ)
  have he : ∀ ν, HasFDerivAt (fun x : E => (ℓ x : ℂ) * Complex.I) e ν := fun ν => by
    have h1 : HasFDerivAt (fun x : E => (ℓ x : ℂ)) (Complex.ofRealCLM ∘L ℓ) ν :=
      Complex.ofRealCLM.hasFDerivAt.comp ν ℓ.hasFDerivAt
    simpa [e, mul_comm] using h1.mul_const Complex.I
  have hexp : ∀ ν, HasFDerivAt (fun x : E => Complex.exp ((ℓ x : ℂ) * Complex.I))
      (Complex.exp ((ℓ ν : ℂ) * Complex.I) • e) ν := fun ν => by
    have h := (Complex.hasDerivAt_exp ((ℓ ν : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
    refine (h.comp ν (he ν)).congr_fderiv ?_
    ext v
    simp [e, smul_eq_mul, mul_comm]
  constructor
  · intro ν _
    simp [expLinearTaylor]
  · intro n _ ν _
    refine HasFDerivAt.hasFDerivWithinAt ?_
    set M := (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℂ)).compContinuousLinearMap
      (fun _ => ℓ)
    have hsc : HasFDerivAt
        (fun x : E => Complex.I ^ n * Complex.exp ((ℓ x : ℂ) * Complex.I) * c)
        ((Complex.I ^ n * Complex.exp ((ℓ ν : ℂ) * Complex.I) * c) • e) ν := by
      refine (((hexp ν).const_mul (Complex.I ^ n)).mul_const c).congr_fderiv ?_
      ext v
      simp [e]
      ring
    have hsmul : HasFDerivAt (fun x : E => expLinearTaylor ℓ c x n)
        (((Complex.I ^ n * Complex.exp ((ℓ ν : ℂ) * Complex.I) * c) • e).smulRight M) ν := by
      simpa only [expLinearTaylor_eq_smul] using hsc.smul_const M
    refine hsmul.congr_fderiv ?_
    ext x v
    change _ = (expLinearTaylor ℓ c ν n.succ) (Fin.cons x v)
    simp only [expLinearTaylor_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ContinuousLinearMap.smulRight_apply, M,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul, smul_eq_mul, mul_one,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_prod,
      smul_apply, e]
    rw [pow_succ]
    ring
  · intro n _
    refine Continuous.continuousOn ?_
    simp_rw [expLinearTaylor_eq_smul]
    exact ((continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ℓ.continuous).mul continuous_const))).mul
      continuous_const).smul continuous_const

section Integral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Differentiating `ν ↦ ∫ a, exp (i ℓ(a)(ν)) * φ(a) dμ` under the integral sign to all orders. -/
theorem hasFTaylorSeriesUpToOn_integral_exp_linear
    {ℓ : α → E →L[ℝ] ℝ} {φ : α → ℂ}
    (hmeas : ∀ (ν : E) (n : ℕ), AEStronglyMeasurable (fun a => expLinearTaylor (ℓ a) (φ a) ν n) μ)
    (hint : ∀ n : ℕ, Integrable (fun a => ‖φ a‖ * ‖ℓ a‖ ^ n) μ) :
    HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω)
      (fun ν : E => ∫ a, Complex.exp ((ℓ a ν : ℂ) * Complex.I) * φ a ∂μ)
      (fun ν n => ∫ a, expLinearTaylor (ℓ a) (φ a) ν n ∂μ) Set.univ :=
  hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
    (fun ν _ n _ => hmeas ν n)
    (Filter.Eventually.of_forall fun a ν _ n _ => norm_expLinearTaylor_le (ℓ a) (φ a) ν n)
    (fun n _ => hint n)
    (Filter.Eventually.of_forall fun a => hasFTaylorSeriesUpToOn_exp_linear (ℓ a) (φ a))

/-- `ν ↦ ∫ a, exp (i ℓ(a)(ν)) * φ(a) dμ` is `C^∞` on `E` whenever `a ↦ ‖φ a‖ * ‖ℓ a‖ ^ n` is
integrable for every `n : ℕ`. -/
theorem contDiff_integral_exp_linear
    {ℓ : α → E →L[ℝ] ℝ} {φ : α → ℂ}
    (hmeas : ∀ (ν : E) (n : ℕ), AEStronglyMeasurable (fun a => expLinearTaylor (ℓ a) (φ a) ν n) μ)
    (hint : ∀ n : ℕ, Integrable (fun a => ‖φ a‖ * ‖ℓ a‖ ^ n) μ) :
    ContDiff ℝ ∞ (fun ν : E => ∫ a, Complex.exp ((ℓ a ν : ℂ) * Complex.I) * φ a ∂μ) :=
  contDiffOn_univ.1 (hasFTaylorSeriesUpToOn_integral_exp_linear hmeas hint).contDiffOn

/-- Uniform bound on the `n`-th Fréchet derivative of `ν ↦ ∫ a, exp (i ℓ(a)(ν)) * φ(a) dμ`:
`‖iteratedFDeriv ℝ n f ν‖ ≤ ∫ a, ‖φ a‖ * ‖ℓ a‖ ^ n dμ` for every `ν : E`. -/
theorem norm_iteratedFDeriv_integral_exp_linear_le
    {ℓ : α → E →L[ℝ] ℝ} {φ : α → ℂ}
    (hmeas : ∀ (ν : E) (n : ℕ), AEStronglyMeasurable (fun a => expLinearTaylor (ℓ a) (φ a) ν n) μ)
    (hint : ∀ n : ℕ, Integrable (fun a => ‖φ a‖ * ‖ℓ a‖ ^ n) μ)
    (n : ℕ) (ν : E) :
    ‖iteratedFDeriv ℝ n
      (fun x : E => ∫ a, Complex.exp ((ℓ a x : ℂ) * Complex.I) * φ a ∂μ) ν‖ ≤
      ∫ a, ‖φ a‖ * ‖ℓ a‖ ^ n ∂μ := by
  have hts := hasFTaylorSeriesUpToOn_integral_exp_linear hmeas hint
  have heq : ∫ a, expLinearTaylor (ℓ a) (φ a) ν n ∂μ =
      iteratedFDeriv ℝ n
        (fun x : E => ∫ a, Complex.exp ((ℓ a x : ℂ) * Complex.I) * φ a ∂μ) ν := by
    rw [← iteratedFDerivWithin_univ]
    exact hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ (Set.mem_univ ν)
  rw [← heq]
  exact norm_integral_le_of_norm_le (hint n)
    (Filter.Eventually.of_forall fun a => norm_expLinearTaylor_le (ℓ a) (φ a) ν n)

/-- Continuity of `a ↦ expLinearTaylor (ℓ a) (φ a) ν n` when `ℓ` and `φ` are continuous. -/
theorem continuous_expLinearTaylor {X : Type*} [TopologicalSpace X]
    {ℓ : X → E →L[ℝ] ℝ} {φ : X → ℂ} (hℓ : Continuous ℓ) (hφ : Continuous φ) (ν : E) (n : ℕ) :
    Continuous fun a => expLinearTaylor (ℓ a) (φ a) ν n := by
  have h1 : Continuous fun a =>
      Complex.I ^ n * Complex.exp ((ℓ a ν : ℂ) * Complex.I) * φ a :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ ν).continuous.comp hℓ)).mul
        continuous_const))).mul hφ
  have h2 : Continuous fun a =>
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℂ)).compContinuousLinearMap
        (fun _ => ℓ a) :=
    (ContinuousLinearMap.apply ℝ _
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℂ))).continuous.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin n => E) (fun _ : Fin n => ℝ) ℂ).cont.comp
        (continuous_pi fun _ => hℓ))
  simp_rw [expLinearTaylor_eq_smul]
  exact h1.smul h2

end Integral

end GSpinGGP
