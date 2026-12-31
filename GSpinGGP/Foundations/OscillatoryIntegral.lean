/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Smoothness and derivative bounds for linear-phase oscillatory integrals

For a measure space `(α, μ)`, a real normed space `E`, a complex normed space `F`, an
`AEStronglyMeasurable` family of continuous linear functionals `ℓ : α → (E →L[ℝ] ℝ)`, and an
`AEStronglyMeasurable` amplitude `φ : α → F` such that `a ↦ ‖φ a‖ * ‖ℓ a‖ ^ n` is integrable for
every `n : ℕ`, the oscillatory integral

`ν ↦ ∫ a, exp(i ℓ(a)(ν)) • φ(a) dμ(a)`

is `C^∞` on `E` (`contDiff_integral_exp_linear`), and its `n`-th Fréchet derivative satisfies

`‖D^n (ν ↦ ∫ a, exp(i ℓ(a)(ν)) • φ(a) dμ(a)) ν‖ ≤ ∫ a, ‖φ a‖ * ‖ℓ a‖ ^ n dμ(a)`

(`norm_iteratedFDeriv_integral_exp_linear_le`), built on Tau Ceti's
`ContinuousLinearMap.norm_iteratedFDeriv_cexp_comp_le`.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace GSpinGGP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

private theorem contDiff_exp_linear (ℓ : E →L[ℝ] ℝ) (c : F) :
    ContDiff ℝ ∞ fun ν : E => Complex.exp ((ℓ ν : ℂ) * Complex.I) • c :=
  (((Complex.ofRealCLM.contDiff.comp ℓ.contDiff).mul contDiff_const).cexp).smul contDiff_const

/-- Every derivative of `ν ↦ exp (i ℓ(ν)) • c` is bounded by `‖c‖ ‖ℓ‖ ^ n`. -/
theorem norm_iteratedFDeriv_exp_linear_le (ℓ : E →L[ℝ] ℝ) (c : F) (n : ℕ) (ν : E) :
    ‖iteratedFDeriv ℝ n (fun ν : E => Complex.exp ((ℓ ν : ℂ) * Complex.I) • c) ν‖ ≤
      ‖c‖ * ‖ℓ‖ ^ n := by
  let e : E →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM ∘L ℓ)
  let Lc : ℂ →L[ℝ] F := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ
  have hLc : ‖Lc‖ ≤ ‖c‖ := Lc.opNorm_le_bound (norm_nonneg _) fun z => by
    simp [Lc, norm_smul, mul_comm]
  have he : (fun ν : E => Complex.exp ((ℓ ν : ℂ) * Complex.I) • c) =
      Lc ∘ fun ν => Complex.exp (e ν) := by ext ν; simp [e, Lc, mul_comm]
  have hn : ‖e‖ ≤ ‖ℓ‖ := e.opNorm_le_bound (norm_nonneg _) fun v => by simpa [e] using ℓ.le_opNorm v
  rw [he, Lc.iteratedFDeriv_comp_left (e.contDiff.cexp.contDiffAt) (mod_cast le_top)]
  refine (Lc.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_mul hLc (e.norm_iteratedFDeriv_cexp_comp_le n ν) (norm_nonneg _)
    (norm_nonneg _)).trans ?_
  rw [show ‖Complex.exp (e ν)‖ = 1 by simp [e, Complex.norm_exp], one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn n) (norm_nonneg _)

/-- The derivatives of `ν ↦ exp (i ℓ(a)(ν)) • φ(a)` are continuous in `a`. -/
theorem continuous_iteratedFDeriv_exp_linear {X : Type*} [TopologicalSpace X]
    {ℓ : X → E →L[ℝ] ℝ} {φ : X → F} (hℓ : Continuous ℓ) (hφ : Continuous φ) (n : ℕ) (ν : E) :
    Continuous fun a =>
      iteratedFDeriv ℝ n (fun ν : E => Complex.exp ((ℓ a ν : ℂ) * Complex.I) • φ a) ν := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hg : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  let mkLc : F →L[ℝ] (ℂ →L[ℝ] F) :=
    LinearMap.mkContinuous
      { toFun := fun c => (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ
        map_add' := fun c₁ c₂ => ContinuousLinearMap.ext fun z => smul_add z c₁ c₂
        map_smul' := fun r c => ContinuousLinearMap.ext fun z => by
          change z • (r • c) = r • (z • c); exact smul_comm z r c }
      1 fun c => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z => by
          simp [norm_smul, mul_comm]
  have h (a : X) : iteratedFDeriv ℝ n
      (fun ν : E => Complex.exp ((ℓ a ν : ℂ) * Complex.I) • φ a) ν =
      (mkLc (φ a)).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ n g (ℓ a ν)).compContinuousLinearMap fun _ => ℓ a) := by
    rw [← (ℓ a).iteratedFDeriv_comp_right hg ν (mod_cast le_top),
      ← (mkLc (φ a)).iteratedFDeriv_comp_left ((hg.comp (ℓ a).contDiff).contDiffAt)
        (mod_cast le_top)]
    congr 1
  simp_rw [h]
  exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin n => E) ℂ F).continuous.comp (mkLc.continuous.comp hφ) |>.clm_apply
    ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin n => E) (fun _ : Fin n => ℝ) ℂ).cont.comp (continuous_pi fun _ => hℓ)
      |>.clm_apply ((hg.continuous_iteratedFDeriv (mod_cast le_top)).comp
        (hℓ.clm_apply continuous_const)))

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ℓ : α → E →L[ℝ] ℝ} {φ : α → F}

private theorem aestronglyMeasurable_iteratedFDeriv_exp_linear
    (hℓ : AEStronglyMeasurable ℓ μ) (hφ : AEStronglyMeasurable φ μ) (n : ℕ) (ν : E) :
    AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n
      (fun ν : E => Complex.exp ((ℓ a ν : ℂ) * Complex.I) • φ a) ν) μ := by
  have hf : Continuous fun p : (E →L[ℝ] ℝ) × F =>
      iteratedFDeriv ℝ n (fun ν : E => Complex.exp ((p.1 ν : ℂ) * Complex.I) • p.2) ν :=
    continuous_iteratedFDeriv_exp_linear (X := (E →L[ℝ] ℝ) × F) continuous_fst continuous_snd n ν
  have h1 : AEStronglyMeasurable (fun a => (ℓ a, φ a)) μ := hℓ.prodMk hφ
  have h2 := hf.comp_aestronglyMeasurable h1
  exact h2

private theorem hasFTaylorSeriesUpToOn_integral_exp_linear
    (hℓ : AEStronglyMeasurable ℓ μ) (hφ : AEStronglyMeasurable φ μ)
    (hint : ∀ n : ℕ, Integrable (fun a => ‖φ a‖ * ‖ℓ a‖ ^ n) μ) :
    HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω)
      (fun ν : E => ∫ a, Complex.exp ((ℓ a ν : ℂ) * Complex.I) • φ a ∂μ)
      (fun ν n => ∫ a, iteratedFDeriv ℝ n
        (fun ν : E => Complex.exp ((ℓ a ν : ℂ) * Complex.I) • φ a) ν ∂μ) Set.univ :=
  hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
    (fun ν _ n _ => aestronglyMeasurable_iteratedFDeriv_exp_linear hℓ hφ n ν)
    (.of_forall fun a ν _ n _ => norm_iteratedFDeriv_exp_linear_le (ℓ a) (φ a) n ν)
    (fun n _ => hint n)
    (.of_forall fun a => hasFTaylorSeriesUpToOn_univ_iff.2
      (contDiff_exp_linear (ℓ a) (φ a)).ftaylorSeries)

/-- Smoothness of a linear-phase oscillatory integral `ν ↦ ∫ exp(i ℓ(a)(ν)) • φ(a) dμ(a)`. -/
theorem contDiff_integral_exp_linear
    (hℓ : AEStronglyMeasurable ℓ μ) (hφ : AEStronglyMeasurable φ μ)
    (hint : ∀ n : ℕ, Integrable (fun a => ‖φ a‖ * ‖ℓ a‖ ^ n) μ) :
    ContDiff ℝ ∞ (fun ν : E => ∫ a, Complex.exp ((ℓ a ν : ℂ) * Complex.I) • φ a ∂μ) :=
  contDiffOn_univ.1 (hasFTaylorSeriesUpToOn_integral_exp_linear hℓ hφ hint).contDiffOn

/-- Derivative bound for a linear-phase oscillatory integral:
`‖D^n (ν ↦ ∫ exp(i ℓ(a)(ν)) • φ(a) dμ(a)) ν‖ ≤ ∫ ‖φ a‖ * ‖ℓ a‖ ^ n dμ(a)`. -/
theorem norm_iteratedFDeriv_integral_exp_linear_le
    (hℓ : AEStronglyMeasurable ℓ μ) (hφ : AEStronglyMeasurable φ μ)
    (hint : ∀ n : ℕ, Integrable (fun a => ‖φ a‖ * ‖ℓ a‖ ^ n) μ) (n : ℕ) (ν : E) :
    ‖iteratedFDeriv ℝ n
      (fun x : E => ∫ a, Complex.exp ((ℓ a x : ℂ) * Complex.I) • φ a ∂μ) ν‖ ≤
      ∫ a, ‖φ a‖ * ‖ℓ a‖ ^ n ∂μ := by
  rw [← iteratedFDerivWithin_univ, ← (hasFTaylorSeriesUpToOn_integral_exp_linear hℓ hφ
    hint).eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ (Set.mem_univ ν)]
  exact norm_integral_le_of_norm_le (hint n)
    (.of_forall fun a => norm_iteratedFDeriv_exp_linear_le (ℓ a) (φ a) n ν)

end GSpinGGP
