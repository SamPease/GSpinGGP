/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.LocalFieldBridge
import GSpinGGP.Foundations.ModuleTopologyPAdic
import GSpinGGP.Foundations.TestFnProd
import GSpinGGP.Literature.Fourier
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.NumberTheory.LocalField.AddChar.Fourier
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Fourier transforms and self-dual measures on products

Basic analytic properties of `NontrivialAddChar`, `fourierWRT`, and `IsSelfDual` over local fields:

* `NontrivialAddChar.norm_apply`, `NontrivialAddChar.continuous_val`: unit norm and continuity of a
  continuous additive character viewed in `ℂ`.
* `fourierWRT_eq_fourierIntegral`: identifies `fourierWRT μ B ψ f` with Mathlib's
  `VectorFourier.fourierIntegral ψ.toAddChar μ (-B) f`.
* `continuous_fourierWRT`, `hasCompactSupport_fourierWRT`: continuity and compact support of the
  Fourier transform of a test function (via Mathlib `VectorFourier.fourierIntegral_continuous` and
  Tau Ceti `VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant`).
* `isSelfDual_prod`: the product of two self-dual measures is self-dual for the orthogonal sum
  bilinear form `LinearMap.BilinForm.prod`.
* `fourierWRT_prod_mul`, `fourierWRT_map_prod_mul`: the Fourier transform of `f₁ ⊗ f₂` on an
  orthogonal sum is `f̂₁ ⊗ f̂₂` (directly on `V₁ × V₂`, and transported along a measurable
  equivalence `V₁ × V₂ ≃ V`).
* `fourierWRT_sum_of_isTestFn`: finite additivity of `fourierWRT` on test functions.
* `isSelfDual_selfDualMeasure`: `selfDualMeasure B ψ` is self-dual when a self-dual measure exists.
* `IsSelfDual.smul_of_bilin_comp_right`: transporting `IsSelfDual` along a homeomorphism acting in
  the second slot of the bilinear form and scaling the measure.
* `mul_nondegenerate`, `selfDualField`, `isSelfDual_selfDualField`: the self-dual additive Haar
  measure on `F` for `(x, y) ↦ ψ(x y)`.
* `isSelfDual_unique`, `IsSelfDual.map`, `isSelfDual_map_iff`, `selfDualMeasure_map`,
  `isSelfDual_selfDualHaar_of_nondegenerate`: uniqueness and transport of self-dual measures.
* `selfDualMeasure_prod`, `selfDualMeasure_eq_map_prod`, `selfDualHaar_eq_map_prod`,
  `fourierLie_eq_mul_of_sup_eq`, `fourierLie_eq_sum_mul_of_sup_eq`,
  `exists_sum_tensor_of_sup_eq`: self-dual measures and Fourier transforms on orthogonal direct
  sums.
-/

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace NontrivialAddChar

variable {F : Type*} [NontriviallyNormedField F]

/-- Every value of `ψ` lies on the unit circle. -/
theorem norm_apply (ψ : NontrivialAddChar F) (t : F) : ‖(ψ t : ℂ)‖ = 1 :=
  Circle.norm_coe (ψ.toAddChar t)

/-- `ψ` viewed as a function `F → ℂ` is continuous. -/
theorem continuous_val (ψ : NontrivialAddChar F) : Continuous (fun t : F => (ψ t : ℂ)) :=
  continuous_subtypeVal.comp ψ.continuous

end NontrivialAddChar

section FourierWRT

variable {F : Type*} [NontriviallyNormedField F]

/-- Bridge between `fourierWRT` and Mathlib's `VectorFourier.fourierIntegral`:
`fourierWRT μ B ψ f = VectorFourier.fourierIntegral ψ.toAddChar μ (-B) f`. -/
theorem fourierWRT_eq_fourierIntegral {V : Type*} [AddCommGroup V] [Module F V]
    [MeasurableSpace V] (μ : Measure V) (B : LinearMap.BilinForm F V)
    (ψ : NontrivialAddChar F) (f : V → ℂ) :
    fourierWRT μ B ψ f = VectorFourier.fourierIntegral ψ.toAddChar μ (-B) f := by
  ext Y
  simp only [fourierWRT, VectorFourier.fourierIntegral, LinearMap.neg_apply, neg_neg,
    Circle.smul_def, smul_eq_mul, mul_comm]
  rfl

/-- The Fourier transform of a test function is continuous. -/
theorem continuous_fourierWRT [LocalField F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm F V) (ψ : NontrivialAddChar F) {f : V → ℂ} (hf : IsTestFn f) :
    Continuous (fourierWRT μ B ψ f) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := IsModuleTopology.isTopologicalAddGroup F V
  haveI : SecondCountableTopology V :=
    (TauCeti.ModuleTopology.equivFunHomeomorph (Module.finBasis F V)).isEmbedding
      |>.secondCountableTopology
  haveI : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis F V)
  rw [fourierWRT_eq_fourierIntegral]
  exact VectorFourier.fourierIntegral_continuous ψ.continuous
    (IsModuleTopology.continuous_bilinear_of_finite_left (-B))
    (hf.1.continuous.integrable_of_hasCompactSupport hf.2)

/-- Over an ultrametric local field, the Fourier transform of a test function with respect to a
nondegenerate bilinear form has compact support. -/
theorem hasCompactSupport_fourierWRT [LocalField F] [IsUltrametricDist F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate) (ψ : NontrivialAddChar F)
    {f : V → ℂ} (hf : IsTestFn f) : HasCompactSupport (fourierWRT μ B ψ f) := by
  letI := normValuativeRel F
  haveI := NormValuativeRel.isNonarchimedeanLocalField F
  letI : Module (Valuation.integer (ValuativeRel.valuation F)) V :=
    Module.compHom V (Valuation.integer (ValuativeRel.valuation F)).subtype
  haveI : IsScalarTower (Valuation.integer (ValuativeRel.valuation F)) F V :=
    ⟨fun r c v => by change ((r : F) * c) • v = (r : F) • (c • v); exact mul_smul _ _ _⟩
  have hBneg : (-B).Nondegenerate :=
    ⟨fun x hx => hB.1 x fun y => by simpa using hx y,
      fun y hy => hB.2 y fun x => by simpa using hy x⟩
  rw [fourierWRT_eq_fourierIntegral]
  exact VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant
    ψ.continuous ψ.ne_one hBneg μ hf.1 hf.2

/-- Product of two self-dual measures is self-dual for the orthogonal sum bilinear form
`LinearMap.BilinForm.prod B₁ B₂`. -/
theorem isSelfDual_prod [LocalField F] [IsUltrametricDist F] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁] [TopologicalSpace V₁]
    [IsModuleTopology F V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂] [TopologicalSpace V₂]
    [IsModuleTopology F V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) {ψ : NontrivialAddChar F}
    {μ₁ : Measure V₁} {μ₂ : Measure V₂}
    (hμ₁ : IsSelfDual μ₁ B₁ ψ) (hμ₂ : IsSelfDual μ₂ B₂ ψ) :
    IsSelfDual (μ₁.prod μ₂) (LinearMap.BilinForm.prod B₁ B₂) ψ := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI := IsModuleTopology.isTopologicalAddGroup F V₁
  haveI := IsModuleTopology.isTopologicalAddGroup F V₂
  haveI := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V₁)
  haveI := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V₂)
  haveI : SecondCountableTopology V₁ :=
    (TauCeti.ModuleTopology.equivFunHomeomorph (Module.finBasis F V₁)).isEmbedding
      |>.secondCountableTopology
  haveI : SecondCountableTopology V₂ :=
    (TauCeti.ModuleTopology.equivFunHomeomorph (Module.finBasis F V₂)).isEmbedding
      |>.secondCountableTopology
  haveI := hμ₁.1
  haveI := hμ₂.1
  refine ⟨inferInstance, fun f hf Z => ?_⟩
  have hBprod_nd : (LinearMap.BilinForm.prod B₁ B₂).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_prod_iff.mpr ⟨hB₁, hB₂⟩
  have hf_hat_cont : Continuous (fourierWRT (μ₁.prod μ₂) (LinearMap.BilinForm.prod B₁ B₂) ψ f) :=
    continuous_fourierWRT (LinearMap.BilinForm.prod B₁ B₂) ψ hf
  have hf_hat_cpt :
      HasCompactSupport (fourierWRT (μ₁.prod μ₂) (LinearMap.BilinForm.prod B₁ B₂) ψ f) :=
    hasCompactSupport_fourierWRT hBprod_nd ψ hf
  have hBcont : Continuous (fun Y : V₁ × V₂ => (LinearMap.BilinForm.prod B₁ B₂) Z Y) :=
    IsModuleTopology.continuous_of_linearMap (LinearMap.BilinForm.prod B₁ B₂ Z)
  have hout_int : Integrable (fun Y : V₁ × V₂ =>
      fourierWRT (μ₁.prod μ₂) (LinearMap.BilinForm.prod B₁ B₂) ψ f Y *
        ψ (-((LinearMap.BilinForm.prod B₁ B₂) Z Y)))
      (μ₁.prod μ₂) :=
    (hf_hat_cont.mul (ψ.continuous_val.comp hBcont.neg)).integrable_of_hasCompactSupport
      hf_hat_cpt.mul_right
  set F₂ : V₁ → V₂ → ℂ := fun x₁ y₂ => fourierWRT μ₂ B₂ ψ (fun x₂ => f (x₁, x₂)) y₂
  have hf_hat_eq : ∀ y₁ y₂,
      fourierWRT (μ₁.prod μ₂) (LinearMap.BilinForm.prod B₁ B₂) ψ f (y₁, y₂) =
        fourierWRT μ₁ B₁ ψ (fun x₁ => F₂ x₁ y₂) y₁ := by
    intro y₁ y₂
    have hB_in : Continuous (fun X : V₁ × V₂ => (LinearMap.BilinForm.prod B₁ B₂) X (y₁, y₂)) :=
      IsModuleTopology.continuous_of_linearMap ((LinearMap.BilinForm.prod B₁ B₂).flip (y₁, y₂))
    have hin_int : Integrable (fun X : V₁ × V₂ =>
        f X * ψ ((LinearMap.BilinForm.prod B₁ B₂) X (y₁, y₂))) (μ₁.prod μ₂) :=
      (hf.1.continuous.mul (ψ.continuous_val.comp hB_in)).integrable_of_hasCompactSupport
        hf.2.mul_right
    unfold fourierWRT
    rw [integral_prod _ hin_int]
    refine integral_congr_ae (Eventually.of_forall fun x₁ => ?_)
    simp only [F₂, fourierWRT, LinearMap.BilinForm.prod_apply, NontrivialAddChar.map_add,
      ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x₂ => ?_)
    ring
  have hF₂_test : ∀ y₂, IsTestFn (fun x₁ => F₂ x₁ y₂) := by
    intro y₂
    refine ⟨?_, ?_⟩
    · have hev := TauCeti.eventually_forall_apply_addAct_eq_of_hasCompactSupport (G := V₁)
        hf.1 hf.2 (act := fun p v => (p.1 + v, p.2)) (by fun_prop) (fun p => by simp)
        (fun p v => by simp)
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₁ => ?_
      have ht : Tendsto (fun x₁' : V₁ => x₁' - x₁) (𝓝 x₁) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' x₁ 0 (sub_self x₁)
      filter_upwards [ht hev] with x₁' hx₁'
      simp only [F₂, fourierWRT]
      congr 1; funext x₂
      have := hx₁' (x₁, x₂)
      congr 1
      simpa using this
    · refine HasCompactSupport.intro (hf.2.isCompact.image continuous_fst) fun x₁ hx₁ => ?_
      simp only [F₂, fourierWRT]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x₂ => ?_)
      have h0 : f (x₁, x₂) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx₁ ⟨(x₁, x₂), h, rfl⟩
      simp [h0]
  have hf_slice : ∀ x₁, IsTestFn (fun x₂ => f (x₁, x₂)) := by
    intro x₁
    refine ⟨hf.1.comp_continuous (continuous_const.prodMk continuous_id), ?_⟩
    refine HasCompactSupport.intro (hf.2.isCompact.image continuous_snd) fun x₂ hx₂ => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx₂ ⟨(x₁, x₂), h, rfl⟩
  rw [integral_prod_symm _ hout_int]
  calc ∫ y₂, (∫ y₁, fourierWRT (μ₁.prod μ₂) (LinearMap.BilinForm.prod B₁ B₂) ψ f (y₁, y₂) *
          ψ (-((LinearMap.BilinForm.prod B₁ B₂) Z (y₁, y₂))) ∂μ₁) ∂μ₂
      = ∫ y₂, (∫ y₁, fourierWRT μ₁ B₁ ψ (fun x₁ => F₂ x₁ y₂) y₁ * ψ (-(B₁ Z.1 y₁)) ∂μ₁) *
          ψ (-(B₂ Z.2 y₂)) ∂μ₂ := by
        refine integral_congr_ae (Eventually.of_forall fun y₂ => ?_)
        dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
        dsimp only
        rw [hf_hat_eq y₁ y₂, LinearMap.BilinForm.prod_apply, neg_add, NontrivialAddChar.map_add]
        ring
    _ = ∫ y₂, F₂ Z.1 y₂ * ψ (-(B₂ Z.2 y₂)) ∂μ₂ := by
        refine integral_congr_ae (Eventually.of_forall fun y₂ => ?_)
        dsimp only
        rw [hμ₁.2 _ (hF₂_test y₂) Z.1]
    _ = f Z := hμ₂.2 _ (hf_slice Z.1) Z.2

/-- **The Fourier transform of a tensor product** on `V₁ × V₂` with the orthogonal sum form:
`(f₁ ⊗ f₂)^(y₁, y₂) = f̂₁(y₁) f̂₂(y₂)` (Fubini, `ψ(B₁ x₁ y₁ + B₂ x₂ y₂) = ψ(B₁ x₁ y₁) ψ(B₂ x₂ y₂)`).
No integrability is needed: if one factor is not integrable both sides vanish. -/
theorem fourierWRT_prod_mul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [MeasurableSpace V₁]
    [AddCommGroup V₂] [Module F V₂] [MeasurableSpace V₂] (μ₁ : Measure V₁) (μ₂ : Measure V₂)
    [SFinite μ₁] [SFinite μ₂] (B₁ : LinearMap.BilinForm F V₁) (B₂ : LinearMap.BilinForm F V₂)
    (ψ : NontrivialAddChar F) (f₁ : V₁ → ℂ) (f₂ : V₂ → ℂ) (y : V₁ × V₂) :
    fourierWRT (μ₁.prod μ₂) (LinearMap.BilinForm.prod B₁ B₂) ψ (fun x => f₁ x.1 * f₂ x.2) y =
      fourierWRT μ₁ B₁ ψ f₁ y.1 * fourierWRT μ₂ B₂ ψ f₂ y.2 := by
  unfold fourierWRT
  rw [← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [LinearMap.BilinForm.prod_apply, NontrivialAddChar.map_add]
  ring

/-- **The Fourier transform of a tensor product**, transported along a measurable equivalence
`e : V₁ × V₂ ≃ V` that carries the orthogonal sum `B₁ ⊕ B₂` to `B`: if
`f(e(x₁, x₂)) = f₁(x₁) f₂(x₂)`, then `f̂(e(y₁, y₂)) = f̂₁(y₁) f̂₂(y₂)` for the measure
`e_*(μ₁ × μ₂)` on `V`. -/
theorem fourierWRT_map_prod_mul {V₁ V₂ V : Type*} [AddCommGroup V₁] [Module F V₁]
    [MeasurableSpace V₁] [AddCommGroup V₂] [Module F V₂] [MeasurableSpace V₂] [AddCommGroup V]
    [Module F V] [MeasurableSpace V] (μ₁ : Measure V₁) (μ₂ : Measure V₂) [SFinite μ₁]
    [SFinite μ₂] {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}
    {B : LinearMap.BilinForm F V} (e : V₁ × V₂ ≃ᵐ V)
    (hB : ∀ x y, B (e x) (e y) = B₁ x.1 y.1 + B₂ x.2 y.2) (ψ : NontrivialAddChar F)
    {f : V → ℂ} {f₁ : V₁ → ℂ} {f₂ : V₂ → ℂ} (hf : ∀ x, f (e x) = f₁ x.1 * f₂ x.2)
    (y : V₁ × V₂) :
    fourierWRT ((μ₁.prod μ₂).map e) B ψ f (e y) =
      fourierWRT μ₁ B₁ ψ f₁ y.1 * fourierWRT μ₂ B₂ ψ f₂ y.2 := by
  rw [← fourierWRT_prod_mul]
  unfold fourierWRT
  rw [integral_map_equiv e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hf, hB, LinearMap.BilinForm.prod_apply]

/-- The Fourier transform is additive on finite sums of test functions, for a measure finite on
compacts on a space with its module topology. -/
theorem fourierWRT_sum_of_isTestFn {V : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [IsModuleTopology F V] [MeasurableSpace V] [OpensMeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasureOnCompacts μ] (B : LinearMap.BilinForm F V) (ψ : NontrivialAddChar F)
    {ι : Type*} (t : Finset ι) {g : ι → V → ℂ} (hg : ∀ i ∈ t, IsTestFn (g i)) (Y : V) :
    fourierWRT μ B ψ (∑ i ∈ t, g i) Y = ∑ i ∈ t, fourierWRT μ B ψ (g i) Y := by
  have hBY : Continuous fun X : V => B X Y :=
    IsModuleTopology.continuous_of_linearMap (B.flip Y)
  unfold fourierWRT
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum t fun i hi =>
    ((hg i hi).1.continuous.mul (ψ.continuous_val.comp hBY)).integrable_of_hasCompactSupport
      (hg i hi).2.mul_right

/-- Transport `IsSelfDual` to a new bilinear form `B'` related to `B` by a homeomorphism `e` in the
second slot: if `B' u v = B u (e v)` and `e_* μ = (c ^ 2)⁻¹ • μ` with `c ≠ 0`, then `c • μ` is
self-dual for `(B', ψ)`. -/
theorem IsSelfDual.smul_of_bilin_comp_right {V : Type*} [AddCommGroup V] [Module F V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
    {B B' : LinearMap.BilinForm F V} {ψ : NontrivialAddChar F} {μ : Measure V}
    (hμ : IsSelfDual μ B ψ) (e : V ≃ₜ V) (hB : ∀ u v, B' u v = B u (e v))
    {c : ℝ≥0} (hc0 : c ≠ 0) (hmap : μ.map e = (c ^ 2)⁻¹ • μ) :
    IsSelfDual (c • μ) B' ψ := by
  haveI := hμ.1
  refine ⟨Measure.IsAddHaarMeasure.nnreal_smul μ hc0, fun f hf Z => ?_⟩
  have hfour : ∀ Y, fourierWRT (c • μ) B' ψ f Y = ((c : ℝ) : ℂ) * fourierWRT μ B ψ f (e Y) :=
    fun Y => by
      unfold fourierWRT
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      dsimp only
      rw [hB X Y]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  simp only [hfour, hB, mul_assoc]
  rw [integral_const_mul]
  have hch := integral_map_equiv e.toMeasurableEquiv
    (fun W : V => fourierWRT μ B ψ f W * ψ (-(B Z W))) (μ := μ)
  change ∫ W, fourierWRT μ B ψ f W * ψ (-(B Z W)) ∂(μ.map e) =
      ∫ W, fourierWRT μ B ψ f (e W) * ψ (-(B Z (e W))) ∂μ at hch
  rw [hmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at hch
  rw [← hch, hμ.2 f hf Z, ← mul_assoc, ← mul_assoc]
  have hc_cancel : ((c : ℝ) : ℂ) * ((c : ℝ) : ℂ) * ((((c ^ 2)⁻¹ : ℝ≥0) : ℝ) : ℂ) = 1 := by
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
    push_cast
    field_simp [hcR]
  rw [hc_cancel, one_mul]

/-- `selfDualMeasure B ψ` is self-dual as soon as some self-dual measure exists. -/
theorem isSelfDual_selfDualMeasure {V : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [MeasurableSpace V] {B : LinearMap.BilinForm F V} {ψ : NontrivialAddChar F}
    (h : ∃ μ, IsSelfDual μ B ψ) : IsSelfDual (selfDualMeasure B ψ) B ψ := by
  unfold selfDualMeasure
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The standard multiplication pairing `(x, y) ↦ x * y` on a field is nondegenerate. -/
theorem mul_nondegenerate {K : Type*} [Field K] : (LinearMap.mul K K).Nondegenerate :=
  ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩

/-- The self-dual additive Haar measure on `F` for `(x, y) ↦ ψ(x y)`. -/
def selfDualField [MeasurableSpace F] (ψ : NontrivialAddChar F) : Measure F :=
  selfDualMeasure (LinearMap.mul F F) ψ

/-- Over an ultrametric local field, `selfDualField ψ` is self-dual for `(x, y) ↦ ψ(x y)`. -/
theorem isSelfDual_selfDualField [LocalField F] [IsUltrametricDist F] [MeasurableSpace F]
    [BorelSpace F] (ψ : NontrivialAddChar F) :
    IsSelfDual (selfDualField ψ) (LinearMap.mul F F) ψ :=
  isSelfDual_selfDualMeasure (exists_isSelfDual (LinearMap.mul F F) mul_nondegenerate ψ)

end FourierWRT

section SelfDualTransport

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]

/-- **Uniqueness of the self-dual measure.** Two Haar measures on `V` that are both self-dual for
`B` and `ψ` are equal: they differ by a constant `c > 0`, and Fourier inversion for `c μ` reads
`c² f = f`.

Source: Weil, *Basic Number Theory*, 3rd ed., Ch. VII §2, pp. 104–105 ("the" self-dual Haar
measure for a given identification of `G` with `G*`), together with the uniqueness of Haar measure.
Weil's identification `V ≅ V*` needs `B` nondegenerate; the argument below does not use this.

Proof: by uniqueness of Haar measure (`V` is locally compact and second countable),
`ν = c μ` with `c > 0`; then `f(0) = c² f(0)` for a test function `f` with `f(0) ≠ 0`
(`exists_isTestFn_ne_zero`), so `c = 1`. -/
theorem isSelfDual_unique {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    {B : LinearMap.BilinForm F V} {ψ : NontrivialAddChar F} {μ ν : Measure V}
    (hμ : IsSelfDual μ B ψ) (hν : IsSelfDual ν B ψ) : μ = ν := by
  haveI := IsModuleTopology.isTopologicalAddGroup F V
  haveI := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V)
  haveI := secondCountableTopology_of_finiteDimensional F V
  haveI := hμ.1
  haveI := hν.1
  have hc := Measure.isAddLeftInvariant_eq_smul ν μ
  set c := Measure.addHaarScalarFactor ν μ
  obtain ⟨f, hf, hf0⟩ := exists_isTestFn_ne_zero F V
  have h1 := hμ.2 f hf 0
  have h2 := hν.2 f hf 0
  have hfour : fourierWRT ν B ψ f = fun Y => (c : ℂ) * fourierWRT μ B ψ f Y := by
    funext Y
    rw [fourierWRT, fourierWRT, hc, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
  rw [hfour, hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at h2
  simp only [mul_assoc] at h2
  rw [integral_const_mul, h1, ← mul_assoc] at h2
  have hc2 : ((c : ℝ) : ℂ) * (c : ℂ) = 1 := mul_right_cancel₀ hf0 (h2.trans (one_mul _).symm)
  have hc1 : c = 1 := by
    have : (c : ℝ) * c = 1 := by exact_mod_cast hc2
    have hpos : (0 : ℝ) ≤ c := c.property
    have : (c : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  rw [hc, hc1, one_smul]

omit [PAdicField F] in
/-- One direction of `isSelfDual_map_iff`. -/
theorem IsSelfDual.map {V V' : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V] [AddCommGroup V'] [Module F V']
    [TopologicalSpace V'] [IsTopologicalAddGroup V'] [MeasurableSpace V'] [BorelSpace V']
    (e : V ≃ₗ[F] V') (he : Continuous e) (he' : Continuous e.symm)
    {B : LinearMap.BilinForm F V} {B' : LinearMap.BilinForm F V'}
    (hB : ∀ u v, B' (e u) (e v) = B u v) {ψ : NontrivialAddChar F} {μ : Measure V}
    (hμ : IsSelfDual μ B ψ) : IsSelfDual (μ.map e) B' ψ := by
  let h : V ≃ₜ V' := ⟨e.toEquiv, he, he'⟩
  let em : V ≃ᵐ V' := h.toMeasurableEquiv
  have hem : (em : V → V') = e := rfl
  haveI := hμ.1
  refine ⟨e.toAddEquiv.isAddHaarMeasure_map μ he he', fun f hf Z' => ?_⟩
  have hf' : IsTestFn (f ∘ e) :=
    ⟨hf.1.comp_continuous he, hf.2.comp_homeomorph h⟩
  have hfour : ∀ Y, fourierWRT (μ.map e) B' ψ f (e Y) = fourierWRT μ B ψ (f ∘ e) Y := fun Y => by
    unfold fourierWRT
    rw [← hem, integral_map_equiv em]
    simp only [hem, Function.comp_apply, hB]
  calc ∫ Y', fourierWRT (μ.map e) B' ψ f Y' * ψ (-(B' Z' Y')) ∂(μ.map e)
      = ∫ Y, fourierWRT (μ.map e) B' ψ f (e Y) * ψ (-(B' Z' (e Y))) ∂μ := by
        rw [← hem, integral_map_equiv em]
    _ = ∫ Y, fourierWRT μ B ψ (f ∘ e) Y * ψ (-(B (e.symm Z') Y)) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
        simp only [hfour, ← hB, LinearEquiv.apply_symm_apply]
    _ = f Z' := by rw [hμ.2 _ hf' (e.symm Z'), Function.comp_apply, LinearEquiv.apply_symm_apply]

omit [PAdicField F] in
/-- **Self-duality is transported by isometries**: for a linear homeomorphism `e : V ≃ V'` with
`B'(e u, e v) = B(u, v)`, `e_* μ` is self-dual for `B'` iff `μ` is self-dual for `B`
(change of variables). -/
theorem isSelfDual_map_iff {V V' : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V] [AddCommGroup V'] [Module F V']
    [TopologicalSpace V'] [IsTopologicalAddGroup V'] [MeasurableSpace V'] [BorelSpace V']
    (e : V ≃ₗ[F] V') (he : Continuous e) (he' : Continuous e.symm)
    {B : LinearMap.BilinForm F V} {B' : LinearMap.BilinForm F V'}
    (hB : ∀ u v, B' (e u) (e v) = B u v) (ψ : NontrivialAddChar F) (μ : Measure V) :
    IsSelfDual (μ.map e) B' ψ ↔ IsSelfDual μ B ψ := by
  refine ⟨fun h => ?_, IsSelfDual.map e he he' hB⟩
  have hB' : ∀ u v, B (e.symm u) (e.symm v) = B' u v := fun u v => by
    rw [← hB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have := IsSelfDual.map e.symm he' he hB' h
  rwa [Measure.map_map he'.measurable he.measurable,
    show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply, Measure.map_id] at this

/-- **The self-dual measures correspond** under a linear homeomorphism `e : V ≃ V'` with
`B'(e u, e v) = B(u, v)`: `selfDualMeasure B' ψ = e_* selfDualMeasure B ψ` (transport,
`isSelfDual_map_iff`, and uniqueness, `isSelfDual_unique`). -/
theorem selfDualMeasure_map {V V' : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V] [AddCommGroup V'] [Module F V']
    [FiniteDimensional F V'] [TopologicalSpace V'] [IsTopologicalAddGroup V']
    [IsModuleTopology F V'] [MeasurableSpace V'] [BorelSpace V']
    (e : V ≃ₗ[F] V') (he : Continuous e) (he' : Continuous e.symm)
    {B : LinearMap.BilinForm F V} {B' : LinearMap.BilinForm F V'}
    (hB : ∀ u v, B' (e u) (e v) = B u v) (ψ : NontrivialAddChar F) :
    selfDualMeasure B' ψ = (selfDualMeasure B ψ).map e := by
  have key := fun μ => isSelfDual_map_iff e he he' hB ψ μ
  let em : V ≃ᵐ V' := (⟨e.toEquiv, he, he'⟩ : V ≃ₜ V').toMeasurableEquiv
  unfold selfDualMeasure
  by_cases h : ∃ μ, IsSelfDual μ B ψ
  · have h' : ∃ μ, IsSelfDual μ B' ψ := ⟨_, (key _).mpr h.choose_spec⟩
    rw [dite_eq_left h, dite_eq_left h']
    exact isSelfDual_unique h'.choose_spec ((key _).mpr h.choose_spec)
  · have h' : ¬ ∃ μ, IsSelfDual μ B' ψ := by
      rintro ⟨μ', hμ'⟩
      refine h ⟨μ'.map e.symm, (key _).mp ?_⟩
      rwa [show (μ'.map e.symm).map e = μ' from em.map_map_symm]
    rw [dite_eq_right h, dite_eq_right h', Measure.map_zero]

/-- The self-dual measure on a Lie subalgebra on which `b` is nondegenerate is self-dual
(it exists, `exists_isSelfDual`). -/
theorem isSelfDual_selfDualHaar_of_nondegenerate {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A] (𝔤 : LieSubalgebra F A)
    {b : LinearMap.BilinForm F A} (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (ψ : NontrivialAddChar F) :
    IsSelfDual (selfDualHaar 𝔤 b ψ) (restrictForm 𝔤 b) ψ := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  have hind : IsInducing (𝔤.incl.toLinearMap : ↥𝔤 → A) := IsInducing.subtypeVal
  exact isSelfDual_selfDualMeasure
    (exists_isSelfDual_of_isInducing 𝔤.incl.toLinearMap hind Subtype.val_injective _ hnd ψ)

end SelfDualTransport

section SelfDualProd

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

section VectorSpace

variable {V₁ V₂ : Type*}
  [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁] [TopologicalSpace V₁]
  [IsModuleTopology F V₁] [MeasurableSpace V₁] [BorelSpace V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂] [TopologicalSpace V₂]
  [IsModuleTopology F V₂] [MeasurableSpace V₂] [BorelSpace V₂]

/-- **The self-dual measure of an orthogonal sum is the product of the self-dual measures**:
for nondegenerate `B₁`, `B₂`, `selfDualMeasure (B₁ ⊕ B₂) ψ = selfDualMeasure B₁ ψ × selfDualMeasure
B₂ ψ` (the product is self-dual, `isSelfDual_prod`, and self-dual measures are unique,
`isSelfDual_unique`). -/
theorem selfDualMeasure_prod {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) (ψ : NontrivialAddChar F) :
    selfDualMeasure (LinearMap.BilinForm.prod B₁ B₂) ψ =
      (selfDualMeasure B₁ ψ).prod (selfDualMeasure B₂ ψ) := by
  haveI := secondCountableTopology_of_finiteDimensional F V₁
  haveI := secondCountableTopology_of_finiteDimensional F V₂
  have h₁ : ∃ μ, IsSelfDual μ B₁ ψ := exists_isSelfDual B₁ hB₁ ψ
  have h₂ : ∃ μ, IsSelfDual μ B₂ ψ := exists_isSelfDual B₂ hB₂ ψ
  have hprod := isSelfDual_prod hB₁ hB₂ (isSelfDual_selfDualMeasure h₁)
    (isSelfDual_selfDualMeasure h₂)
  exact isSelfDual_unique (isSelfDual_selfDualMeasure ⟨_, hprod⟩) hprod

/-- **The self-dual measure of an orthogonal direct sum**, transported along a linear
homeomorphism `e : V₁ × V₂ ≃ V` with `B(e x, e y) = B₁(x₁, y₁) + B₂(x₂, y₂)`:
`selfDualMeasure B ψ = e_*(selfDualMeasure B₁ ψ × selfDualMeasure B₂ ψ)`. -/
theorem selfDualMeasure_eq_map_prod {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V]
    [BorelSpace V] {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}
    {B : LinearMap.BilinForm F V} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (e : (V₁ × V₂) ≃ₗ[F] V) (he : Continuous e) (he' : Continuous e.symm)
    (hB : ∀ x y, B (e x) (e y) = B₁ x.1 y.1 + B₂ x.2 y.2) (ψ : NontrivialAddChar F) :
    selfDualMeasure B ψ = ((selfDualMeasure B₁ ψ).prod (selfDualMeasure B₂ ψ)).map e := by
  haveI := secondCountableTopology_of_finiteDimensional F V₁
  haveI := secondCountableTopology_of_finiteDimensional F V₂
  haveI := IsModuleTopology.isTopologicalAddGroup F V₁
  haveI := IsModuleTopology.isTopologicalAddGroup F V₂
  haveI := IsModuleTopology.isTopologicalAddGroup F V
  rw [← selfDualMeasure_prod hB₁ hB₂ ψ]
  exact selfDualMeasure_map e he he' (fun x y => by rw [hB, LinearMap.BilinForm.prod_apply]) ψ

end VectorSpace

section Lie

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A] {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A} {b : LinearMap.BilinForm F A}

omit [IsUltrametricDist F] in
/-- `𝔥 = 𝔪₁ ⊕ 𝔪₂` as a linear homeomorphism `𝔪₁ × 𝔪₂ ≃ 𝔥`, `(Y₁, Y₂) ↦ Y₁ + Y₂`. -/
theorem exists_continuousLinearEquiv_prod_of_sup_eq
    (hsum : 𝔥.toSubmodule = 𝔪₁.toSubmodule ⊔ 𝔪₂.toSubmodule)
    (hdisj : Disjoint 𝔪₁.toSubmodule 𝔪₂.toSubmodule) :
    ∃ e : (↥𝔪₁ × ↥𝔪₂) ≃L[F] ↥𝔥, ∀ p, (e p : A) = (p.1 : A) + (p.2 : A) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_isCompl (𝔷 := 𝔪₁.toSubmodule) hsum hdisj
  haveI := isModuleTopology_lieSubalgebra 𝔪₁
  haveI := isModuleTopology_lieSubalgebra 𝔪₂
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₁
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₂
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  let e : (↥𝔪₁ × ↥𝔪₂) ≃ₗ[F] ↥𝔥 := Φ
  exact ⟨⟨e, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩, hΦ⟩

omit [LocalField F] [IsUltrametricDist F] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A] in
/-- On `𝔥 = 𝔪₁ ⊕ 𝔪₂` with `b(𝔪₁, 𝔪₂) = b(𝔪₂, 𝔪₁) = 0`, `b` is the orthogonal sum of its
restrictions. -/
theorem restrictForm_add_of_orthogonal
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0) {Y Z : ↥𝔥} {p q : ↥𝔪₁ × ↥𝔪₂}
    (hY : (Y : A) = p.1 + p.2) (hZ : (Z : A) = q.1 + q.2) :
    restrictForm 𝔥 b Y Z = restrictForm 𝔪₁ b p.1 q.1 + restrictForm 𝔪₂ b p.2 q.2 := by
  change b (Y : A) (Z : A) = b (p.1 : A) (q.1 : A) + b (p.2 : A) (q.2 : A)
  rw [hY, hZ, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    (horth _ p.1.property _ q.2.property).1, (horth _ q.1.property _ p.2.property).2]
  abel

variable (hsum : 𝔥.toSubmodule = 𝔪₁.toSubmodule ⊔ 𝔪₂.toSubmodule)
  (hdisj : Disjoint 𝔪₁.toSubmodule 𝔪₂.toSubmodule)
  {s : ↥𝔪₁ × ↥𝔪₂ → ↥𝔥} (hs : ∀ p, (s p : A) = (p.1 : A) + (p.2 : A))
include hsum hdisj hs

/-- **Self-dual measures on an orthogonal direct sum**: if `𝔥 = 𝔪₁ ⊕ 𝔪₂` with
`b(𝔪₁, 𝔪₂) = b(𝔪₂, 𝔪₁) = 0` and `b` nondegenerate on `𝔪₁` and on `𝔪₂`, then the self-dual
measure of `𝔥` is the image of the product of those of `𝔪₁` and `𝔪₂` under `(Y₁, Y₂) ↦ Y₁ + Y₂`. -/
theorem selfDualHaar_eq_map_prod (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hnd₁ : (restrictForm 𝔪₁ b).Nondegenerate) (hnd₂ : (restrictForm 𝔪₂ b).Nondegenerate)
    (ψ : NontrivialAddChar F) :
    selfDualHaar 𝔥 b ψ = ((selfDualHaar 𝔪₁ b ψ).prod (selfDualHaar 𝔪₂ b ψ)).map s := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_prod_of_sup_eq hsum hdisj
  have hse : s = e := funext fun p => Subtype.ext ((hs p).trans (he p).symm)
  haveI := isModuleTopology_lieSubalgebra 𝔪₁
  haveI := isModuleTopology_lieSubalgebra 𝔪₂
  haveI := isModuleTopology_lieSubalgebra 𝔥
  rw [hse]
  exact selfDualMeasure_eq_map_prod hnd₁ hnd₂ e.toLinearEquiv e.continuous e.symm.continuous
    (fun x y => restrictForm_add_of_orthogonal horth (he x) (he y)) ψ

/-- **The Fourier transform of a tensor product on an orthogonal direct sum**: if
`𝔥 = 𝔪₁ ⊕ 𝔪₂` with `b(𝔪₁, 𝔪₂) = b(𝔪₂, 𝔪₁) = 0`, `b` nondegenerate on `𝔪₁` and on `𝔪₂`, and
`f(Y₁ + Y₂) = f₁(Y₁) f₂(Y₂)`, then `f̂(Y₁ + Y₂) = f̂₁(Y₁) f̂₂(Y₂)`. -/
theorem fourierLie_eq_mul_of_sup_eq (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hnd₁ : (restrictForm 𝔪₁ b).Nondegenerate) (hnd₂ : (restrictForm 𝔪₂ b).Nondegenerate)
    (ψ : NontrivialAddChar F) {f : ↥𝔥 → ℂ} {f₁ : ↥𝔪₁ → ℂ} {f₂ : ↥𝔪₂ → ℂ}
    (hf : ∀ p, f (s p) = f₁ p.1 * f₂ p.2) (p : ↥𝔪₁ × ↥𝔪₂) :
    fourierLie 𝔥 b ψ f (s p) = fourierLie 𝔪₁ b ψ f₁ p.1 * fourierLie 𝔪₂ b ψ f₂ p.2 := by
  have hmeas := selfDualHaar_eq_map_prod hsum hdisj hs horth hnd₁ hnd₂ ψ
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_prod_of_sup_eq hsum hdisj
  have hse : s = e := funext fun p => Subtype.ext ((hs p).trans (he p).symm)
  obtain ⟨-, -, -, h₃, -⟩ := lieSubalgebra_topology 𝔥
  obtain ⟨hl₁, -, -, h₁, -⟩ := lieSubalgebra_topology 𝔪₁
  obtain ⟨hl₂, -, -, h₂, -⟩ := lieSubalgebra_topology 𝔪₂
  haveI : (selfDualHaar 𝔪₁ b ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₁ hnd₁ ψ).1
  haveI : (selfDualHaar 𝔪₂ b ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₂ hnd₂ ψ).1
  let em : (↥𝔪₁ × ↥𝔪₂) ≃ᵐ ↥𝔥 := e.toHomeomorph.toMeasurableEquiv
  have hem : (em : ↥𝔪₁ × ↥𝔪₂ → ↥𝔥) = s := hse.symm
  unfold fourierLie
  rw [hmeas, ← hem]
  exact fourierWRT_map_prod_mul _ _ em
    (fun x y => restrictForm_add_of_orthogonal horth (hem ▸ hs x) (hem ▸ hs y)) ψ
    (fun x => hem ▸ hf x) p

/-- **The Fourier transform of a finite sum of tensors on an orthogonal direct sum**: under the
hypotheses of `fourierLie_eq_mul_of_sup_eq`, if `f(Y₁ + Y₂) = ∑ᵢ f₁ᵢ(Y₁) f₂ᵢ(Y₂)` with test
functions `f₁ᵢ`, `f₂ᵢ`, then `f̂(Y₁ + Y₂) = ∑ᵢ f̂₁ᵢ(Y₁) f̂₂ᵢ(Y₂)`. -/
theorem fourierLie_eq_sum_mul_of_sup_eq (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hnd₁ : (restrictForm 𝔪₁ b).Nondegenerate) (hnd₂ : (restrictForm 𝔪₂ b).Nondegenerate)
    (ψ : NontrivialAddChar F) {ι : Type*} (t : Finset ι) {f : ↥𝔥 → ℂ}
    {f₁ : ι → ↥𝔪₁ → ℂ} {f₂ : ι → ↥𝔪₂ → ℂ} (hf₁ : ∀ i ∈ t, IsTestFn (f₁ i))
    (hf₂ : ∀ i ∈ t, IsTestFn (f₂ i)) (hf : ∀ p, f (s p) = ∑ i ∈ t, f₁ i p.1 * f₂ i p.2)
    (p : ↥𝔪₁ × ↥𝔪₂) :
    fourierLie 𝔥 b ψ f (s p) =
      ∑ i ∈ t, fourierLie 𝔪₁ b ψ (f₁ i) p.1 * fourierLie 𝔪₂ b ψ (f₂ i) p.2 := by
  have hmeas := selfDualHaar_eq_map_prod hsum hdisj hs horth hnd₁ hnd₂ ψ
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_prod_of_sup_eq hsum hdisj
  have hse : s = e := funext fun p => Subtype.ext ((hs p).trans (he p).symm)
  haveI := isModuleTopology_lieSubalgebra 𝔪₁
  haveI := isModuleTopology_lieSubalgebra 𝔪₂
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₁
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₂
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  obtain ⟨-, -, -, h₃, -⟩ := lieSubalgebra_topology 𝔥
  obtain ⟨hl₁, -, -, h₁, -⟩ := lieSubalgebra_topology 𝔪₁
  obtain ⟨hl₂, -, -, h₂, -⟩ := lieSubalgebra_topology 𝔪₂
  haveI : (selfDualHaar 𝔪₁ b ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₁ hnd₁ ψ).1
  haveI : (selfDualHaar 𝔪₂ b ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₂ hnd₂ ψ).1
  haveI : (selfDualHaar 𝔥 b ψ).IsAddHaarMeasure := by
    rw [hmeas, hse]
    exact e.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map _ e.continuous e.symm.continuous
  let g : ι → ↥𝔥 → ℂ := fun i Y => f₁ i (e.symm Y).1 * f₂ i (e.symm Y).2
  have hg : ∀ i q, g i (s q) = f₁ i q.1 * f₂ i q.2 := fun i q => by
    simp only [g, hse, ContinuousLinearEquiv.symm_apply_apply]
  have hgt : ∀ i ∈ t, IsTestFn (g i) := fun i hi =>
    have h := (hf₁ i hi).mul_prod (hf₂ i hi)
    ⟨h.1.comp_continuous e.symm.continuous, h.2.comp_homeomorph e.symm.toHomeomorph⟩
  have hfg : f = ∑ i ∈ t, g i := funext fun Y => by
    obtain ⟨q, rfl⟩ : ∃ q, s q = Y := ⟨e.symm Y, by rw [hse]; exact e.apply_symm_apply Y⟩
    rw [hf, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hg i q).symm
  unfold fourierLie
  rw [hfg, fourierWRT_sum_of_isTestFn _ _ _ t hgt]
  exact Finset.sum_congr rfl fun i _ =>
    fourierLie_eq_mul_of_sup_eq hsum hdisj hs horth hnd₁ hnd₂ ψ (hg i) p

/-- **Test functions on a direct sum are sums of tensors**: if `𝔥 = 𝔪₁ ⊕ 𝔪₂` and a
test function `f` on `𝔥` vanishes at `Y₁ + Y₂` unless `Y₂ ∈ Ω₂`, then
`f(Y₁ + Y₂) = ∑ᵢ f₁ᵢ(Y₁) f₂ᵢ(Y₂)` with test functions `f₁ᵢ`, `f₂ᵢ` and each `f₂ᵢ` vanishing off
`Ω₂` (`IsTestFn.exists_eq_sum_mul`). -/
theorem exists_sum_tensor_of_sup_eq {f : ↥𝔥 → ℂ} (hf : IsTestFn f) (Ω₂ : Set ↥𝔪₂)
    (hΩ : ∀ p : ↥𝔪₁ × ↥𝔪₂, f (s p) ≠ 0 → p.2 ∈ Ω₂) :
    ∃ (ι : Type) (_ : Fintype ι) (f₁ : ι → ↥𝔪₁ → ℂ) (f₂ : ι → ↥𝔪₂ → ℂ),
      (∀ i, IsTestFn (f₁ i)) ∧ (∀ i, IsTestFn (f₂ i)) ∧
      (∀ i Y, f₂ i Y ≠ 0 → Y ∈ Ω₂) ∧
      ∀ p, f (s p) = ∑ i, f₁ i p.1 * f₂ i p.2 := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_prod_of_sup_eq hsum hdisj
  have hse : s = e := funext fun p => Subtype.ext ((hs p).trans (he p).symm)
  haveI := t2Space_of_moduleTopology F A
  obtain ⟨h₁, h₁', -, -, -⟩ := lieSubalgebra_topology 𝔪₁
  obtain ⟨h₂, h₂', -, -, -⟩ := lieSubalgebra_topology 𝔪₂
  have hg : IsTestFn (f ∘ e) :=
    ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e.toHomeomorph⟩
  obtain ⟨n, f₁, f₂, hf₁, hf₂, -, -, hproj, hsum'⟩ := IsTestFn.exists_eq_sum_mul hg
  refine ⟨Fin n, inferInstance, f₁, f₂, hf₁, hf₂, fun i Y hY => ?_, fun p => ?_⟩
  · obtain ⟨x, hx⟩ := hproj i Y hY
    exact hΩ (x, Y) (by rw [hse]; exact hx)
  · rw [hse]
    exact hsum' p

end Lie

end SelfDualProd

end GSpinGGP
