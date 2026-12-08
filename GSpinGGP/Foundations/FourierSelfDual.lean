/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.LocalFieldBridge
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
* `isSelfDual_selfDualMeasure`: `selfDualMeasure B ψ` is self-dual when a self-dual measure exists.
* `IsSelfDual.smul_of_bilin_comp_right`: transporting `IsSelfDual` along a homeomorphism acting in
  the second slot of the bilinear form and scaling the measure.
* `mul_nondegenerate`, `selfDualField`, `isSelfDual_selfDualField`: the self-dual additive Haar
  measure on `F` for `(x, y) ↦ ψ(x y)`.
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
    IsSelfDual (selfDualField ψ) (LinearMap.mul F F) ψ := by
  have hex : ∃ μ : Measure F, IsSelfDual μ (LinearMap.mul F F) ψ :=
    exists_isSelfDual (LinearMap.mul F F) mul_nondegenerate ψ
  unfold selfDualField selfDualMeasure
  rw [dite_eq_left hex]
  exact hex.choose_spec

end FourierWRT

end GSpinGGP
