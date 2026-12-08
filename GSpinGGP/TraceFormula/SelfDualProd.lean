/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FourierSelfDual
import GSpinGGP.Foundations.TestFnProd
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.TraceFormula.JHatTransport

/-!
# Self-dual measures and Fourier transforms on an orthogonal direct sum

Let `V = V₁ ⊕ V₂` be an orthogonal direct sum of finite-dimensional spaces over a non-archimedean
local field, with nondegenerate forms `B₁`, `B₂`. The self-dual measure of `B₁ ⊕ B₂` is the product
of the self-dual measures of `B₁` and `B₂`, and the Fourier transform of `f₁ ⊗ f₂` is `f̂₁ ⊗ f̂₂`.

For a Lie subalgebra `𝔥 = 𝔪₁ ⊕ 𝔪₂` (as vector spaces) of the ambient algebra with `b(𝔪₁, 𝔪₂) =
b(𝔪₂, 𝔪₁) = 0` and `b` nondegenerate on `𝔪₁` and on `𝔪₂`, written through any map
`s : 𝔪₁ × 𝔪₂ → 𝔥` with `s(Y₁, Y₂) = Y₁ + Y₂`:

* `selfDualHaar_eq_map_prod`: `dY = s_*(dY₁ × dY₂)` for the self-dual measures;
* `fourierLie_eq_mul_of_sup_eq`: if `f(Y₁ + Y₂) = f₁(Y₁) f₂(Y₂)`, then
  `f̂(Y₁ + Y₂) = f̂₁(Y₁) f̂₂(Y₂)`;
* `fourierLie_eq_sum_mul_of_sup_eq`: the same for a finite sum of tensors of test functions;
* `exists_sum_tensor_of_sup_eq`: a test function on `𝔥` vanishing off `𝔪₁ + Ω₂` is a finite sum of
  products `f₁(Y₁) f₂(Y₂)` of test functions with every `f₂` vanishing off `Ω₂`.
-/

noncomputable section

open MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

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

/-- **Test functions on an orthogonal direct sum are sums of tensors**: if `𝔥 = 𝔪₁ ⊕ 𝔪₂` and a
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

end GSpinGGP
