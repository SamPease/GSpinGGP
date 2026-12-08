/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalIntegral
import GSpinGGP.TraceFormula.OrbitMeasureProd

/-!
# `ĵ` on a sum of two commuting ideals

Let `𝔥 = 𝔪₁ ⊕ 𝔪₂` be a sum of two commuting ideals on which `G` acts independently
(`IsIdealSum`), and `b` an invariant form, nondegenerate on `𝔥`, with `𝔪₁ ⊥ 𝔪₂`. The nilpotent
orbits of `𝔥` are the sums `O₁ + O₂` (`IsIdealSum.nilOrbitEquiv`) and their orbit measures are
products (`IsIdealSum.isOrbitMeasure_eq_map_prod`). This file draws the consequences for the
functions `ĵ(O, ·)` (Beuzart-Plessis, Astérisque 418, §1.8, p. 34; Thesis §4.1.1):

* `IsIdealSum.isRegularSS_sumEquiv_iff`: `Y₁ + Y₂` is regular semisimple in `𝔥` iff `Y₁` and
  `Y₂` are regular semisimple in the summands (given that semisimplicity passes to the
  summands);
* `IsIdealSum.integral_fourierLie_orbitMeasure_tensor`: `μ_{O₁+O₂}((f₁ ⊗ f₂)^) =
  μ_{O₁}(f̂₁) μ_{O₂}(f̂₂)`;
* `IsIdealSum.integral_mul_eq_sum_of_isJHat`: for `j` representing `f ↦ μ_{O₁+O₂}(f̂)` and a test
  function `f = Σᵢ f₁ᵢ ⊗ f₂ᵢ`, `∫ f j = Σᵢ μ_{O₁}(f̂₁ᵢ) μ_{O₂}(f̂₂ᵢ)`;
* `IsIdealSum.isJHat_mul`, `IsIdealSum.jHat_sumEquiv`: the product formula
  `ĵ(O₁ + O₂, Y₁ + Y₂) = ĵ(O₁, Y₁) ĵ(O₂, Y₂)` on regular semisimple elements;
* `IsIdealSum.eqOn_zero_of_factor`, `IsIdealSum.jHat_eq_zero_of_factor`: if the distribution
  `f₂ ↦ μ_{O₂}(f̂₂)` vanishes on test functions supported in `Ω₂`, then `ĵ(O₁ + O₂, ·)` vanishes
  on every open set of regular elements whose `𝔪₂`-components lie in `Ω₂`;
* `IsIdealSum.exists_isJHat_right` (in `TraceFormula/JHatIdealSumFactor.lean`): a representative
  of `f₂ ↦ μ_{O₂}(f̂₂)` on `𝔪₂`, obtained by averaging one of `f ↦ μ_{0+O₂}(f̂)` on `𝔥` over a
  compact open set of regular elements of `𝔪₁`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

namespace IsIdealSum

variable {G : Subgroup Aˣ} {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A} (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂)
include h

/-! ### Regular semisimple elements -/

/-- The centralizer of `Y₁ + Y₂` in `𝔥` is abelian iff those of `Y₁` in `𝔪₁` and `Y₂` in `𝔪₂`
are (`add_mem_lieCentralizer_add_iff`; the two summands commute). -/
theorem isLieAbelian_lieCentralizer_add_iff {Y₁ Y₂ : A} (hY₁ : Y₁ ∈ 𝔪₁) (hY₂ : Y₂ ∈ 𝔪₂) :
    IsLieAbelian ↥(lieCentralizer 𝔥 (Y₁ + Y₂)) ↔
      IsLieAbelian ↥(lieCentralizer 𝔪₁ Y₁) ∧ IsLieAbelian ↥(lieCentralizer 𝔪₂ Y₂) := by
  simp only [isLieAbelian_iff_forall_commute]
  have z₁ : (0 : A) ∈ lieCentralizer 𝔪₁ Y₁ := zero_mem _
  have z₂ : (0 : A) ∈ lieCentralizer 𝔪₂ Y₂ := zero_mem _
  constructor
  · intro hc
    refine ⟨fun W hW W' hW' => ?_, fun W hW W' hW' => ?_⟩
    · have m : ∀ {V}, V ∈ lieCentralizer 𝔪₁ Y₁ → V + 0 ∈ lieCentralizer 𝔥 (Y₁ + Y₂) :=
        fun hV => (h.add_mem_lieCentralizer_add_iff hY₁ hY₂ (mem_lieCentralizer.mp hV).1
          (zero_mem _)).mpr ⟨hV, z₂⟩
      simpa using hc _ (m hW) _ (m hW')
    · have m : ∀ {V}, V ∈ lieCentralizer 𝔪₂ Y₂ → 0 + V ∈ lieCentralizer 𝔥 (Y₁ + Y₂) :=
        fun hV => (h.add_mem_lieCentralizer_add_iff hY₁ hY₂ (zero_mem _)
          (mem_lieCentralizer.mp hV).1).mpr ⟨z₁, hV⟩
      simpa using hc _ (m hW) _ (m hW')
  · rintro ⟨hc₁, hc₂⟩ Z hZ Z' hZ'
    obtain ⟨W₁, h₁, W₂, h₂, rfl⟩ := h.exists_add (mem_lieCentralizer.mp hZ).1
    obtain ⟨W₁', h₁', W₂', h₂', rfl⟩ := h.exists_add (mem_lieCentralizer.mp hZ').1
    obtain ⟨c₁, c₂⟩ := (h.add_mem_lieCentralizer_add_iff hY₁ hY₂ h₁ h₂).mp hZ
    obtain ⟨c₁', c₂'⟩ := (h.add_mem_lieCentralizer_add_iff hY₁ hY₂ h₁' h₂').mp hZ'
    simp only [mul_add, add_mul, hc₁ _ c₁ _ c₁', hc₂ _ c₂ _ c₂', (h.commute₁₂ h₁ h₂').eq,
      (h.commute₁₂ h₁' h₂).eq]
    abel

/-- **Regular semisimple elements of `𝔥 = 𝔪₁ ⊕ 𝔪₂` are sums of regular semisimple elements**,
given that semisimplicity passes to the summands (`hss`; the converse holds since commuting
semisimple elements have a semisimple sum, `F` being perfect). -/
theorem isRegularSS_add_iff [PerfectField F] [FiniteDimensional F A]
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c) {Y₁ Y₂ : A}
    (hY₁ : Y₁ ∈ 𝔪₁) (hY₂ : Y₂ ∈ 𝔪₂) :
    IsRegularSS 𝔥 (Y₁ + Y₂) ↔ IsRegularSS 𝔪₁ Y₁ ∧ IsRegularSS 𝔪₂ Y₂ := by
  unfold IsRegularSS
  rw [h.isLieAbelian_lieCentralizer_add_iff hY₁ hY₂]
  constructor
  · rintro ⟨hs, a₁, a₂⟩
    exact ⟨⟨(hss _ hY₁ _ hY₂ hs).1, a₁⟩, (hss _ hY₁ _ hY₂ hs).2, a₂⟩
  · rintro ⟨⟨s₁, a₁⟩, s₂, a₂⟩
    exact ⟨isSS_add_of_commute (h.commute₁₂ hY₁ hY₂) s₁ s₂, a₁, a₂⟩

/-- `isRegularSS_add_iff` for `h.sumEquiv p`. -/
theorem isRegularSS_sumEquiv_iff [PerfectField F] [FiniteDimensional F A]
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c) (p : ↥𝔪₁ × ↥𝔪₂) :
    IsRegularSS 𝔥 (h.sumEquiv p : A) ↔ IsRegularSS 𝔪₁ (p.1 : A) ∧ IsRegularSS 𝔪₂ (p.2 : A) :=
  h.isRegularSS_add_iff hss p.1.2 p.2.2

/-- `O₁ + O₂` as a set: the nilpotent orbit `h.nilOrbitEquiv (O₁, O₂)` of `𝔥` is the set of sums
of elements of `O₁` and `O₂`. -/
theorem image_val_nilOrbitSet_nilOrbitEquiv (O₁ : NilOrbit G 𝔪₁) (O₂ : NilOrbit G 𝔪₂) :
    (Subtype.val '' nilOrbitSet (h.nilOrbitEquiv (O₁, O₂)) : Set A) =
      (fun p : A × A => p.1 + p.2) ''
        ((Subtype.val '' nilOrbitSet O₁) ×ˢ (Subtype.val '' nilOrbitSet O₂)) := by
  ext Z
  constructor
  · rintro ⟨Z', hZ', rfl⟩
    obtain ⟨p, rfl⟩ := h.sumEquiv.surjective Z'
    have hp : p ∈ h.sumEquiv ⁻¹' nilOrbitSet (h.nilOrbitEquiv (O₁, O₂)) := hZ'
    rw [h.preimage_sumEquiv_nilOrbitSet] at hp
    exact ⟨((p.1 : A), (p.2 : A)), ⟨⟨p.1, hp.1, rfl⟩, ⟨p.2, hp.2, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨_, _⟩, ⟨⟨Y₁, hY₁, rfl⟩, ⟨Y₂, hY₂, rfl⟩⟩, rfl⟩
    have hp : (Y₁, Y₂) ∈ h.sumEquiv ⁻¹' nilOrbitSet (h.nilOrbitEquiv (O₁, O₂)) := by
      rw [h.preimage_sumEquiv_nilOrbitSet]; exact ⟨hY₁, hY₂⟩
    exact ⟨_, hp, rfl⟩

/-- **Every pair of nilpotent orbits of the summands sums to a nilpotent orbit of `𝔥`**. -/
theorem exists_nilOrbit_of_sum (O₁ : NilOrbit G 𝔪₁) (O₂ : NilOrbit G 𝔪₂) :
    ∃ O : NilOrbit G 𝔥,
      (Subtype.val '' nilOrbitSet O : Set A) =
        (fun p : A × A => p.1 + p.2) ''
          ((Subtype.val '' nilOrbitSet O₁) ×ˢ (Subtype.val '' nilOrbitSet O₂)) :=
  ⟨_, h.image_val_nilOrbitSet_nilOrbitEquiv O₁ O₂⟩

/-! ### Products of orbit measures and of `ĵ` -/

section Fourier

variable [PAdicField F] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]
  {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F}

omit h in
/-- The chosen orbit measure is an orbit measure when one exists. -/
theorem isOrbitMeasure_orbitMeasure_of_exists {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {O : NilOrbit G 𝔤} (hμ : ∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ) :
    IsOrbitMeasure G 𝔤 b ψ O (orbitMeasure G 𝔤 b ψ O) := by
  unfold orbitMeasure; rw [dite_eq_left hμ]; exact hμ.choose_spec

omit h in
/-- The chosen representative of `f ↦ μ_O(f̂)` represents it when one exists. -/
theorem isJHat_choose_of_exists {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {O : NilOrbit G 𝔤} (hj : ∃ j, IsJHat G 𝔤 b ψ O j) :
    IsJHat G 𝔤 b ψ O (fun X : ↥𝔤 => jHat G 𝔤 b ψ O (X : A)) := by
  have e : (fun X : ↥𝔤 => jHat G 𝔤 b ψ O (X : A)) = hj.choose := funext fun X => by
    simp only [jHat, dite_eq_left hj, X.2, ↓reduceDIte]
  rw [e]; exact hj.choose_spec

/-- **Orbit measures on the first summand are σ-finite** (`IsOrbitMeasure.sigmaFinite`), given the
local surjectivity of the orbit charts on `𝔥` (which passes to `𝔪₁`,
`eventually_conj_eq_orbitMap_of_commute_in`). -/
theorem sigmaFinite_of_isOrbitMeasure_left
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    {O₁ : NilOrbit G 𝔪₁} {μ₁ : Measure ↥𝔪₁} (hμ₁ : IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁) :
    SigmaFinite μ₁ := by
  haveI := t2Space_of_moduleTopology F A
  set X₁ : ↥𝔪₁ := ⟨(Quotient.out O₁).1, (Quotient.out O₁).2.1⟩
  have hX₁ : X₁ ∈ nilOrbitSet O₁ := ⟨(Quotient.out O₁).2.2, Quotient.out_eq O₁⟩
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.ker (LieAlgebra.ad F ↥𝔪₁ X₁))
  exact IsOrbitMeasure.sigmaFinite h.conj₁ hX₁ hC₁.symm (fun U hU =>
    eventually_conj_eq_orbitMap_of_commute_in (𝔷 := 𝔪₂.toSubmodule) (by rw [h.sum, sup_comm])
      (fun Z hZ a ha => (h.commute₁₂ ha hZ).symm) h.le₁ hsurj X₁ C₁ hC₁.symm hU) hμ₁

/-- `sigmaFinite_of_isOrbitMeasure_left` for the second summand. -/
theorem sigmaFinite_of_isOrbitMeasure_right
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    {O₂ : NilOrbit G 𝔪₂} {μ₂ : Measure ↥𝔪₂} (hμ₂ : IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂) :
    SigmaFinite μ₂ :=
  h.symm.sigmaFinite_of_isOrbitMeasure_left hsurj hμ₂

/-- **`μ_{O₁+O₂}((f₁ ⊗ f₂)^) = μ_{O₁}(f̂₁) μ_{O₂}(f̂₂)`**: the orbit measure of `O₁ + O₂` is the
image of the product of those of `O₁` and `O₂` (`isOrbitMeasure_eq_map_prod`), and the Fourier
transform of `f₁ ⊗ f₂` is `f̂₁ ⊗ f̂₂` (`fourierLie_eq_mul_of_sup_eq`). No integrability is
needed (`integral_prod_mul`). -/
theorem integral_fourierLie_orbitMeasure_tensor
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    {O₁ : NilOrbit G 𝔪₁} {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : ∃ μ₁, IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁) (hμ₂ : ∃ μ₂, IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂)
    {f : ↥𝔥 → ℂ} {f₁ : ↥𝔪₁ → ℂ} {f₂ : ↥𝔪₂ → ℂ} (hf : ∀ p, f (h.sumEquiv p) = f₁ p.1 * f₂ p.2) :
    ∫ X, fourierLie 𝔥 b ψ f X ∂(orbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂))) =
      (∫ X, fourierLie 𝔪₁ b ψ f₁ X ∂(orbitMeasure G 𝔪₁ b ψ O₁)) *
        ∫ X, fourierLie 𝔪₂ b ψ f₂ X ∂(orbitMeasure G 𝔪₂ b ψ O₂) := by
  have i₁ := isOrbitMeasure_orbitMeasure_of_exists hμ₁
  have i₂ := isOrbitMeasure_orbitMeasure_of_exists hμ₂
  haveI := h.sigmaFinite_of_isOrbitMeasure_left hsurj i₁
  haveI := h.sigmaFinite_of_isOrbitMeasure_right hsurj i₂
  rw [h.isOrbitMeasure_eq_map_prod horth hinv hnd hsurj
    (isOrbitMeasure_orbitMeasure_of_exists hμ) i₁ i₂, ← h.coe_sumMeasurableEquiv,
    integral_map_equiv]
  simp_rw [h.coe_sumMeasurableEquiv]
  rw [← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  exact fourierLie_eq_mul_of_sup_eq h.sum h.disj (h.coe_sumEquiv_apply) horth
    (h.restrictForm_nondegenerate_left horth hnd) (h.restrictForm_nondegenerate_right horth hnd)
    ψ hf p

/-- `(Y₁, Y₂) ↦ Y₁ + Y₂` as a homeomorphism `𝔪₁ × 𝔪₂ ≃ 𝔥`. -/
def sumHomeomorph : (↥𝔪₁ × ↥𝔪₂) ≃ₜ ↥𝔥 where
  toEquiv := h.sumEquiv.toEquiv
  continuous_toFun := by
    haveI := t2Space_of_moduleTopology F A
    haveI := isTopologicalRing_of_moduleTopology F A
    haveI := isModuleTopology_lieSubalgebra 𝔪₁
    haveI := isModuleTopology_lieSubalgebra 𝔪₂
    haveI := isModuleTopology_lieSubalgebra 𝔥
    haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
    obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₁
    obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₂
    exact IsModuleTopology.continuous_of_linearMap h.sumEquiv.toLinearMap
  continuous_invFun := by
    haveI := t2Space_of_moduleTopology F A
    haveI := isTopologicalRing_of_moduleTopology F A
    haveI := isModuleTopology_lieSubalgebra 𝔪₁
    haveI := isModuleTopology_lieSubalgebra 𝔪₂
    haveI := isModuleTopology_lieSubalgebra 𝔥
    haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₁
    haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₂
    obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₁
    obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₂
    exact IsModuleTopology.continuous_of_linearMap h.sumEquiv.symm.toLinearMap

@[simp] theorem coe_sumHomeomorph : (h.sumHomeomorph : ↥𝔪₁ × ↥𝔪₂ → ↥𝔥) = h.sumEquiv := rfl

@[simp] theorem coe_sumHomeomorph_symm :
    (h.sumHomeomorph.symm : ↥𝔥 → ↥𝔪₁ × ↥𝔪₂) = h.sumEquiv.symm := rfl

/-- `Y₁ + Y₂ ↦ f₁(Y₁) f₂(Y₂)` is a test function on `𝔥` if `f₁` and `f₂` are. -/
theorem isTestFn_tensor {f₁ : ↥𝔪₁ → ℂ} {f₂ : ↥𝔪₂ → ℂ} (hf₁ : IsTestFn f₁) (hf₂ : IsTestFn f₂) :
    IsTestFn fun Z : ↥𝔥 => f₁ (h.sumEquiv.symm Z).1 * f₂ (h.sumEquiv.symm Z).2 := by
  have ht := hf₁.mul_prod hf₂
  exact ⟨ht.1.comp_continuous h.sumHomeomorph.symm.continuous,
    ht.2.comp_homeomorph h.sumHomeomorph.symm⟩

/-- **The Haar side of a sum of tensors**: if `j` represents `f ↦ μ_{O₁+O₂}(f̂)` and
`f(Y₁ + Y₂) = Σᵢ f₁ᵢ(Y₁) f₂ᵢ(Y₂)` with test functions `f₁ᵢ`, `f₂ᵢ`, then
`∫ f j = Σᵢ μ_{O₁}(f̂₁ᵢ) μ_{O₂}(f̂₂ᵢ)`. The sum is taken on the Haar side, where `j` is locally
integrable (`integral_finsetSum`); each term is `integral_fourierLie_orbitMeasure_tensor`. -/
theorem integral_mul_eq_sum_of_isJHat
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    {O₁ : NilOrbit G 𝔪₁} {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : ∃ μ₁, IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁) (hμ₂ : ∃ μ₂, IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂)
    {j : ↥𝔥 → ℂ} (hj : IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) j)
    {ι : Type*} (t : Finset ι) {f : ↥𝔥 → ℂ} {f₁ : ι → ↥𝔪₁ → ℂ} {f₂ : ι → ↥𝔪₂ → ℂ}
    (hf₁ : ∀ i ∈ t, IsTestFn (f₁ i)) (hf₂ : ∀ i ∈ t, IsTestFn (f₂ i))
    (hf : ∀ p, f (h.sumEquiv p) = ∑ i ∈ t, f₁ i p.1 * f₂ i p.2) :
    ∫ X, f X * j X ∂(selfDualHaar 𝔥 b ψ) =
      ∑ i ∈ t, (∫ X, fourierLie 𝔪₁ b ψ (f₁ i) X ∂(orbitMeasure G 𝔪₁ b ψ O₁)) *
        ∫ X, fourierLie 𝔪₂ b ψ (f₂ i) X ∂(orbitMeasure G 𝔪₂ b ψ O₂) := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  set g : ι → ↥𝔥 → ℂ := fun i Z => f₁ i (h.sumEquiv.symm Z).1 * f₂ i (h.sumEquiv.symm Z).2
  have hg : ∀ i p, g i (h.sumEquiv p) = f₁ i p.1 * f₂ i p.2 := fun i p => by
    simp only [g, LinearEquiv.symm_apply_apply]
  have hgt : ∀ i ∈ t, IsTestFn (g i) := fun i hi => h.isTestFn_tensor (hf₁ i hi) (hf₂ i hi)
  have hfg : ∀ Z, f Z * j Z = ∑ i ∈ t, g i Z * j Z := fun Z => by
    obtain ⟨p, rfl⟩ := h.sumEquiv.surjective Z
    rw [hf, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hg]
  have hint : ∀ i ∈ t, Integrable (fun Z => g i Z * j Z) (selfDualHaar 𝔥 b ψ) := fun i hi => by
    simpa [mul_comm] using hj.2.1.integrable_smul_left_of_hasCompactSupport
      (hgt i hi).1.continuous (hgt i hi).2
  simp_rw [hfg]
  rw [integral_finsetSum t hint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hj.2.2 _ (hgt i hi)]
  exact h.integral_fourierLie_orbitMeasure_tensor horth hinv hnd hsurj hμ hμ₁ hμ₂ (hg i)

/-- **`ĵ(O₁ + O₂, ·)` vanishes where the `𝔪₂`-components lie in a set `Ω₂` on which
`f₂ ↦ μ_{O₂}(f̂₂)` vanishes**: if `μ_{O₂}(f̂₂) = 0` for all test functions `f₂` supported in `Ω₂`,
then every representative `j` of `f ↦ μ_{O₁+O₂}(f̂)` vanishes on each open set `U` of regular
semisimple elements whose `𝔪₂`-components lie in `Ω₂`. A test function supported in `U` is a sum of
tensors `f₁ᵢ ⊗ f₂ᵢ` with `f₂ᵢ` supported in `Ω₂` (`exists_sum_tensor_of_sup_eq`), so it
integrates to `0` against `j` (`integral_mul_eq_sum_of_isJHat`); conclude by
`eqOn_zero_of_integral_mul_eq_zero`. -/
theorem eqOn_zero_of_factor
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    {O₁ : NilOrbit G 𝔪₁} {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : ∃ μ₁, IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁) (hμ₂ : ∃ μ₂, IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂)
    {j : ↥𝔥 → ℂ} (hj : IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) j) {Ω₂ : Set ↥𝔪₂}
    (hvan : ∀ f₂ : ↥𝔪₂ → ℂ, IsTestFn f₂ → (∀ Y, f₂ Y ≠ 0 → Y ∈ Ω₂) →
      ∫ X, fourierLie 𝔪₂ b ψ f₂ X ∂(orbitMeasure G 𝔪₂ b ψ O₂) = 0)
    {U : Set ↥𝔥} (hU : IsOpen U) (hUreg : U ⊆ {Z | IsRegularSS 𝔥 (Z : A)})
    (hUΩ : ∀ p : ↥𝔪₁ × ↥𝔪₂, h.sumEquiv p ∈ U → p.2 ∈ Ω₂) :
    Set.EqOn j 0 U := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate 𝔥 hnd ψ).1
  refine eqOn_zero_of_integral_mul_eq_zero hj.2.1 hU (hj.1.mono hUreg)
    fun f hf hcs hfU => ?_
  obtain ⟨ι, _, f₁, f₂, hf₁, hf₂, hf₂Ω, hfs⟩ := exists_sum_tensor_of_sup_eq h.sum h.disj
    (h.coe_sumEquiv_apply) ⟨hf, hcs⟩ Ω₂ fun p hp => hUΩ p (hfU _ hp)
  simp_rw [mul_comm (j _)]
  rw [h.integral_mul_eq_sum_of_isJHat horth hinv hnd hsurj hμ hμ₁ hμ₂ hj Finset.univ
    (fun i _ => hf₁ i) (fun i _ => hf₂ i) hfs]
  exact Finset.sum_eq_zero fun i _ => by rw [hvan _ (hf₂ i) (hf₂Ω i), mul_zero]

/-- `eqOn_zero_of_factor` for the chosen function `ĵ(O₁ + O₂, ·)`. -/
theorem jHat_eq_zero_of_factor
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    {O₁ : NilOrbit G 𝔪₁} {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : ∃ μ₁, IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁) (hμ₂ : ∃ μ₂, IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂)
    (hj : ∃ j, IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) j) {Ω₂ : Set ↥𝔪₂}
    (hvan : ∀ f₂ : ↥𝔪₂ → ℂ, IsTestFn f₂ → (∀ Y, f₂ Y ≠ 0 → Y ∈ Ω₂) →
      ∫ X, fourierLie 𝔪₂ b ψ f₂ X ∂(orbitMeasure G 𝔪₂ b ψ O₂) = 0)
    {U : Set ↥𝔥} (hU : IsOpen U) (hUreg : U ⊆ {Z | IsRegularSS 𝔥 (Z : A)})
    (hUΩ : ∀ p : ↥𝔪₁ × ↥𝔪₂, h.sumEquiv p ∈ U → p.2 ∈ Ω₂) {Z : ↥𝔥} (hZ : Z ∈ U) :
    jHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) (Z : A) = 0 :=
  h.eqOn_zero_of_factor horth hinv hnd hsurj hμ hμ₁ hμ₂ (isJHat_choose_of_exists hj) hvan hU
    hUreg hUΩ hZ

/-- **The product formula for representatives**: if `j₁`, `j₂` represent `f₁ ↦ μ_{O₁}(f̂₁)` and
`f₂ ↦ μ_{O₂}(f̂₂)`, then `Y₁ + Y₂ ↦ j₁(Y₁) j₂(Y₂)` represents `f ↦ μ_{O₁+O₂}(f̂)`, provided some
representative `j` of the latter exists (`hj`, used for the linearity of `f ↦ μ_{O₁+O₂}(f̂)`) and
semisimplicity passes to the summands (`hss`, for the continuity on the regular set). Both sides are
computed on sums of tensors (`exists_sum_tensor_of_sup_eq`): on the left by
`integral_mul_eq_sum_of_isJHat`, on the right by `integral_prod_mul` (the self-dual measure of `𝔥`
is the product of those of the summands, `selfDualHaar_eq_map_prod`). -/
theorem isJHat_mul
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c)
    {O₁ : NilOrbit G 𝔪₁} {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : ∃ μ₁, IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁) (hμ₂ : ∃ μ₂, IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂)
    (hj : ∃ j, IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) j)
    {j₁ : ↥𝔪₁ → ℂ} {j₂ : ↥𝔪₂ → ℂ} (hj₁ : IsJHat G 𝔪₁ b ψ O₁ j₁)
    (hj₂ : IsJHat G 𝔪₂ b ψ O₂ j₂) :
    IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂))
      (fun Z => j₁ (h.sumEquiv.symm Z).1 * j₂ (h.sumEquiv.symm Z).2) := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₁
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₂
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₁
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₂
  have hnd₁ := h.restrictForm_nondegenerate_left horth hnd
  have hnd₂ := h.restrictForm_nondegenerate_right horth hnd
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₁ hnd₁ ψ).1
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₂ hnd₂ ψ).1
  have hsd := selfDualHaar_eq_map_prod h.sum h.disj h.coe_sumEquiv_apply horth hnd₁ hnd₂ ψ
  set P : ↥𝔪₁ × ↥𝔪₂ → ℂ := fun p => j₁ p.1 * j₂ p.2
  have hPe : (fun Z => j₁ (h.sumEquiv.symm Z).1 * j₂ (h.sumEquiv.symm Z).2) =
      P ∘ h.sumHomeomorph.symm := rfl
  have hPl : LocallyIntegrable P ((selfDualHaar 𝔪₁ b ψ).prod (selfDualHaar 𝔪₂ b ψ)) :=
    MeasureTheory.LocallyIntegrable.mul_prod hj₁.2.1 hj₂.2.1
  have hsd' : selfDualHaar 𝔥 b ψ =
      ((selfDualHaar 𝔪₁ b ψ).prod (selfDualHaar 𝔪₂ b ψ)).map h.sumHomeomorph := hsd
  have hloc : LocallyIntegrable (P ∘ h.sumHomeomorph.symm) (selfDualHaar 𝔥 b ψ) := by
    rw [hsd', locallyIntegrable_map_homeomorph]
    convert hPl using 1
    funext p; simp
  refine ⟨?_, hPe ▸ hloc, fun f hf => ?_⟩
  · -- continuity on the regular set
    set R : Set (↥𝔪₁ × ↥𝔪₂) := {p | IsRegularSS 𝔪₁ (p.1 : A) ∧ IsRegularSS 𝔪₂ (p.2 : A)}
    have c₁ : ContinuousOn (fun p : ↥𝔪₁ × ↥𝔪₂ => j₁ p.1) R :=
      hj₁.1.comp continuousOn_fst fun p (hp : p ∈ R) => hp.1
    have c₂ : ContinuousOn (fun p : ↥𝔪₁ × ↥𝔪₂ => j₂ p.2) R :=
      hj₂.1.comp continuousOn_snd fun p (hp : p ∈ R) => hp.2
    have hc : ContinuousOn P R := c₁.mul c₂
    rw [hPe]
    refine hc.comp h.sumHomeomorph.symm.continuous.continuousOn fun Z hZ => ?_
    have := (h.isRegularSS_sumEquiv_iff hss (h.sumEquiv.symm Z)).mp (by simpa using hZ)
    exact this
  · -- the defining identity, on sums of tensors
    obtain ⟨ι, _, f₁, f₂, hf₁, hf₂, -, hfs⟩ := exists_sum_tensor_of_sup_eq h.sum h.disj
      (h.coe_sumEquiv_apply) hf Set.univ fun _ _ => Set.mem_univ _
    obtain ⟨j, hj⟩ := hj
    rw [hj.2.2 f hf, h.integral_mul_eq_sum_of_isJHat horth hinv hnd hsurj hμ hμ₁ hμ₂ hj
      Finset.univ (fun i _ => hf₁ i) (fun i _ => hf₂ i) hfs]
    set g : ι → ↥𝔥 → ℂ := fun i Z => f₁ i (h.sumEquiv.symm Z).1 * f₂ i (h.sumEquiv.symm Z).2
    have hgt : ∀ i ∈ Finset.univ, IsTestFn (g i) := fun i _ => h.isTestFn_tensor (hf₁ i) (hf₂ i)
    have hfg : ∀ Z, f Z * (P ∘ h.sumHomeomorph.symm) Z =
        ∑ i, g i Z * (P ∘ h.sumHomeomorph.symm) Z := fun Z => by
      obtain ⟨p, rfl⟩ := h.sumEquiv.surjective Z
      rw [hfs, Finset.sum_mul]
      simp [g]
    have hint : ∀ i ∈ Finset.univ, Integrable (fun Z => g i Z * (P ∘ h.sumHomeomorph.symm) Z)
        (selfDualHaar 𝔥 b ψ) := fun i hi => by
      simpa [mul_comm] using hloc.integrable_smul_left_of_hasCompactSupport
        (hgt i hi).1.continuous (hgt i hi).2
    rw [hPe]
    simp_rw [hfg]
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsd', ← h.sumHomeomorph.toMeasurableEquiv_coe, integral_map_equiv]
    symm
    refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans
      ((integral_prod_mul (μ := selfDualHaar 𝔪₁ b ψ) (ν := selfDualHaar 𝔪₂ b ψ)
        (fun x => f₁ i x * j₁ x) (fun y => f₂ i y * j₂ y)).trans ?_)
    · simp only [Homeomorph.toMeasurableEquiv_coe, Function.comp_apply, g, P,
        coe_sumHomeomorph]
      rw [show h.sumHomeomorph.symm (h.sumEquiv p) = p from h.sumEquiv.symm_apply_apply p,
        h.sumEquiv.symm_apply_apply p]
      ring
    · rw [← hj₁.2.2 _ (hf₁ i), ← hj₂.2.2 _ (hf₂ i)]

/-- **The product formula `ĵ(O₁ + O₂, Y₁ + Y₂) = ĵ(O₁, Y₁) ĵ(O₂, Y₂)`** for `Y₁ + Y₂` regular
semisimple (equivalently `Y₁` and `Y₂` regular semisimple, `isRegularSS_sumEquiv_iff`), given
that the regular semisimple set of `𝔥` is open (`hopen`): `isJHat_mul` for the chosen
representatives on the summands, and two representatives agree on the open regular set
(`eqOn_of_isJHat`). -/
theorem jHat_sumEquiv
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c)
    (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)})
    {O₁ : NilOrbit G 𝔪₁} {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : ∃ μ₁, IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁) (hμ₂ : ∃ μ₂, IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂)
    (hj : ∃ j, IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) j)
    (hj₁ : ∃ j₁, IsJHat G 𝔪₁ b ψ O₁ j₁) (hj₂ : ∃ j₂, IsJHat G 𝔪₂ b ψ O₂ j₂)
    (p : ↥𝔪₁ × ↥𝔪₂) (hp : IsRegularSS 𝔥 (h.sumEquiv p : A)) :
    jHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) ((p.1 : A) + p.2) =
      jHat G 𝔪₁ b ψ O₁ (p.1 : A) * jHat G 𝔪₂ b ψ O₂ (p.2 : A) := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  have hsdh := isSelfDual_selfDualHaar_of_nondegenerate 𝔥 hnd ψ
  haveI := hsdh.1
  have hP := h.isJHat_mul horth hinv hnd hsurj hss hμ hμ₁ hμ₂ hj (isJHat_choose_of_exists hj₁)
    (isJHat_choose_of_exists hj₂)
  have := eqOn_of_isJHat hsdh (isJHat_choose_of_exists hj) hP hopen le_rfl hp
  simpa using this

end Fourier

end IsIdealSum

end GSpinGGP
