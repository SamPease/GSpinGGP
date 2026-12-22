/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpHaar

/-!
# An automorphism given by conjugation preserves Haar measure if its differential does

Let `j : 𝓗 → Aˣ` embed a group in the units of a finite-dimensional algebra over a `p`-adic field,
`Z ⊆ 𝓗` the elements mapped to scalars, and `𝔤 ⊆ A` a complement of `F·1` in the Lie algebra of
`𝓗` (the hypotheses of `exists_expA_chart`). Let `φ` be a topological group automorphism of
`𝓗/Z` induced by conjugation by a unit `u` of `A`, and suppose that `X ↦ u X u⁻¹` maps `𝔤` onto
itself and preserves additive Haar measure on `𝔤` (for instance because it preserves a
nondegenerate bilinear form, `LinearMap.BilinForm.measurePreserving_isometryGroup`).

* `map_eq_of_expA_conj`: `φ` preserves every Haar measure of `𝓗/Z` (so its modulus is `1`,
  `mulEquivHaarChar_eq_one_of_map_eq`).

Proof: one `exp` chart `Φ` of `𝓗/Z` near `1` (`exists_expA_chart`) carries an additive Haar
measure `μ` of `𝔤` to the given Haar measure `μK`. Since `e^{u X u⁻¹} = u e^X u⁻¹`
(`expA_units_conj`), `φ ∘ Φ = Φ ∘ Ad(u)` near `0`, and `Ad(u)` preserves `μ`; then
`Measure.map_eq_of_chart_conj`. No unimodularity of `𝓗/Z` is used.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

section ExpChartConj

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- **An automorphism of `𝓗/Z` induced by an algebra automorphism preserves Haar measure when its
differential preserves additive Haar measure on the Lie algebra.** With the hypotheses of
`exists_expA_chart`, let `φ` be a topological group automorphism of `𝓗/Z` with
`φ(hZ) = h'Z` whenever `j h' = e (j h)` for `e : A ≃ₐ[F] A`, and `𝔸 : 𝔤 ≃ₗ 𝔤` the restriction
of `e` to `𝔤`, preserving every additive Haar measure of `𝔤`. Then `φ` preserves every Haar
measure of `𝓗/Z`. -/
theorem map_eq_of_expA_algEquiv
    {𝓗 : Type*} [Group 𝓗] [TopologicalSpace 𝓗] [IsTopologicalGroup 𝓗]
    (j : 𝓗 →* Aˣ) (hj : Topology.IsEmbedding fun h => ((j h : Aˣ) : A))
    (Z : Subgroup 𝓗) [Z.Normal]
    (hZ : ∀ h, h ∈ Z ↔ ((j h : Aˣ) : A) ∈ Set.range (algebraMap F A))
    (hscal : ∀ c : F, c ≠ 0 → ∃ h, ((j h : Aˣ) : A) = algebraMap F A c)
    (𝔤 : Submodule F A) (h𝔤 : ∀ t : F, algebraMap F A t ∈ 𝔤 → t = 0)
    (hexp : ∀ᶠ X in 𝓝 (0 : A), X ∈ 𝔤 → ∃ h, ((j h : Aˣ) : A) = expA F X)
    (hlog : ∀ᶠ W in 𝓝 (0 : A), ∀ h, ((j h : Aˣ) : A) = expA F W →
      ∃ t : F, W - algebraMap F A t ∈ 𝔤)
    [T2Space (𝓗 ⧸ Z)] [LocallyCompactSpace (𝓗 ⧸ Z)] [SecondCountableTopology (𝓗 ⧸ Z)]
    [MeasurableSpace (𝓗 ⧸ Z)] [BorelSpace (𝓗 ⧸ Z)]
    (μK : Measure (𝓗 ⧸ Z)) [μK.IsHaarMeasure]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [SecondCountableTopology 𝔤] [LocallyCompactSpace 𝔤]
    (φ : 𝓗 ⧸ Z ≃ₜ* 𝓗 ⧸ Z) (e : A ≃ₐ[F] A)
    (hφ : ∀ h h' : 𝓗, ((j h' : Aˣ) : A) = e ((j h : Aˣ) : A) → φ (h : 𝓗 ⧸ Z) = h')
    (𝔸 : 𝔤 ≃ₗ[F] 𝔤) (h𝔸 : ∀ X : 𝔤, (𝔸 X : A) = e (X : A))
    (h𝔸μ : ∀ μ : Measure 𝔤, μ.IsAddHaarMeasure → MeasurePreserving 𝔸 μ μ) :
    μK.map φ = μK := by
  let _ := isTopologicalRing_of_moduleTopology F A
  obtain ⟨μ, hμ, Φ, U, hUo, hU0, hΦc, hΦn, hΦU, hμS⟩ :=
    exists_expA_chart j hj Z hZ hscal 𝔤 h𝔤 hexp hlog μK
  have h𝔸m := h𝔸μ μ hμ
  have h𝔸symm : ∀ Y : 𝔤, (𝔸.symm Y : A) = e.symm (Y : A) := fun Y => by
    have h1 := h𝔸 (𝔸.symm Y)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [h1, AlgEquiv.symm_apply_apply]
  have hc𝔸 : Continuous 𝔸 := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ 𝔸 : 𝔤 → A) = e.toLinearMap ∘ Subtype.val := funext fun Y => h𝔸 Y
    rw [this]
    exact (IsModuleTopology.continuous_of_linearMap e.toLinearMap).comp continuous_subtypeVal
  have hc𝔸s : Continuous 𝔸.symm := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ 𝔸.symm : 𝔤 → A) = e.symm.toLinearMap ∘ Subtype.val :=
      funext fun Y => h𝔸symm Y
    rw [this]
    exact (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).comp continuous_subtypeVal
  let 𝔸' : 𝔤 ≃ₜ+ 𝔤 := ⟨𝔸.toAddEquiv, hc𝔸, hc𝔸s⟩
  refine Measure.map_eq_of_chart_conj μK μ φ Φ U hUo hU0 hΦc hΦn hμS 𝔸' h𝔸m ?_
  intro X hX hAX
  obtain ⟨h, hh, hΦh⟩ := hΦU X hX
  obtain ⟨h', hh', hΦh'⟩ := hΦU (𝔸 X) hAX
  rw [hΦh]
  change φ (h : 𝓗 ⧸ Z) = Φ (𝔸 X)
  rw [hΦh']
  refine hφ h h' ?_
  rw [hh', hh, h𝔸]
  exact (map_expA_of_leftInverse e.toLinearMap e.symm.toLinearMap
    (fun n => map_pow e (X : A) n) (fun n => e.symm_apply_apply _)).symm

/-- **An automorphism of `𝓗/Z` given by conjugation preserves Haar measure when conjugation
preserves additive Haar measure on the Lie algebra.** With the hypotheses of
`exists_expA_chart`, let `φ` be a topological group automorphism of `𝓗/Z` with
`φ(hZ) = h'Z` whenever `j h' = u (j h) u⁻¹`, and `𝔸 : 𝔤 ≃ₗ 𝔤` the conjugation `X ↦ u X u⁻¹`,
preserving every additive Haar measure of `𝔤`. Then `φ` preserves every Haar measure of `𝓗/Z`. -/
theorem map_eq_of_expA_conj
    {𝓗 : Type*} [Group 𝓗] [TopologicalSpace 𝓗] [IsTopologicalGroup 𝓗]
    (j : 𝓗 →* Aˣ) (hj : Topology.IsEmbedding fun h => ((j h : Aˣ) : A))
    (Z : Subgroup 𝓗) [Z.Normal]
    (hZ : ∀ h, h ∈ Z ↔ ((j h : Aˣ) : A) ∈ Set.range (algebraMap F A))
    (hscal : ∀ c : F, c ≠ 0 → ∃ h, ((j h : Aˣ) : A) = algebraMap F A c)
    (𝔤 : Submodule F A) (h𝔤 : ∀ t : F, algebraMap F A t ∈ 𝔤 → t = 0)
    (hexp : ∀ᶠ X in 𝓝 (0 : A), X ∈ 𝔤 → ∃ h, ((j h : Aˣ) : A) = expA F X)
    (hlog : ∀ᶠ W in 𝓝 (0 : A), ∀ h, ((j h : Aˣ) : A) = expA F W →
      ∃ t : F, W - algebraMap F A t ∈ 𝔤)
    [T2Space (𝓗 ⧸ Z)] [LocallyCompactSpace (𝓗 ⧸ Z)] [SecondCountableTopology (𝓗 ⧸ Z)]
    [MeasurableSpace (𝓗 ⧸ Z)] [BorelSpace (𝓗 ⧸ Z)]
    (μK : Measure (𝓗 ⧸ Z)) [μK.IsHaarMeasure]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [SecondCountableTopology 𝔤] [LocallyCompactSpace 𝔤]
    (φ : 𝓗 ⧸ Z ≃ₜ* 𝓗 ⧸ Z) (u : Aˣ)
    (hφ : ∀ h h' : 𝓗, ((j h' : Aˣ) : A) = (u : A) * (j h : A) * ((u⁻¹ : Aˣ) : A) →
      φ (h : 𝓗 ⧸ Z) = h')
    (𝔸 : 𝔤 ≃ₗ[F] 𝔤) (h𝔸 : ∀ X : 𝔤, (𝔸 X : A) = (u : A) * X * ((u⁻¹ : Aˣ) : A))
    (h𝔸μ : ∀ μ : Measure 𝔤, μ.IsAddHaarMeasure → MeasurePreserving 𝔸 μ μ) :
    μK.map φ = μK := by
  let e : A ≃ₐ[F] A :=
    { toFun := fun X => (u : A) * X * ((u⁻¹ : Aˣ) : A)
      invFun := fun X => ((u⁻¹ : Aˣ) : A) * X * (u : A)
      left_inv := fun X => by simp [mul_assoc]
      right_inv := fun X => by simp [mul_assoc]
      map_mul' := fun X Y => by simp [mul_assoc]
      map_add' := fun X Y => by simp [mul_add, add_mul]
      map_smul' := fun r X => by simp [mul_assoc] }
  exact map_eq_of_expA_algEquiv j hj Z hZ hscal 𝔤 h𝔤 hexp hlog μK φ e hφ 𝔸 h𝔸 h𝔸μ

end ExpChartConj

end GSpinGGP
