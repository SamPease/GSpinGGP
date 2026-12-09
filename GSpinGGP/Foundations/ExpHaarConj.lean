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

* `map_eq_of_expA_conj`: `φ` preserves every Haar measure of `𝓗/Z`;
* `mulEquivHaarChar_eq_one_of_expA_conj`: equivalently, its modulus is `1`.

Proof: one `exp` chart `Φ` of `𝓗/Z` near `1` (`exists_expA_chart`) carries an additive Haar
measure `μ` of `𝔤` to the given Haar measure `μK`. Since `e^{u X u⁻¹} = u e^X u⁻¹`
(`expA_units_conj`), `φ ∘ Φ = Φ ∘ Ad(u)` near `0`, so `μK ∘ φ⁻¹` and `μK` agree on the measurable
subsets of a neighbourhood of `1` (Ad(u) preserves `μ`), and two Haar measures that agree near `1`
are equal (`Measure.eq_of_isHaarMeasure_of_eqOn_nhds`). No unimodularity of `𝓗/Z` is used.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

section ExpChartConj

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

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
  let _ := isTopologicalRing_of_moduleTopology F A
  obtain ⟨μ, hμ, Φ, U, hUo, hU0, hΦc, hΦn, hΦU, hμS⟩ :=
    exists_expA_chart j hj Z hZ hscal 𝔤 h𝔤 hexp hlog μK
  have h𝔸m := h𝔸μ μ hμ
  -- `𝔸` and its inverse are continuous: conjugation is continuous on `A`
  have hconj : ∀ v : Aˣ, Continuous fun X : A => (v : A) * X * ((v⁻¹ : Aˣ) : A) := fun v =>
    (continuous_const.mul continuous_id).mul continuous_const
  have h𝔸symm : ∀ Y : 𝔤, (𝔸.symm Y : A) = ((u⁻¹ : Aˣ) : A) * Y * (u : A) := fun Y => by
    have e := h𝔸 (𝔸.symm Y)
    rw [LinearEquiv.apply_symm_apply] at e
    rw [e]
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  have hc𝔸s : Continuous 𝔸.symm := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ 𝔸.symm : 𝔤 → A) =
        (fun X : A => ((u⁻¹ : Aˣ) : A) * X * (((u⁻¹)⁻¹ : Aˣ) : A)) ∘ Subtype.val := by
      funext Y; simp only [Function.comp_apply, h𝔸symm, inv_inv]
    rw [this]; exact (hconj u⁻¹).comp continuous_subtypeVal
  -- the neighbourhood on which both `Y` and `𝔸⁻¹ Y` lie in the chart domain
  set V : Set 𝔤 := U ∩ 𝔸.symm ⁻¹' U with hV
  have hVo : IsOpen V := hUo.inter (hUo.preimage hc𝔸s)
  have hV0 : (0 : 𝔤) ∈ V := ⟨hU0, by simpa using hU0⟩
  -- `φ ∘ Φ = Φ ∘ 𝔸` on `𝔸⁻¹ V`
  have hcomm : ∀ X ∈ U, 𝔸 X ∈ U → φ (Φ X) = Φ (𝔸 X) := by
    intro X hX hAX
    obtain ⟨h, hh, hΦh⟩ := hΦU X hX
    obtain ⟨h', hh', hΦh'⟩ := hΦU (𝔸 X) hAX
    rw [hΦh, hΦh']
    refine hφ h h' ?_
    rw [hh', hh, h𝔸, expA_units_conj]
  have : (μK.map φ).IsHaarMeasure := φ.isHaarMeasure_map μK
  refine (Measure.eq_of_isHaarMeasure_of_eqOn_nhds μK (μK.map φ)
    (hΦn V (hVo.mem_nhds hV0)) fun B hB hBV => ?_).symm
  -- `B = Φ '' S` with `S = V ∩ Φ⁻¹ B` measurable
  set S : Set 𝔤 := V ∩ Φ ⁻¹' B with hS
  have hSm : MeasurableSet S := by
    have hc : Continuous (V.domRestrict Φ) :=
      (hΦc.mono Set.inter_subset_left).domRestrict
    have := (hVo.measurableSet).subtype_image (hc.measurable hB)
    convert this using 1
    ext X
    constructor
    · rintro ⟨hXV, hXB⟩; exact ⟨⟨X, hXV⟩, hXB, rfl⟩
    · rintro ⟨⟨Y, hY⟩, hYB, rfl⟩; exact ⟨hY, hYB⟩
  have hBS : B = Φ '' S := by
    ext q
    refine ⟨fun hq => ?_, fun ⟨X, hX, hXq⟩ => hXq ▸ hX.2⟩
    obtain ⟨X, hX, rfl⟩ := hBV hq
    exact ⟨X, ⟨hX, hq⟩, rfl⟩
  -- `φ⁻¹ (Φ '' S) = Φ '' (𝔸⁻¹ S)`
  have hpre : φ ⁻¹' (Φ '' S) = Φ '' (𝔸 ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨Y, hY, hYq⟩
      refine ⟨𝔸.symm Y, by simpa using hY, ?_⟩
      apply φ.injective
      rw [hcomm _ hY.1.2 (by simpa using hY.1.1), LinearEquiv.apply_symm_apply, hYq]
    · rintro ⟨X, hX, rfl⟩
      have hXU : X ∈ U := by simpa using hX.1.2
      exact ⟨𝔸 X, hX, (hcomm X hXU hX.1.1).symm⟩
  have hSU : S ⊆ U := fun X hX => hX.1.1
  have hTU : 𝔸 ⁻¹' S ⊆ U := fun X hX => by simpa using hX.1.2
  have hTm : MeasurableSet (𝔸 ⁻¹' S) := h𝔸m.measurable hSm
  rw [Measure.map_apply (f := ⇑φ) (by fun_prop) hB, hBS, hpre, ← hμS _ hTU hTm,
    ← hμS _ hSU hSm, h𝔸m.measure_preimage hSm.nullMeasurableSet]

/-- **The modulus of such an automorphism is `1`** (`map_eq_of_expA_conj`, Mathlib's
`mulEquivHaarChar`). -/
theorem mulEquivHaarChar_eq_one_of_expA_conj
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
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [SecondCountableTopology 𝔤] [LocallyCompactSpace 𝔤]
    (φ : 𝓗 ⧸ Z ≃ₜ* 𝓗 ⧸ Z) (u : Aˣ)
    (hφ : ∀ h h' : 𝓗, ((j h' : Aˣ) : A) = (u : A) * (j h : A) * ((u⁻¹ : Aˣ) : A) →
      φ (h : 𝓗 ⧸ Z) = h')
    (𝔸 : 𝔤 ≃ₗ[F] 𝔤) (h𝔸 : ∀ X : 𝔤, (𝔸 X : A) = (u : A) * X * ((u⁻¹ : Aˣ) : A))
    (h𝔸μ : ∀ μ : Measure 𝔤, μ.IsAddHaarMeasure → MeasurePreserving 𝔸 μ μ) :
    mulEquivHaarChar φ = 1 := by
  have e := map_eq_of_expA_conj j hj Z hZ hscal 𝔤 h𝔤 hexp hlog (Measure.haar) φ u hφ 𝔸 h𝔸 h𝔸μ
  unfold mulEquivHaarChar
  rw! [e]
  exact Measure.haarScalarFactor_self _

end ExpChartConj

end GSpinGGP
