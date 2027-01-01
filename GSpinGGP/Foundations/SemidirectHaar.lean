/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import TauCeti.MeasureTheory.Measure.Haar.SemidirectGraph

/-!
# Integration in semidirect coordinates

* `exists_lintegral_haar_eq`: the integral against Haar measure is a constant multiple of the
  integral against any other Haar measure.
* `exists_lintegral_comp_eq`: for an isomorphism `e : S ≃ Z`, `∫_S f(e s) ds = c ∫_Z f(z) dz`.
* `exists_lintegral_eq_lintegral_semidirectGraph`: if `G` is isomorphic to the semidirect graph
  `U ⋊ B` of a homomorphism `ι : B → A` normalizing `U ≤ A`, integrals over `G` are iterated
  integrals over `B` and `U`, up to a constant; from Tau Ceti's
  `isHaarMeasure_map_semidirectGraphHomeomorph`.

All results are for general locally compact groups.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace GSpinGGP

/-- The integral against Haar measure is a constant multiple of the integral against a given Haar
measure `μ`. -/
theorem exists_lintegral_haar_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞,
      ∫⁻ g, f g ∂(haar : Measure G) = c * ∫⁻ g, f g ∂μ := by
  refine ⟨haarScalarFactor (haar : Measure G) μ, ?_, ENNReal.coe_ne_top, fun f => ?_⟩
  · exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure (haar : Measure G) μ).ne'
  · conv_lhs => rw [isMulLeftInvariant_eq_smul (haar : Measure G) μ]
    rw [lintegral_smul_measure]; rfl

/-- For an isomorphism `e : S ≃ Z` of locally compact groups, `∫_S f(e s) ds = c ∫_Z f(z) dz` with
one `c ∈ (0, ∞)` for all measurable `f ≥ 0`. -/
theorem exists_lintegral_comp_eq {S Z : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (e : S ≃ₜ* Z) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : Z → ℝ≥0∞, Measurable f →
      ∫⁻ s, f (e s) ∂(haar : Measure S) = c * ∫⁻ z, f z ∂(haar : Measure Z) := by
  have := e.isHaarMeasure_map (haar : Measure S)
  obtain ⟨c, h, h', hc⟩ := exists_lintegral_haar_eq ((haar : Measure S).map e)
  refine ⟨c⁻¹, ENNReal.inv_ne_zero.2 h', ENNReal.inv_ne_top.2 h, fun f hf => ?_⟩
  rw [hc f, lintegral_map hf (show Measurable e from e.continuous.measurable), ← mul_assoc,
    ENNReal.inv_mul_cancel h h', one_mul]

/-- **Integration in semidirect coordinates**: `∫_G f dg = c ∫_B ∫_U f(E(u, b)) du db` with one
`c ∈ (0, ∞)` for all measurable `f ≥ 0`. -/
theorem exists_lintegral_eq_lintegral_semidirectGraph {A B G : Type*} [Group A] [Group B] [Group G]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup G]
    [LocallyCompactSpace B] [LocallyCompactSpace G]
    [SecondCountableTopology A] [SecondCountableTopology B] [SecondCountableTopology G]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace G] [BorelSpace G]
    {U : Subgroup A} [LocallyCompactSpace U] {ι : B →* A}
    (hU : ∀ b, ι b ∈ Subgroup.normalizer (U : Set A)) (hι : Continuous ι)
    (E : ↥(U.semidirectGraph ι hU) ≃ₜ* G) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂(haar : Measure G) =
        c * ∫⁻ b, ∫⁻ u, f (E (U.semidirectGraphHomeomorph ι hU hι (u, b))) ∂haar ∂haar := by
  have : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  have := TauCeti.isHaarMeasure_map_semidirectGraphHomeomorph hU hι
    (haar : Measure U) (haar : Measure B)
  have := E.isHaarMeasure_map
    (((haar : Measure U).prod (haar : Measure B)).map (U.semidirectGraphHomeomorph ι hU hι))
  obtain ⟨c, h0, ht, hc⟩ := exists_lintegral_haar_eq
    ((((haar : Measure U).prod (haar : Measure B)).map (U.semidirectGraphHomeomorph ι hU hι)).map E)
  have hE : Measurable E := E.continuous.measurable
  refine ⟨c, h0, ht, fun f hf => (hc f).trans ?_⟩
  have hg := (hf.comp hE).comp (U.semidirectGraphHomeomorph ι hU hι).measurable
  rw [lintegral_map hf hE]
  exact congrArg (c * ·) ((lintegral_map (hf.comp hE) (Homeomorph.measurable _)).trans
    (lintegral_prod_symm _ hg.aemeasurable))

end GSpinGGP
