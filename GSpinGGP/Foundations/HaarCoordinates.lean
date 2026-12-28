/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# The modulus of an automorphism that is linear in coordinates

Let `U` be a locally compact group and `e : E ≃ₜ U` a homeomorphism from a finite-dimensional vector
space over a locally compact field `K` which carries an additive Haar measure to a Haar measure (for
instance the exponential of a unipotent group).  An automorphism `φ` of `U` that is a linear map `A`
in the coordinate `e` multiplies Haar measure by the modulus of `det A`
(`mulEquivHaarChar_eq_distribHaarChar_det`).
-/

open MeasureTheory Measure

namespace GSpinGGP

variable {K E U : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] [SecondCountableTopology K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [IsModuleTopology K E] [MeasurableSpace E] [BorelSpace E]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [LocallyCompactSpace U]
  [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]

/-- **The modulus of an automorphism `φ` of `U` which is the linear map `A` in a coordinate
`e : E ≃ₜ U` carrying additive Haar measure to Haar measure is the modulus of `det A`.**
`U` is second countable.
Unified: every locally compact second countable field. -/
theorem mulEquivHaarChar_eq_distribHaarChar_det (e : E ≃ₜ U) {μ : Measure E} [μ.IsAddHaarMeasure]
    [(μ.map e).IsHaarMeasure] (φ : U ≃ₜ* U) (A : E ≃ₗ[K] E)
    (h : ∀ x, φ (e x) = e (A x)) : mulEquivHaarChar φ = distribHaarChar K A.det := by
  have : (μ.map e).Regular := by
    rw [isMulLeftInvariant_eq_smul (μ.map e) haar]; infer_instance
  have hA : Measurable A :=
    (IsModuleTopology.continuous_of_linearMap A.toLinearMap).measurable
  have he : Measurable e := e.continuous.measurable
  have hmap : (μ.map e).map φ = (distribHaarChar K A.det)⁻¹ • μ.map e := by
    calc (μ.map e).map φ = μ.map (φ ∘ e) := Measure.map_map φ.continuous.measurable he
      _ = μ.map (e ∘ A) := congrArg (μ.map ·) (funext h)
      _ = (μ.map A).map e := (Measure.map_map he hA).symm
      _ = _ := by rw [LinearEquiv.map_addHaar_eq_smul, map_inv, Measure.map_smul _ he.aemeasurable]
  have h1 := mulEquivHaarChar_smul_map (μ.map e) φ
  rw [hmap, smul_smul] at h1
  have h2 := haarScalarFactor_smul (μ.map e) (μ.map e)
    (c := mulEquivHaarChar φ * (distribHaarChar K A.det)⁻¹)
  simp only [h1, haarScalarFactor_self, smul_eq_mul, mul_one] at h2
  exact (mul_inv_eq_one₀ distribHaarChar_pos.ne').1 h2.symm

end GSpinGGP
