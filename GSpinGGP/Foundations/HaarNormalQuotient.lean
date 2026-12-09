/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Quotient formula for a closed normal subgroup

For a locally compact Hausdorff group `G`, a closed normal subgroup `N` with a Haar measure `μN`,
and the Haar measure on `G/N`, some positive finite multiple `m` of the Haar measure on `G/N`
satisfies
`∫_G φ(g) dg = ∫_{G/N} ∫_N φ(q̃ n) dμN(n) dm(q)` for `φ ∈ C_c(G)` (`q̃` any representative).

No unimodularity is needed: Mathlib's Haar measure on an extension
(`TopologicalGroup.IsSES.inducedMeasure`, built by the Riesz–Markov–Kakutani theorem from the
iterated integral) is a left Haar measure on `G`, hence a positive multiple of `Measure.haar`
(`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`).
-/

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **The quotient formula for a closed normal subgroup**: for `μN` a Haar measure on `N`, there
is `c ∈ (0, ∞)` such that `∫_G φ dg = ∫_{G/N} ∫_N φ(q̃ n) dμN(n) d(c · dq)` for every continuous
compactly supported `φ : G → ℝ`, where `dg`, `dq` are `Measure.haar` on `G` and `G/N` and `q̃` is
`Quotient.out q`. -/
theorem exists_integral_eq_integral_quotient_smul_haar (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    (μN : Measure N) [μN.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ g, φ g ∂(Measure.haar : Measure G) =
        ∫ q, ∫ n, φ (Quotient.out q * (n : G)) ∂μN ∂(c • (Measure.haar : Measure (G ⧸ N))) := by
  set H := TopologicalGroup.IsSES.ofClosedSubgroup N hN
  set μC : Measure (G ⧸ N) := Measure.haar
  set ν : Measure G := H.inducedMeasure μN μC
  set κ : ℝ≥0 := haarScalarFactor (Measure.haar : Measure G) ν
  refine ⟨(κ : ℝ≥0∞), by simpa using (haarScalarFactor_pos_of_isHaarMeasure _ ν).ne',
    ENNReal.coe_ne_top, fun φ hφ hφc => ?_⟩
  set f : CompactlySupportedContinuousMap G ℝ := ⟨⟨φ, hφ⟩, hφc⟩
  rw [integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport _ ν hφ hφc,
    integral_smul_nnreal_measure, integral_smul_measure, ENNReal.coe_toReal, NNReal.smul_def]
  congr 1
  have h1 : ∫ g, φ g ∂ν = ∫ g, f g ∂ν := rfl
  rw [h1, TopologicalGroup.IsSES.integral_inducedMeasure, TopologicalGroup.IsSES.integrate_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hq : QuotientGroup.mk' N (Quotient.out q) = q := Quotient.out_eq q
  simp only
  rw [← hq, TopologicalGroup.IsSES.pushforward_apply_apply, hq]
  rfl

end GSpinGGP
