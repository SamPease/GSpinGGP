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

The same holds for any short exact sequence `1 → A → B → C → 1` of topological groups
(`TopologicalGroup.IsSES`), with `C` in place of `B ⧸ A`, any Haar measure on `B` in place of
`Measure.haar`, and any section `s` of `B → C` in place of `Quotient.out`
(`TopologicalGroup.IsSES.exists_integral_eq_integral_smul_haar`).  `IsSES.ofIsOpenQuotientMap`
builds such a sequence from an open continuous surjective homomorphism with closed kernel,
and `isHaarMeasure_eq_of_apply_eq` pins a Haar measure by its value on one compact set.
-/

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **An open continuous surjective homomorphism with closed kernel is a short exact sequence**
`1 → N → B → C → 1` of topological groups, `N` being the kernel of `ψ` given as a closed
subgroup. -/
theorem _root_.TopologicalGroup.IsSES.ofIsOpenQuotientMap {B C : Type*} [Group B] [Group C]
    [TopologicalSpace B] [TopologicalSpace C] {ψ : B →* C} (hψ : IsOpenQuotientMap ψ)
    (N : Subgroup B) (hN : IsClosed (N : Set B)) (hker : ∀ b, ψ b = 1 ↔ b ∈ N) :
    TopologicalGroup.IsSES N.subtype ψ where
  isClosedEmbedding := ⟨⟨Topology.IsInducing.subtypeVal, N.subtype_injective⟩, by simpa⟩
  isOpenQuotientMap := hψ
  mulExact y := ⟨fun h => ⟨⟨y, (hker y).1 h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact (hker _).2 k.prop⟩

/-- **Weil's formula for a short exact sequence** `1 → A → B → C → 1` of locally compact groups:
for Haar measures `μA` on `A` and `μB` on `B`, there is `c ∈ (0, ∞)` such that
`∫_B f db = ∫_C ∫_A f(s(y) φ(a)) dμA(a) d(c · dy)(y)` for every continuous compactly supported
`f : B → ℝ` and every section `s` of `ψ` (`dy = Measure.haar` on `C`).

The Haar measure `TopologicalGroup.IsSES.inducedMeasure` on `B` is a positive multiple of `μB`
(`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`); no unimodularity is needed. -/
theorem _root_.TopologicalGroup.IsSES.exists_integral_eq_integral_smul_haar
    {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace C] [BorelSpace C]
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ s : C → B, (∀ y, ψ (s y) = y) →
      ∀ f : B → ℝ, Continuous f → HasCompactSupport f →
        ∫ b, f b ∂μB = ∫ y, ∫ a, f (s y * φ a) ∂μA ∂(c • (Measure.haar : Measure C)) := by
  set ν : Measure B := H.inducedMeasure μA Measure.haar
  set κ : ℝ≥0 := haarScalarFactor μB ν
  refine ⟨(κ : ℝ≥0∞), by simpa using (haarScalarFactor_pos_of_isHaarMeasure μB ν).ne',
    ENNReal.coe_ne_top, fun s hs f hf hfc => ?_⟩
  set g : CompactlySupportedContinuousMap B ℝ := ⟨⟨f, hf⟩, hfc⟩
  rw [integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport _ ν hf hfc,
    integral_smul_nnreal_measure, integral_smul_measure, ENNReal.coe_toReal, NNReal.smul_def]
  congr 1
  have h1 : ∫ b, f b ∂ν = ∫ b, g b ∂ν := rfl
  rw [h1, TopologicalGroup.IsSES.integral_inducedMeasure, TopologicalGroup.IsSES.integrate_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← hs y, TopologicalGroup.IsSES.pushforward_apply_apply, hs y]
  rfl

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
  obtain ⟨c, h0, htop, h⟩ := TopologicalGroup.IsSES.exists_integral_eq_integral_smul_haar
    (TopologicalGroup.IsSES.ofClosedSubgroup N hN) μN Measure.haar
  exact ⟨c, h0, htop, h _ Quotient.out_eq⟩

omit [T2Space G] in
/-- **Two Haar measures that agree on one compact set of nonzero measure are equal** (in a second
countable group, Haar measures are proportional,
`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`).
This is how a normalization `μ(K) = 1` on a compact open subgroup `K` pins a Haar measure. -/
theorem isHaarMeasure_eq_of_apply_eq [SecondCountableTopology G] {μ μ' : Measure G}
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {K : Set G} (hK : IsCompact K) (h0 : μ K ≠ 0)
    (h : μ' K = μ K) : μ' = μ := by
  have e := Measure.isMulLeftInvariant_eq_smul μ' μ
  rw [ENNReal.smul_def] at e
  have h1 := congrArg (fun ν : Measure G => ν K) e
  simp only [smul_apply, smul_eq_mul, h] at h1
  have hc : ((haarScalarFactor μ' μ : ℝ≥0) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right h0 hK.measure_lt_top.ne).1 h1.symm
  rw [e, hc, one_smul]

end GSpinGGP
