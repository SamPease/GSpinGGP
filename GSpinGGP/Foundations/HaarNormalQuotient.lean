/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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
builds such a sequence from an open continuous surjective homomorphism with closed kernel.
-/

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal CompactlySupported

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

/-- **Weil's formula for a short exact sequence**, any Haar measures on the three groups:
`∫_B f db = c ∫_C ∫_A f(y a) da dy` with one `c > 0` for all `f ∈ C_c(B)`.  The Haar measure
`TopologicalGroup.IsSES.inducedMeasure` on `B` is a positive multiple of `μB`. -/
theorem _root_.TopologicalGroup.IsSES.exists_integral_eq_mul_integral_pushforward
    {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace C] [BorelSpace C]
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure]
    (μC : Measure C) [μC.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : CompactlySupportedContinuousMap B ℝ,
      ∫ b, f b ∂μB = c * ∫ y, H.pushforward μA f y ∂μC := by
  refine ⟨haarScalarFactor μB (H.inducedMeasure μA μC),
    (haarScalarFactor_pos_of_isHaarMeasure _ _).ne', fun f => ?_⟩
  have h := integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μB (H.inducedMeasure μA μC)
    f.continuous f.hasCompactSupport
  rw [integral_smul_nnreal_measure] at h
  refine h.trans (congrArg (_ * ·) ?_)
  exact (H.integral_inducedMeasure μA μC f).trans (H.integrate_apply μA μC f)

/-- **Weil's formula for a short exact sequence**, functions with values in a Banach space.
Generalizes `TopologicalGroup.IsSES.exists_integral_eq_mul_integral_pushforward` (`E = ℝ`). -/
theorem _root_.TopologicalGroup.IsSES.exists_integral_eq_smul_integral_pushforward
    {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace C] [BorelSpace C]
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure]
    (μC : Measure C) [μC.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : C_c(B, E)), ∫ b, f b ∂μB = c • ∫ y, H.pushforward μA f y ∂μC := by
  obtain ⟨c, hc, h⟩ := H.exists_integral_eq_mul_integral_pushforward μA μB μC
  refine ⟨c, by exact_mod_cast pos_iff_ne_zero.2 hc, fun {E} _ _ _ f => ?_⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L => ?_
  have hL : ∀ y, H.pushforward μA (⟨⟨fun b => L (f b), by fun_prop⟩,
      f.hasCompactSupport.comp_left (map_zero L)⟩ : C_c(B, ℝ)) y = L (H.pushforward μA f y) :=
    fun y => L.integral_comp_comm (H.pullback f _).integrable
  rw [← L.integral_comp_comm f.integrable, map_smul,
    ← L.integral_comp_comm (H.pushforward μA f).integrable]
  simpa only [hL, smul_eq_mul] using! h ⟨⟨fun b => L (f b), by fun_prop⟩,
    f.hasCompactSupport.comp_left (map_zero L)⟩

/-- **Weil's formula for a short exact sequence** `1 → A → B → C → 1` of locally compact groups:
for Haar measures `μA` on `A` and `μB` on `B`, there is `c ∈ (0, ∞)` such that
`∫_B f db = ∫_C ∫_A f(s(y) φ(a)) dμA(a) d(c · dy)(y)` for every continuous compactly supported
`f : B → ℝ` and every section `s` of `ψ` (`dy = Measure.haar` on `C`).

This is `TopologicalGroup.IsSES.exists_integral_eq_mul_integral_pushforward` with the pushforward
written through a section; no unimodularity is needed. -/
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
  obtain ⟨c, hc, h⟩ := H.exists_integral_eq_mul_integral_pushforward μA μB haar
  refine ⟨c, by simpa, ENNReal.coe_ne_top, fun s hs f hf hfc => (h ⟨⟨f, hf⟩, hfc⟩).trans ?_⟩
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun y => ?_))
  exact (congrArg _ (hs y)).symm.trans (H.pushforward_apply_apply μA _ (s y))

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


end GSpinGGP
