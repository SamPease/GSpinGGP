/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrating a locally integrable function of two variables over a compact slice

Let `Φ` be a locally integrable function on `X × Y` (for a product measure `μ × ν`) and `K ⊆ X`
compact. This file studies `y ↦ ∫_{x ∈ K} Φ(x, y) dμ(x)`:

* `LocallyIntegrable.setIntegral_prod_right`: it is locally integrable (Fubini on `K × N` for
  compact `N`);
* `LocallyIntegrable.integral_mul_setIntegral_prod_right`: for a continuous compactly supported
  `g` and measurable `K`, `∫ g(y) ∫_K Φ(x, y) dμ(x) dν(y) = ∫ 1_K(x) g(y) Φ(x, y) d(μ × ν)`;
* `continuousAt_setIntegral_prod_right`: it is continuous at `y₀` when `Φ` is continuous on an
  open set containing `K × {y₀}` (tube lemma and dominated convergence).
-/

open MeasureTheory Topology Filter Set

namespace GSpinGGP

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y}

/-- **Slices of a locally integrable function over a compact set are locally integrable**: near
`y₀` take a compact neighbourhood `N`; `Φ` is integrable on `K × N`, and Fubini
(`Integrable.integral_prod_right`) gives the integrability of `y ↦ ∫_K Φ(x, y)` on `N`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.setIntegral_prod_right
    [WeaklyLocallyCompactSpace Y] [SFinite μ] [SFinite ν] {Φ : X × Y → E}
    (hΦ : LocallyIntegrable Φ (μ.prod ν)) {K : Set X} (hK : IsCompact K) :
    LocallyIntegrable (fun y => ∫ x in K, Φ (x, y) ∂μ) ν := by
  intro y₀
  obtain ⟨N, hN, hy₀N⟩ := exists_compact_mem_nhds y₀
  refine ⟨N, hy₀N, ?_⟩
  have hint : Integrable Φ ((μ.restrict K).prod (ν.restrict N)) := by
    rw [Measure.prod_restrict]
    exact hΦ.integrableOn_isCompact (hK.prod hN)
  exact hint.integral_prod_right

/-- **Pairing a slice integral with a test function**: for `K` compact and measurable and `g`
continuous with compact support, `∫ g(y) (∫_K Φ(x, y) dμ) dν = ∫ 1_K(x) g(y) Φ(x, y) d(μ × ν)`.
The right side is integrable since `Φ` is integrable on the compact set `K × supp g` and
`(x, y) ↦ 1_K(x) g(y)` is bounded and vanishes off it (`Integrable.bdd_mul`); conclude by Fubini
(`integral_prod_symm`). -/
theorem _root_.MeasureTheory.LocallyIntegrable.integral_mul_setIntegral_prod_right
    [OpensMeasurableSpace Y] [SFinite μ] [SFinite ν]
    {Φ : X × Y → ℂ} (hΦ : LocallyIntegrable Φ (μ.prod ν)) {K : Set X} (hK : IsCompact K)
    (hKm : MeasurableSet K) {g : Y → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ y, g y * ∫ x in K, Φ (x, y) ∂μ ∂ν =
      ∫ p, (K.indicator 1 p.1 * g p.2) * Φ p ∂(μ.prod ν) := by
  have hTm : MeasurableSet (K ×ˢ tsupport g) := hKm.prod (isClosed_tsupport g).measurableSet
  have hΦT : Integrable ((K ×ˢ tsupport g).indicator Φ) (μ.prod ν) :=
    (integrable_indicator_iff hTm).mpr (hΦ.integrableOn_isCompact (hK.prod hgc))
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hkm : Measurable fun p : X × Y => K.indicator (1 : X → ℂ) p.1 * g p.2 :=
    ((measurable_const.indicator hKm).comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  have hint : Integrable (fun p : X × Y => (K.indicator 1 p.1 * g p.2) * Φ p) (μ.prod ν) := by
    refine (hΦT.bdd_mul (c := C) hkm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)).congr
      (Eventually.of_forall fun p => ?_)
    · by_cases h1 : p.1 ∈ K
      · simpa [h1] using hC p.2
      · simpa [h1] using (norm_nonneg _).trans (hC p.2)
    · by_cases h1 : p.1 ∈ K
      · by_cases h2 : p.2 ∈ tsupport g
        · simp [h1, h2]
        · simp [h1, h2, image_eq_zero_of_notMem_tsupport h2]
      · simp [h1]
  rw [integral_prod_symm _ hint]
  congr 1
  funext y
  rw [← integral_indicator hKm, ← integral_const_mul]
  congr 1
  funext x
  by_cases hx : x ∈ K <;> simp [hx]

omit [MeasurableSpace Y] in
/-- **Continuity of a slice integral**: if `Φ` is continuous on an open set `R ⊇ K × {y₀}`, with
`K` compact, then `y ↦ ∫_K Φ(x, y) dμ` is continuous at `y₀`. By the tube lemma there is a
compact neighbourhood `N` of `y₀` with `K × N ⊆ R`; `Φ` is bounded on `K × N`, and dominated
convergence (`continuousAt_of_dominated`) applies. -/
theorem continuousAt_setIntegral_prod_right [LocallyCompactSpace Y] [FirstCountableTopology Y]
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    {Φ : X × Y → ℂ} {R : Set (X × Y)} (hR : IsOpen R) (hΦ : ContinuousOn Φ R) {K : Set X}
    (hK : IsCompact K) (hKm : MeasurableSet K) {y₀ : Y} (hKR : ∀ x ∈ K, (x, y₀) ∈ R) :
    ContinuousAt (fun y => ∫ x in K, Φ (x, y) ∂μ) y₀ := by
  obtain ⟨u, v, -, hv, hKu, hy₀v, huv⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := y₀)) hR fun ⟨x, y⟩ ⟨hx, hy⟩ => by
      obtain rfl : y = y₀ := hy
      exact hKR x hx
  obtain ⟨N, hN, hy₀N, hNv⟩ := exists_compact_subset hv (hy₀v rfl)
  have hKN : K ×ˢ N ⊆ R := fun p hp => huv ⟨hKu hp.1, hNv hp.2⟩
  obtain ⟨C, hC⟩ := (hK.prod hN).exists_bound_of_continuousOn (hΦ.mono hKN)
  have hNn : N ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.mp hy₀N
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · filter_upwards [hNn] with y hy
    refine ContinuousOn.aestronglyMeasurable ?_ hKm
    exact (hΦ.mono hKN).comp (Continuous.prodMk_left y).continuousOn fun x hx => ⟨hx, hy⟩
  · filter_upwards [hNn] with y hy
    exact ae_restrict_of_forall_mem hKm fun x hx => hC _ ⟨hx, hy⟩
  · refine ae_restrict_of_forall_mem hKm fun x hx => ?_
    exact (hΦ.continuousAt (hR.mem_nhds (hKR x hx))).comp (Continuous.prodMk_right x).continuousAt

end GSpinGGP
