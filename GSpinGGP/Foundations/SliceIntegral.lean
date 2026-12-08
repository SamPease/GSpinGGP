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
  `g` and clopen `K`, `∫ g(y) ∫_K Φ(x, y) dμ(x) dν(y) = ∫ 1_K(x) g(y) Φ(x, y) d(μ × ν)`;
* `continuousAt_setIntegral_prod_right`: it is continuous at `y₀` when `Φ` is continuous on an
  open set containing `K × {y₀}` (tube lemma and dominated convergence).
-/

open MeasureTheory Topology Filter Set

namespace GSpinGGP

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- **Slices of a locally integrable function over a compact set are locally integrable**: near
`y₀` take a compact neighbourhood `N`; `Φ` is integrable on `K × N`, and Fubini
(`Integrable.integral_prod_right`) gives the integrability of `y ↦ ∫_K Φ(x, y)` on `N`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.setIntegral_prod_right [LocallyCompactSpace Y]
    [T2Space Y] [OpensMeasurableSpace Y] [SFinite μ] [SFinite ν] {Φ : X × Y → ℂ}
    (hΦ : LocallyIntegrable Φ (μ.prod ν)) {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K) :
    LocallyIntegrable (fun y => ∫ x in K, Φ (x, y) ∂μ) ν := by
  intro y₀
  obtain ⟨N, hN, hy₀N, -⟩ := exists_compact_subset isOpen_univ (mem_univ y₀)
  refine ⟨N, mem_interior_iff_mem_nhds.mp hy₀N, ?_⟩
  have hint : Integrable ((K ×ˢ N).indicator Φ) (μ.prod ν) :=
    (integrable_indicator_iff (hKm.prod hN.isClosed.measurableSet)).mpr
      (hΦ.integrableOn_isCompact (hK.prod hN))
  refine (hint.integral_prod_right.integrableOn).congr_fun (fun y hy => ?_)
    hN.isClosed.measurableSet
  simp only
  rw [← integral_indicator hKm]
  congr 1
  funext x
  by_cases hx : x ∈ K <;> simp [hx, hy]

/-- **Pairing a slice integral with a test function**: for `K` clopen and compact and `g`
continuous with compact support, `∫ g(y) (∫_K Φ(x, y) dμ) dν = ∫ 1_K(x) g(y) Φ(x, y) d(μ × ν)`.
The right side is integrable since `(x, y) ↦ 1_K(x) g(y)` is continuous with compact support
(`LocallyIntegrable.integrable_smul_left_of_hasCompactSupport`); conclude by Fubini
(`integral_prod_symm`). -/
theorem _root_.MeasureTheory.LocallyIntegrable.integral_mul_setIntegral_prod_right [T2Space X]
    [T2Space Y] [OpensMeasurableSpace X] [OpensMeasurableSpace (X × Y)] [SFinite μ] [SFinite ν]
    {Φ : X × Y → ℂ} (hΦ : LocallyIntegrable Φ (μ.prod ν)) {K : Set X} (hKc : IsClopen K)
    (hK : IsCompact K) {g : Y → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ y, g y * ∫ x in K, Φ (x, y) ∂μ ∂ν =
      ∫ p, (K.indicator 1 p.1 * g p.2) * Φ p ∂(μ.prod ν) := by
  have hk : Continuous fun p : X × Y => K.indicator (1 : X → ℂ) p.1 * g p.2 :=
    ((hKc.continuous_indicator continuous_const).comp continuous_fst).mul
      (hg.comp continuous_snd)
  have hkc : HasCompactSupport fun p : X × Y => K.indicator (1 : X → ℂ) p.1 * g p.2 :=
    HasCompactSupport.intro (hK.prod hgc) fun p hp => by
      by_cases h1 : p.1 ∈ K
      · have h2 : p.2 ∉ tsupport g := fun h2 => hp ⟨h1, h2⟩
        simp [image_eq_zero_of_notMem_tsupport h2]
      · simp [h1]
  have hint := hΦ.integrable_smul_left_of_hasCompactSupport hk hkc
  simp only [smul_eq_mul] at hint
  rw [integral_prod_symm _ hint]
  congr 1
  funext y
  rw [← integral_indicator hKc.isClosed.measurableSet, ← integral_const_mul]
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
