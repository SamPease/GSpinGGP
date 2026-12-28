/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralQuotientIntegrable
import GSpinGGP.Foundations.WeilQuotient

/-!
# Volumes in quotients

* `IsWeilMeasure.measure_mul_measure_image_le`: `μ(C) m(mk Y) ≤ ν(B)` if `C Y ⊆ B`, for a Weil
  measure `m` on `S\Γ`.
* `IsWeilMeasure.measure_le_mul_measure_image`: `ν(B) ≤ μ(A) m(mk Y)` if `B ⊆ S Y` and
  `{s | s y ∈ B} ⊆ A` for `y ∈ Y`.
* `IsWeilMeasure.measure_image_pos`: `m` is positive on the images of sets with nonempty interior.
* `exists_haar_image_mk_le_haar_mul`: `vol_{G/S}(B S) ≤ c vol_G(B Z)` for `S` closed and central and
  `Z` a neighbourhood of `1` in `S`.
* `exists_haar_le_haar_image_mk`: `vol_G(B) ≤ c vol_{G/S}(B S)` if `B⁻¹ B ∩ S` lies in a fixed
  compact set.
-/

open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal Pointwise

namespace GSpinGGP

section Weil

variable {S Γ : Type*} [Group S] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [TopologicalSpace S] [IsTopologicalGroup S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {ι : S →* Γ} {ν : Measure Γ} {μ : Measure S} {m : Measure (CosetSpace ι)}
  [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulRightInvariant]

/-- If `ι(C) Y ⊆ B`, then `μ(C) m(mk Y) ≤ ν(B)`. -/
theorem IsWeilMeasure.measure_mul_measure_image_le [SFinite μ] (hemb : IsClosedEmbedding ι)
    (h : IsWeilMeasure ι ν μ m) {C : Set S} {Y B : Set Γ} (hB : MeasurableSet B)
    (hCY : ∀ s ∈ C, ∀ y ∈ Y, ι s * y ∈ B) : μ C * m (CosetSpace.mk ι '' Y) ≤ ν B := by
  have hf : Measurable (B.indicator (1 : Γ → ℝ≥0∞)) := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, h.lintegral_eq_of_measurable hemb hf]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_lintegral_fibre hemb hf) (μ C))
  refine mul_le_mul' le_rfl (measure_mono ?_)
  rintro _ ⟨y, hy, rfl⟩
  change μ C ≤ ∫⁻ s, B.indicator 1 (ι s * CosetSpace.out ι (CosetSpace.mk ι y)) ∂μ
  rw [lintegral_fibre_out_mk]
  have hB' : MeasurableSet {s | ι s * y ∈ B} :=
    (hemb.continuous.mul continuous_const).measurable hB
  calc μ C ≤ μ {s | ι s * y ∈ B} := measure_mono fun s hs => hCY s hs y hy
    _ = ∫⁻ s, {s | ι s * y ∈ B}.indicator 1 s ∂μ := (lintegral_indicator_one hB').symm
    _ = _ := rfl

omit [SecondCountableTopology S] in
/-- If `B ⊆ ι(S) Y` and `{s | ι(s) y ∈ B} ⊆ A` for `y ∈ Y`, then `ν(B) ≤ μ(A) m(mk Y)`. -/
theorem IsWeilMeasure.measure_le_mul_measure_image [SFinite μ] (hemb : IsClosedEmbedding ι)
    (h : IsWeilMeasure ι ν μ m) {A : Set S} {Y B : Set Γ} (hB : MeasurableSet B)
    (hY : MeasurableSet (CosetSpace.mk ι '' Y))
    (hBY : ∀ g ∈ B, CosetSpace.mk ι g ∈ CosetSpace.mk ι '' Y)
    (hA : ∀ y ∈ Y, ∀ s, ι s * y ∈ B → s ∈ A) : ν B ≤ μ A * m (CosetSpace.mk ι '' Y) := by
  rw [← lintegral_indicator_one hB,
    h.lintegral_eq_of_measurable hemb (measurable_one.indicator hB),
    ← lintegral_indicator_const hY]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ CosetSpace.mk ι '' Y
  · obtain ⟨y, hy, rfl⟩ := hq
    rw [lintegral_fibre_out_mk, indicator_of_mem (Set.mem_image_of_mem _ hy)]
    have hB' : MeasurableSet {s | ι s * y ∈ B} :=
      (hemb.continuous.mul continuous_const).measurable hB
    calc _ = ∫⁻ s, {s | ι s * y ∈ B}.indicator 1 s ∂μ := rfl
      _ = μ {s | ι s * y ∈ B} := lintegral_indicator_one hB'
      _ ≤ μ A := measure_mono fun s hs => hA y hy s hs
  · rw [indicator_of_notMem hq]
    refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun s => ?_)).le
    refine indicator_of_notMem (fun hs => hq ?_) _
    have h3 : CosetSpace.mk ι (ι s * CosetSpace.out ι q) = q :=
      ((CosetSpace.mk_eq_mk_iff ι _ _).2 ((CosetSpace.rel_iff ι _ _).2 ⟨s, rfl⟩)).symm.trans
        (CosetSpace.mk_out ι q)
    exact h3 ▸ hBY _ hs

omit [IsTopologicalGroup S] [SecondCountableTopology S] in
/-- A Weil measure is positive on the image of a set with nonempty interior. -/
theorem IsWeilMeasure.measure_image_pos (hemb : IsClosedEmbedding ι) (h : IsWeilMeasure ι ν μ m)
    {Y : Set Γ} (hY : (interior Y).Nonempty) : 0 < m (CosetSpace.mk ι '' Y) := by
  have : IsClosed (ι.range : Set Γ) := by rw [MonoidHom.coe_range]; exact hemb.isClosed_range
  refine pos_iff_ne_zero.2 fun h0 => ?_
  set T := toMeasurable m (CosetSpace.mk ι '' Y)
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hπ : Measurable (CosetSpace.mk ι) :=
    (CosetSpace.isOpenQuotientMap_mk ι).continuous.measurable
  have h1 : ν (CosetSpace.mk ι ⁻¹' T) = 0 := by
    rw [← lintegral_indicator_one (hπ hT), h.lintegral_eq_of_measurable hemb
      (measurable_one.indicator (hπ hT))]
    have h2 : ∀ q : CosetSpace ι, ∫⁻ s, (CosetSpace.mk ι ⁻¹' T).indicator (1 : Γ → ℝ≥0∞)
        (ι s * CosetSpace.out ι q) ∂μ = T.indicator (fun _ => μ univ) q := fun q => by
      have h3 : ∀ s, CosetSpace.mk ι (ι s * CosetSpace.out ι q) = q := fun s =>
        ((CosetSpace.mk_eq_mk_iff ι _ _).2 ((CosetSpace.rel_iff ι _ _).2 ⟨s, rfl⟩)).symm.trans
          (CosetSpace.mk_out ι q)
      by_cases hq : q ∈ T
      · simp [indicator, h3, hq]
      · simp [indicator, h3, hq]
    rw [lintegral_congr h2, lintegral_indicator_const hT, measure_toMeasurable, h0, mul_zero]
  refine (isOpen_interior.measure_pos ν hY).ne' (measure_mono_null (fun y hy => ?_) h1)
  exact subset_toMeasurable _ _ ⟨y, interior_subset hy, rfl⟩

end Weil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- For `S` closed and central, `Z` a compact neighbourhood of `1` in `S` and `B` compact,
`vol_{G/S}(B S) ≤ c vol_G(B Z)`, with `c < ∞` independent of `B`. -/
theorem exists_haar_image_mk_le_haar_mul [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G) [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)]
    {Z : Set S} (hZ : IsCompact Z) (hZ1 : Z ∈ 𝓝 1) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ B : Set G, IsCompact B →
      (haar : Measure (G ⧸ S)) (QuotientGroup.mk '' B) ≤
        c * (haar : Measure G) (B * (Subtype.val '' Z)) := by
  obtain ⟨c, hc0, hct, hc⟩ := exists_lintegral_eq_lintegral_central_quotient S hS hSc
  have hZ0 : (haar : Measure S) Z ≠ 0 := (measure_pos_of_mem_nhds _ hZ1).ne'
  have hZt : (haar : Measure S) Z ≠ ⊤ := hZ.measure_ne_top
  refine ⟨(c * haar Z)⁻¹, ENNReal.inv_ne_top.2 (mul_ne_zero hc0 hZ0), fun B hB => ?_⟩
  have hA : MeasurableSet (B * (Subtype.val '' Z)) :=
    (hB.mul (hZ.image continuous_subtypeVal)).measurableSet
  have hB' : MeasurableSet ((QuotientGroup.mk : G → G ⧸ S) '' B) :=
    (hB.image QuotientGroup.continuous_mk).measurableSet
  rw [← ENNReal.mul_le_iff_le_inv (mul_ne_zero hc0 hZ0) (ENNReal.mul_ne_top hct hZt),
    ← lintegral_indicator_one hA, hc _ (measurable_one.indicator hA), mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← setLIntegral_const, ← lintegral_indicator hB']
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ (QuotientGroup.mk : G → G ⧸ S) '' B
  · obtain ⟨b, hb, e⟩ := hq
    -- `out q = b t` with `t ∈ S`
    let t : S := ⟨b⁻¹ * Quotient.out q,
      QuotientGroup.eq.1 (e.trans (QuotientGroup.out_eq' q).symm)⟩
    have hc' : ∀ s : S, (s : G) * Quotient.out q = b * (t * s : S) := fun s => by
      change _ = b * (b⁻¹ * Quotient.out q * s)
      rw [mul_assoc, mul_inv_cancel_left]
      exact (Subgroup.mem_center_iff.1 (hSc s.2) _).symm
    rw [indicator_of_mem (show q ∈ (QuotientGroup.mk : G → G ⧸ S) '' B from ⟨b, hb, e⟩),
      ← lintegral_indicator_one hZ.measurableSet, ← lintegral_mul_left_eq_self (Z.indicator 1) t]
    refine lintegral_mono fun s => ?_
    by_cases hs : t * s ∈ Z
    · rw [indicator_of_mem hs, hc',
        indicator_of_mem (Set.mul_mem_mul hb (Set.mem_image_of_mem _ hs))]
      exact le_rfl
    · rw [indicator_of_notMem hs]; exact zero_le
  · rw [indicator_of_notMem hq]; exact zero_le

/-- For `S` closed and central and `Z ⊆ S` compact, `vol_G(B) ≤ c vol_{G/S}(B S)` for all compact
`B` with `B⁻¹ B ∩ S ⊆ Z`, with `c < ∞` independent of `B`. -/
theorem exists_haar_le_haar_image_mk [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G) [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)]
    {Z : Set S} (hZ : IsCompact Z) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ B : Set G, IsCompact B → (∀ b ∈ B, ∀ s : S, b * s ∈ B → s ∈ Z) →
      (haar : Measure G) B ≤ c * (haar : Measure (G ⧸ S)) (QuotientGroup.mk '' B) := by
  obtain ⟨c, -, hct, hc⟩ := exists_lintegral_eq_lintegral_central_quotient S hS hSc
  refine ⟨c * haar Z, ENNReal.mul_ne_top hct hZ.measure_ne_top, fun B hB hBZ => ?_⟩
  have hB' : MeasurableSet ((QuotientGroup.mk : G → G ⧸ S) '' B) :=
    (hB.image QuotientGroup.continuous_mk).measurableSet
  rw [← lintegral_indicator_one hB.measurableSet,
    hc _ (measurable_one.indicator hB.measurableSet), mul_assoc, ← lintegral_indicator_const hB']
  refine mul_le_mul' le_rfl (lintegral_mono fun q => ?_)
  have hcom : ∀ (s : S) (g : G), (s : G) * g = g * s := fun s g =>
    (Subgroup.mem_center_iff.1 (hSc s.2) _).symm
  by_cases hq : q ∈ (QuotientGroup.mk : G → G ⧸ S) '' B
  · obtain ⟨b, hb, e⟩ := id hq
    -- `out q = b t` with `t ∈ S`
    let t : S := ⟨b⁻¹ * Quotient.out q,
      QuotientGroup.eq.1 (e.trans (QuotientGroup.out_eq' q).symm)⟩
    have hc' : ∀ s : S, (s : G) * Quotient.out q = b * (t * s : S) := fun s => by
      change _ = b * (b⁻¹ * Quotient.out q * s)
      rw [mul_assoc, mul_inv_cancel_left, hcom]
    rw [indicator_of_mem hq, ← lintegral_indicator_one hZ.measurableSet,
      ← lintegral_mul_left_eq_self (Z.indicator 1) t]
    refine lintegral_mono fun s => ?_
    by_cases hs : b * (t * s : S) ∈ B
    · rw [indicator_of_mem (hBZ b hb _ hs)]
      exact indicator_le_self' (fun _ _ => zero_le) _
    · rw [hc', indicator_of_notMem hs]; exact zero_le
  · rw [indicator_of_notMem hq]
    refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun s => ?_)).le
    refine indicator_of_notMem (fun hs => hq ⟨_, hs, ?_⟩) _
    rw [hcom, QuotientGroup.mk_mul_of_mem _ s.2]
    exact QuotientGroup.out_eq' q

end GSpinGGP
