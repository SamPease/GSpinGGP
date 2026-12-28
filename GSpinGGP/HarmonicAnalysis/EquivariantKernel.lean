/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceMeasurable
import GSpinGGP.Foundations.WeilMeasure
import GSpinGGP.HarmonicAnalysis.QuotientIntegral

/-!
# From integrals over `H` to integrals over `H ∩ P`

Let `G = P K` be an Iwasawa decomposition of a unimodular group, `H ⊆ G` a closed unimodular
subgroup with `H P` open, `A` a closed normal subgroup of `H` contained in `P`, and `T ≥ 0` a kernel
on `G × G` with `T(p x, p y) = δ_P(p) T(x, y)`.

* `IwasawaDecomp.exists_lintegral_inf_lt_top`: if
  `∫_{H/A} ω(h) ∫_K T(k, k h) dk dh < ∞`, then `∫_{(H ∩ P)/A} ω(x⁻¹ s y) T(x, s y) d_L s < ∞` for
  some `x, y ∈ H`.
* `exists_lintegral_subgroup_mul_lt_top`: if `∫_{X/A} Ψ < ∞`, then `∫_{S/A} Ψ(s y) ds < ∞` for
  some `y ∈ X`, for `S` a closed subgroup of `X` containing `A`.

This is the argument of Beuzart-Plessis, Astérisque 418, proof of Prop. 6.8.1(iii), pp. 155–157
(Thesis Prop. 8.5.1(iii)), with two applications of Fubini's theorem:
`∫_K T(k, k h) dk` dominates `∫_C T(x, x h) dx` for `C ⊆ H` compact, so `h ↦ ω(h) T(x, x h)` is
integrable over `H/A` for almost all `x ∈ C`; and the integral of `h ↦ ω(x⁻¹ h) T(x, h)` over `H/A`
dominates its integral over `((H ∩ P)/A) y` for almost all `y`.

* `isClosedEmbedding_quotientMap`: `S/A → X/A` is a closed embedding if `S → X` is.
-/

open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace GSpinGGP

/-! ## Quotients by a common normal subgroup -/

section Quotient

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]

/-- If `ι : S → X` is a closed embedding of groups and `A ⊆ ι(S)` is normal in `X`, then
`S/ι⁻¹(A) → X/A` is a closed embedding. -/
theorem isClosedEmbedding_quotientMap {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] {ι : S →* X} (hι : IsClosedEmbedding ι) (B : Subgroup S) [B.Normal]
    (A : Subgroup X) [A.Normal] (hB : B = A.comap ι) (hA : A ≤ ι.range) :
    IsClosedEmbedding (QuotientGroup.map B A ι hB.le) := by
  refine .of_continuous_injective_isClosedMap ?_ ?_ fun Z hZ => ?_
  · exact QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
      (QuotientGroup.continuous_mk.comp hι.continuous)
  · rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq
    exact (QuotientGroup.eq_one_iff s).2 (hB ▸ hq)
  · rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage]
    convert hι.isClosedMap _ (hZ.preimage (QuotientGroup.continuous_mk (N := B))) using 1
    ext x
    constructor
    · rintro ⟨q, hq, hqx⟩
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.map_mk, QuotientGroup.eq] at hqx
      obtain ⟨t, ht⟩ := hA hqx
      refine ⟨s * t, ?_, by rw [map_mul, ht, mul_inv_cancel_left]⟩
      have ht' : t ∈ B := by rw [hB, Subgroup.mem_comap, ht]; exact hqx
      change (QuotientGroup.mk (s * t) : S ⧸ B) ∈ Z
      rwa [QuotientGroup.mk_mul_of_mem s ht']
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, hs, rfl⟩

variable [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (A : Subgroup X) [IsClosed (A : Set X)] [MeasurableSpace (X ⧸ A)]
  [BorelSpace (X ⧸ A)]

/-- A measurable `A`-invariant function on `X` descends to a measurable function on `X/A`
(Souslin). -/
theorem measurable_comp_out_of_invariant {β : Type*} [MeasurableSpace β] {f : X → β}
    (hf : Measurable f) (hinv : ∀ x, ∀ a ∈ A, f (x * a) = f x) :
    Measurable fun q : X ⧸ A => f (Quotient.out q) := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace X
  refine (Measurable.measurable_comp_iff_of_surjective
    (QuotientGroup.continuous_mk (N := A)).measurable QuotientGroup.mk_surjective).1 ?_
  convert hf using 1
  exact funext (comp_out_mk_of_invariant A hinv)

/-- Let `S → X` be a closed embedding of groups, `A ⊆ S` closed and normal in `X`, and `Ψ ≥ 0`
measurable on `X`, right invariant under `A`, with `∫_{X/A} Ψ < ∞`. Then `∫_{S/A} Ψ(s y) ds < ∞`
for some `y ∈ X`. -/
theorem exists_lintegral_subgroup_mul_lt_top [A.Normal]
    {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] {ι : S →* X} (hι : IsClosedEmbedding ι) (B : Subgroup S) [B.Normal]
    (hB : B = A.comap ι) (hA : A ≤ ι.range) [MeasurableSpace (S ⧸ B)] [BorelSpace (S ⧸ B)]
    [LocallyCompactSpace (S ⧸ B)] (μ : Measure (S ⧸ B)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {Ψ : X → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hΨA : ∀ x, ∀ a ∈ A, Ψ (x * a) = Ψ x)
    (hfin : ∫⁻ q : X ⧸ A, Ψ (Quotient.out q) ∂haar < ⊤) :
    ∃ y : X, ∫⁻ q : S ⧸ B, Ψ (ι (Quotient.out q) * y) ∂μ < ⊤ := by
  have hemb := isClosedEmbedding_quotientMap hι B A hB hA
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : X ⧸ A)
  obtain ⟨M, hM, hle⟩ := exists_setLIntegral_lintegral_subgroup_le hemb hC μ
    (haar : Measure (X ⧸ A))
  have h4 := (hle _ (measurable_comp_out_of_invariant A hΨ hΨA)).trans_lt
    (ENNReal.mul_lt_top hM.lt_top hfin)
  obtain ⟨y', hy'⟩ : ∃ y' : X ⧸ A, ∫⁻ q : S ⧸ B,
      Ψ (Quotient.out (QuotientGroup.map B A ι hB.le q * y')) ∂μ < ⊤ := by
    by_contra! h
    simp only [top_le_iff] at h
    simp only [h, setLIntegral_const] at h4
    rw [ENNReal.top_mul (measure_pos_of_mem_nhds _ hC1).ne'] at h4
    exact lt_irrefl _ h4
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y'
  refine ⟨y, lt_of_le_of_lt (le_of_eq (lintegral_congr fun q => ?_)) hy'⟩
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [QuotientGroup.map_mk, ← QuotientGroup.mk_mul, comp_out_mk_of_invariant A hΨA]

end Quotient

/-! ## The integral over `(H ∩ P)/A` -/

namespace IwasawaDecomp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- If `∫_{H/A} ω(h) ∫_K T(k, k h) dk dh < ∞`, then `h ↦ ω(h) T(x, x h)` is integrable over `H/A`
for some `x ∈ H`. -/
private theorem exists_lintegral_quotient_lt_top (I : IwasawaDecomp G) (H : Subgroup G)
    [LocallyCompactSpace ↥H] [SecondCountableTopology ↥H]
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    (A : Subgroup ↥H) [IsClosed (A : Set ↥H)] [MeasurableSpace (↥H ⧸ A)] [BorelSpace (↥H ⧸ A)]
    (μ : Measure (↥H ⧸ A)) [SFinite μ]
    {T : G → G → ℝ≥0∞} (hT : Measurable (Function.uncurry T))
    (hTP : ∀ (p : ↥I.P) x y, T (p * x) (p * y) = modularCharacter p * T x y)
    (hTA : ∀ x y, ∀ a ∈ A, T x (y * a) = T x y)
    {ω : ↥H → ℝ≥0∞} (hω : Measurable ω) (hωA : ∀ h, ∀ a ∈ A, ω (h * a) = ω h)
    (hfin : ∫⁻ q : ↥H ⧸ A, ω (Quotient.out q) *
      ∫⁻ k : ↥I.K, T k (k * (Quotient.out q : ↥H)) ∂haar ∂μ < ⊤) :
    ∃ x : ↥H, ∫⁻ q : ↥H ⧸ A, ω (Quotient.out q) * T x (x * (Quotient.out q : ↥H)) ∂μ < ⊤ := by
  have hFm : Measurable fun p : (↥H ⧸ A) × ↥H =>
      ω (Quotient.out p.1) * T p.2 (p.2 * (Quotient.out p.1 : ↥H)) := by
    refine (measurable_iff_comp_prodMap_of_surjective
      (QuotientGroup.continuous_mk (N := A)).measurable QuotientGroup.mk_surjective
      measurable_id Function.surjective_id).2 ?_
    have hc : Continuous fun p : ↥H × ↥H => ((p.2 : G), (p.2 : G) * (p.1 : G)) := by fun_prop
    have h1 : Measurable fun p : ↥H × ↥H => ω p.1 * T p.2 (p.2 * p.1) :=
      (hω.comp measurable_fst).mul (hT.comp hc.measurable)
    convert h1 using 1
    funext p
    exact congrArg₂ (· * ·) (comp_out_mk_of_invariant A hωA p.1)
      (comp_out_mk_of_invariant A (f := fun h : ↥H => T p.2 (p.2 * h)) (fun h a ha => by
        simp only [Subgroup.coe_mul, ← mul_assoc]
        exact hTA _ _ _ ha) p.1)
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : ↥H)
  obtain ⟨B, hB, hBle⟩ := I.exists_setLIntegral_H_le_lintegral_K H hH hopen hC
  have h1 : ∫⁻ x in C, ∫⁻ q : ↥H ⧸ A, ω (Quotient.out q) *
      T x (x * (Quotient.out q : ↥H)) ∂μ ∂haar < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun (x : ↥H) (q : ↥H ⧸ A) => ω (Quotient.out q) *
      T x (x * (Quotient.out q : ↥H))) (hFm.comp measurable_swap).aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun q => ?_)
      ((lintegral_const_mul' B _ hB).trans_lt (ENNReal.mul_lt_top hB.lt_top hfin))
    have hc : Continuous fun x : G => (x, x * (Quotient.out q : ↥H)) := by fun_prop
    have hm : Measurable fun x : G => T x (x * (Quotient.out q : ↥H)) := hT.comp hc.measurable
    have hm' : Measurable fun x : ↥H => T x (x * (Quotient.out q : ↥H)) :=
      hm.comp measurable_subtypeVal
    rw [lintegral_const_mul _ hm', mul_left_comm]
    gcongr
    exact hBle _ hm fun p x => by rw [mul_assoc, hTP]
  have h2 := ae_lt_top hFm.lintegral_prod_left' h1.ne
  have h3 : (haar : Measure ↥H).restrict C ≠ 0 := by
    rw [Ne, restrict_eq_zero]; exact (measure_pos_of_mem_nhds _ hC1).ne'
  have : (ae ((haar : Measure ↥H).restrict C)).NeBot := ae_neBot.2 h3
  exact h2.exists

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The substitution `h ↦ x⁻¹ h` in an integral over `H/A`. -/
private theorem lintegral_quotient_translate {H : Subgroup G} [LocallyCompactSpace ↥H]
    (A : Subgroup ↥H) [IsClosed (A : Set ↥H)] [A.Normal] [MeasurableSpace (↥H ⧸ A)]
    [BorelSpace (↥H ⧸ A)] {T : G → G → ℝ≥0∞} (hTA : ∀ x y, ∀ a ∈ A, T x (y * a) = T x y)
    {ω : ↥H → ℝ≥0∞} (hωA : ∀ h, ∀ a ∈ A, ω (h * a) = ω h) (x : ↥H) :
    ∫⁻ q : ↥H ⧸ A, ω (x⁻¹ * Quotient.out q) * T x (Quotient.out q : ↥H) ∂haar =
      ∫⁻ q : ↥H ⧸ A, ω (Quotient.out q) * T x (x * (Quotient.out q : ↥H)) ∂haar := by
  have hΨA : ∀ h : ↥H, ∀ a ∈ A, ω (x⁻¹ * (h * a)) * T x ((h * a : ↥H) : G) =
      ω (x⁻¹ * h) * T x h := fun h a ha => by
    rw [← mul_assoc, hωA _ a ha, Subgroup.coe_mul, hTA _ _ _ ha]
  rw [← lintegral_mul_left_eq_self _ (QuotientGroup.mk x : ↥H ⧸ A)]
  refine lintegral_congr fun q => ?_
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_mul]
  refine (comp_out_mk_of_invariant A (f := fun h : ↥H => ω (x⁻¹ * h) * T x h) hΨA (x * h)).trans ?_
  simp only [inv_mul_cancel_left]
  exact (congrArg₂ (· * ·) (comp_out_mk_of_invariant A hωA h)
    (comp_out_mk_of_invariant A (f := fun h : ↥H => T x (x * h)) (fun h a ha => by
      simp only [Subgroup.coe_mul, ← mul_assoc]
      exact hTA _ _ _ ha) h)).symm

/-- **From `H/A` to `(H ∩ P)/A`** (Beuzart-Plessis, Astérisque 418, proof of Prop. 6.8.1(iii),
pp. 155–157; Thesis, proof of Prop. 8.5.1(iii)). Let `G = P K` be unimodular, `H` a closed
unimodular subgroup with `H P` open, `A ⊆ H ∩ P` closed and normal in `H`, `T ≥ 0` a measurable
kernel with `T(p x, p y) = δ_P(p) T(x, y)`, and `ω ≥ 0` a measurable function on `H`, both right
invariant under `A`. If `∫_{H/A} ω(h) ∫_K T(k, k h) dk dh < ∞`, then
`∫_{(H ∩ P)/A} ω(x⁻¹ s y) T(x, s y) d_L s < ∞` for some `x, y ∈ H`. -/
theorem exists_lintegral_inf_lt_top (I : IwasawaDecomp G) (H : Subgroup G) [LocallyCompactSpace ↥H]
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    (A : Subgroup G) (hAP : A ≤ I.P) [IsClosed (A.subgroupOf H : Set ↥H)]
    [(A.subgroupOf H).Normal] [(A.subgroupOf (H ⊓ I.P)).Normal]
    [MeasurableSpace (↥H ⧸ A.subgroupOf H)] [BorelSpace (↥H ⧸ A.subgroupOf H)]
    [MeasurableSpace (↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P))]
    [BorelSpace (↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P))]
    [LocallyCompactSpace (↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P))]
    {T : G → G → ℝ≥0∞} (hT : Measurable (Function.uncurry T))
    (hTP : ∀ (p : ↥I.P) x y, T (p * x) (p * y) = modularCharacter p * T x y)
    (hTA : ∀ x y, ∀ a ∈ A, T x (y * a) = T x y)
    {ω : ↥H → ℝ≥0∞} (hω : Measurable ω) (hωA : ∀ h, ∀ a ∈ A.subgroupOf H, ω (h * a) = ω h)
    (hfin : ∫⁻ q : ↥H ⧸ A.subgroupOf H, ω (Quotient.out q) *
      ∫⁻ k : ↥I.K, T k (k * (Quotient.out q : ↥H)) ∂haar ∂haar < ⊤) :
    ∃ x y : ↥H, ∫⁻ q : ↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P),
      ω (x⁻¹ * Subgroup.inclusion inf_le_left (Quotient.out q) * y) *
        T x ((Quotient.out q : ↥(H ⊓ I.P)) * y) ∂haar < ⊤ := by
  have : SecondCountableTopology ↥H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hTA' : ∀ x y, ∀ a ∈ A.subgroupOf H, T x (y * a) = T x y := fun x y a ha => hTA x y a ha
  obtain ⟨x, hx⟩ := I.exists_lintegral_quotient_lt_top H hH hopen (A.subgroupOf H) haar hT hTP hTA'
    hω hωA hfin
  rw [← lintegral_quotient_translate (A.subgroupOf H) hTA' hωA x] at hx
  have hemb : IsClosedEmbedding (Subgroup.inclusion (inf_le_left : H ⊓ I.P ≤ H)) :=
    (IsClosedEmbedding.of_comp_iff hH.isClosedEmbedding_subtypeVal).1
      (hH.inter I.isClosed_P).isClosedEmbedding_subtypeVal
  have hc : Continuous fun h : ↥H => ((x : G), (h : G)) := by fun_prop
  obtain ⟨y, hy⟩ := exists_lintegral_subgroup_mul_lt_top (A.subgroupOf H) hemb
    (A.subgroupOf (H ⊓ I.P)) rfl (fun a ha => ⟨⟨a, a.2, hAP ha⟩, rfl⟩) haar
    (Ψ := fun h : ↥H => ω (x⁻¹ * h) * T x h)
    ((hω.comp (measurable_const_mul _)).mul (hT.comp hc.measurable))
    (fun h a ha => by rw [← mul_assoc, hωA _ a ha, Subgroup.coe_mul, hTA' _ _ a ha]) hx
  exact ⟨x, y, by simpa only [mul_assoc, Subgroup.coe_mul, Subgroup.coe_inclusion] using hy⟩

end IwasawaDecomp

end GSpinGGP
