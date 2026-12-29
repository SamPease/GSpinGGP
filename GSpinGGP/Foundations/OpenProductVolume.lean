/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenProductHaar

/-!
# Volumes of the sets `C x D` in an open product `H Q`

Let `Q` and `H` be closed subgroups of a unimodular group `G` with `H` unimodular and `H Q` open.

* `exists_haar_mul_mul_le`: `vol(C x D) ≤ c δ_Q(x)` for `C ⊆ H` compact and
  `x ∈ Q`, `D ⊆ Q` such that `x⁻¹ s x D` stays in a fixed compact set for `s` in a neighbourhood of
  `1` in `H ∩ Q`.
* `exists_modularCharacter_le_haar_mul_mul`: `δ_Q(x) ≤ c vol(C x D)` for `C ⊆ H` and `D ⊆ Q` compact
  of positive volume.
-/

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Pointwise

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- `∫_Q ∫_H 1_K(q x) 1_T(h) dh d_L q = δ_Q(x) vol(T) vol(K)`. -/
private theorem lintegral_lintegral_indicator_mul_right (Q H : Subgroup G) [LocallyCompactSpace ↥Q]
    [LocallyCompactSpace ↥H] {T : Set ↥H} (hT : MeasurableSet T) {K : Set ↥Q}
    (hK : MeasurableSet K) (x : ↥Q) :
    ∫⁻ h : ↥H, ∫⁻ q : ↥Q, K.indicator (1 : ↥Q → ℝ≥0∞) (q * x) * T.indicator 1 h ∂haar ∂haar =
      modularCharacter x * ((haar : Measure ↥H) T * (haar : Measure ↥Q) K) := by
  have h3 : ∀ h : ↥H, ∫⁻ q : ↥Q, K.indicator (1 : ↥Q → ℝ≥0∞) (q * x) * T.indicator 1 h ∂haar =
      modularCharacter x * (haar : Measure ↥Q) K * T.indicator 1 h := fun h => by
    rw [← lintegral_indicator_one hK,
      ← TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular]
    exact lintegral_mul_const (T.indicator 1 h)
      (f := fun q : ↥Q => K.indicator (1 : ↥Q → ℝ≥0∞) (q * x))
      ((measurable_one.indicator hK).comp (measurable_mul_const x))
  rw [lintegral_congr h3, lintegral_const_mul _ (measurable_one.indicator hT),
    lintegral_indicator_one hT]
  ring

/-- **Upper bound for `vol(C x D)`**, `C ⊆ H`, `x ∈ Q`, `D ⊆ Q`: at most `c δ_Q(x)`, with `c`
depending only on `C`, on a compact neighbourhood `S` of `1` in `H ∩ Q` and on a compact set `K`
containing the `x⁻¹ s x d`, `s ∈ S`, `d ∈ D`. -/
theorem exists_haar_mul_mul_le (Q H : Subgroup G) [LocallyCompactSpace ↥Q]
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ Q)] (hQ : IsClosed (Q : Set G))
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((H : Set G) * (Q : Set G)))
    {S : Set ↥(H ⊓ Q)} (hS : IsCompact S) (hS1 : S ∈ 𝓝 1) {C : Set ↥H} (hC : IsCompact C)
    {K : Set ↥Q} (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (x : ↥Q) (D : Set ↥Q), IsCompact D →
      (∀ s ∈ S, ∀ y ∈ D, x⁻¹ * ⟨s, s.2.2⟩ * x * y ∈ K) →
      (haar : Measure G) ((Subtype.val '' C) * ((x * · : G → G) '' (Subtype.val '' D))) ≤
        c * modularCharacter x := by
  have : (haar : Measure G).IsInvInvariant := isInvInvariant_of_isMulRightInvariant _
  obtain ⟨c₀, hc₀, h⟩ :=
    exists_setLIntegral_mul_le_lintegral_lintegral Q H hQ hH (isOpen_mul_comm hopen)
  set μS : ℝ≥0∞ := (haar : Measure ↥(H ⊓ Q)).inv S
  have hμ0 : μS ≠ 0 := (measure_pos_of_mem_nhds _ hS1).ne'
  have hμt : μS ≠ ⊤ := hS.measure_ne_top
  -- the compact set of the `s c⁻¹`
  let T : Set ↥H := (fun p : ↥(H ⊓ Q) × ↥H => ⟨p.1, p.1.2.1⟩ * p.2⁻¹) '' (S ×ˢ C)
  have hT : IsCompact T := (hS.prod hC).image (by fun_prop)
  refine ⟨μS⁻¹ * (c₀ * ((haar : Measure ↥H) T * (haar : Measure ↥Q) K⁻¹)),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hμ0) (ENNReal.mul_ne_top hc₀
      (ENNReal.mul_ne_top hT.measure_ne_top hK.inv.measure_ne_top)), fun x D hD hx => ?_⟩
  set A : Set G := (Subtype.val '' C) * ((x * · : G → G) '' (Subtype.val '' D))
  have hA : IsCompact A := (hC.image continuous_subtypeVal).mul
    ((hD.image continuous_subtypeVal).image (continuous_const_mul _))
  -- the test function `E(q, h) = 1_{K⁻¹}(q x) 1_T(h)`
  let E : ↥Q × ↥H → ℝ≥0∞ := fun p => K⁻¹.indicator 1 (p.1 * x) * T.indicator 1 p.2
  have hE : Measurable E :=
    ((measurable_one.indicator hK.inv.measurableSet).comp
      (by fun_prop : Measurable fun p : ↥Q × ↥H => p.1 * x)).mul
      ((measurable_one.indicator hT.measurableSet).comp measurable_snd)
  have h1 := h E (A⁻¹.indicator fun _ => μS) hE fun q y => by
    by_cases hg : (q : G) * y ∈ A⁻¹
    · -- `q y = (k x d)⁻¹`, so `q = (x d)⁻¹ t⁻¹` and `y = t k⁻¹` with `t = y k ∈ H ∩ Q`
      obtain ⟨_, ⟨k, hk, rfl⟩, _, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, e⟩ := Set.mem_inv.1 hg
      have e1 : (y * k : G) = (q : G)⁻¹ * (d : G)⁻¹ * (x : G)⁻¹ := by
        have e' : (k : G) = (q * y : G)⁻¹ * (x * d : G)⁻¹ := eq_mul_inv_of_mul_eq e
        rw [e']; group
      let t : ↥(H ⊓ Q) := ⟨y * k, H.mul_mem y.2 k.2, e1 ▸ Q.mul_mem (Q.mul_mem (Q.inv_mem q.2)
        (Q.inv_mem d.2)) (Q.inv_mem x.2)⟩
      have hS' : ∫⁻ s, S.indicator 1 (s * t) ∂(haar : Measure ↥(H ⊓ Q)).inv = μS :=
        (lintegral_mul_right_eq_self (S.indicator 1) t).trans
          (lintegral_indicator_one hS.measurableSet)
      rw [indicator_of_mem hg, ← hS']
      refine lintegral_mono fun s => ?_
      by_cases hs : s * t ∈ S
      · have hq : q * (⟨s, s.2.2⟩ : ↥Q)⁻¹ * x =
            (x⁻¹ * ⟨(s * t : ↥(H ⊓ Q)), (s * t).2.2⟩ * x * d)⁻¹ := by
          refine Subtype.ext ?_
          change (q : G) * (s : G)⁻¹ * x = ((x : G)⁻¹ * (s * (y * k)) * x * d)⁻¹
          rw [e1]; group
        have hy : (⟨s, s.2.1⟩ : ↥H) * y = ⟨(s * t : ↥(H ⊓ Q)), (s * t).2.1⟩ * k⁻¹ := by
          refine Subtype.ext ?_
          change (s : G) * y = s * (y * k) * (k : G)⁻¹
          group
        change _ ≤ K⁻¹.indicator 1 (q * (⟨s, s.2.2⟩ : ↥Q)⁻¹ * x) *
          T.indicator 1 ((⟨s, s.2.1⟩ : ↥H) * y)
        rw [hq, hy, indicator_of_mem hs, indicator_of_mem (Set.inv_mem_inv.2 (hx _ hs d hd)),
          indicator_of_mem (show _ ∈ T from ⟨(s * t, k), ⟨hs, hk⟩, rfl⟩)]
        simp
      · rw [indicator_of_notMem hs]; exact zero_le
    · rw [indicator_of_notMem hg]; exact zero_le
  have h2 : ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (q, h) ∂haar ∂haar =
      modularCharacter x * ((haar : Measure ↥H) T * (haar : Measure ↥Q) K⁻¹) :=
    lintegral_lintegral_indicator_mul_right Q H hT.measurableSet hK.inv.measurableSet x
  have hsub : A⁻¹ ⊆ (Q : Set G) * (H : Set G) := by
    rintro g hg
    obtain ⟨_, ⟨k, hk, rfl⟩, _, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, e⟩ := Set.mem_inv.1 hg
    refine ⟨((x * d)⁻¹ : ↥Q), SetLike.coe_mem _, (k⁻¹ : ↥H), SetLike.coe_mem _, ?_⟩
    rw [← inv_inj, ← e]; simp [mul_assoc]
  rw [setLIntegral_indicator hA.inv.measurableSet, inter_eq_left.2 hsub, setLIntegral_const,
    measure_inv, h2] at h1
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv hμ0 hμt]
  refine h1.trans (le_of_eq ?_)
  ring

/-- **Lower bound for `vol(C x D)`**, `C ⊆ H`, `x ∈ Q`, `D ⊆ Q`: at least `c⁻¹ δ_Q(x)`. -/
theorem exists_modularCharacter_le_haar_mul_mul (Q H : Subgroup G) [LocallyCompactSpace ↥Q]
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ Q)] (hQ : IsClosed (Q : Set G))
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((H : Set G) * (Q : Set G)))
    {C : Set ↥H} (hC : IsCompact C) (hC0 : (haar : Measure ↥H) C ≠ 0) {D : Set ↥Q}
    (hD : IsCompact D) (hD0 : (haar : Measure ↥Q) D⁻¹ ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x : ↥Q, (modularCharacter x : ℝ≥0∞) ≤ c * (haar : Measure G)
      ((Subtype.val '' C) * ((x * · : G → G) '' (Subtype.val '' D))) := by
  have : (haar : Measure G).IsInvInvariant := isInvInvariant_of_isMulRightInvariant _
  have : SecondCountableTopology ↥H := TopologicalSpace.Subtype.secondCountableTopology _
  have : (haar : Measure ↥H).IsInvInvariant := isInvInvariant_of_isMulRightInvariant _
  obtain ⟨c₀, hc₀, h⟩ :=
    exists_lintegral_lintegral_le_setLIntegral_mul Q H hQ hH (isOpen_mul_comm hopen)
  -- `C⁻¹ C ∩ Q`, a compact subset of `H ∩ Q`
  have hHe := hH.isClosedEmbedding_subtypeVal
  let S : Set ↥(H ⊓ Q) := Subtype.val ⁻¹' (Subtype.val '' (C⁻¹ * C))
  have hS : IsCompact S := (hH.inter hQ).isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hC.inv.mul hC).image continuous_subtypeVal)
  set μS : ℝ≥0∞ := (haar : Measure ↥(H ⊓ Q)).inv S
  have hμt : μS ≠ ⊤ := hS.measure_ne_top
  set v : ℝ≥0∞ := (haar : Measure ↥H) C⁻¹ * (haar : Measure ↥Q) D⁻¹
  have hv0 : v ≠ 0 := mul_ne_zero (by rwa [measure_inv]) hD0
  have hvt : v ≠ ⊤ := ENNReal.mul_ne_top hC.inv.measure_ne_top hD.inv.measure_ne_top
  refine ⟨v⁻¹ * (c₀ * μS), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hv0)
    (ENNReal.mul_ne_top hc₀ hμt), fun x => ?_⟩
  set A : Set G := (Subtype.val '' C) * ((x * · : G → G) '' (Subtype.val '' D))
  have hA : IsCompact A := (hC.image continuous_subtypeVal).mul
    ((hD.image continuous_subtypeVal).image (continuous_const_mul _))
  -- the test function `E(q, h) = 1_{D⁻¹}(q x) 1_{C⁻¹}(h)`
  let E : ↥Q × ↥H → ℝ≥0∞ := fun p => D⁻¹.indicator 1 (p.1 * x) * C⁻¹.indicator 1 p.2
  have hE : Measurable E :=
    ((measurable_one.indicator hD.inv.measurableSet).comp
      (by fun_prop : Measurable fun p : ↥Q × ↥H => p.1 * x)).mul
      ((measurable_one.indicator hC.inv.measurableSet).comp measurable_snd)
  have h1 := h E (A⁻¹.indicator fun _ => μS) hE fun q y => by
    -- if `E(q s₀⁻¹, s₀ y) ≠ 0` then `E(q s⁻¹, s y) ≤ 1_S(s s₀⁻¹)` and `q y ∈ A⁻¹`
    by_cases hs₀ : ∃ s₀ : ↥(H ⊓ Q), q * (⟨s₀, s₀.2.2⟩ : ↥Q)⁻¹ * x ∈ D⁻¹ ∧
      (⟨s₀, s₀.2.1⟩ : ↥H) * y ∈ C⁻¹
    · obtain ⟨s₀, hq, hy⟩ := hs₀
      have hg : (q : G) * y ∈ A⁻¹ := by
        refine Set.mem_inv.2 ⟨_, ⟨_, hy, rfl⟩, _, ⟨_, ⟨_, hq, rfl⟩, rfl⟩, ?_⟩
        change ((s₀ : G) * y)⁻¹ * (x * ((q : G) * (s₀ : G)⁻¹ * x)⁻¹) = ((q : G) * y)⁻¹
        group
      rw [indicator_of_mem hg]
      refine le_trans (lintegral_mono fun s => ?_)
        ((lintegral_mul_right_eq_self (μ := (haar : Measure ↥(H ⊓ Q)).inv) (S.indicator 1)
          s₀⁻¹).trans (lintegral_indicator_one hS.measurableSet)).le
      by_cases hs : (⟨s, s.2.1⟩ : ↥H) * y ∈ C⁻¹
      · have hsS : s * s₀⁻¹ ∈ S := by
          refine ⟨_, Set.mul_mem_mul hs hy, ?_⟩
          change (s : G) * y * ((s₀ : G) * y)⁻¹ = s * (s₀ : G)⁻¹
          group
        rw [indicator_of_mem hsS]
        exact mul_le_one (indicator_le_self' (fun _ _ => zero_le) _)
          (indicator_le_self' (fun _ _ => zero_le) _)
      · change D⁻¹.indicator 1 _ * C⁻¹.indicator 1 _ ≤ _
        rw [indicator_of_notMem hs, mul_zero]; exact zero_le
    · refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun s => ?_)).le.trans zero_le
      change D⁻¹.indicator 1 _ * C⁻¹.indicator 1 _ = 0
      by_cases hs : (⟨s, s.2.1⟩ : ↥H) * y ∈ C⁻¹
      · rw [indicator_of_notMem (fun hq => hs₀ ⟨s, hq, hs⟩), zero_mul]
      · rw [indicator_of_notMem hs, mul_zero]
  have h2 : ∫⁻ h : ↥H, ∫⁻ q : ↥Q, E (q, h) ∂haar ∂haar = modularCharacter x * v :=
    lintegral_lintegral_indicator_mul_right Q H hC.inv.measurableSet hD.inv.measurableSet x
  have h3 : ∫⁻ g in (Q : Set G) * (H : Set G), A⁻¹.indicator (fun _ => μS) g ∂haar ≤
      μS * (haar : Measure G) A := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_indicator_const hA.inv.measurableSet, measure_inv]
  rw [h2] at h1
  rw [mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt)]
  calc _ ≤ _ := h1
    _ ≤ c₀ * (μS * (haar : Measure G) A) := mul_le_mul' le_rfl h3
    _ = _ := (mul_assoc _ _ _).symm

end GSpinGGP
