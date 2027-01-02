/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralQuotientIntegrable
import GSpinGGP.Foundations.WeilUnfolding

/-!
# Averages over a closed central subgroup

Let `S` be a closed central subgroup of a unimodular locally compact group `G`.

* `exists_integral_eq_integral_central_quotient`: `∫_G f = c ∫_{G ⧸ S} ∫_S f(s q̃) ds dq` for
  integrable `f`, with one `c > 0`;
* `integrable_inv_pow_of_integrable_central`: if `ξ τ^{-D}` is integrable on `G` for a positive
  `S`-invariant `ξ` and a logarithmic norm `τ`, then `τ^{-D}` is integrable on `S`;
* `exists_integral_inv_pow_central_le`: then, for `S` any unimodular subgroup,
  `∫_S τ(s g)^{-(n+D)} ds ≤ C (inf_{s ∈ S} τ(s g))^{-n}`, with `C` independent of `n` and `g`;
* `IsLogNorm.exists_central_cutoff`: if the balls of `τ` are compact, there is a bounded function
  `κ ≥ 0` with `∫_S κ(s g) ds = 1` for all `g`, bi-invariant under a given compact open subgroup,
  on whose support `τ` and `inf_{s ∈ S} τ(s ·)` differ by a bounded amount.

The results are for general locally compact groups.
-/

noncomputable section

open MeasureTheory Measure Topology
open scoped ENNReal

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **The quotient formula for a closed central subgroup**, for integrable functions:
`∫_G f dg = c ∫_{G ⧸ S} ∫_S f(s q̃) ds dm(q)` with one `c > 0` for each Haar measure `m` of `G ⧸ S`,
and the inner integral is an integrable function of `q`. -/
theorem exists_integral_eq_integral_central_quotient [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G)
    [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)] (m : Measure (G ⧸ S)) [m.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E},
      Integrable f (haar : Measure G) →
        Integrable (fun q : G ⧸ S => ∫ s : S, f ((s : G) * Quotient.out q) ∂haar) m ∧
        ∫ g, f g ∂(haar : Measure G) =
          c • ∫ q : G ⧸ S, ∫ s : S, f ((s : G) * Quotient.out q) ∂haar ∂m := by
  have := isMulRightInvariant_of_le_center hSc (haar : Measure S)
  obtain ⟨c, h0, htop, hW⟩ := exists_isWeilMeasure_central_quotient S hS hSc
  -- the Haar measure `m` is a multiple of `haar`
  set k := m.haarScalarFactor haar
  have hk : 0 < k := haarScalarFactor_pos_of_isHaarMeasure m haar
  have hm : m = k • (haar : Measure (G ⧸ S)) := isMulLeftInvariant_eq_smul m haar
  refine ⟨c.toReal * (k : ℝ)⁻¹, mul_pos (ENNReal.toReal_pos h0 htop) (by positivity),
    fun {E} _ _ {f} hf => ?_⟩
  obtain ⟨-, h1, h2⟩ := hW.integrable_fibre_and_integral_eq hS.isClosedEmbedding_subtypeVal hf
  have hfib (q : G ⧸ S) : ∫ s, f (S.subtype s * CosetSpace.out S.subtype (normalQuotHomeomorph S q))
      ∂(haar : Measure S) = ∫ s : S, f ((s : G) * Quotient.out q) ∂haar := by
    rw [← mk_out_eq_normalQuotHomeomorph, integral_fibre_out_mk]
    rfl
  rw [(normalQuotHomeomorph S).measurableEmbedding.integrable_map_iff] at h1
  rw [(normalQuotHomeomorph S).measurableEmbedding.integral_map, integral_smul_measure] at h2
  simp only [hfib] at h2
  have h3 := ((integrable_smul_measure h0 htop).1 h1).congr (.of_forall hfib)
  rw [hm]
  refine ⟨h3.smul_measure_nnreal, h2.trans ?_⟩
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_smul, mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hk.ne'), mul_one]

/-- Integrability on the central subgroup of a power of a logarithmic norm. -/
theorem integrable_inv_pow_of_integrable_central [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G) {ξ τ : G → ℝ} (hξ0 : ∀ g, 0 < ξ g)
    (hξS : ∀ s ∈ S, ∀ g, ξ (s * g) = ξ g)
    (hτ : IsLogNorm τ) (hτc : Continuous τ) {D : ℕ}
    (hint : Integrable (fun g => ξ g * (τ g ^ D)⁻¹) (haar : Measure G)) :
    Integrable (fun s : S => (τ s ^ D)⁻¹) haar := by
  have := Subgroup.normal_of_le_center hSc
  borelize (G ⧸ S)
  have := isMulRightInvariant_of_le_center hSc (haar : Measure S)
  obtain ⟨c, h0, htop, hW⟩ := exists_isWeilMeasure_central_quotient S hS hSc
  obtain ⟨h1, -, -⟩ := hW.integrable_fibre_and_integral_eq hS.isClosedEmbedding_subtypeVal hint
  -- a point where the fibre integral converges
  have hne : ((c • (haar : Measure (G ⧸ S))).map (normalQuotHomeomorph S)) ≠ 0 := by
    rw [Ne, Measure.map_eq_zero_iff (normalQuotHomeomorph S).measurable.aemeasurable,
      ← Measure.measure_univ_eq_zero, smul_apply, smul_eq_mul]
    exact mul_ne_zero h0 (Measure.measure_univ_ne_zero.2 (NeZero.ne _))
  have := ae_neBot.2 hne
  obtain ⟨q, hq⟩ := h1.exists
  set x : G := CosetSpace.out S.subtype q
  obtain ⟨C, hC, hCle⟩ := hτ.exists_mul_mul_le 1 x
  refine ((hq.const_mul (ξ x)⁻¹).const_mul (C ^ D)).mono' ?_ (.of_forall fun s => ?_)
  · exact ((hτc.comp continuous_subtypeVal).pow D |>.inv₀ fun s =>
      pow_ne_zero _ (hτ.pos _).ne').aestronglyMeasurable
  · have h2 : τ (s * x) ≤ C * τ s := by simpa using hCle s
    rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (hτ.nonneg _) _))]
    change _ ≤ C ^ D * ((ξ x)⁻¹ * (ξ (s * x) * (τ (s * x) ^ D)⁻¹))
    rw [hξS _ s.2, inv_mul_cancel_left₀ (hξ0 x).ne', ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (hτ.pos _) _), inv_mul_le_iff₀ (pow_pos (hτ.pos _) _), mul_comm,
      ← mul_pow]
    exact pow_le_pow_left₀ (hτ.nonneg _) h2 D

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- **Averages of powers of a logarithmic norm along a unimodular subgroup**: if `τ^{-D}` is
integrable on `S`, then `∫_S τ(s g)^{-(n+D)} ds ≤ C (inf_{s ∈ S} τ(s g))^{-n}`. -/
theorem exists_integral_inv_pow_central_le (S : Subgroup G) [LocallyCompactSpace S]
    [(haar : Measure S).IsMulRightInvariant] {τ : G → ℝ} (hτ : IsLogNorm τ) (hτc : Continuous τ)
    {D : ℕ} (hint : Integrable (fun s : S => (τ s ^ D)⁻¹) haar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : G),
      Integrable (fun s : S => (τ (s * g) ^ (n + D))⁻¹) haar ∧
      ∫ s : S, (τ (s * g) ^ (n + D))⁻¹ ∂haar ≤ C * (infLeft τ S g ^ n)⁻¹ := by
  have hpos (g : G) (n : ℕ) : 0 < (τ g ^ n)⁻¹ := inv_pos.2 (pow_pos (hτ.pos g) n)
  refine ⟨3 ^ D * ∫ s : S, (τ s ^ D)⁻¹ ∂haar, mul_nonneg (by positivity)
    (integral_nonneg fun s => (hpos _ _).le), fun n g => ?_⟩
  obtain ⟨s₀, hs₀, hlt⟩ := exists_mem_lt_infLeft_add_one τ S g
  have hι1 := hτ.one_le_infLeft S g
  -- the pointwise bound
  have hle (s : S) : (τ (s * g) ^ (n + D))⁻¹ ≤
      (infLeft τ S g ^ n)⁻¹ * (3 ^ D * (τ (s * (⟨s₀, hs₀⟩ : S)⁻¹ : S) ^ D)⁻¹) := by
    have h1 : infLeft τ S g ≤ τ (s * g) := hτ.infLeft_le_of_mem S s.2 g
    have h2 : τ (s * (⟨s₀, hs₀⟩ : S)⁻¹ : S) ≤ 3 * τ (s * g) := by
      have h3 : ((s * (⟨s₀, hs₀⟩ : S)⁻¹ : S) : G) = s * g * (s₀ * g)⁻¹ := by
        simp [mul_assoc]
      rw [h3]
      have h4 := hτ.mul_le (s * g) (s₀ * g)⁻¹
      rw [hτ.inv_eq] at h4
      linarith
    rw [pow_add, mul_inv]
    refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 n)) ?_
      (hpos _ _).le (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hτ.pos _) _), inv_mul_le_iff₀
      (pow_pos (hτ.pos _) _), mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (hτ.nonneg _) h2 D
  have hint' : Integrable (fun s : S =>
      (infLeft τ S g ^ n)⁻¹ * (3 ^ D * (τ (s * (⟨s₀, hs₀⟩ : S)⁻¹ : S) ^ D)⁻¹)) haar :=
    ((hint.comp_mul_right _).const_mul _).const_mul _
  have hint'' : Integrable (fun s : S => (τ (s * g) ^ (n + D))⁻¹) haar := by
    refine hint'.mono' ?_ (.of_forall fun s => ?_)
    · exact ((hτc.comp (continuous_subtypeVal.mul continuous_const)).pow _ |>.inv₀ fun s =>
        pow_ne_zero _ (hτ.pos _).ne').aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hpos _ _).le]
      exact hle s
  refine ⟨hint'', (integral_mono hint'' hint' hle).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_const_mul,
    integral_mul_right_eq_self (fun s : S => (τ s ^ D)⁻¹), mul_comm]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The indicator function of a bi-`K`-invariant set `E`, divided by the volumes of the fibres
`{s ∈ S | s g ∈ E}`, when these are open and their volumes are finite and bounded below. -/
private theorem exists_cutoff_of_fibres {S K : Subgroup G} [LocallyCompactSpace S]
    (hSc : S ≤ Subgroup.center G) {E : Set G} (hEl : ∀ k ∈ K, ∀ g, k * g ∈ E ↔ g ∈ E)
    (hEr : ∀ k ∈ K, ∀ g, g * k ∈ E ↔ g ∈ E) (ho : ∀ g, IsOpen {s : S | (s : G) * g ∈ E}) {m : ℝ}
    (hm : 0 < m) (hle : ∀ g, m ≤ (haar : Measure S).real {s : S | (s : G) * g ∈ E}) :
    ∃ κ : G → ℝ, (∀ g, 0 ≤ κ g ∧ κ g ≤ m⁻¹) ∧
      (∀ k ∈ K, ∀ g, κ (k * g) = κ g ∧ κ (g * k) = κ g) ∧
      (∀ g, ∫ s : S, κ (s * g) ∂haar = 1) ∧ ∀ g, κ g ≠ 0 → g ∈ E := by
  classical
  have := isMulRightInvariant_of_le_center hSc (haar : Measure S)
  let Φ (g : G) : Set S := {s | (s : G) * g ∈ E}
  have hΦl (k : G) (hk : k ∈ K) (g : G) : Φ (k * g) = Φ g := Set.ext fun s => by
    change (s : G) * (k * g) ∈ E ↔ (s : G) * g ∈ E
    rw [← mul_assoc, ← Subgroup.mem_center_iff.1 (hSc s.property), mul_assoc, hEl k hk]
  have hΦr (k : G) (hk : k ∈ K) (g : G) : Φ (g * k) = Φ g := Set.ext fun s => by
    change (s : G) * (g * k) ∈ E ↔ (s : G) * g ∈ E
    rw [← mul_assoc, hEr k hk]
  have hΦS (s : S) (g : G) :
      (haar : Measure S).real (Φ (s * g)) = (haar : Measure S).real (Φ g) := by
    have : Φ (s * g) = (· * s) ⁻¹' Φ g := Set.ext fun t => by simp [Φ, mul_assoc]
    rw [this, Measure.real, measure_preimage_mul_right, Measure.real]
  refine ⟨E.indicator fun g => ((haar : Measure S).real (Φ g))⁻¹,
    fun g => ⟨Set.indicator_nonneg (fun _ _ => inv_nonneg.2 measureReal_nonneg) g, ?_⟩,
    fun k hk g => ⟨?_, ?_⟩, fun g => ?_, fun g => Set.mem_of_indicator_ne_zero⟩
  · exact Set.indicator_apply_le' (fun _ => inv_anti₀ hm (hle g)) fun _ => (inv_pos.2 hm).le
  · simp only [Set.indicator_apply, hEl k hk, hΦl k hk]
  · simp only [Set.indicator_apply, hEr k hk, hΦr k hk]
  · have h1 (s : S) : E.indicator (fun g => ((haar : Measure S).real (Φ g))⁻¹) (s * g) =
        (Φ g).indicator (fun _ => ((haar : Measure S).real (Φ g))⁻¹) s := by
      simp only [Set.indicator_apply, hΦS]
      rfl
    simp only [h1]
    rw [integral_indicator_const _ (ho g).measurableSet, smul_eq_mul,
      mul_inv_cancel₀ (hm.trans_le (hle g)).ne']

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- **A cutoff along a closed central subgroup `S`, adapted to a logarithmic norm `τ` with compact
balls**: for a compact open subgroup `K` there is a bounded `κ ≥ 0` on `G`, bi-`K`-invariant, with
`∫_S κ(s g) ds = 1` for all `g` and `τ ≤ inf_{s ∈ S} τ(s ·) + C` where `κ ≠ 0`.

It is the indicator function of `E = K {τ < inf_{s ∈ S} τ(s ·) + 1} K`, divided by its integrals
over the cosets of `S`. These are at least `vol(S ∩ K)`, because `S g` meets
`{τ < inf_{s ∈ S} τ(s ·) + 1}`.

That the balls of `τ` are compact and that `K` is open are conveniences of this construction: they
give the finiteness of these volumes and the lower bound.  For a compact subgroup `K` and any
logarithmic norm one can take for `E` a union of sets `V K r K`, with `V` a relatively compact open
neighbourhood of `1` in `S` and one `r` in each double coset `S K g K`. -/
theorem IsLogNorm.exists_central_cutoff {S : Subgroup G} (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G) [LocallyCompactSpace S] {τ : G → ℝ} (hτ : IsLogNorm τ)
    (hball : ∀ B : ℝ, IsCompact {g | τ g ≤ B}) {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) :
    ∃ (κ : G → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ g, 0 ≤ κ g ∧ κ g ≤ C) ∧
      (∀ k ∈ K, ∀ g, κ (k * g) = κ g ∧ κ (g * k) = κ g) ∧
      (∀ g, ∫ s : S, κ (s * g) ∂haar = 1) ∧ ∀ g, κ g ≠ 0 → τ g ≤ infLeft τ S g + C := by
  have := isMulRightInvariant_of_le_center hSc (haar : Measure S)
  have := Subgroup.normal_of_le_center hSc
  obtain ⟨B, hB0, hB⟩ := hτ.exists_le_of_isCompact hKc
  -- the set `E`, and the bound for `τ` on it
  let E : Set G := {g | ∃ k ∈ K, ∃ k' ∈ K, τ (k * g * k') < infLeft τ S (k * g * k') + 1}
  have hE (g : G) (hg : g ∈ E) : τ g ≤ infLeft τ S g + (1 + 4 * B) := by
    obtain ⟨k, hk, k', hk', h⟩ := hg
    have h1 := hτ.le_mul_add' k g
    have h2 := hτ.le_mul_add (k * g) k'
    have h3 := (hτ.isLogNorm_infLeft S).mul_le (k * g) k'
    have h4 := (hτ.isLogNorm_infLeft S).mul_le k g
    linarith [hB k hk, hB k' hk', hτ.infLeft_le S k, hτ.infLeft_le S k']
  have hEl (k : G) (hk : k ∈ K) (g : G) : k * g ∈ E ↔ g ∈ E := by
    constructor
    · rintro ⟨k₁, h₁, k₂, h₂, h⟩
      exact ⟨k₁ * k, K.mul_mem h₁ hk, k₂, h₂, by simpa only [mul_assoc] using h⟩
    · rintro ⟨k₁, h₁, k₂, h₂, h⟩
      exact ⟨k₁ * k⁻¹, K.mul_mem h₁ (K.inv_mem hk), k₂, h₂, by
        simpa only [mul_assoc, inv_mul_cancel_left] using h⟩
  have hEr (k : G) (hk : k ∈ K) (g : G) : g * k ∈ E ↔ g ∈ E := by
    constructor
    · rintro ⟨k₁, h₁, k₂, h₂, h⟩
      exact ⟨k₁, h₁, k * k₂, K.mul_mem hk h₂, by simpa only [mul_assoc] using h⟩
    · rintro ⟨k₁, h₁, k₂, h₂, h⟩
      exact ⟨k₁, h₁, k⁻¹ * k₂, K.mul_mem (K.inv_mem hk) h₂, by
        simpa only [mul_assoc, mul_inv_cancel_left] using h⟩
  have hEo : IsOpen E := isOpen_iff_mem_nhds.2 fun g hg => by
    filter_upwards [(hKo.preimage (continuous_mul_const g⁻¹)).mem_nhds
      (show g * g⁻¹ ∈ K by simp)] with x hx
    have := (hEl _ hx g).2 hg
    rwa [inv_mul_cancel_right] at this
  -- the volume of the fibre of `E` in `S g` is finite, and at least that of `S ∩ K`
  let Φ (g : G) : Set S := {s | (s : G) * g ∈ E}
  have hΦlt (g : G) : haar (Φ g) < ⊤ := by
    refine (measure_mono fun s hs => ?_).trans_lt
      (hS.isClosedEmbedding_subtypeVal.isCompact_preimage
        (hball (infLeft τ S g + (1 + 4 * B) + τ g))).measure_lt_top
    have h1 := hE _ hs
    rw [hτ.infLeft_mul_left S s.property] at h1
    exact (hτ.le_mul_add _ g).trans (by linarith)
  let U : Set S := {s | (s : G) ∈ K}
  have hUpos : 0 < haar U := (hKo.preimage continuous_subtypeVal).measure_pos _ ⟨1, K.one_mem⟩
  have hle (g : G) : haar U ≤ haar (Φ g) := by
    obtain ⟨s₀, hs₀, hlt⟩ := exists_mem_lt_infLeft_add_one τ S g
    rw [← measure_preimage_mul_right haar (⟨s₀, hs₀⟩ : S)⁻¹ U]
    refine measure_mono fun s hs => ?_
    have h1 : s₀ * g ∈ E := ⟨1, K.one_mem, 1, K.one_mem, by
      simpa only [one_mul, mul_one, hτ.infLeft_mul_left S hs₀] using hlt⟩
    have h2 := (hEl _ hs (s₀ * g)).2 h1
    simpa [Φ, mul_assoc] using h2
  have hUr : 0 < (haar : Measure S).real U :=
    ENNReal.toReal_pos hUpos.ne' ((hle 1).trans_lt (hΦlt 1)).ne
  obtain ⟨κ, h1, h2, h3, h4⟩ := exists_cutoff_of_fibres hSc hEl hEr
    (fun g => hEo.preimage (by fun_prop)) hUr fun g => ENNReal.toReal_mono (hΦlt g).ne (hle g)
  have hm := inv_pos.2 hUr
  exact ⟨κ, ((haar : Measure S).real U)⁻¹ + (1 + 4 * B), by positivity,
    fun g => ⟨(h1 g).1, (h1 g).2.trans (by linarith)⟩, h2, h3,
    fun g hg => (hE g (h4 g hg)).trans (by linarith)⟩

end GSpinGGP
