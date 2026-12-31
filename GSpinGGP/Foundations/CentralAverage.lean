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
* `exists_integral_inv_pow_central_le`: then
  `∫_S τ(s g)^{-(n+D)} ds ≤ C (inf_{s ∈ S} τ(s g))^{-n}`, with `C` independent of `n` and `g`.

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
    have h : normalQuotHomeomorph S q = CosetSpace.mk S.subtype (Quotient.out q) := by
      rw [← normalQuotHomeomorph_mk]; exact congrArg _ (Quotient.out_eq q).symm
    rw [h, integral_fibre_out_mk]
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
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G)
    {ξ τ : G → ℝ} (hξ0 : ∀ g, 0 < ξ g) (hξS : ∀ s ∈ S, ∀ g, ξ (s * g) = ξ g)
    (hτ : IsLogNorm τ) (hτc : Continuous τ) {D : ℕ}
    (hint : Integrable (fun g => ξ g * (τ g ^ D)⁻¹) (haar : Measure G)) :
    Integrable (fun s : S => (τ s ^ D)⁻¹) haar := by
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
/-- **Averages of powers of a logarithmic norm along a central subgroup**: if `τ^{-D}` is integrable
on `S`, then `∫_S τ(s g)^{-(n+D)} ds ≤ C (inf_{s ∈ S} τ(s g))^{-n}`. -/
theorem exists_integral_inv_pow_central_le (S : Subgroup G) [LocallyCompactSpace S]
    (hSc : S ≤ Subgroup.center G) {τ : G → ℝ} (hτ : IsLogNorm τ) (hτc : Continuous τ) {D : ℕ}
    (hint : Integrable (fun s : S => (τ s ^ D)⁻¹) haar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : G),
      Integrable (fun s : S => (τ (s * g) ^ (n + D))⁻¹) haar ∧
      ∫ s : S, (τ (s * g) ^ (n + D))⁻¹ ∂haar ≤ C * (infLeft τ S g ^ n)⁻¹ := by
  have := isMulRightInvariant_of_le_center hSc (haar : Measure S)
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

end GSpinGGP
