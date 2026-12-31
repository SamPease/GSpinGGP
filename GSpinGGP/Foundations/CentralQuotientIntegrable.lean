/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilMeasureSES
import GSpinGGP.Foundations.WeilQuotient
import GSpinGGP.Foundations.HaarNormalQuotient
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.ModularCharacterNormal
import GSpinGGP.HarmonicAnalysis.LogNorm
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The quotient formula for a closed normal subgroup, and integrability modulo a central subgroup

Let `S` be a closed normal subgroup of a locally compact group `G`.

* `unimodular_of_invariant_compactOpen`: if `G` is unimodular and `S` has a compact open subgroup
  invariant under conjugation by `G`, then conjugation has Haar modulus `1` on `S`, and `S` and
  `G ⧸ S` are unimodular.
* `exists_isWeilMeasure_normal_quotient`: if conjugation has Haar modulus `1` on `S`, a multiple of
  the Haar measure of `G ⧸ S` is a Weil measure on `S\G`; `exists_isWeilMeasure_central_quotient` is
  the case of a central `S`, for `G` unimodular.
* `lintegral_eq_lintegral_normal_quotient`: the quotient formula for measurable `f ≥ 0`, for `S`
  unimodular and a multiple of the Haar measure of `G ⧸ S` that is a Weil measure on `S\G`;
  `exists_lintegral_eq_lintegral_central_quotient` is the case of a central `S`, for `G`
  unimodular.
* `integrable_quotient_of_integrable_central`: let `G` be unimodular, `S` central, `τ` a continuous
  logarithmic norm on `G`, and `ξ ≥ 0` a continuous `S`-invariant function.  If `ξ τ^{-D}` is
  integrable on `G`, then `ξ (inf_{s ∈ S} τ(s ·))^{-D}` is integrable on `G ⧸ S`: over a compact
  neighbourhood of the point of the fibre where `τ` is almost minimal, `τ` is bounded by a multiple
  of the infimum.

The results are for general locally compact second-countable groups.
-/

noncomputable section

open MeasureTheory Measure Topology TauCeti
open scoped ENNReal NNReal

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] in
/-- A left Haar measure on a central subgroup is right invariant. -/
theorem isMulRightInvariant_of_le_center {S : Subgroup G} (hSc : S ≤ Subgroup.center G)
    (μ : Measure S) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  isMulRightInvariant_of_forall_commute
    (fun a b => Subtype.ext (Subgroup.mem_center_iff.1 (hSc b.property) a)) μ

/-- `mk (out q)` in the coset space `S\G` is the image of `q ∈ G ⧸ S`. -/
theorem mk_out_eq_normalQuotHomeomorph (S : Subgroup G) [S.Normal] (q : G ⧸ S) :
    CosetSpace.mk S.subtype (Quotient.out q) = normalQuotHomeomorph S q := by
  rw [← normalQuotHomeomorph_mk]; exact congrArg _ (Quotient.out_eq q)

/-- **A multiple of the Haar measure of `G ⧸ S` is a Weil measure** on `S\G`, for `S` closed
and normal with `G`-conjugation of Haar modulus `1`. -/
theorem exists_isWeilMeasure_normal_quotient
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)]
    (hchar : ∀ g : G, mulEquivHaarChar (ContinuousAut.conjNormal (N := S) g) = 1) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ IsWeilMeasure S.subtype (haar : Measure G) (haar : Measure S)
      ((c • (haar : Measure (G ⧸ S))).map (normalQuotHomeomorph S)) := by
  -- `S` is unimodular, since `Δ_S(s)` is the modulus of conjugation by `s`
  have : (haar : Measure S).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun s => by
      rw [← mulEquivHaarChar_conj]
      exact hchar s
  obtain ⟨c, h0, htop, hc⟩ :=
    exists_integral_eq_integral_quotient_smul_haar S hS (haar : Measure S)
  refine ⟨c, h0, htop, fun φ hφ hφc => ?_⟩
  rw [hc φ hφ hφc, (normalQuotHomeomorph S).measurableEmbedding.integral_map]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [← mk_out_eq_normalQuotHomeomorph, integral_fibre_out_mk]
  have h := mulEquivHaarChar_smul_integral_map (μ := (haar : Measure S))
    (f := fun s : S => φ ((s : G) * Quotient.out q)) (ContinuousAut.conjNormal (Quotient.out q))
  rw [hchar, one_smul] at h
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (integral_map_equiv (ContinuousAut.conjNormal (N := S)
    (Quotient.out q)).toHomeomorph.toMeasurableEquiv _).symm
  exact integral_congr_ae (.of_forall fun s => congrArg φ (inv_mul_cancel_right _ _).symm)

/-- **The quotient formula for a closed normal subgroup** with unimodular `S`, when `c` times the
Haar measure of `G ⧸ S` is a Weil measure on `S\G` (`hW`), for every measurable `f ≥ 0`:
`∫⁻_G f dg = c ∫⁻_{G ⧸ S} ∫⁻_S f(s q̃) ds dq`. -/
theorem lintegral_eq_lintegral_normal_quotient
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)] [(haar : Measure S).IsMulRightInvariant]
    {c : ℝ≥0∞}
    (hW : IsWeilMeasure S.subtype (haar : Measure G) (haar : Measure S)
      ((c • (haar : Measure (G ⧸ S))).map (normalQuotHomeomorph S)))
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂(haar : Measure G) =
      c * ∫⁻ q : G ⧸ S, ∫⁻ s : S, f ((s : G) * Quotient.out q) ∂haar ∂haar := by
  rw [hW.lintegral_eq_of_measurable hS.isClosedEmbedding_subtypeVal hf,
    (normalQuotHomeomorph S).measurableEmbedding.lintegral_map, lintegral_smul_measure, smul_eq_mul]
  refine congrArg _ (lintegral_congr fun q => ?_)
  rw [← mk_out_eq_normalQuotHomeomorph, lintegral_fibre_out_mk]
  rfl

omit [SecondCountableTopology G] in
/-- Conjugation has modulus `1` on a closed normal subgroup `S` with a `G`-invariant compact open
subgroup `S₀`, and then `S` and `G ⧸ S` are unimodular whenever `G` is. -/
theorem unimodular_of_invariant_compactOpen [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] (hS : IsClosed (S : Set G)) [LocallyCompactSpace S]
    [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)]
    {S₀ : Subgroup S} (hS₀o : IsOpen (S₀ : Set S)) (hS₀c : IsCompact (S₀ : Set S))
    (hS₀conj : ∀ (g : G) (s : S), s ∈ S₀ → (MulAut.conjNormal g s : S) ∈ S₀) :
    (∀ g : G, mulEquivHaarChar (ContinuousAut.conjNormal (N := S) g) = 1) ∧
    (haar : Measure S).IsMulRightInvariant ∧
    (haar : Measure (G ⧸ S)).IsMulRightInvariant := by
  have : IsClosed (S : Set G) := hS
  have hSES := TopologicalGroup.IsSES.ofClosedSubgroup S hS
  have hG (g : G) : Measure.modularCharacter g = 1 := DFunLike.congr_fun
    (Measure.modularCharacter_eq_one_of_isMulRightInvariant (haar : Measure G)) g
  have hchar (g : G) : mulEquivHaarChar (ContinuousAut.conjNormal (N := S) g) = 1 := by
    have hpre : ContinuousAut.conjNormal (N := S) g ⁻¹' (S₀ : Set S) = S₀ :=
      Set.Subset.antisymm (fun s hs => by
        simpa using! (congr($(map_mul (ContinuousAut.conjNormal (N := S)) g⁻¹ g) s) ▸
          hS₀conj g⁻¹ _ hs : ContinuousAut.conjNormal (N := S) (g⁻¹ * g) s ∈ S₀))
        fun s hs => hS₀conj g s hs
    have h := mulEquivHaarChar_smul_preimage (haar : Measure S) (X := S₀)
      (ContinuousAut.conjNormal (N := S) g)
    rw [hpre, ENNReal.smul_def, smul_eq_mul] at h
    exact_mod_cast (ENNReal.mul_eq_right (hS₀o.measure_pos _ ⟨1, S₀.one_mem⟩).ne'
      hS₀c.measure_lt_top.ne).1 h
  refine ⟨hchar, Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun s => by
    rw [← hSES.modularCharacter_map s, hG],
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ fun q => ?_⟩
  induction q using QuotientGroup.induction_on with | H g =>
  have h := hSES.modularCharacter_eq_mul_mulEquivHaarChar g (ContinuousAut.conjNormal g)
    fun _ => rfl
  rw [hG g, hchar g, mul_one] at h
  exact h.symm

/-- **A multiple of the Haar measure of `G ⧸ S` is a Weil measure** on `S\G`, for `S` closed and
central. -/
theorem exists_isWeilMeasure_central_quotient [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G) [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ IsWeilMeasure S.subtype (haar : Measure G) (haar : Measure S)
      ((c • (haar : Measure (G ⧸ S))).map (normalQuotHomeomorph S)) := by
  refine exists_isWeilMeasure_normal_quotient S hS fun g => ?_
  have hid : ContinuousAut.conjNormal (N := S) g = ContinuousMulEquiv.refl S :=
    ContinuousMulEquiv.ext fun s => Subtype.ext <| by
      change g * (s : G) * g⁻¹ = s
      rw [Subgroup.mem_center_iff.1 (hSc s.property) g, mul_inv_cancel_right]
  rw [hid, mulEquivHaarChar_refl]

/-- **The quotient formula for a closed central subgroup**, for every measurable `f ≥ 0`:
`∫_G f dg = c ∫_{G ⧸ S} ∫_S f(s q̃) ds dq` with one `c ∈ (0, ∞)`. -/
theorem exists_lintegral_eq_lintegral_central_quotient [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] [LocallyCompactSpace S] (hS : IsClosed (S : Set G))
    (hSc : S ≤ Subgroup.center G) [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂(haar : Measure G) =
        c * ∫⁻ q : G ⧸ S, ∫⁻ s : S, f ((s : G) * Quotient.out q) ∂haar ∂haar := by
  have := isMulRightInvariant_of_le_center hSc (haar : Measure S)
  obtain ⟨c, h0, htop, hW⟩ := exists_isWeilMeasure_central_quotient S hS hSc
  exact ⟨c, h0, htop, fun _ hf => lintegral_eq_lintegral_normal_quotient S hS hW hf⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The infimum of a continuous log-norm along a central subgroup is measurable on the quotient. -/
theorem measurable_infLeft_out (S : Subgroup G) (hSc : S ≤ Subgroup.center G)
    [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)] {τ : G → ℝ} (hτ : IsLogNorm τ)
    (hτc : Continuous τ) : Measurable fun q : G ⧸ S => infLeft τ S (Quotient.out q) := by
  refine UpperSemicontinuous.measurable (upperSemicontinuous_iff_isOpen_preimage.2 fun a => ?_)
  rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage]
  have h : (QuotientGroup.mk : G → G ⧸ S) ⁻¹'
      ((fun q => infLeft τ S (Quotient.out q)) ⁻¹' Set.Iio a) = infLeft τ S ⁻¹' Set.Iio a := by
    ext g
    simp only [Set.mem_preimage]
    rw [comp_out_mk_of_invariant S (f := infLeft τ S) fun g s hs => by
      rw [Subgroup.mem_center_iff.1 (hSc hs) g]; exact hτ.infLeft_mul_left S hs g]
  rw [h]
  exact upperSemicontinuous_iff_isOpen_preimage.1
    (upperSemicontinuous_ciInf (fun g => hτ.bddBelow_infLeft S g) fun _ : S =>
      (hτc.comp (continuous_const.mul continuous_id)).upperSemicontinuous) a

/-- **Integrability modulo a closed central subgroup** `S`: for a continuous log-norm `τ` and a
measurable `S`-invariant `ξ ≥ 0`, integrability of `ξ τ^{-D}` on `G` implies integrability of
`ξ (inf_{s ∈ S} τ(s ·))^{-D}` on `G ⧸ S`. -/
theorem integrable_quotient_of_integrable_central [(haar : Measure G).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] (hS : IsClosed (S : Set G)) (hSc : S ≤ Subgroup.center G)
    [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)] {ξ τ : G → ℝ} (hξc : Continuous ξ)
    (hξ0 : ∀ g, 0 ≤ ξ g) (hξS : ∀ s ∈ S, ∀ g, ξ (s * g) = ξ g) (hτ : IsLogNorm τ)
    (hτc : Continuous τ) (D : ℕ)
    (hint : Integrable (fun g => ξ g * (τ g ^ D)⁻¹) (haar : Measure G)) :
    Integrable (fun q : G ⧸ S => ξ (Quotient.out q) * (infLeft τ S (Quotient.out q) ^ D)⁻¹)
      (haar : Measure (G ⧸ S)) := by
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  set ι := infLeft τ S
  have hι1 : ∀ g, 1 ≤ ι g := hτ.one_le_infLeft S
  set F : G → ℝ := fun g => ξ g * (ι g ^ D)⁻¹
  have hF0 : ∀ g, 0 ≤ F g := fun g =>
    mul_nonneg (hξ0 g) (inv_nonneg.2 (pow_nonneg (zero_le_one.trans (hι1 g)) _))
  -- measurability on the quotient
  have hFm : Measurable fun q : G ⧸ S => F (Quotient.out q) := by
    have hcomm : ∀ s ∈ S, ∀ g, g * s = s * g := fun s hs g => Subgroup.mem_center_iff.1 (hSc hs) g
    have hξm := (continuous_comp_out_of_invariant S hξc
      fun g s hs => by rw [hcomm s hs, hξS s hs]).measurable
    exact hξm.mul ((measurable_infLeft_out S hSc hτ hτc).pow_const D).inv
  -- a compact neighbourhood `U` of `1` in `S`, where `τ ≤ M`
  obtain ⟨U, hUc, hU1⟩ := exists_compact_mem_nhds (1 : S)
  obtain ⟨M, hM0, hM⟩ := hτ.exists_le_of_isCompact (hUc.image continuous_subtypeVal)
  have hμU : (haar : Measure S) U ≠ 0 := (measure_pos_of_mem_nhds _ hU1).ne'
  set k : ℝ := ((M + 2) ^ D)⁻¹
  have hk : 0 < k := by positivity
  -- lower bound of the fibre integral
  have hfib : ∀ g, (haar : Measure S) U * ENNReal.ofReal (k * F g) ≤
      ∫⁻ s : S, ENNReal.ofReal (ξ ((s : G) * g) * (τ ((s : G) * g) ^ D)⁻¹) ∂haar := fun g => by
    obtain ⟨s₀, hs₀⟩ := exists_lt_of_ciInf_lt (show (⨅ s : S, τ ((s : G) * g)) < ι g + 1 from
      lt_add_one _)
    have hle : ∀ u ∈ U, ENNReal.ofReal (k * F g) ≤
        ENNReal.ofReal (ξ (((u * s₀ : S) : G) * g) * (τ (((u * s₀ : S) : G) * g) ^ D)⁻¹) := by
      intro u hu
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hξS _ (u * s₀).2]
      have h1 : τ (((u * s₀ : S) : G) * g) ≤ (M + 2) * ι g := by
        have h2 : τ (((u * s₀ : S) : G) * g) ≤ τ u + τ (s₀ * g) := by
          rw [Subgroup.coe_mul, mul_assoc]; exact hτ.mul_le _ _
        have h3 := hM u ⟨u, hu, rfl⟩
        nlinarith [hι1 g]
      have h4 : k * F g = ξ g * (((M + 2) * ι g) ^ D)⁻¹ := by
        simp only [F, k]; rw [mul_pow, mul_inv]; ring
      rw [h4]
      refine mul_le_mul_of_nonneg_left ?_ (hξ0 g)
      have := hτ.pos (((u * s₀ : S) : G) * g)
      gcongr
    have := isMulRightInvariant_of_le_center hSc (haar : Measure S)
    calc (haar : Measure S) U * ENNReal.ofReal (k * F g)
        = ∫⁻ _ in U, ENNReal.ofReal (k * F g) ∂haar := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ u in U, ENNReal.ofReal (ξ (((u * s₀ : S) : G) * g) *
            (τ (((u * s₀ : S) : G) * g) ^ D)⁻¹) ∂haar := setLIntegral_mono' hUc.measurableSet hle
      _ ≤ ∫⁻ u, ENNReal.ofReal (ξ (((u * s₀ : S) : G) * g) *
            (τ (((u * s₀ : S) : G) * g) ^ D)⁻¹) ∂haar := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_mul_right_eq_self (fun s : S =>
          ENNReal.ofReal (ξ ((s : G) * g) * (τ ((s : G) * g) ^ D)⁻¹)) s₀
  obtain ⟨c, h0, -, hc⟩ := exists_lintegral_eq_lintegral_central_quotient S hS hSc
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun q => hF0 _)]
  have hfin := (hasFiniteIntegral_iff_ofReal (.of_forall fun g =>
    mul_nonneg (hξ0 g) (inv_nonneg.2 (pow_nonneg (hτ.nonneg g) _)))).1 hint.2
  have hm : Measurable fun g => ENNReal.ofReal (ξ g * (τ g ^ D)⁻¹) :=
    (hξc.measurable.mul (hτc.measurable.pow_const D).inv).ennreal_ofReal
  rw [hc _ hm] at hfin
  have hlt := ENNReal.lt_top_of_mul_ne_top_right hfin.ne h0
  have hle := lintegral_mono (μ := (haar : Measure (G ⧸ S))) fun q => hfib (Quotient.out q)
  simp_rw [ENNReal.ofReal_mul hk.le, ← mul_assoc] at hle
  rw [lintegral_const_mul _ hFm.ennreal_ofReal] at hle
  exact ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hlt).ne
    (mul_ne_zero hμU (ENNReal.ofReal_pos.2 hk).ne')

end GSpinGGP
