/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceMeasurable
import TauCeti.MeasureTheory.Group.OrbitCutoff.CosetMeasure

/-!
# Existence and uniqueness of the Weil measure

For a closed embedding `ι : S → Γ` of unimodular, locally compact, Hausdorff, second countable
groups there is exactly one Weil measure on `ι(S)\Γ` for given Haar measures (Bourbaki,
*Integration*, Ch. VII §2). Existence comes from Tau Ceti's coset measure (`ν` weighted by an orbit
cutoff). For uniqueness the Weil formula is extended from `C_c(Γ)` to all measurable `f ≥ 0`, and
the orbit cutoff then recovers the measure from `ν`.

## Main statements

* `lintegral_fibre_eq_of_rel`, `measurable_lintegral_fibre`: the fibre `lintegral`
  `q ↦ ∫⁻ s, f (ι s * out q) dμ` does not depend on the representative and is measurable;
* `IsWeilMeasure.lintegral_eq`: the Weil formula for nonnegative `φ ∈ C_c(Γ)` in `lintegral` form;
* `isWeilMeasure_of_lintegral_eq`: conversely, the `lintegral` form for nonnegative `φ ∈ C_c(Γ)`
  implies the Weil formula;
* `IsWeilMeasure.lintegral_eq_of_measurable`: the Weil formula for every measurable `f ≥ 0`;
* `weil_quotient_radon`, `weil_quotient`, `IsWeilMeasure.unique`: existence and uniqueness;
* `IsWeilMeasure.sigmaFinite`: a Weil measure is σ-finite.
-/

open MeasureTheory Topology
open scoped ENNReal

namespace GSpinGGP

section General

variable {S Γ : Type*} [Group S] [Group Γ]

/-- The `lintegral` form of `integral_fibre_eq_of_rel`: the fibre `lintegral` is independent of
the representative, for right-invariant `μ`. -/
theorem lintegral_fibre_eq_of_rel [MeasurableSpace S] [MeasurableMul S] (ι : S →* Γ)
    (μ : Measure S) [μ.IsMulRightInvariant] (f : Γ → ℝ≥0∞) {γ γ' : Γ}
    (h : QuotientGroup.rightRel ι.range γ γ') :
    ∫⁻ s, f (ι s * γ') ∂μ = ∫⁻ s, f (ι s * γ) ∂μ := by
  obtain ⟨s₀, rfl⟩ := (CosetSpace.rel_iff ι γ γ').1 h
  have : (fun s => f (ι s * (ι s₀ * γ))) = fun s => (fun t => f (ι t * γ)) (s * s₀) := by
    funext s; simp [mul_assoc]
  rw [this, lintegral_mul_right_eq_self (fun t => f (ι t * γ)) s₀]

/-- The fibre `lintegral` at the chosen representative `out (mk γ)` equals the one at `γ`. -/
theorem lintegral_fibre_out_mk [MeasurableSpace S] [MeasurableMul S] (ι : S →* Γ)
    (μ : Measure S) [μ.IsMulRightInvariant] (f : Γ → ℝ≥0∞) (γ : Γ) :
    ∫⁻ s, f (ι s * CosetSpace.out ι (CosetSpace.mk ι γ)) ∂μ = ∫⁻ s, f (ι s * γ) ∂μ :=
  (lintegral_fibre_eq_of_rel ι μ f (CosetSpace.rel_out_mk ι γ)).symm

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [TopologicalSpace S] [IsTopologicalGroup S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {ι : S →* Γ} {ν : Measure Γ} {μ : Measure S} {m : Measure (CosetSpace ι)}

/-- For measurable `f ≥ 0` on `Γ`, the fibre `lintegral` `q ↦ ∫⁻ s, f (ι s * out q) dμ` is
measurable on `ι(S)\Γ` (`ι(S)` closed, `μ` right invariant and s-finite). -/
theorem measurable_lintegral_fibre (hemb : IsClosedEmbedding ι) [μ.IsMulRightInvariant]
    [SFinite μ] {f : Γ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : CosetSpace ι => ∫⁻ s, f (ι s * CosetSpace.out ι q) ∂μ := by
  have : IsClosed (ι.range : Set Γ) := by rw [MonoidHom.coe_range]; exact hemb.isClosed_range
  refine CosetSpace.measurable_comp_out ι (G := fun x => ∫⁻ s, f (ι s * x) ∂μ) ?_ fun t x => ?_
  · have hc : Continuous fun p : Γ × S => ι p.2 * p.1 :=
      (hemb.continuous.comp continuous_snd).mul continuous_fst
    exact (hf.comp hc.measurable).lintegral_prod_right'
  · exact lintegral_fibre_eq_of_rel ι μ f ((CosetSpace.rel_iff ι x (ι t * x)).2 ⟨t, rfl⟩)

omit [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ] [IsTopologicalGroup S]
  [SecondCountableTopology S] in
/-- **The Weil formula for nonnegative `φ ∈ C_c(Γ)`, in `lintegral` form.** -/
theorem IsWeilMeasure.lintegral_eq (hemb : IsClosedEmbedding ι)
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    (h : IsWeilMeasure ι ν μ m) (φ : Γ → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : 0 ≤ φ) :
    ∫⁻ g, ENNReal.ofReal (φ g) ∂ν =
      ∫⁻ q, ∫⁻ s, ENNReal.ofReal (φ (ι s * CosetSpace.out ι q)) ∂μ ∂m := by
  -- each fibre function is continuous with compact support on `S`
  have hfib : ∀ γ : Γ, Integrable (fun s => φ (ι s * γ)) μ := fun γ => by
    have he : IsClosedEmbedding fun s : S => ι s * γ :=
      (Homeomorph.mulRight γ).isClosedEmbedding.comp hemb
    exact (hφ.comp he.continuous).integrable_of_hasCompactSupport
      (hφc.comp_isClosedEmbedding he)
  have hinner : ∀ q : CosetSpace ι, ∫⁻ s, ENNReal.ofReal (φ (ι s * CosetSpace.out ι q)) ∂μ =
      ENNReal.ofReal (∫ s, φ (ι s * CosetSpace.out ι q) ∂μ) := fun q =>
    (ofReal_integral_eq_lintegral_ofReal (hfib _) (Filter.Eventually.of_forall
      fun s => hφ0 _)).symm
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_of_hasCompactSupport hφc)
    (Filter.Eventually.of_forall hφ0)]
  by_cases h0 : ∫ g, φ g ∂ν = 0
  · -- then `φ = 0`, since `ν` is positive on open sets
    have hφz : φ = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
      exact (hφ.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφc hφ0 hx).ne' h0
    simp [hφz]
  · have hF : Integrable (fun q : CosetSpace ι => ∫ s, φ (ι s * CosetSpace.out ι q) ∂μ) m :=
      Integrable.of_integral_ne_zero (by rwa [← h φ hφ hφc])
    rw [h φ hφ hφc, ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall
      fun q => integral_nonneg fun s => hφ0 _)]

/-- **The `lintegral` form of the Weil formula for nonnegative `φ ∈ C_c(Γ)` implies the Weil
formula.** -/
theorem isWeilMeasure_of_lintegral_eq (hemb : IsClosedEmbedding ι) [IsFiniteMeasureOnCompacts ν]
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (h : ∀ φ : Γ → ℝ, Continuous φ → HasCompactSupport φ → 0 ≤ φ →
      ∫⁻ g, ENNReal.ofReal (φ g) ∂ν =
        ∫⁻ q, ∫⁻ s, ENNReal.ofReal (φ (ι s * CosetSpace.out ι q)) ∂μ ∂m) :
    IsWeilMeasure ι ν μ m := by
  have hfib : ∀ (ψ : Γ → ℝ), Continuous ψ → HasCompactSupport ψ → ∀ γ : Γ,
      Integrable (fun s => ψ (ι s * γ)) μ := fun ψ hψ hψc γ => by
    have he : IsClosedEmbedding fun s : S => ι s * γ :=
      (Homeomorph.mulRight γ).isClosedEmbedding.comp hemb
    exact (hψ.comp he.continuous).integrable_of_hasCompactSupport
      (hψc.comp_isClosedEmbedding he)
  -- the nonnegative case
  have key : ∀ ψ : Γ → ℝ, Continuous ψ → HasCompactSupport ψ → 0 ≤ ψ →
      Integrable (fun q : CosetSpace ι => ∫ s, ψ (ι s * CosetSpace.out ι q) ∂μ) m ∧
        ∫ g, ψ g ∂ν = ∫ q, ∫ s, ψ (ι s * CosetSpace.out ι q) ∂μ ∂m := by
    intro ψ hψ hψc hψ0
    set F : CosetSpace ι → ℝ := fun q => ∫ s, ψ (ι s * CosetSpace.out ι q) ∂μ
    have hF0 : ∀ q, 0 ≤ F q := fun q => integral_nonneg fun s => hψ0 _
    have hinner : ∀ q, ENNReal.ofReal (F q) =
        ∫⁻ s, ENNReal.ofReal (ψ (ι s * CosetSpace.out ι q)) ∂μ := fun q =>
      ofReal_integral_eq_lintegral_ofReal (hfib ψ hψ hψc _)
        (Filter.Eventually.of_forall fun s => hψ0 _)
    have hFm : Measurable F := by
      have : F = fun q => (∫⁻ s, ENNReal.ofReal (ψ (ι s * CosetSpace.out ι q)) ∂μ).toReal := by
        funext q; rw [← hinner, ENNReal.toReal_ofReal (hF0 q)]
      rw [this]
      exact (measurable_lintegral_fibre hemb
        (ENNReal.measurable_ofReal.comp hψ.measurable)).ennreal_toReal
    have hlin : ∫⁻ q, ENNReal.ofReal (F q) ∂m = ∫⁻ g, ENNReal.ofReal (ψ g) ∂ν := by
      simp_rw [hinner]; exact (h ψ hψ hψc hψ0).symm
    have hfin : ∫⁻ g, ENNReal.ofReal (ψ g) ∂ν < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hψ.integrable_of_hasCompactSupport hψc)
        (Filter.Eventually.of_forall hψ0)]
      exact ENNReal.ofReal_lt_top
    have hFi : Integrable F m :=
      ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall hF0)).2 (hlin ▸ hfin)⟩
    refine ⟨hFi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hψ0)
        hψ.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0)
        hFm.aestronglyMeasurable, hlin]
  intro φ hφ hφc
  have hpc : Continuous fun x => max (φ x) 0 := hφ.max continuous_const
  have hnc : Continuous fun x => max (-φ x) 0 := hφ.neg.max continuous_const
  have hps : HasCompactSupport fun x => max (φ x) 0 :=
    hφc.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hns : HasCompactSupport fun x => max (-φ x) 0 :=
    hφc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hp := key _ hpc hps fun x => le_max_right _ _
  have hn := key _ hnc hns fun x => le_max_right _ _
  have hsplit : ∀ x, max (φ x) 0 - max (-φ x) 0 = φ x := fun x => max_zero_sub_eq_self _
  calc ∫ g, φ g ∂ν = ∫ g, (max (φ g) 0 - max (-φ g) 0) ∂ν := by simp_rw [hsplit]
    _ = ∫ g, max (φ g) 0 ∂ν - ∫ g, max (-φ g) 0 ∂ν :=
        integral_sub (hpc.integrable_of_hasCompactSupport hps)
          (hnc.integrable_of_hasCompactSupport hns)
    _ = ∫ q, (∫ s, max (φ (ι s * CosetSpace.out ι q)) 0 ∂μ -
          ∫ s, max (-φ (ι s * CosetSpace.out ι q)) 0 ∂μ) ∂m := by
        rw [hp.2, hn.2, integral_sub hp.1 hn.1]
    _ = ∫ q, ∫ s, φ (ι s * CosetSpace.out ι q) ∂μ ∂m := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        dsimp only
        rw [← integral_sub (hfib _ hpc hps _) (hfib _ hnc hns _)]
        simp_rw [hsplit]

omit [IsTopologicalGroup S] [SecondCountableTopology S] in
/-- **The Weil formula for every measurable `f ≥ 0`**, in `lintegral` form. Both sides are integrals
of `f` against measures on `Γ`, namely `ν` and the average over `m` of the images of `μ` under
`s ↦ ι s * out q`; they are finite on compact sets and agree on `C_c(Γ)`, so they are equal. -/
theorem IsWeilMeasure.lintegral_eq_of_measurable (hemb : IsClosedEmbedding ι)
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulRightInvariant] (h : IsWeilMeasure ι ν μ m) {f : Γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂ν = ∫⁻ q, ∫⁻ s, f (ι s * CosetSpace.out ι q) ∂μ ∂m := by
  have : IsTopologicalGroup S := hemb.isInducing.isTopologicalGroup ι
  have : SecondCountableTopology S := hemb.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace S := hemb.locallyCompactSpace
  -- the fibre measures `κ q`, the image of `μ` under `s ↦ ι s * out q`
  let κ : CosetSpace ι → Measure Γ := fun q => μ.map fun s => ι s * CosetSpace.out ι q
  have hmul : ∀ q, Measurable fun s => ι s * CosetSpace.out ι q := fun q =>
    (hemb.continuous.mul continuous_const).measurable
  have hκ : Measurable κ := Measure.measurable_of_measurable_coe _ fun E hE => by
    convert measurable_lintegral_fibre (μ := μ) hemb (measurable_one.indicator hE) using 2 with q
    rw [← lintegral_map (measurable_one.indicator hE) (hmul q), lintegral_indicator_one hE]
  have hbind : ∀ {f : Γ → ℝ≥0∞}, Measurable f →
      ∫⁻ g, f g ∂(m.bind κ) = ∫⁻ q, ∫⁻ s, f (ι s * CosetSpace.out ι q) ∂μ ∂m := fun hf => by
    rw [Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
    exact lintegral_congr fun q => lintegral_map hf (hmul q)
  -- `ν` and `m.bind κ` agree on `C_c(Γ)`, hence are equal
  have hC : ∀ φ : Γ → ℝ, Continuous φ → HasCompactSupport φ → 0 ≤ φ →
      ∫⁻ g, ENNReal.ofReal (φ g) ∂ν = ∫⁻ g, ENNReal.ofReal (φ g) ∂(m.bind κ) :=
    fun φ hφ hφc hφ0 => (h.lintegral_eq hemb φ hφ hφc hφ0).trans
      (hbind (ENNReal.measurable_ofReal.comp hφ.measurable)).symm
  have hfin : IsFiniteMeasureOnCompacts (m.bind κ) := ⟨fun K hK => by
    obtain ⟨φ, hφ1, -, hφc, hφ01⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty _)
    calc (m.bind κ) K = ∫⁻ g, K.indicator 1 g ∂(m.bind κ) :=
          (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ g, ENNReal.ofReal (φ g) ∂(m.bind κ) := lintegral_mono fun g => by
          by_cases hg : g ∈ K
          · simp [hg, hφ1 hg]
          · simp [hg]
      _ < ∞ := by
          rw [← hC φ φ.continuous hφc fun g => (hφ01 g).1,
            ← ofReal_integral_eq_lintegral_ofReal (φ.continuous.integrable_of_hasCompactSupport hφc)
              (.of_forall fun g => (hφ01 g).1)]
          exact ENNReal.ofReal_lt_top⟩
  have : ν = m.bind κ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun φ => ?_
    have hφ : Continuous fun g => (φ g : ℝ) := NNReal.continuous_coe.comp φ.continuous
    have hi : ∀ ρ : Measure Γ, ∫ g, (φ g : ℝ) ∂ρ = (∫⁻ g, ENNReal.ofReal (φ g) ∂ρ).toReal :=
      fun ρ => integral_eq_lintegral_of_nonneg_ae (.of_forall fun g => (φ g).2)
        hφ.aestronglyMeasurable
    rw [hi, hi, hC _ hφ (φ.hasCompactSupport.comp_left NNReal.coe_zero) fun g => (φ g).2]
  rw [this, hbind hf]

end General

set_option linter.unusedVariables false in
/-- **Weil's quotient-measure formula** (Bourbaki, *Integration* II, Ch. VII §2: no. 2, Prop. 4(b)
and Def. 1, formula (7), p. VII.31 — a measure `μ` on `X` with `δ(ξ)μ = Δ_H(ξ)μ` for `ξ ∈ H` is
`λ^♯` for exactly one measure `λ = μ/β` on `X/H`, i.e. `∫_X f dμ = ∫_{X/H} ∫_H f(xξ) dβ(ξ) dλ`;
and no. 6, Thm 3 and its Cor. 2, pp. VII.43–44: for `μ`, `β` Haar this `λ` is `G`-invariant, and
unique up to a constant, when `Δ_G|_H = Δ_H`. The right-coset form here is the same theorem applied
to `γ ↦ γ⁻¹`).

Let `Γ` and `S` be locally compact, Hausdorff, second countable topological groups with their
Borel σ-algebras, `ι : S → Γ` a continuous homomorphism that is a closed embedding, and `ν`, `μ`
Haar measures on `Γ`, `S` that are also right invariant (`Γ` and `S` unimodular). Then there is
a measure `m` on `ι(S)\Γ`, unique among the measures finite on compact sets, with
`∫_Γ φ dν = ∫_{ι(S)\Γ} ∫_S φ(ι(s) q) dμ(s) dm(q)` for all `φ ∈ C_c(Γ)`.

Unimodularity of both groups is stronger than the sources need (`Δ_Γ|_S = Δ_S`) but is what is
used: `Γ = G(F)/A_G(F)` and `S = H(F)/A_{G,H}(F)` (Thesis §7.1).

Bourbaki's measures are Radon measures; uniqueness is stated here among the Borel measures that
are finite on compact sets, which on the second countable, locally compact Hausdorff space
`ι(S)\Γ` are exactly the Radon measures. Uniqueness among *all* Borel measures is proved from
this below (`weil_quotient`), since any Weil measure is finite on compacts
(`IsWeilMeasure.isFiniteMeasureOnCompacts`).

Proved from Tau Ceti: `m` is the image on `ι(S)\Γ` of `Measure.cosetMeasure ν μ ι`, the measure `ν`
weighted by an orbit cutoff `β ≥ 0`, `∫_S β(ι(s)γ) dμ(s) = 1`. The formula is
`Measure.measurePreserving_cosetMeasure`. For uniqueness, the formula for `m'` at
`β · 1_{mk⁻¹ E}` (`IsWeilMeasure.lintegral_eq_of_measurable`) reads `m' E = ∫_{mk⁻¹ E} β dν`. The
hypothesis `hι` is part of `hemb`, and the proof does not use that `m'` is finite on compacts. -/
theorem weil_quotient_radon {S Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (ι : S →* Γ) (hι : Continuous ι) (hemb : IsClosedEmbedding ι)
    (ν : Measure Γ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (μ : Measure S) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ m : Measure (CosetSpace ι), IsWeilMeasure ι ν μ m ∧
      ∀ m' : Measure (CosetSpace ι), IsFiniteMeasureOnCompacts m' → IsWeilMeasure ι ν μ m' →
        m' = m := by
  refine ⟨(ν.cosetMeasure μ ι).map (CosetSpace.mk ι), ?_, fun m' _ hm' => ?_⟩
  · refine isWeilMeasure_of_lintegral_eq hemb fun φ hφ _ _ => ?_
    have hf : Measurable fun g => ENNReal.ofReal (φ g) :=
      ENNReal.measurable_ofReal.comp hφ.measurable
    rw [lintegral_map (measurable_lintegral_fibre hemb hf) (CosetSpace.measurable_mk ι)]
    simp_rw [lintegral_fibre_out_mk ι μ fun g => ENNReal.ofReal (φ g)]
    have hp := ν.measurePreserving_cosetMeasure μ hemb
    rw [← hp.lintegral_comp hf]
    exact lintegral_prod _ (hf.comp hp.measurable).aemeasurable
  · -- test the formula for `m'` on `β · 1_{mk⁻¹ E}`, `β` the orbit cutoff
    let := MulAction.compHom Γ ι
    have : ProperSMul S Γ := properSMul_of_isClosedEmbedding ι hemb fun _ _ ↦ rfl
    have hβ : IsOrbitCutoff μ (μ.orbitCutoff : Γ → ℝ≥0∞) := μ.isOrbitCutoff_orbitCutoff
    ext E hE
    have hE' : MeasurableSet (CosetSpace.mk ι ⁻¹' E) := CosetSpace.measurable_mk ι hE
    rw [Measure.map_apply (CosetSpace.measurable_mk ι) hE, Measure.cosetMeasure_def,
      Measure.cutoffMeasure_def, withDensity_apply _ hE', ← lintegral_indicator hE',
      hm'.lintegral_eq_of_measurable hemb (hβ.measurable.indicator hE'),
      ← lintegral_indicator_one hE]
    refine lintegral_congr fun q => ?_
    have hmk : ∀ s, CosetSpace.mk ι (ι s * CosetSpace.out ι q) = q := fun s => by
      conv_rhs => rw [← CosetSpace.mk_out ι q]
      exact ((CosetSpace.mk_eq_mk_iff ι _ _).2 ((CosetSpace.rel_iff ι _ _).2 ⟨s, rfl⟩)).symm
    by_cases hq : q ∈ E
    · simp only [Set.indicator, Set.mem_preimage, hmk, hq, ite_true, Pi.one_apply]
      exact (hβ.lintegral_smul _).symm
    · simp [Set.indicator, hmk, hq]

/-- **Weil's quotient-measure formula**, with uniqueness among all Borel measures on `ι(S)\Γ`:
from `weil_quotient_radon`, since every Weil measure is finite on compact sets
(`IsWeilMeasure.isFiniteMeasureOnCompacts`). -/
theorem weil_quotient {S Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (ι : S →* Γ) (hι : Continuous ι) (hemb : IsClosedEmbedding ι)
    (ν : Measure Γ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (μ : Measure S) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃! m : Measure (CosetSpace ι), IsWeilMeasure ι ν μ m := by
  obtain ⟨m, hm, huniq⟩ := weil_quotient_radon ι hι hemb ν μ
  exact ⟨m, hm, fun m' h' => huniq m' (h'.isFiniteMeasureOnCompacts hι hemb) h'⟩

/-- A Weil measure is σ-finite (from `IsWeilMeasure.isFiniteMeasureOnCompacts`). -/
theorem IsWeilMeasure.sigmaFinite {S Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [MeasurableSpace S] [BorelSpace S]
    {ι : S →* Γ} (hemb : IsClosedEmbedding ι)
    {ν : Measure Γ} [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    {μ : Measure S} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] [μ.IsMulRightInvariant]
    {m : Measure (CosetSpace ι)} (h : IsWeilMeasure ι ν μ m) : SigmaFinite m := by
  have := h.isFiniteMeasureOnCompacts hemb.continuous hemb
  exact SigmaFinite.of_isFiniteMeasureOnCompacts _

/-- Uniqueness of the Weil measure, in the form used to compare two candidates (from
`weil_quotient`). -/
theorem IsWeilMeasure.unique {S Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {ι : S →* Γ} (hι : Continuous ι) (hemb : IsClosedEmbedding ι)
    {ν : Measure Γ} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {μ : Measure S} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {m m' : Measure (CosetSpace ι)} (h : IsWeilMeasure ι ν μ m) (h' : IsWeilMeasure ι ν μ m') :
    m = m' :=
  (weil_quotient ι hι hemb ν μ).unique h h'

end GSpinGGP
