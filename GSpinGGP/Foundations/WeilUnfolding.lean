/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.WeilMeasureSES
import GSpinGGP.Foundations.WeilStages

/-!
# Weil measures for non-unimodular groups and the unfolding of a matrix coefficient

Let `D` be a locally compact, Hausdorff, second countable group, with modular character `δ`
(`μ(E g⁻¹) = δ(g) μ(E)` for a left Haar measure `μ`), so that `δ · μ` is a right Haar measure.

* `isWeilMeasure_comap_of_isSES`: for a short exact sequence `1 → K → D →ᵖ G → 1` and a closed
  subgroup `S ≤ G`, `G` and `S` unimodular, the Weil measure on `p⁻¹(S)\D` for a right Haar measure
  of `D` is, up to a positive constant, the image of the Weil measure on `S\G`.
* `IsWeilMeasure.integrable_fibre_and_integral_eq`: the Weil formula for an integrable function.
* `integral_mul_coefficient_eq`: **the unfolding identity.**  For a closed unimodular `S ≤ D` with
  `δ|_S = 1`, a unitary character `ζ` of `S` and functions `W`, `W'` with `W(s x) = ζ̄(s) W(x)`,
  `∫_D φ(y) (∫_{S\D} W(q) W̄'(q y) dq) δ(y)^{1/2} dy` is
  `∫_{S\D} ∫_{S\D} W(q) W̄'(q') (∫_S φ(q⁻¹ s q') ζ(s) ds) δ(q)^{-1/2} δ(q')^{-1/2} dq' dq`,
  `dy` a left Haar measure (Thesis (9.3.15); R. Beuzart-Plessis, *A local trace formula for the
  Gan-Gross-Prasad conjecture for unitary groups*, Astérisque 418 (2020), §7.4).

No field occurs here: the statements hold in the non-archimedean, real and complex cases alike.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology ComplexConjugate ProbabilityTheory
open scoped ENNReal NNReal

namespace GSpinGGP

/-! ## 1. The Weil measure on the preimage of a subgroup -/

section Comap

/-- **Weil's formula for a short exact sequence**, any Haar measures on the three groups. -/
private theorem exists_integral_eq_mul_integral_pushforward {A B C : Type*}
    [Group A] [Group B] [Group C]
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

/-- A unimodular group: `∫ f(x⁻¹) dx = ∫ f(x) dx`. -/
private theorem integral_inv_eq_self_of_unimodular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (f : G → ℝ) :
    ∫ x, f x⁻¹ ∂μ = ∫ x, f x ∂μ := by
  rw [TauCeti.integral_inv_eq_integral_modularCharacter_smul_of_regular]
  simp [modularCharacter_eq_one_of_isMulRightInvariant μ]

/-- **The Weil measure on `p⁻¹(S)\D` from the one on `S\G`**: for a short exact sequence
`1 → K → D →ᵖ G → 1` and a closed subgroup `S` of `G`, `G`, `S` and `p⁻¹(S)` unimodular, the
image under `S\G ≃ p⁻¹(S)\D` of a Weil measure is, up to a constant in `(0, ∞)`, a Weil measure
for the right Haar measure `δ_D · μ_D` of `D`.  (Bourbaki, *Intégration*, Ch. VII, §2.)
Unified: no field occurs. -/
theorem isWeilMeasure_comap_of_isSES {K D G : Type*} [Group K] [Group D] [Group G]
    [TopologicalSpace K] [TopologicalSpace D] [TopologicalSpace G]
    [IsTopologicalGroup K] [IsTopologicalGroup D] [IsTopologicalGroup G]
    [LocallyCompactSpace D] [LocallyCompactSpace G]
    [T2Space D] [T2Space G] [SecondCountableTopology D] [SecondCountableTopology G]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace G] [BorelSpace G]
    {φ : K →* D} {p : D →* G} (H : TopologicalGroup.IsSES φ p)
    {S : Subgroup G} [MeasurableSpace ↥S] [BorelSpace ↥S]
    [MeasurableSpace ↥(S.comap p)] [BorelSpace ↥(S.comap p)] (hS : IsClosed (S : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (m : Measure (CosetSpace S.subtype)) (hm : IsWeilMeasure S.subtype μG μS m)
    (μD : Measure D) [μD.IsHaarMeasure]
    (μT : Measure ↥(S.comap p)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ IsWeilMeasure (S.comap p).subtype
      (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) μT
      (c • m.map (CosetSpace.quotHomeomorphOfSES H S).symm) := by
  have : LocallyCompactSpace K := H.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace ↥S := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology ↥(S.comap p) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥S := TopologicalSpace.Subtype.secondCountableTopology _
  have hT : IsClosed (S.comap p : Set D) := hS.preimage H.isOpenQuotientMap.continuous
  have : LocallyCompactSpace ↥(S.comap p) := hT.isClosedEmbedding_subtypeVal.locallyCompactSpace
  borelize K
  have HT := H.comap hS
  obtain ⟨c₀, h₀, hD⟩ := exists_integral_eq_mul_integral_pushforward H (haar : Measure K) μD μG
  obtain ⟨c₁, h₁, hT'⟩ := exists_integral_eq_mul_integral_pushforward HT (haar : Measure K) μT μS
  refine ⟨((c₀ / c₁ : ℝ≥0) : ℝ≥0∞), by simp [h₀, h₁], ENNReal.coe_ne_top, fun f hf hfc => ?_⟩
  -- `P (p x) = ∫_K f((x k)⁻¹) dk`
  let fi : CompactlySupportedContinuousMap D ℝ :=
    ⟨⟨fun y => f y⁻¹, hf.comp continuous_inv⟩, hfc.comp_homeomorph (Homeomorph.inv D)⟩
  set P := H.pushforward (haar : Measure K) fi
  have hP : ∀ x : D, P (p x) = ∫ k, f (x * φ k)⁻¹ ∂haar := fun x =>
    TopologicalGroup.IsSES.pushforward_apply_apply H _ fi x
  -- the fibre integrals over `S` and over `p⁻¹(S)`
  have hfib : ∀ y : D, ∫ t : ↥(S.comap p), f ((t : D) * y) ∂μT =
      c₁ * ∫ s : ↥S, P ((s : G) * p y)⁻¹ ∂μS := fun y => by
    let g : CompactlySupportedContinuousMap ↥(S.comap p) ℝ :=
      ⟨⟨fun t => f ((t : D)⁻¹ * y), by fun_prop⟩,
        hfc.comp_isClosedEmbedding (((Homeomorph.mulRight y).isClosedEmbedding.comp
          (Homeomorph.inv D).isClosedEmbedding).comp hT.isClosedEmbedding_subtypeVal)⟩
    have h1 := hT' g
    rw [← integral_inv_eq_self_of_unimodular μT fun t : ↥(S.comap p) => f ((t : D) * y),
      ← integral_inv_eq_self_of_unimodular μS fun s : ↥S => P ((s : G) * p y)⁻¹]
    refine h1.trans (congrArg _ (integral_congr_ae (.of_forall fun s => ?_)))
    obtain ⟨t, rfl⟩ := HT.isOpenQuotientMap.surjective s
    have h2 : ((((p.subgroupComap S t)⁻¹ : ↥S) : G) * p y)⁻¹ = p (y⁻¹ * t) := by
      rw [map_mul, map_inv, mul_inv_rev, Subgroup.coe_inv, inv_inv]; rfl
    dsimp only
    rw [h2, hP]
    refine (TopologicalGroup.IsSES.pushforward_apply_apply HT _ g t).trans ?_
    refine integral_congr_ae (.of_forall fun k => ?_)
    change f (((t : D) * φ k)⁻¹ * y) = f (y⁻¹ * t * φ k)⁻¹
    congr 1; group
  have hF : ∫ x, P x⁻¹ ∂μG = ∫ q, ∫ s : ↥S, P ((s : G) * CosetSpace.out S.subtype q)⁻¹ ∂μS ∂m :=
    hm (fun x => P x⁻¹) (P.continuous.comp continuous_inv)
      (P.hasCompactSupport.comp_homeomorph (Homeomorph.inv G))
  have hinv : ∫ y, f y ∂μD.inv = ∫ y, f y⁻¹ ∂μD :=
    (MeasurableEquiv.inv D).measurableEmbedding.integral_map f
  rw [← Measure.inv_eq_withDensity_modularCharacter_of_regular, hinv,
    integral_smul_measure,
    (CosetSpace.quotHomeomorphOfSES H S).symm.measurableEmbedding.integral_map]
  refine (hD fi).trans ?_
  rw [← integral_inv_eq_self_of_unimodular μG, hF, ENNReal.coe_toReal, NNReal.coe_div, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  -- `p` of the representative of the image of `q` is in the coset `q`
  set y := CosetSpace.out (S.comap p).subtype ((CosetSpace.quotHomeomorphOfSES H S).symm q)
  have hq : CosetSpace.mk S.subtype (p y) = q := by
    rw [← CosetSpace.quotHomeomorphOfSES_mk H, CosetSpace.mk_out, Homeomorph.apply_symm_apply]
  have h3 := integral_fibre_out_mk S.subtype μS (fun x => P x⁻¹) (p y)
  rw [hq] at h3
  dsimp only
  refine (congrArg _ h3).trans (Eq.trans ?_ (congrArg _ (hfib y)).symm)
  have : (c₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 h₁
  change _ * (∫ s : ↥S, P ((s : G) * p y)⁻¹ ∂μS) = _
  field_simp

end Comap

/-! ## 2. The Weil formula for integrable functions -/

section Integrable

variable {S Γ : Type*} [Group S] [Group Γ]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  {ι : S →* Γ} {ν : Measure Γ} {μ : Measure S} {m : Measure (CosetSpace ι)}

/-- **The Weil formula for an integrable function** `f` on `Γ`: `s ↦ f(ι(s) out q)` is integrable
for almost every `q`, its integral is an integrable function of `q`, and
`∫_Γ f dν = ∫_{ι(S)\Γ} ∫_S f(ι(s) out q) dμ(s) dm(q)`. -/
theorem IsWeilMeasure.integrable_fibre_and_integral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hemb : IsClosedEmbedding ι)
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulRightInvariant] (h : IsWeilMeasure ι ν μ m) {f : Γ → E} (hf : Integrable f ν) :
    (∀ᵐ q ∂m, Integrable (fun s => f (ι s * CosetSpace.out ι q)) μ) ∧
      Integrable (fun q => ∫ s, f (ι s * CosetSpace.out ι q) ∂μ) m ∧
      ∫ g, f g ∂ν = ∫ q, ∫ s, f (ι s * CosetSpace.out ι q) ∂μ ∂m := by
  have : IsTopologicalGroup S := hemb.isInducing.isTopologicalGroup ι
  have : SecondCountableTopology S := hemb.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace S := hemb.locallyCompactSpace
  have hmul : ∀ q, Measurable fun s => ι s * CosetSpace.out ι q := fun q =>
    (hemb.continuous.mul continuous_const).measurable
  -- the fibre measures form a kernel `κ`, and `ν = κ ∘ₘ m`
  have hap : ∀ E, MeasurableSet E → ∀ q, (μ.map fun s => ι s * CosetSpace.out ι q) E =
      ∫⁻ s, E.indicator 1 (ι s * CosetSpace.out ι q) ∂μ := fun E hE q => by
    rw [← lintegral_map (measurable_one.indicator hE) (hmul q), lintegral_indicator_one hE]
  let κ : Kernel (CosetSpace ι) Γ := ⟨fun q => μ.map fun s => ι s * CosetSpace.out ι q,
    Measure.measurable_of_measurable_coe _ fun E hE => by
      simp_rw [hap E hE]
      exact measurable_lintegral_fibre hemb (measurable_one.indicator hE)⟩
  have hν : ν = κ ∘ₘ m := by
    ext E hE
    rw [Measure.bind_apply hE κ.aemeasurable, ← lintegral_indicator_one hE,
      h.lintegral_eq_of_measurable hemb (measurable_one.indicator hE)]
    exact lintegral_congr fun q => (hap E hE q).symm
  rw [hν, Measure.comp_eq_comp_const_apply] at hf ⊢
  have hae : ∀ᵐ q ∂m, Integrable f (κ q) := by simpa using hf.ae_of_comp
  have hfib : (fun q => ∫ x, f x ∂κ q) =ᵐ[m] fun q => ∫ s, f (ι s * CosetSpace.out ι q) ∂μ :=
    hae.mono fun q hq => integral_map (hmul q).aemeasurable hq.1
  refine ⟨hae.mono fun q hq => hq.comp_measurable (hmul q), ?_, ?_⟩
  · have := hf.integral_comp
    rw [Kernel.const_apply] at this
    exact this.congr hfib
  · rw [Kernel.integral_comp hf, Kernel.const_apply]
    exact integral_congr_ae hfib

end Integrable

/-! ## 3. The unfolding identity -/

section Unfolding

variable {D : Type*} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [LocallyCompactSpace D] [T2Space D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D]

private theorem isOpenPos_and_isFinite_withDensity_modularCharacter (μD : Measure D)
    [μD.IsHaarMeasure] :
    (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)).IsOpenPosMeasure ∧
      IsFiniteMeasureOnCompacts (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) := by
  rw [← Measure.inv_eq_withDensity_modularCharacter_of_regular]
  exact ⟨(Homeomorph.inv D).continuous.isOpenPosMeasure_map (Homeomorph.inv D).surjective,
    IsFiniteMeasureOnCompacts.map μD (Homeomorph.inv D)⟩

/-- **The unfolding identity** (Thesis (9.3.15), Beuzart-Plessis §7.4): see the module docstring.
`hfin` is the absolute convergence of the right side; `CosetSpace.out` is a choice of
representatives, on which the integrands do not depend.  Unified: no field occurs. -/
theorem integral_mul_coefficient_eq {S : Subgroup D} [MeasurableSpace ↥S] [BorelSpace ↥S]
    (hS : IsClosed (S : Set D))
    (μD : Measure D) [μD.IsHaarMeasure]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (hδ : ∀ s : ↥S, modularCharacter (s : D) = 1)
    {m : Measure (CosetSpace S.subtype)} [SFinite m]
    (hm : IsWeilMeasure S.subtype (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) μS m)
    (ζ : ↥S →* Circle) {W W' φ : D → ℂ}
    (hW : ∀ (s : ↥S) x, W (s * x) = conj (ζ s : ℂ) * W x)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x)
    (hWm : Measurable W) (hWm' : Measurable W') (hφ : Measurable φ)
    (hfin : ∫⁻ q, ∫⁻ q', ‖W (CosetSpace.out S.subtype q)‖ₑ * ‖W' (CosetSpace.out S.subtype q')‖ₑ *
      (∫⁻ s : ↥S, ‖φ ((CosetSpace.out S.subtype q)⁻¹ * s * CosetSpace.out S.subtype q')‖ₑ ∂μS) *
      ENNReal.ofReal ((modularCharacter (CosetSpace.out S.subtype q) : ℝ) ^ (-(1 / 2) : ℝ) *
        (modularCharacter (CosetSpace.out S.subtype q') : ℝ) ^ (-(1 / 2) : ℝ)) ∂m ∂m < ∞) :
    ∫ y, φ y * (∫ q, W (CosetSpace.out S.subtype q) *
        conj (W' (CosetSpace.out S.subtype q * y)) ∂m) *
        (((modularCharacter y : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ∂μD =
      ∫ q, ∫ q', W (CosetSpace.out S.subtype q) * conj (W' (CosetSpace.out S.subtype q')) *
        (∫ s : ↥S, φ ((CosetSpace.out S.subtype q)⁻¹ * s * CosetSpace.out S.subtype q') *
          (ζ s : ℂ) ∂μS) *
        (((modularCharacter (CosetSpace.out S.subtype q) : ℝ) ^ (-(1 / 2) : ℝ) *
          (modularCharacter (CosetSpace.out S.subtype q') : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
          ∂m ∂m := by
  obtain ⟨_, _⟩ := isOpenPos_and_isFinite_withDensity_modularCharacter μD
  have hemb : IsClosedEmbedding S.subtype := hS.isClosedEmbedding_subtypeVal
  have : IsClosed (S.subtype.range : Set D) := by rwa [S.range_subtype]
  have hδm : Measurable fun y : D => modularCharacter y :=
    TauCeti.continuous_modularCharacter.measurable
  -- the square root `c` of `δ`
  set c : D → ℝ := fun y => (modularCharacter y : ℝ) ^ (1 / 2 : ℝ) with hc
  have hδ0 : ∀ y : D, 0 < (modularCharacter y : ℝ) := fun y =>
    NNReal.coe_pos.2 (modularCharacterFun_pos y)
  have hc0 : ∀ y, 0 < c y := fun y => Real.rpow_pos_of_pos (hδ0 y) _
  have hcn : ∀ y : D, (modularCharacter y : ℝ) ^ (-(1 / 2) : ℝ) = (c y)⁻¹ := fun y =>
    Real.rpow_neg (hδ0 y).le _
  have hcc : ∀ y, c y * c y = modularCharacter y := fun y => by
    rw [hc, ← Real.rpow_add (hδ0 y)]; norm_num
  have hcmul : ∀ x y, c (x * y) = c x * c y := fun x y => by
    simp only [hc, map_mul, NNReal.coe_mul]; exact Real.mul_rpow (hδ0 x).le (hδ0 y).le
  have hcS : ∀ (s : ↥S) x, c (s * x) = c x := fun s x => by
    rw [hcmul]; simp [hc, hδ s]
  have hcinv : ∀ x, c x⁻¹ = (c x)⁻¹ := fun x => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hcmul, inv_mul_cancel]; simp [hc]
  have hcm : Measurable c := hδm.coe_nnreal_real.pow_const _
  have hζ : ∀ s : ↥S, (ζ s : ℂ) * conj (ζ s : ℂ) = 1 := fun s => by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  simp only [hcn] at hfin ⊢
  -- the integrand `Ψ` on `D × D`, and its form `θ` after `y ↦ x⁻¹ y`
  let Ψ : D → D → ℂ := fun x y => W x * conj (W' (x * y)) * φ y * (c y : ℂ)
  let θ : D → D → ℂ := fun x y => W x * conj (W' y) * φ (x⁻¹ * y) * (((c x)⁻¹ * (c y)⁻¹ : ℝ) : ℂ)
  have hΨinv : ∀ (s : ↥S) x y, Ψ (s * x) y = Ψ x y := fun s x y => by
    simp only [Ψ, hW, mul_assoc (s : D), hW', map_mul, Complex.conj_conj]
    linear_combination (W x * conj (W' (x * y)) * φ y * (c y : ℂ)) * hζ s
  have hΨθ : ∀ x y, Ψ x (x⁻¹ * y) = (modularCharacter y : ℝ≥0) • θ x y := fun x y => by
    have h1 : (c y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc0 y).ne'
    rw [NNReal.smul_def, ← hcc, Complex.real_smul]
    simp only [Ψ, θ, mul_inv_cancel_left, hcmul, hcinv]
    push_cast
    field_simp
  have hθm : ∀ x, Measurable (θ x) := fun x => by
    have h1 : Measurable fun y => conj (W' y) := Complex.continuous_conj.measurable.comp hWm'
    exact ((h1.const_mul _).mul (hφ.comp (measurable_const_mul _))).mul
      (Complex.measurable_ofReal.comp (hcm.inv.const_mul _))
  have hθS : ∀ x (s : ↥S) x', θ x (s * x') = W x * conj (W' x') * (φ (x⁻¹ * s * x') * (ζ s : ℂ)) *
      (((c x)⁻¹ * (c x')⁻¹ : ℝ) : ℂ) := fun x s x' => by
    simp only [θ, hW', hcS, map_mul, Complex.conj_conj, mul_assoc]; ring
  -- joint measurability on `D × S\D`
  have hGm : Measurable fun z : D × CosetSpace S.subtype =>
      Ψ (CosetSpace.out S.subtype z.2) z.1 := by
    refine (measurable_iff_comp_prodMap_of_surjective (f := (id : D → D)) measurable_id
      Function.surjective_id (CosetSpace.measurable_mk S.subtype)
      fun q => ⟨CosetSpace.out S.subtype q, CosetSpace.mk_out S.subtype q⟩).2 ?_
    have he : (fun z : D × CosetSpace S.subtype => Ψ (CosetSpace.out S.subtype z.2) z.1) ∘
        Prod.map id (CosetSpace.mk S.subtype) = fun z => Ψ z.2 z.1 := funext fun z =>
      CosetSpace.apply_out_mk S.subtype (Φ := fun x => Ψ x z.1) (fun s x => hΨinv s x z.1) z.2
    rw [he]
    have h1 : Measurable fun z : D × D => conj (W' (z.2 * z.1)) :=
      Complex.continuous_conj.measurable.comp (hWm'.comp (measurable_snd.mul measurable_fst))
    exact (((hWm.comp measurable_snd).mul h1).mul (hφ.comp measurable_fst)).mul
      (Complex.measurable_ofReal.comp (hcm.comp measurable_fst))
  -- absolute convergence of the left side
  have hG : Integrable (fun z : D × CosetSpace S.subtype =>
      Ψ (CosetSpace.out S.subtype z.2) z.1) (μD.prod m) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hGm.eNorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun q => ?_) hfin
    dsimp only
    set x := CosetSpace.out S.subtype q
    calc ∫⁻ y, ‖Ψ x y‖ₑ ∂μD = ∫⁻ y, ‖Ψ x (x⁻¹ * y)‖ₑ ∂μD :=
          (lintegral_mul_left_eq_self (fun y => ‖Ψ x y‖ₑ) x⁻¹).symm
      _ = ∫⁻ y, ‖θ x y‖ₑ ∂(μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hδm.coe_nnreal_ennreal (hθm x).eNorm]
          refine lintegral_congr fun y => ?_
          rw [hΨθ, NNReal.smul_def, Complex.real_smul, eNorm_mul]; simp [eNorm_eq_nnNorm]
      _ = _ := by
          rw [hm.lintegral_eq_of_measurable hemb (hθm x).eNorm]
          refine lintegral_congr fun q' => ?_
          rw [← lintegral_const_mul' _ _ (by finiteness),
            ← lintegral_mul_const' _ _ (by finiteness)]
          refine lintegral_congr fun s => ?_
          have hz : ‖(ζ s : ℂ)‖ₑ = 1 := by simp [eNorm_eq_nnNorm]
          have hr : 0 ≤ (c x)⁻¹ * (c (CosetSpace.out S.subtype q'))⁻¹ :=
            mul_nonneg (inv_nonneg.2 (hc0 _).le) (inv_nonneg.2 (hc0 _).le)
          rw [Subgroup.coe_subtype, hθS]
          simp only [eNorm_mul, hz, mul_one, RCLike.eNorm_conj]
          congr 1
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  -- Fubini, the substitution, and Weil's formula
  calc _ = ∫ y, ∫ q, Ψ (CosetSpace.out S.subtype q) y ∂m ∂μD := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [mul_comm (φ y), mul_assoc, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun q => by simp only [Ψ, mul_assoc]; rfl)
    _ = ∫ q, ∫ y, Ψ (CosetSpace.out S.subtype q) y ∂μD ∂m := integral_integral_swap hG
    _ = _ := by
        refine integral_congr_ae (hG.prod_left_ae.mono fun q hq => ?_)
        dsimp only at hq ⊢
        set x := CosetSpace.out S.subtype q
        have hθi : Integrable (θ x) (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) := by
          rw [integrable_withDensity_iff_integrable_smul hδm]
          exact (hq.comp_mul_left x⁻¹).congr (.of_forall (hΨθ x))
        rw [← integral_mul_left_eq_self (fun y => Ψ x y) x⁻¹]
        simp_rw [hΨθ]
        rw [← integral_withDensity_eq_integral_smul hδm,
          (hm.integrable_fibre_and_integral_eq hemb hθi).2.2]
        refine integral_congr_ae (.of_forall fun q' => ?_)
        dsimp only
        rw [← integral_const_mul, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun s => hθS x s _)

end Unfolding

end GSpinGGP
