/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.BindIntegral
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.WeilMeasureSES
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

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
* `integral_mul_coefficient_eq_of_transport`: the same with the integrals over `S\D` transported to
  a space `Q → D`.

No field occurs here: the statements hold in the non-archimedean, real and complex cases alike.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology ComplexConjugate ProbabilityTheory
open scoped ENNReal NNReal

namespace GSpinGGP

/-- `z̄ z = 1` on the unit circle. -/
theorem _root_.Circle.coe_conj_mul_self (z : Circle) : conj (z : ℂ) * z = 1 := by
  simp [← Circle.coe_inv_eq_conj]

/-! ## 1. The Weil measure on the preimage of a subgroup -/

section Comap

/-- **The Weil measure on `p⁻¹(S)\D` from the one on `S\G`**: for a short exact sequence
`1 → K → D →ᵖ G → 1` and a closed subgroup `S` of `G`, `G`, `S` and `p⁻¹(S)` unimodular, the
image under `S\G ≃ p⁻¹(S)\D` of a Weil measure is, up to a constant in `(0, ∞)`, a Weil measure
for the right Haar measure `δ_D · μ_D` of `D`.  (Bourbaki, *Intégration*, Ch. VII, §2.)
That `δ_D = 1` on `p⁻¹(S)`, which the existence of an invariant measure on `p⁻¹(S)\D` requires, is a
consequence of the unimodularity of `G`, `S` and `p⁻¹(S)` and is not a hypothesis.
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
  have := isInvInvariant_of_isMulRightInvariant μG
  have := isInvInvariant_of_isMulRightInvariant μS
  have := isInvInvariant_of_isMulRightInvariant μT
  have HT := H.comap hS
  obtain ⟨c₀, h₀, hD⟩ := H.exists_integral_eq_mul_integral_pushforward (haar : Measure K) μD μG
  obtain ⟨c₁, h₁, hT'⟩ := HT.exists_integral_eq_mul_integral_pushforward (haar : Measure K) μT μS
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
    rw [← integral_inv_eq_self (fun t : ↥(S.comap p) => f ((t : D) * y)) μT,
      ← integral_inv_eq_self (fun s : ↥S => P ((s : G) * p y)⁻¹) μS]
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
  rw [← integral_inv_eq_self _ μG, hF, ENNReal.coe_toReal, NNReal.coe_div, smul_eq_mul,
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
  have hap : ∀ E, MeasurableSet E → ∀ q, (μ.map fun s => ι s * CosetSpace.out ι q) E =
      ∫⁻ s, E.indicator 1 (ι s * CosetSpace.out ι q) ∂μ := fun E hE q => by
    rw [← lintegral_map (measurable_one.indicator hE) (hmul q), lintegral_indicator_one hE]
  have hκ : Measurable fun q => μ.map fun s => ι s * CosetSpace.out ι q :=
    Measure.measurable_of_measurable_coe _ fun E hE => by
      simp_rw [hap E hE]
      exact measurable_lintegral_fibre hemb (measurable_one.indicator hE)
  refine integral_of_eq_bind_map hmul hκ (Measure.ext fun E hE => ?_) hf
  rw [Measure.bind_apply hE hκ.aemeasurable, ← lintegral_indicator_one hE,
    h.lintegral_eq_of_measurable hemb (measurable_one.indicator hE)]
  exact lintegral_congr fun q => (hap E hE q).symm

end Integrable

/-! ## 3. The unfolding identity -/

section Unfolding

variable {D : Type*} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [LocallyCompactSpace D] [T2Space D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D]

/-- The square root `δ^{1/2}` of the modular character. -/
private def sqrtMod : D →* ℝ where
  toFun y := (modularCharacter y : ℝ) ^ (1 / 2 : ℝ)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, NNReal.coe_mul]
    exact Real.mul_rpow (modularCharacter x).2 (modularCharacter y).2

private theorem sqrtMod_pos (y : D) : 0 < sqrtMod y :=
  Real.rpow_pos_of_pos (NNReal.coe_pos.2 (modularCharacterFun_pos y)) _

private theorem rpow_neg_half_modularCharacter (y : D) :
    (modularCharacter y : ℝ) ^ (-(1 / 2) : ℝ) = (sqrtMod y)⁻¹ :=
  Real.rpow_neg (modularCharacter y).2 _

private theorem sqrtMod_mul_self (y : D) : sqrtMod y * sqrtMod y = modularCharacter y := by
  change (modularCharacter y : ℝ) ^ (1 / 2 : ℝ) * (modularCharacter y : ℝ) ^ (1 / 2 : ℝ) = _
  have h : 0 < (modularCharacter y : ℝ) := NNReal.coe_pos.2 (modularCharacterFun_pos y)
  rw [← Real.rpow_add h]; norm_num

private theorem sqrtMod_inv (x : D) : sqrtMod x⁻¹ = (sqrtMod x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])

private theorem measurable_sqrtMod : Measurable (sqrtMod : D → ℝ) :=
  TauCeti.continuous_modularCharacter.measurable.coe_nnreal_real.pow_const _

/-- The integrand `W(x) W̄'(x y) φ(y) δ(y)^{1/2}` of the left side of the unfolding identity. -/
private def unfoldL (W W' φ : D → ℂ) (x y : D) : ℂ :=
  W x * conj (W' (x * y)) * φ y * (sqrtMod y : ℂ)

/-- The integrand `W(x) W̄'(y) φ(x⁻¹ y) δ(x)^{-1/2} δ(y)^{-1/2}` after the substitution
`y ↦ x⁻¹ y`. -/
private def unfoldR (W W' φ : D → ℂ) (x y : D) : ℂ :=
  W x * conj (W' y) * φ (x⁻¹ * y) * (((sqrtMod x)⁻¹ * (sqrtMod y)⁻¹ : ℝ) : ℂ)

/-- The substitution `y ↦ x⁻¹ y`. -/
private theorem unfoldL_inv_mul (W W' φ : D → ℂ) (x y : D) :
    unfoldL W W' φ x (x⁻¹ * y) = (modularCharacter y : ℝ≥0) • unfoldR W W' φ x y := by
  have h1 : (sqrtMod y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrtMod_pos y).ne'
  rw [NNReal.smul_def, ← sqrtMod_mul_self, Complex.real_smul]
  simp only [unfoldL, unfoldR, mul_inv_cancel_left, map_mul, sqrtMod_inv]
  push_cast
  field_simp

private theorem measurable_unfoldR {W' φ : D → ℂ} (W : D → ℂ) (hWm' : Measurable W')
    (hφ : Measurable φ) (x : D) : Measurable (unfoldR W W' φ x) := by
  have h1 : Measurable fun y => conj (W' y) := Complex.continuous_conj.measurable.comp hWm'
  exact ((h1.const_mul _).mul (hφ.comp (measurable_const_mul _))).mul
    (Complex.measurable_ofReal.comp (measurable_sqrtMod.inv.const_mul _))

section Subgroup

variable {S : Subgroup D} (ζ : ↥S →* Circle) {W W' φ : D → ℂ}

/-- The integrand of the left side is a function of the coset of `x`. -/
private theorem unfoldL_smul (hW : ∀ (s : ↥S) x, W (s * x) = conj (ζ s : ℂ) * W x)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x) (s : ↥S) (x y : D) :
    unfoldL W W' φ (s * x) y = unfoldL W W' φ x y := by
  have hζ := Circle.coe_conj_mul_self (ζ s)
  simp only [unfoldL, hW, mul_assoc (s : D), hW', map_mul, Complex.conj_conj]
  linear_combination (W x * conj (W' (x * y)) * φ y * (sqrtMod y : ℂ)) * hζ

/-- The integrand after the substitution, on the coset `S x'`. -/
private theorem unfoldR_smul (hδ : ∀ s : ↥S, modularCharacter (s : D) = 1)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x) (x : D) (s : ↥S) (x' : D) :
    unfoldR W W' φ x (s * x') = W x * conj (W' x') * (φ (x⁻¹ * s * x') * (ζ s : ℂ)) *
      (((sqrtMod x)⁻¹ * (sqrtMod x')⁻¹ : ℝ) : ℂ) := by
  have hs : sqrtMod (s : D) = 1 := by simp [sqrtMod, hδ s]
  simp only [unfoldR, hW', map_mul, hs, one_mul, Complex.conj_conj, mul_assoc]; ring

/-- Joint measurability on `D × S\D` of the integrand of the left side. -/
private theorem measurable_unfoldL_out (hS : IsClosed (S : Set D))
    (hW : ∀ (s : ↥S) x, W (s * x) = conj (ζ s : ℂ) * W x)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x)
    (hWm : Measurable W) (hWm' : Measurable W') (hφ : Measurable φ) :
    Measurable fun z : D × CosetSpace S.subtype =>
      unfoldL W W' φ (CosetSpace.out S.subtype z.2) z.1 := by
  have : IsClosed (S.subtype.range : Set D) := by rwa [S.range_subtype]
  refine (measurable_iff_comp_prodMap_of_surjective (f := (id : D → D)) measurable_id
    Function.surjective_id (CosetSpace.measurable_mk S.subtype)
    fun q => ⟨CosetSpace.out S.subtype q, CosetSpace.mk_out S.subtype q⟩).2 ?_
  have he : (fun z : D × CosetSpace S.subtype =>
      unfoldL W W' φ (CosetSpace.out S.subtype z.2) z.1) ∘
      Prod.map id (CosetSpace.mk S.subtype) = fun z => unfoldL W W' φ z.2 z.1 := funext fun z =>
    CosetSpace.apply_out_mk S.subtype (Φ := fun x => unfoldL W W' φ x z.1)
      (fun s x => unfoldL_smul ζ hW hW' s x z.1) z.2
  rw [he]
  have h1 : Measurable fun z : D × D => conj (W' (z.2 * z.1)) :=
    Complex.continuous_conj.measurable.comp (hWm'.comp (measurable_snd.mul measurable_fst))
  exact (((hWm.comp measurable_snd).mul h1).mul (hφ.comp measurable_fst)).mul
    (Complex.measurable_ofReal.comp (measurable_sqrtMod.comp measurable_fst))

/-- The integral over `y` of the absolute value of the integrand of the left side. -/
private theorem lintegral_enorm_unfoldL [MeasurableSpace ↥S] [BorelSpace ↥S]
    (hS : IsClosed (S : Set D)) (μD : Measure D) [μD.IsHaarMeasure]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (hδ : ∀ s : ↥S, modularCharacter (s : D) = 1) {m : Measure (CosetSpace S.subtype)}
    (hm : IsWeilMeasure S.subtype (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) μS m)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x)
    (hWm' : Measurable W') (hφ : Measurable φ) (x : D) :
    ∫⁻ y, ‖unfoldL W W' φ x y‖ₑ ∂μD =
      ∫⁻ q', ‖W x‖ₑ * ‖W' (CosetSpace.out S.subtype q')‖ₑ *
        (∫⁻ s : ↥S, ‖φ (x⁻¹ * s * CosetSpace.out S.subtype q')‖ₑ ∂μS) *
        ENNReal.ofReal ((sqrtMod x)⁻¹ * (sqrtMod (CosetSpace.out S.subtype q'))⁻¹) ∂m := by
  have hemb : IsClosedEmbedding S.subtype := hS.isClosedEmbedding_subtypeVal
  have hδm : Measurable fun y : D => modularCharacter y :=
    TauCeti.continuous_modularCharacter.measurable
  have hθm := (measurable_unfoldR W hWm' hφ x).eNorm
  calc ∫⁻ y, ‖unfoldL W W' φ x y‖ₑ ∂μD = ∫⁻ y, ‖unfoldL W W' φ x (x⁻¹ * y)‖ₑ ∂μD :=
        (lintegral_mul_left_eq_self (fun y => ‖unfoldL W W' φ x y‖ₑ) x⁻¹).symm
    _ = ∫⁻ y, ‖unfoldR W W' φ x y‖ₑ ∂(μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hδm.coe_nnreal_ennreal hθm]
        refine lintegral_congr fun y => ?_
        rw [unfoldL_inv_mul, NNReal.smul_def, Complex.real_smul, eNorm_mul]
        simp [eNorm_eq_nnNorm]
    _ = _ := by
        rw [← Measure.inv_eq_withDensity_modularCharacter_of_regular] at hm ⊢
        rw [hm.lintegral_eq_of_measurable hemb hθm]
        refine lintegral_congr fun q' => ?_
        rw [← lintegral_const_mul' _ _ (by finiteness),
          ← lintegral_mul_const' _ _ (by finiteness)]
        refine lintegral_congr fun s => ?_
        have hz : ‖(ζ s : ℂ)‖ₑ = 1 := by simp [eNorm_eq_nnNorm]
        have hr : 0 ≤ (sqrtMod x)⁻¹ * (sqrtMod (CosetSpace.out S.subtype q'))⁻¹ :=
          mul_nonneg (inv_nonneg.2 (sqrtMod_pos _).le) (inv_nonneg.2 (sqrtMod_pos _).le)
        rw [Subgroup.coe_subtype, unfoldR_smul ζ hδ hW']
        simp only [eNorm_mul, hz, mul_one, RCLike.eNorm_conj]
        congr 1
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The integral over `y` of the integrand of the left side: the substitution `y ↦ x⁻¹ y` and
Weil's formula. -/
private theorem integral_unfoldL [MeasurableSpace ↥S] [BorelSpace ↥S]
    (hS : IsClosed (S : Set D)) (μD : Measure D) [μD.IsHaarMeasure]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (hδ : ∀ s : ↥S, modularCharacter (s : D) = 1) {m : Measure (CosetSpace S.subtype)}
    (hm : IsWeilMeasure S.subtype (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) μS m)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x) {x : D}
    (hx : Integrable (unfoldL W W' φ x) μD) :
    ∫ y, unfoldL W W' φ x y ∂μD =
      ∫ q', W x * conj (W' (CosetSpace.out S.subtype q')) *
        (∫ s : ↥S, φ (x⁻¹ * s * CosetSpace.out S.subtype q') * (ζ s : ℂ) ∂μS) *
        (((sqrtMod x)⁻¹ * (sqrtMod (CosetSpace.out S.subtype q'))⁻¹ : ℝ) : ℂ) ∂m := by
  have hemb : IsClosedEmbedding S.subtype := hS.isClosedEmbedding_subtypeVal
  have hδm : Measurable fun y : D => modularCharacter y :=
    TauCeti.continuous_modularCharacter.measurable
  have hθi : Integrable (unfoldR W W' φ x)
      (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) := by
    rw [integrable_withDensity_iff_integrable_smul hδm]
    exact (hx.comp_mul_left x⁻¹).congr (.of_forall (unfoldL_inv_mul W W' φ x))
  rw [← integral_mul_left_eq_self (fun y => unfoldL W W' φ x y) x⁻¹]
  simp_rw [unfoldL_inv_mul]
  rw [← integral_withDensity_eq_integral_smul hδm]
  rw [← Measure.inv_eq_withDensity_modularCharacter_of_regular] at hm hθi ⊢
  rw [(hm.integrable_fibre_and_integral_eq hemb hθi).2.2]
  refine integral_congr_ae (.of_forall fun q' => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun s => unfoldR_smul ζ hδ hW' x s _)

end Subgroup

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
  simp only [rpow_neg_half_modularCharacter] at hfin ⊢
  -- absolute convergence of the left side
  have hGm := measurable_unfoldL_out ζ hS hW hW' hWm hWm' hφ
  have hG : Integrable (fun z : D × CosetSpace S.subtype =>
      unfoldL W W' φ (CosetSpace.out S.subtype z.2) z.1) (μD.prod m) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hGm.eNorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun q => ?_) hfin
    dsimp only
    exact lintegral_enorm_unfoldL ζ hS μD μS hδ hm hW' hWm' hφ _
  -- Fubini, the substitution, and Weil's formula
  calc _ = ∫ y, ∫ q, unfoldL W W' φ (CosetSpace.out S.subtype q) y ∂m ∂μD := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [mul_comm (φ y), mul_assoc, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun q => by simp only [unfoldL, mul_assoc]; rfl)
    _ = ∫ q, ∫ y, unfoldL W W' φ (CosetSpace.out S.subtype q) y ∂μD ∂m :=
        integral_integral_swap hG
    _ = _ := by
        refine integral_congr_ae (hG.prod_left_ae.mono fun q hq => ?_)
        dsimp only at hq ⊢
        exact integral_unfoldL ζ hS μD μS hδ hm hW' hq

end Unfolding

/-! ## The unfolding identity on a space identified with `S\D` -/

section Twist

variable {D : Type*} [Group D] {S : Subgroup D} (ζ : ↥S →* Circle)

private theorem inv_coset_mul (s t : ↥S) (x x' : D) :
    ((s : D) * x)⁻¹ * t * x' = x⁻¹ * (s⁻¹ * t : ↥S) * x' := by
  rw [Subgroup.coe_mul, Subgroup.coe_inv]; group

private theorem mul_coset_mul (s t : ↥S) (x x' : D) :
    x⁻¹ * t * ((s : D) * x') = x⁻¹ * (t * s : ↥S) * x' := by
  rw [Subgroup.coe_mul]; group

variable [MeasurableSpace ↥S] [MeasurableMul ↥S] (μS : Measure ↥S)

/-- `∫_S φ(x⁻¹ s x') ζ(s) ds` is `ζ`-equivariant in `x`. -/
theorem integral_twist_mul_left [μS.IsMulLeftInvariant] (φ : D → ℂ) (s : ↥S) (x x' : D) :
    ∫ t : ↥S, φ (((s : D) * x)⁻¹ * t * x') * (ζ t : ℂ) ∂μS =
      ζ s * ∫ t : ↥S, φ (x⁻¹ * t * x') * (ζ t : ℂ) ∂μS := by
  rw [← integral_const_mul,
    ← integral_mul_left_eq_self (fun t : ↥S => (ζ s : ℂ) * (φ (x⁻¹ * t * x') * (ζ t : ℂ))) s⁻¹]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [inv_coset_mul]
  rw [show (ζ t : ℂ) = ζ s * ζ (s⁻¹ * t) by rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]]
  ring

/-- `∫_S φ(x⁻¹ s x') ζ(s) ds` is `conj ζ`-equivariant in `x'`. -/
theorem integral_twist_mul_right [μS.IsMulRightInvariant] (φ : D → ℂ) (s : ↥S) (x x' : D) :
    ∫ t : ↥S, φ (x⁻¹ * t * ((s : D) * x')) * (ζ t : ℂ) ∂μS =
      conj (ζ s : ℂ) * ∫ t : ↥S, φ (x⁻¹ * t * x') * (ζ t : ℂ) ∂μS := by
  rw [← integral_const_mul, ← integral_mul_right_eq_self
    (fun t : ↥S => conj (ζ s : ℂ) * (φ (x⁻¹ * t * x') * (ζ t : ℂ))) s]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [mul_coset_mul]
  rw [map_mul, Circle.coe_mul, show conj (ζ s : ℂ) * (φ (x⁻¹ * (t * s : ↥S) * x') * (ζ t * ζ s)) =
    conj (ζ s : ℂ) * ζ s * (φ (x⁻¹ * (t * s : ↥S) * x') * ζ t) by ring,
    Circle.coe_conj_mul_self, one_mul]

/-- A transport of `∫⁻` over `S\D`, applied in two variables. -/
private theorem lintegral_lintegral_transport [TopologicalSpace D]
    {ν : Measure (CosetSpace S.subtype)} {Q : Type*}
    [MeasurableSpace Q] {m : Measure Q} {c : ℝ≥0∞} (hc : c ≠ ∞) {l : Q → D}
    (hl : ∀ {K : D → ℝ≥0∞}, (∀ (s : ↥S) x, K (s * x) = K x) →
      ∫⁻ q, K (CosetSpace.out S.subtype q) ∂ν = c * ∫⁻ q, K (l q) ∂m)
    {K : D → D → ℝ≥0∞} (hK : ∀ (s : ↥S) x x', K (s * x) x' = K x x')
    (hK' : ∀ (s : ↥S) x x', K x (s * x') = K x x') :
    ∫⁻ q, ∫⁻ q', K (CosetSpace.out S.subtype q) (CosetSpace.out S.subtype q') ∂ν ∂ν =
      c * (c * ∫⁻ q, ∫⁻ q', K (l q) (l q') ∂m ∂m) := by
  simp only [fun x => hl (K := K x) (hK' · x)]
  rw [lintegral_const_mul' _ _ hc, hl (K := fun x => ∫⁻ q', K x (l q') ∂m) fun s x => by
    simp only [hK]]

/-- A transport of `∫` over `S\D`, applied in two variables. -/
private theorem integral_integral_transport [TopologicalSpace D]
    {ν : Measure (CosetSpace S.subtype)} {Q : Type*}
    [MeasurableSpace Q] {m : Measure Q} {c : ℂ} {l : Q → D}
    (hl : ∀ {K : D → ℂ}, (∀ (s : ↥S) x, K (s * x) = K x) →
      ∫ q, K (CosetSpace.out S.subtype q) ∂ν = c * ∫ q, K (l q) ∂m)
    {K : D → D → ℂ} (hK : ∀ (s : ↥S) x x', K (s * x) x' = K x x')
    (hK' : ∀ (s : ↥S) x x', K x (s * x') = K x x') :
    ∫ q, ∫ q', K (CosetSpace.out S.subtype q) (CosetSpace.out S.subtype q') ∂ν ∂ν =
      c * (c * ∫ q, ∫ q', K (l q) (l q') ∂m ∂m) := by
  simp only [fun x => hl (K := K x) (hK' · x)]
  rw [integral_const_mul, hl (K := fun x => ∫ q', K x (l q') ∂m) fun s x => by simp only [hK]]

/-- `integral_mul_coefficient_eq` with the integrals over `S\D` transported by `λ : Q → D` to a
space `Q` with a measure `m`. -/
theorem integral_mul_coefficient_eq_of_transport [TopologicalSpace D]
    [IsTopologicalGroup D] [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D]
    [BorelSpace D] [T2Space D] [BorelSpace ↥S] (hS : IsClosed (S : Set D)) (μD : Measure D)
    [μD.IsHaarMeasure] [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (hδ : ∀ s : ↥S, modularCharacter (s : D) = 1)
    {ν : Measure (CosetSpace S.subtype)} [SFinite ν]
    (hν : IsWeilMeasure S.subtype (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) μS ν)
    {Q : Type*} [MeasurableSpace Q] {m : Measure Q} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    {l : Q → D}
    (hl : ∀ {K : D → ℂ}, (∀ (s : ↥S) x, K (s * x) = K x) →
      ∫ q, K (CosetSpace.out S.subtype q) ∂ν = (c.toReal : ℂ) * ∫ q, K (l q) ∂m)
    (hl' : ∀ {K : D → ℝ≥0∞}, (∀ (s : ↥S) x, K (s * x) = K x) →
      ∫⁻ q, K (CosetSpace.out S.subtype q) ∂ν = c * ∫⁻ q, K (l q) ∂m)
    {W W' φ : D → ℂ} (hW : ∀ (s : ↥S) x, W (s * x) = conj (ζ s : ℂ) * W x)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x)
    (hWm : Measurable W) (hWm' : Measurable W') (hφ : Measurable φ)
    (hfin : ∫⁻ q, ∫⁻ q', ‖W (l q)‖ₑ * ‖W' (l q')‖ₑ *
      (∫⁻ s : ↥S, ‖φ ((l q)⁻¹ * s * l q')‖ₑ ∂μS) *
      ENNReal.ofReal ((modularCharacter (l q) : ℝ) ^ (-(1 / 2) : ℝ) *
        (modularCharacter (l q') : ℝ) ^ (-(1 / 2) : ℝ)) ∂m ∂m < ∞) :
    ∫ y, φ y * (∫ q, W (l q) * conj (W' (l q * y)) ∂m) *
        (((modularCharacter y : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ∂μD =
      c.toReal * ∫ q, ∫ q', W (l q) * conj (W' (l q')) *
        (∫ s : ↥S, φ ((l q)⁻¹ * s * l q') * (ζ s : ℂ) ∂μS) *
        (((modularCharacter (l q) : ℝ) ^ (-(1 / 2) : ℝ) *
          (modularCharacter (l q') : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) ∂m ∂m := by
  have hδ' : ∀ (s : ↥S) x, modularCharacter ((s : D) * x) = modularCharacter x := fun s x => by
    rw [map_mul, hδ, one_mul]
  have hWe : ∀ {W : D → ℂ}, (∀ (s : ↥S) x, W (s * x) = conj (ζ s : ℂ) * W x) →
      ∀ (s : ↥S) x, ‖W (s * x)‖ₑ = ‖W x‖ₑ := fun hW s x => by
    rw [← ofReal_norm, ← ofReal_norm, hW, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul]
  have hc' : (c.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hc0 hc).ne'
  -- absolute convergence over `(S\D)²`
  let L : D → D → ℝ≥0∞ := fun x x' => ‖W x‖ₑ * ‖W' x'‖ₑ *
    (∫⁻ s : ↥S, ‖φ (x⁻¹ * s * x')‖ₑ ∂μS) * ENNReal.ofReal
      ((modularCharacter x : ℝ) ^ (-(1 / 2) : ℝ) * (modularCharacter x' : ℝ) ^ (-(1 / 2) : ℝ))
  have hL : ∀ (s : ↥S) x x', L (s * x) x' = L x x' := fun s x x' => by
    simp only [L, hWe hW, hδ', inv_coset_mul]
    rw [lintegral_mul_left_eq_self (fun t : ↥S => ‖φ (x⁻¹ * t * x')‖ₑ)]
  have hL' : ∀ (s : ↥S) x x', L x (s * x') = L x x' := fun s x x' => by
    simp only [L, hWe hW', hδ', mul_coset_mul]
    rw [lintegral_mul_right_eq_self (fun t : ↥S => ‖φ (x⁻¹ * t * x')‖ₑ)]
  have hfin' : ∫⁻ q, ∫⁻ q', L (CosetSpace.out S.subtype q) (CosetSpace.out S.subtype q') ∂ν ∂ν
      < ∞ := by
    rw [lintegral_lintegral_transport hc hl' hL hL']
    exact ENNReal.mul_lt_top hc.lt_top (ENNReal.mul_lt_top hc.lt_top hfin)
  have key := integral_mul_coefficient_eq hS μD μS hδ hν ζ hW hW' hWm hWm' hφ hfin'
  -- the right-hand side
  let R : D → D → ℂ := fun x x' => W x * conj (W' x') *
    (∫ s : ↥S, φ (x⁻¹ * s * x') * (ζ s : ℂ) ∂μS) * (((modularCharacter x : ℝ) ^ (-(1 / 2) : ℝ) *
      (modularCharacter x' : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
  have hR : ∀ (s : ↥S) x x', R (s * x) x' = R x x' := fun s x x' => by
    simp only [R]
    rw [hW, integral_twist_mul_left, hδ']
    linear_combination R x x' * Circle.coe_conj_mul_self (ζ s)
  have hR' : ∀ (s : ↥S) x x', R x (s * x') = R x x' := fun s x x' => by
    simp only [R]
    rw [hW', integral_twist_mul_right, hδ', map_mul, Complex.conj_conj]
    linear_combination R x x' * Circle.coe_conj_mul_self (ζ s)
  have h1 := integral_integral_transport hl hR hR'
  -- the left-hand side
  have h2 : ∀ y, ∫ q, W (CosetSpace.out S.subtype q) * conj (W' (CosetSpace.out S.subtype q * y))
      ∂ν = c.toReal * ∫ q, W (l q) * conj (W' (l q * y)) ∂m := fun y =>
    hl (K := fun x => W x * conj (W' (x * y))) fun s x => by
      rw [mul_assoc, hW, hW', map_mul, Complex.conj_conj, mul_mul_mul_comm,
        Circle.coe_conj_mul_self, one_mul]
  simp only [h2] at key
  refine mul_left_cancel₀ hc' (Eq.trans ?_ (key.trans h1))
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)

end Twist

end GSpinGGP
