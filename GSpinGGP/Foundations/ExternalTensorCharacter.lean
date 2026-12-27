/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FixedTrace
import GSpinGGP.Foundations.WeilMeasureSES

/-!
# Character of a factor of an external tensor product

Let `p : G₁ × G₂ →* M` be a continuous open surjective homomorphism of locally compact, Hausdorff,
second countable topological groups whose kernel `Z = p.ker` is central in `G₁ × G₂`, and suppose
`G₁`, `G₂` have bases of compact open subgroups.  If `ρ`, `ρ₁`, `ρ₂` are admissible smooth
representations with `ρ ∘ p ≃ ρ₁ ⊠ ρ₂`, `θ` is a character function of `ρ`, and `f₂` is a test
function on `G₂` with `tr ρ₂(f₂) ≠ 0`, then

  `θ₁(g₁) = (tr ρ₂(f₂))⁻¹ ∫_{G₂} f₂(g₂) θ(p(g₁, g₂)) dg₂`

is a character function of `ρ₁` (`isCharacterOf_of_equiv_externalTensor`).  If moreover `θ` is
continuous on an open set `U_M` and `p(U₁ × tsupport f₂) ⊆ U_M`, then `θ₁` is continuous on `U₁`
(`continuousOn_characterFactor`).

Proof: Weil's quotient formula for the central short exact sequence `1 → Z → G₁ × G₂ → M → 1`
(`TopologicalGroup.IsSES.exists_integral_eq_integral_smul_haar`, upgraded to measurable
nonnegative functions via `IsWeilMeasure.lintegral_eq_of_measurable`) yields a fibre pushforward
`P(f₁ ⊗ f₂) ∈ testFunctions M` satisfying `∫_{G₁ × G₂} (f₁ ⊗ f₂) (θ ∘ p) = ∫_M P(f₁ ⊗ f₂) θ` and
`tr ρ(P(f₁ ⊗ f₂)) = tr ρ₁(f₁) tr ρ₂(f₂)`.

Used to construct the character function on the general linear part `L.glPart` of a Levi subgroup
from Harish-Chandra's character on `L.Mamb` (`TraceFormula/LeviGLPartRep.lean`), without adding a
separate Harish-Chandra axiom for `L.glPart`.
-/

noncomputable section

open MeasureTheory Topology Filter Representation
open scoped ENNReal Pointwise TensorProduct

namespace GSpinGGP

/-! ## 1. Central open quotient: measurable Weil formula and fibre pushforward -/

section CentralQuotientPushforward

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

/-- Left Haar measure on a commutative locally compact group is right-invariant. -/
private theorem isMulRightInvariant_of_comm {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [MeasurableSpace A] (μ : Measure A) [μ.IsMulLeftInvariant]
    (hcomm : ∀ a b : A, a * b = b * a) :
    μ.IsMulRightInvariant := ⟨fun b => by
  have e : (fun a : A => a * b) = fun a => b * a := funext fun a => hcomm a b
  rw [e]
  exact Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := μ) b⟩

omit [SecondCountableTopology M] in
/-- For a continuous open surjective homomorphism `p : G →* M` with central kernel `Z = p.ker`,
there exist a Haar measure `μZ` on `Z` and a finite positive constant `c` such that `μG` satisfies
the measurable Weil formula `∫⁻ x, g x dμG = ∫⁻ m, (c * ∫⁻ z, g (s m * z) dμZ) dμM` for every
section `s` of `p`. -/
theorem exists_lintegral_central_quotient {p : G →* M}
    (hp : IsOpenQuotientMap p) (hcent : ∀ z ∈ p.ker, ∀ x : G, z * x = x * z)
    (μG : Measure G) [μG.IsHaarMeasure] :
    ∃ (μZ : Measure ↥p.ker) (_ : μZ.IsHaarMeasure) (c : ℝ≥0∞), c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ (s : M → G), (∀ m, p (s m) = m) →
      ∀ (g : G → ℝ≥0∞), Measurable g →
        ∫⁻ x, g x ∂μG =
          ∫⁻ m, c * ∫⁻ z : ↥p.ker, g (s m * (z : G)) ∂μZ ∂(Measure.haar : Measure M) := by
  set Z : Subgroup G := p.ker
  have hZ : IsClosed (Z : Set G) := isClosed_eq hp.continuous continuous_const
  let : LocallyCompactSpace ↥Z := hZ.locallyCompactSpace
  have : T2Space ↥Z := inferInstance
  have : SecondCountableTopology ↥Z := TopologicalSpace.Subtype.secondCountableTopology _
  let μZ : Measure ↥Z := Measure.haar
  have : μZ.IsMulRightInvariant :=
    isMulRightInvariant_of_comm μZ fun a b => Subtype.ext (hcent a.val a.property b.val)
  have hSES : TopologicalGroup.IsSES Z.subtype p :=
    TopologicalGroup.IsSES.ofIsOpenQuotientMap hp Z hZ fun _ => Iff.rfl
  obtain ⟨c, hc0, hctop, hweil⟩ := hSES.exists_integral_eq_integral_smul_haar μZ μG
  have hrel : ∀ x y : G, p x = p y ↔ QuotientGroup.rightRel Z.subtype.range x y := fun x y => by
    rw [CosetSpace.rel_iff]
    constructor
    · intro h
      have hmem : y * x⁻¹ ∈ Z := by
        change p (y * x⁻¹) = 1
        rw [map_mul, map_inv, h, mul_inv_cancel]
      exact ⟨⟨y * x⁻¹, hmem⟩, by simp⟩
    · rintro ⟨z, rfl⟩
      rw [map_mul, Subgroup.coe_subtype, MonoidHom.mem_ker.mp z.property, one_mul]
  let e : CosetSpace Z.subtype ≃ₜ M :=
    CosetSpace.homeomorphOfIsOpenQuotientMap Z.subtype hp hrel
  have he_mk : ∀ x : G, e (CosetSpace.mk Z.subtype x) = p x := fun x =>
    CosetSpace.homeomorphOfIsOpenQuotientMap_mk Z.subtype hp hrel x
  have hp_out : ∀ m : M, p (CosetSpace.out Z.subtype (e.symm m)) = m := fun m => by
    rw [← he_mk, CosetSpace.mk_out, e.apply_symm_apply]
  have hm_weil : IsWeilMeasure Z.subtype μG μZ
      ((c • (Measure.haar : Measure M)).map e.symm) := by
    intro φ hφ hφc
    rw [hweil (fun m => CosetSpace.out Z.subtype (e.symm m)) hp_out φ hφ hφc,
      e.symm.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Subgroup.coe_subtype, hcent z.val z.property]
  refine ⟨μZ, inferInstance, c, hc0, hctop, fun s hs g hg => ?_⟩
  rw [hm_weil.lintegral_eq_of_measurable hZ.isClosedEmbedding_subtypeVal hg,
    lintegral_map (measurable_lintegral_fibre hZ.isClosedEmbedding_subtypeVal hg)
      e.symm.continuous.measurable,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' c _ hctop]
  refine lintegral_congr fun m => ?_
  congr 1
  have hmk : CosetSpace.mk Z.subtype (s m) = e.symm m := e.injective (by
    rw [he_mk, hs, e.apply_symm_apply])
  rw [← hmk, lintegral_fibre_out_mk]
  refine lintegral_congr fun z => ?_
  rw [Subgroup.coe_subtype, hcent z.val z.property]

omit [SecondCountableTopology M] in
/-- A central open quotient homomorphism is quasi-measure-preserving from `μG` to `Measure.haar`. -/
theorem quasiMeasurePreserving_of_central_quotient {p : G →* M}
    (hp : IsOpenQuotientMap p) (hcent : ∀ z ∈ p.ker, ∀ x : G, z * x = x * z)
    (μG : Measure G) [μG.IsHaarMeasure] :
    QuasiMeasurePreserving p μG (Measure.haar : Measure M) := by
  obtain ⟨μZ, _, c, -, -, hlin⟩ := exists_lintegral_central_quotient hp hcent μG
  let s : M → G := Function.surjInv hp.surjective
  have hs : ∀ m, p (s m) = m := Function.surjInv_eq hp.surjective
  refine ⟨hp.continuous.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_⟩
  rw [Measure.map_apply hp.continuous.measurable hE,
    ← lintegral_indicator_one (hp.continuous.measurable hE)]
  have hind : (p ⁻¹' E).indicator (1 : G → ℝ≥0∞) =
      fun x => E.indicator (1 : M → ℝ≥0∞) (p x) := by
    funext x; by_cases hx : p x ∈ E <;> simp [hx]
  have hmeas_ind : Measurable fun x : G => E.indicator (1 : M → ℝ≥0∞) (p x) :=
    (measurable_one.indicator hE).comp hp.continuous.measurable
  rw [hind, hlin s hs (fun x => E.indicator (1 : M → ℝ≥0∞) (p x)) hmeas_ind]
  refine (lintegral_eq_zero_iff' ?_).mpr ?_
  · have hmeas : Measurable fun m : M =>
        E.indicator (1 : M → ℝ≥0∞) m * (c * ∫⁻ _z : ↥p.ker, (1 : ℝ≥0∞) ∂μZ) :=
      (measurable_one.indicator hE).mul measurable_const
    refine hmeas.aemeasurable.congr (Filter.Eventually.of_forall fun m => ?_)
    have hval : ∀ z : ↥p.ker, E.indicator (1 : M → ℝ≥0∞) (p (s m * (z : G))) =
        E.indicator (1 : M → ℝ≥0∞) m := fun z => by
      rw [map_mul, MonoidHom.mem_ker.mp z.property, mul_one, hs]
    simp_rw [hval, lintegral_const, one_mul]
    by_cases hm : m ∈ E <;> simp [hm]
  · have hae : ∀ᵐ m ∂(Measure.haar : Measure M), m ∉ E := ae_iff.2 (by simpa using hE0)
    filter_upwards [hae] with m hm
    have hval : ∀ z : ↥p.ker, E.indicator (1 : M → ℝ≥0∞) (p (s m * (z : G))) = 0 := fun z => by
      rw [map_mul, MonoidHom.mem_ker.mp z.property, mul_one, hs, Set.indicator_of_notMem hm]
    simp_rw [hval, lintegral_zero, mul_zero]; rfl

/-- Pulling back a locally integrable function along a central open quotient preserves local
integrability. -/
theorem locallyIntegrable_comp_of_central_quotient {p : G →* M}
    (hp : IsOpenQuotientMap p) (hcent : ∀ z ∈ p.ker, ∀ x : G, z * x = x * z)
    (μG : Measure G) [μG.IsHaarMeasure]
    {θ : M → ℂ} (hθ : LocallyIntegrable θ (Measure.haar : Measure M)) :
    LocallyIntegrable (θ ∘ p) μG := by
  have hZ : IsClosed (p.ker : Set G) := isClosed_eq hp.continuous continuous_const
  obtain ⟨μZ, _, c, -, hctop, hlin⟩ := exists_lintegral_central_quotient hp hcent μG
  let s : M → G := Function.surjInv hp.surjective
  have hs : ∀ m, p (s m) = m := Function.surjInv_eq hp.surjective
  have hqmp := quasiMeasurePreserving_of_central_quotient hp hcent μG
  intro x₀
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds x₀
  refine ⟨K, hKnhds, (hθ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).restrict, ?_⟩
  set θ₀ : M → ℂ := hθ.aestronglyMeasurable.mk θ
  have hθ₀_meas : Measurable θ₀ := hθ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hθ_ae : θ =ᵐ[(Measure.haar : Measure M)] θ₀ := hθ.aestronglyMeasurable.ae_eq_mk
  have hθp_ae : (θ ∘ p) =ᵐ[μG] (θ₀ ∘ p) := hqmp.ae_eq_comp hθ_ae
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_congr_ae (ae_restrict_of_ae (hθp_ae.mono fun x hx => congrArg eNorm hx)),
    ← lintegral_indicator hK.measurableSet]
  have hind : K.indicator (fun x => ‖θ₀ (p x)‖ₑ) =
      fun x => ‖θ₀ (p x)‖ₑ * K.indicator 1 x := by
    funext x; by_cases hx : x ∈ K <;> simp [hx]
  have hmeas_g : Measurable fun x : G => ‖θ₀ (p x)‖ₑ * K.indicator (1 : G → ℝ≥0∞) x :=
    (hθ₀_meas.comp hp.continuous.measurable).eNorm.mul (measurable_one.indicator hK.measurableSet)
  change ∫⁻ x, K.indicator (fun x => ‖θ₀ (p x)‖ₑ) x ∂μG < ⊤
  rw [hind, hlin s hs (fun x => ‖θ₀ (p x)‖ₑ * K.indicator 1 x) hmeas_g]
  have hKinvK : IsCompact (K⁻¹ * K) := hK.inv.mul hK
  set A : ℝ≥0∞ := μZ (p.ker.subtype ⁻¹' (K⁻¹ * K))
  have hAfin : A < ⊤ := (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hKinvK).measure_lt_top
  have hbound : ∀ m : M,
      c * ∫⁻ z : ↥p.ker, ‖θ₀ (p (s m * (z : G)))‖ₑ * K.indicator 1 (s m * (z : G)) ∂μZ ≤
        (c * A) * (p '' K).indicator (fun m => ‖θ₀ m‖ₑ) m := by
    intro m
    have hpz : ∀ z : ↥p.ker, p (s m * (z : G)) = m := fun z => by
      rw [map_mul, MonoidHom.mem_ker.mp z.property, mul_one, hs]
    simp_rw [hpz]
    have hm1 : Measurable fun z : ↥p.ker => K.indicator (1 : G → ℝ≥0∞) (s m * (z : G)) :=
      (measurable_one.indicator hK.measurableSet).comp
        (continuous_const.mul continuous_subtypeVal).measurable
    rw [lintegral_const_mul (‖θ₀ m‖ₑ) hm1]
    by_cases hm : m ∈ p '' K
    · rw [Set.indicator_of_mem hm]
      obtain ⟨x₁, hx₁K, hx₁m⟩ := hm
      let z₀ : ↥p.ker := ⟨(s m)⁻¹ * x₁, by
        change p ((s m)⁻¹ * x₁) = 1
        rw [map_mul, map_inv, hs, hx₁m, inv_mul_cancel]⟩
      have hsub : {z : ↥p.ker | s m * (z : G) ∈ K} ⊆
          (fun z : ↥p.ker => z₀⁻¹ * z) ⁻¹' (p.ker.subtype ⁻¹' (K⁻¹ * K)) := by
        intro z hz
        change ((z₀⁻¹ * z : ↥p.ker) : G) ∈ K⁻¹ * K
        have heq : ((z₀⁻¹ * z : ↥p.ker) : G) = x₁⁻¹ * (s m * (z : G)) := by
          simp [z₀, mul_assoc]
        rw [heq]
        exact Set.mul_mem_mul (Set.inv_mem_inv.2 hx₁K) hz
      have hleA : ∫⁻ z : ↥p.ker, K.indicator (1 : G → ℝ≥0∞) (s m * (z : G)) ∂μZ ≤ A := by
        have hset : (fun z : ↥p.ker => K.indicator (1 : G → ℝ≥0∞) (s m * (z : G))) =
            {z : ↥p.ker | s m * (z : G) ∈ K}.indicator 1 := by
          funext z; by_cases hz : s m * (z : G) ∈ K <;> simp [hz]
        have hmS : MeasurableSet {z : ↥p.ker | s m * (z : G) ∈ K} :=
          hK.measurableSet.preimage (continuous_const.mul continuous_subtypeVal).measurable
        rw [hset, lintegral_indicator_one hmS]
        calc μZ {z : ↥p.ker | s m * (z : G) ∈ K}
            ≤ μZ ((fun z : ↥p.ker => z₀⁻¹ * z) ⁻¹' (p.ker.subtype ⁻¹' (K⁻¹ * K))) :=
              measure_mono hsub
          _ = A := measure_preimage_mul μZ z₀⁻¹ _
      calc c * (‖θ₀ m‖ₑ * ∫⁻ z : ↥p.ker, K.indicator (1 : G → ℝ≥0∞) (s m * (z : G)) ∂μZ)
          ≤ c * (‖θ₀ m‖ₑ * A) := by gcongr
        _ = (c * A) * ‖θ₀ m‖ₑ := by ring
    · have h0 : ∀ z : ↥p.ker, K.indicator (1 : G → ℝ≥0∞) (s m * (z : G)) = 0 := fun z =>
        Set.indicator_of_notMem (fun hmem => hm ⟨s m * (z : G), hmem, hpz z⟩) _
      simp [h0]
  have hθ_int : ∫⁻ m, (p '' K).indicator (fun m => ‖θ₀ m‖ₑ) m ∂(Measure.haar : Measure M) < ⊤ := by
    have hKc : IsCompact (p '' K) := hK.image hp.continuous
    rw [lintegral_indicator hKc.measurableSet]
    have hfin := (hθ.integrableOn_isCompact hKc).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    rwa [lintegral_congr_ae (ae_restrict_of_ae (hθ_ae.mono fun m hm => congrArg eNorm hm))] at hfin
  refine lt_of_le_of_lt (lintegral_mono hbound) ?_
  rw [lintegral_const_mul _ (hθ₀_meas.eNorm.indicator (hK.image hp.continuous).measurableSet)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hctop.lt_top hAfin) hθ_int

omit [T2Space G] [SecondCountableTopology G] in
/-- Nonnegative real case of `integral_mul_comp_eq_integral_fibrePushforward`. -/
private theorem integral_mul_comp_eq_integral_fibrePushforward_nonneg {p : G →* M}
    (hp : IsOpenQuotientMap p)
    (μG : Measure G) (μZ : Measure ↥p.ker) [μZ.IsHaarMeasure]
    {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (hlin : ∀ (s : M → G), (∀ m, p (s m) = m) → ∀ (g : G → ℝ≥0∞), Measurable g →
      ∫⁻ x, g x ∂μG =
        ∫⁻ m, c * ∫⁻ z : ↥p.ker, g (s m * (z : G)) ∂μZ ∂(Measure.haar : Measure M))
    (s : M → G) (hs : ∀ m, p (s m) = m)
    {φ : G → ℝ} (hφ : Continuous φ) (hφcs : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {h : M → ℂ} (hh : LocallyIntegrable h (Measure.haar : Measure M)) :
    ∫ x, (φ x : ℂ) * h (p x) ∂μG =
      ∫ m, ((c.toReal * ∫ z : ↥p.ker, φ (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m
        ∂(Measure.haar : Measure M) := by
  have hZ : IsClosed (p.ker : Set G) := isClosed_eq hp.continuous continuous_const
  have hZemb : IsClosedEmbedding p.ker.subtype := hZ.isClosedEmbedding_subtypeVal
  have hSES : TopologicalGroup.IsSES p.ker.subtype p :=
    TopologicalGroup.IsSES.ofIsOpenQuotientMap hp p.ker hZ fun _ => Iff.rfl
  let φc : CompactlySupportedContinuousMap G ℝ := ⟨⟨φ, hφ⟩, hφcs⟩
  let Pφc : CompactlySupportedContinuousMap M ℝ := hSES.pushforward μZ φc
  let Pφ : M → ℝ := fun m => c.toReal * ∫ z : ↥p.ker, φ (s m * (z : G)) ∂μZ
  have hPφ_eq : ∀ m, Pφ m = c.toReal * Pφc m := fun m => by
    have h1 : Pφc (p (s m)) = ∫ z : ↥p.ker, φ (s m * (z : G)) ∂μZ :=
      hSES.pushforward_apply_apply μZ φc (s m)
    rw [hs m] at h1
    simp [Pφ, h1]
  have hPφ_cont : Continuous Pφ := by
    rw [show Pφ = fun m => c.toReal * Pφc m from funext hPφ_eq]
    exact continuous_const.mul Pφc.continuous
  have hPφ0 : ∀ m, 0 ≤ Pφ m := fun m =>
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => hφ0 _)
  have hmeas_eq : (μG.withDensity fun x => ENNReal.ofReal (φ x)).map p =
      (Measure.haar : Measure M).withDensity fun m => ENNReal.ofReal (Pφ m) := by
    ext E hE
    rw [Measure.map_apply hp.continuous.measurable hE,
      withDensity_apply _ (hp.continuous.measurable hE),
      withDensity_apply _ hE, ← lintegral_indicator (hp.continuous.measurable hE),
      ← lintegral_indicator hE]
    have hind : (p ⁻¹' E).indicator (fun x => ENNReal.ofReal (φ x)) =
        fun x => E.indicator 1 (p x) * ENNReal.ofReal (φ x) := by
      funext x; by_cases hx : p x ∈ E <;> simp [hx]
    have hmeas_g : Measurable fun x : G => E.indicator (1 : M → ℝ≥0∞) (p x) *
        ENNReal.ofReal (φ x) :=
      ((measurable_one.indicator hE).comp hp.continuous.measurable).mul
        (ENNReal.measurable_ofReal.comp hφ.measurable)
    rw [hind, hlin s hs (fun x => E.indicator 1 (p x) * ENNReal.ofReal (φ x)) hmeas_g]
    refine lintegral_congr fun m => ?_
    have hpz : ∀ z : ↥p.ker, p (s m * (z : G)) = m := fun z => by
      rw [map_mul, MonoidHom.mem_ker.mp z.property, mul_one, hs]
    simp_rw [hpz]
    by_cases hm : m ∈ E
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      simp only [Pi.one_apply, one_mul]
      have hemb : IsClosedEmbedding fun z : ↥p.ker => s m * (z : G) :=
        (Homeomorph.mulLeft (s m)).isClosedEmbedding.comp hZemb
      have hfib_int : Integrable (fun z : ↥p.ker => φ (s m * (z : G))) μZ :=
        (hφ.comp hemb.continuous).integrable_of_hasCompactSupport
          (hφcs.comp_isClosedEmbedding hemb)
      rw [← ofReal_integral_eq_lintegral_ofReal hfib_int (.of_forall fun _ => hφ0 _),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hctop]
    · simp [hm]
  have hh_aesm_M : AEStronglyMeasurable h
      ((Measure.haar : Measure M).withDensity fun m => ENNReal.ofReal (Pφ m)) :=
    hh.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hlhs : ∫ x, (φ x : ℂ) * h (p x) ∂μG =
      ∫ x, h (p x) ∂(μG.withDensity fun x => ENNReal.ofReal (φ x)) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := μG) (f := fun x => ENNReal.ofReal (φ x)) (g := fun x => h (p x))
      (ENNReal.measurable_ofReal.comp hφ.measurable) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hφ0 x), Complex.real_smul]
  have hrhs : ∫ m, (Pφ m : ℂ) * h m ∂(Measure.haar : Measure M) =
      ∫ m, h m ∂((Measure.haar : Measure M).withDensity fun m => ENNReal.ofReal (Pφ m)) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := (Measure.haar : Measure M)) (f := fun m => ENNReal.ofReal (Pφ m)) (g := h)
      (ENNReal.measurable_ofReal.comp hPφ_cont.measurable)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun m => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hPφ0 m), Complex.real_smul]
  rw [hlhs, hrhs, ← hmeas_eq,
    integral_map hp.continuous.measurable.aemeasurable (hmeas_eq.symm ▸ hh_aesm_M)]

omit [T2Space G] [SecondCountableTopology G] [SecondCountableTopology M] in
/-- Integrability of the fibre pushforward of a real `φ ∈ C_c(G, ℝ)` against a locally integrable
`h : M → ℂ`. -/
private theorem integrable_fibrePushforward_real {p : G →* M}
    (hp : IsOpenQuotientMap p) (μZ : Measure ↥p.ker) [μZ.IsHaarMeasure] (c : ℝ≥0∞)
    (s : M → G) (hs : ∀ m, p (s m) = m)
    {φ : G → ℝ} (hφ : Continuous φ) (hφcs : HasCompactSupport φ)
    {h : M → ℂ} (hh : LocallyIntegrable h (Measure.haar : Measure M)) :
    Integrable (fun m => ((c.toReal * ∫ z : ↥p.ker, φ (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m)
      (Measure.haar : Measure M) := by
  have hZ : IsClosed (p.ker : Set G) := isClosed_eq hp.continuous continuous_const
  have hSES : TopologicalGroup.IsSES p.ker.subtype p :=
    TopologicalGroup.IsSES.ofIsOpenQuotientMap hp p.ker hZ fun _ => Iff.rfl
  let φc : CompactlySupportedContinuousMap G ℝ := ⟨⟨φ, hφ⟩, hφcs⟩
  let Pφc := hSES.pushforward μZ φc
  let g : M → ℂ := fun m => ((c.toReal * Pφc m : ℝ) : ℂ)
  have hPφ_eq : (fun m => ((c.toReal * ∫ z : ↥p.ker, φ (s m * (z : G)) ∂μZ : ℝ) : ℂ)) = g :=
    funext fun m => by
      have h1 := hSES.pushforward_apply_apply μZ φc (s m)
      rw [hs m] at h1
      exact congrArg (fun r : ℝ => ((c.toReal * r : ℝ) : ℂ)) h1.symm
  have hcont : Continuous g :=
    Complex.continuous_ofReal.comp (continuous_const.mul Pφc.continuous)
  have hcs : HasCompactSupport g :=
    Pφc.hasCompactSupport.comp_left (g := fun r : ℝ => ((c.toReal * r : ℝ) : ℂ)) (by simp)
  have hint : Integrable (fun m => g m • h m) (Measure.haar : Measure M) :=
    hh.integrable_smul_left_of_hasCompactSupport hcont hcs
  exact hint.congr (.of_forall fun m => by
    dsimp only
    change g m * h m = _
    rw [congrFun hPφ_eq m])

/-- Splitting a complex integral into four real parts. -/
private theorem integral_complex_decomp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c d : α → ℂ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) :
    ∫ x, ((a x - b x) + Complex.I * (c x - d x)) ∂μ =
      (∫ x, a x ∂μ - ∫ x, b x ∂μ) + Complex.I * (∫ x, c x ∂μ - ∫ x, d x ∂μ) := by
  have h1 : ∫ x, ((a x - b x) + Complex.I * (c x - d x)) ∂μ =
      (∫ x, (a x - b x) ∂μ) + ∫ x, (Complex.I * (c x - d x)) ∂μ :=
    integral_add (ha.sub hb) ((hc.sub hd).const_mul Complex.I)
  rw [h1, integral_sub ha hb, integral_const_mul, integral_sub hc hd]

/-- **Fibre pushforward integral identity** along a central open quotient `p : G →* M`:
for `(μZ, c)` from `exists_lintegral_central_quotient`, any section `s` of `p`, any continuous
compactly supported `F : G → ℂ`, and any locally integrable `h : M → ℂ`,
`∫ x, F x * h (p x) dμG = ∫ m, P F m * h m dμM`, where
`P F m = (c.toReal : ℂ) * ∫ z : p.ker, F (s m * z) dμZ`. -/
theorem integral_mul_comp_eq_integral_fibrePushforward {p : G →* M}
    (hp : IsOpenQuotientMap p) (hcent : ∀ z ∈ p.ker, ∀ x : G, z * x = x * z)
    (μG : Measure G) [μG.IsHaarMeasure]
    (μZ : Measure ↥p.ker) [μZ.IsHaarMeasure] {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (hlin : ∀ (s : M → G), (∀ m, p (s m) = m) → ∀ (g : G → ℝ≥0∞), Measurable g →
      ∫⁻ x, g x ∂μG =
        ∫⁻ m, c * ∫⁻ z : ↥p.ker, g (s m * (z : G)) ∂μZ ∂(Measure.haar : Measure M))
    (s : M → G) (hs : ∀ m, p (s m) = m)
    {F : G → ℂ} (hFc : Continuous F) (hFcs : HasCompactSupport F)
    {h : M → ℂ} (hh : LocallyIntegrable h (Measure.haar : Measure M)) :
    ∫ x, F x * h (p x) ∂μG =
      ∫ m, ((c.toReal : ℂ) * ∫ z : ↥p.ker, F (s m * (z : G)) ∂μZ) * h m
        ∂(Measure.haar : Measure M) := by
  have hZ : IsClosed (p.ker : Set G) := isClosed_eq hp.continuous continuous_const
  have hZemb : IsClosedEmbedding p.ker.subtype := hZ.isClosedEmbedding_subtypeVal
  have hhp : LocallyIntegrable (h ∘ p) μG :=
    locallyIntegrable_comp_of_central_quotient hp hcent μG hh
  let rP : G → ℝ := fun x => max (F x).re 0
  let rN : G → ℝ := fun x => max (-(F x).re) 0
  let iP : G → ℝ := fun x => max (F x).im 0
  let iN : G → ℝ := fun x => max (-(F x).im) 0
  have hrPc : Continuous rP := (Complex.continuous_re.comp hFc).max continuous_const
  have hrNc : Continuous rN := (Complex.continuous_re.comp hFc).neg.max continuous_const
  have hiPc : Continuous iP := (Complex.continuous_im.comp hFc).max continuous_const
  have hiNc : Continuous iN := (Complex.continuous_im.comp hFc).neg.max continuous_const
  have hrPcs : HasCompactSupport rP :=
    (hFcs.comp_left Complex.zero_re).comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hrNcs : HasCompactSupport rN :=
    (hFcs.comp_left Complex.zero_re).neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hiPcs : HasCompactSupport iP :=
    (hFcs.comp_left Complex.zero_im).comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hiNcs : HasCompactSupport iN :=
    (hFcs.comp_left Complex.zero_im).neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hFdecomp : ∀ x, F x = ((rP x : ℂ) - (rN x : ℂ)) + Complex.I * ((iP x : ℂ) - (iN x : ℂ)) :=
    fun x => by apply Complex.ext <;> simp [rP, rN, iP, iN]
  have hint_G : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
      Integrable (fun x => (φ x : ℂ) * h (p x)) μG := fun φ hφ hφcs =>
    hhp.integrable_smul_left_of_hasCompactSupport (Complex.continuous_ofReal.comp hφ)
      (hφcs.comp_left Complex.ofReal_zero)
  have hfib_decomp : ∀ m : M,
      ((c.toReal : ℂ) * ∫ z : ↥p.ker, F (s m * (z : G)) ∂μZ) =
        (((c.toReal * ∫ z : ↥p.ker, rP (s m * (z : G)) ∂μZ : ℝ) : ℂ) -
         ((c.toReal * ∫ z : ↥p.ker, rN (s m * (z : G)) ∂μZ : ℝ) : ℂ)) +
        Complex.I *
        (((c.toReal * ∫ z : ↥p.ker, iP (s m * (z : G)) ∂μZ : ℝ) : ℂ) -
         ((c.toReal * ∫ z : ↥p.ker, iN (s m * (z : G)) ∂μZ : ℝ) : ℂ)) := fun m => by
    have hemb : IsClosedEmbedding fun z : ↥p.ker => s m * (z : G) :=
      (Homeomorph.mulLeft (s m)).isClosedEmbedding.comp hZemb
    have hfi : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
        Integrable (fun z : ↥p.ker => (φ (s m * (z : G)) : ℂ)) μZ := fun φ hφ hφcs =>
      ((Complex.continuous_ofReal.comp hφ).comp hemb.continuous).integrable_of_hasCompactSupport
        ((hφcs.comp_left Complex.ofReal_zero).comp_isClosedEmbedding hemb)
    simp_rw [hFdecomp]
    rw [integral_complex_decomp (hfi _ hrPc hrPcs) (hfi _ hrNc hrNcs)
          (hfi _ hiPc hiPcs) (hfi _ hiNc hiNcs),
      integral_complex_ofReal, integral_complex_ofReal,
      integral_complex_ofReal, integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
    ring
  have hL : ∫ x, F x * h (p x) ∂μG =
      (∫ x, (rP x : ℂ) * h (p x) ∂μG - ∫ x, (rN x : ℂ) * h (p x) ∂μG) +
        Complex.I * (∫ x, (iP x : ℂ) * h (p x) ∂μG - ∫ x, (iN x : ℂ) * h (p x) ∂μG) := by
    have heq : (fun x => F x * h (p x)) = fun x =>
        ((rP x : ℂ) * h (p x) - (rN x : ℂ) * h (p x)) +
          Complex.I * ((iP x : ℂ) * h (p x) - (iN x : ℂ) * h (p x)) := by
      funext x; rw [hFdecomp x]; ring
    rw [heq]
    exact integral_complex_decomp (hint_G _ hrPc hrPcs) (hint_G _ hrNc hrNcs)
      (hint_G _ hiPc hiPcs) (hint_G _ hiNc hiNcs)
  have hP_int : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ →
      Integrable (fun m => ((c.toReal * ∫ z : ↥p.ker, φ (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m)
        (Measure.haar : Measure M) := fun _ hφ hφcs =>
    integrable_fibrePushforward_real hp μZ c s hs hφ hφcs hh
  have hR : ∫ m, ((c.toReal : ℂ) * ∫ z : ↥p.ker, F (s m * (z : G)) ∂μZ) * h m
        ∂(Measure.haar : Measure M) =
      (∫ m, ((c.toReal * ∫ z : ↥p.ker, rP (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m ∂Measure.haar -
       ∫ m, ((c.toReal * ∫ z : ↥p.ker, rN (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m ∂Measure.haar) +
        Complex.I *
      (∫ m, ((c.toReal * ∫ z : ↥p.ker, iP (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m ∂Measure.haar -
       ∫ m, ((c.toReal * ∫ z : ↥p.ker, iN (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m ∂Measure.haar) := by
    have heq : (fun m => ((c.toReal : ℂ) * ∫ z : ↥p.ker, F (s m * (z : G)) ∂μZ) * h m) =
        fun m =>
          (((c.toReal * ∫ z : ↥p.ker, rP (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m -
           ((c.toReal * ∫ z : ↥p.ker, rN (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m) +
          Complex.I *
          (((c.toReal * ∫ z : ↥p.ker, iP (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m -
           ((c.toReal * ∫ z : ↥p.ker, iN (s m * (z : G)) ∂μZ : ℝ) : ℂ) * h m) := by
      funext m; rw [hfib_decomp m]; ring
    rw [heq]
    exact integral_complex_decomp (hP_int _ hrPc hrPcs) (hP_int _ hrNc hrNcs)
      (hP_int _ hiPc hiPcs) (hP_int _ hiNc hiNcs)
  rw [hL, hR,
    integral_mul_comp_eq_integral_fibrePushforward_nonneg hp μG μZ hctop hlin s hs hrPc hrPcs
      (fun _ => le_max_right _ _) hh,
    integral_mul_comp_eq_integral_fibrePushforward_nonneg hp μG μZ hctop hlin s hs hrNc hrNcs
      (fun _ => le_max_right _ _) hh,
    integral_mul_comp_eq_integral_fibrePushforward_nonneg hp μG μZ hctop hlin s hs hiPc hiPcs
      (fun _ => le_max_right _ _) hh,
    integral_mul_comp_eq_integral_fibrePushforward_nonneg hp μG μZ hctop hlin s hs hiNc hiNcs
      (fun _ => le_max_right _ _) hh]

end CentralQuotientPushforward

/-! ## 2. Trace multiplicativity and character function of the first factor -/

section ExternalTensorCharacter

variable {G₁ G₂ M V V₁ V₂ : Type*}
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [LocallyCompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
  [MeasurableSpace G₁] [BorelSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
  [MeasurableSpace G₂] [BorelSpace G₂]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

omit [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- Local integrability of the averaged factor `g₁ ↦ t₂⁻¹ ∫ f₂(g₂) θ(p(g₁, g₂)) dg₂`. -/
private theorem locallyIntegrable_characterFactor {p : G₁ × G₂ → M}
    {θ : M → ℂ}
    (hθp_loc : LocallyIntegrable (θ ∘ p)
      ((Measure.haar : Measure G₁).prod (Measure.haar : Measure G₂)))
    {f₂ : G₂ → ℂ} (hf₂ : f₂ ∈ testFunctions G₂) (t₂ : ℂ) :
    LocallyIntegrable
      (fun g₁ => t₂⁻¹ * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂(Measure.haar : Measure G₂))
      (Measure.haar : Measure G₁) := by
  set μ₁ : Measure G₁ := Measure.haar
  set μ₂ : Measure G₂ := Measure.haar
  set μP : Measure (G₁ × G₂) := μ₁.prod μ₂
  intro g₀
  obtain ⟨K₁, hK₁, hK₁nhds⟩ := exists_compact_mem_nhds g₀
  refine ⟨K₁, hK₁nhds, ?_⟩
  have hF_int : Integrable (fun x : G₁ × G₂ =>
      K₁.indicator (1 : G₁ → ℂ) x.1 * f₂ x.2 * θ (p x)) μP := by
    have hKprod : IsCompact (K₁ ×ˢ tsupport f₂) := hK₁.prod hf₂.2
    have hsub : IntegrableOn (θ ∘ p) (K₁ ×ˢ tsupport f₂) μP :=
      hθp_loc.integrableOn_isCompact hKprod
    obtain ⟨C₀, hC₀⟩ := hf₂.2.exists_bound_of_continuousOn hf₂.1.continuous.continuousOn
    set C : ℝ := max C₀ 0
    have hC0 : 0 ≤ C := le_max_right C₀ 0
    have hCf₂ : ∀ g₂ : G₂, ‖f₂ g₂‖ ≤ C := fun g₂ => by
      by_cases hg₂ : g₂ ∈ tsupport f₂
      · exact (hC₀ g₂ hg₂).trans (le_max_left C₀ 0)
      · rw [image_eq_zero_of_notMem_tsupport hg₂, norm_zero]; exact hC0
    have hdom :
        Integrable (fun x : G₁ × G₂ => C * ‖(K₁ ×ˢ tsupport f₂).indicator (θ ∘ p) x‖) μP :=
      (((integrable_indicator_iff hKprod.measurableSet).mpr hsub).norm).const_mul C
    have haesm : AEStronglyMeasurable
        (fun x : G₁ × G₂ => K₁.indicator (1 : G₁ → ℂ) x.1 * f₂ x.2 * θ (p x)) μP := by
      have h1 : Measurable fun x : G₁ × G₂ => K₁.indicator (1 : G₁ → ℂ) x.1 :=
        (measurable_const.indicator hK₁.measurableSet).comp measurable_fst
      have h2 : Measurable fun x : G₁ × G₂ => f₂ x.2 :=
        hf₂.1.continuous.measurable.comp measurable_snd
      exact (h1.mul h2).aestronglyMeasurable.mul hθp_loc.aestronglyMeasurable
    refine Integrable.mono' hdom haesm (.of_forall fun ⟨g₁, g₂⟩ => ?_)
    by_cases h1 : g₁ ∈ K₁
    · by_cases h2 : g₂ ∈ tsupport f₂
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mk_mem_prod h1 h2),
          Pi.one_apply, one_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hCf₂ g₂) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
    · rw [Set.indicator_of_notMem h1, zero_mul, zero_mul, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  have hprod := hF_int.integral_prod_left.const_mul t₂⁻¹
  refine (hprod.integrableOn (s := K₁)).congr_fun (fun g₁ hg₁ => ?_) hK₁.measurableSet
  dsimp only
  congr 1
  refine integral_congr_ae (.of_forall fun g₂ => ?_)
  simp [Set.indicator_of_mem hg₁]

/-- For a subgroup `K`, `mk (g * k) = mk g` when `k ∈ K`. -/
private theorem mk_mul_eq_mk_of_mem {H : Type*} [Group H] {K : Subgroup H}
    {g k : H} (hk : k ∈ K) :
    QuotientGroup.mk (s := K) (g * k) = QuotientGroup.mk (s := K) g :=
  QuotientGroup.eq.2 (by simpa [mul_assoc] using K.inv_mem hk)

open Classical in
/-- Coset-volume identity for the fibre pushforward `FM` of `F = f₁ ⊗ f₂` on `M ⧸ KM`. -/
private theorem measure_mul_fibrePushforward_eq {p : G₁ × G₂ →* M}
    (hp : IsOpenQuotientMap p) (hcent : ∀ z ∈ p.ker, ∀ x : G₁ × G₂, z * x = x * z)
    (μZ : Measure ↥p.ker) [μZ.IsHaarMeasure] {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (hlin : ∀ (s : M → G₁ × G₂), (∀ m, p (s m) = m) → ∀ (g : G₁ × G₂ → ℝ≥0∞), Measurable g →
      ∫⁻ x, g x ∂((Measure.haar : Measure G₁).prod (Measure.haar : Measure G₂)) =
        ∫⁻ m, c * ∫⁻ z : ↥p.ker, g (s m * (z : G₁ × G₂)) ∂μZ ∂(Measure.haar : Measure M))
    (s : M → G₁ × G₂) (hs : ∀ m, p (s m) = m)
    {K₁ : Subgroup G₁} (hK₁o : IsOpen (K₁ : Set G₁)) (hK₁c : IsCompact (K₁ : Set G₁))
    {K₂ : Subgroup G₂} (hK₂o : IsOpen (K₂ : Set G₂)) (hK₂c : IsCompact (K₂ : Set G₂))
    {F : G₁ × G₂ → ℂ} (hFc : Continuous F) (hFcs : HasCompactSupport F)
    (hFbi : IsBiInvariant (K₁.prod K₂) F)
    {FM : M → ℂ}
    (hFMdef : ∀ m, FM m = (c.toReal : ℂ) * ∫ z : ↥p.ker, F (s m * (z : G₁ × G₂)) ∂μZ)
    (hFMbi : IsBiInvariant ((K₁.prod K₂).map p) FM) (m₀ : M) :
    ((Measure.haar : Measure M) (((K₁.prod K₂).map p : Subgroup M) : Set M)).toReal * FM m₀ =
      ((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal *
        ((Measure.haar : Measure G₂) (K₂ : Set G₂)).toReal *
        ∑ᶠ q : (G₁ × G₂) ⧸ (K₁.prod K₂),
          if QuotientGroup.mk (s := (K₁.prod K₂).map p) (p q.out) =
              QuotientGroup.mk (s := (K₁.prod K₂).map p) m₀
          then F q.out else 0 := by
  set K := K₁.prod K₂
  set KM := K.map p
  have hKo : IsOpen (K : Set (G₁ × G₂)) := by rw [Subgroup.coe_prod]; exact hK₁o.prod hK₂o
  have hKc : IsCompact (K : Set (G₁ × G₂)) := by rw [Subgroup.coe_prod]; exact hK₁c.prod hK₂c
  have hKMo : IsOpen (KM : Set M) := by rw [Subgroup.coe_map]; exact hp.isOpenMap _ hKo
  have hKMc : IsCompact (KM : Set M) := by rw [Subgroup.coe_map]; exact hKc.image hp.continuous
  set μP := (Measure.haar : Measure G₁).prod (Measure.haar : Measure G₂)
  set S : Set M := (fun y => m₀ * y) '' (KM : Set M)
  have hSo : IsOpen S := (Homeomorph.mulLeft m₀).isOpenMap _ hKMo
  have hSc : IsCompact S := hKMc.image (continuous_const.mul continuous_id)
  have hS_loc : LocallyIntegrable (S.indicator (1 : M → ℂ)) (Measure.haar : Measure M) :=
    ((integrable_indicator_iff hSo.measurableSet).mpr
      (integrableOn_const (hs := hSc.measure_lt_top.ne))).locallyIntegrable
  have hpush_S := integral_mul_comp_eq_integral_fibrePushforward hp hcent μP μZ hctop hlin s hs
    hFc hFcs hS_loc
  have hpush_S' : ∫ x, F x * S.indicator (1 : M → ℂ) (p x) ∂μP =
      ∫ m, FM m * S.indicator (1 : M → ℂ) m ∂(Measure.haar : Measure M) :=
    hpush_S.trans (integral_congr_ae (.of_forall fun m => by dsimp only; rw [hFMdef m]))
  have hS_pre : S = (fun y => m₀⁻¹ * y) ⁻¹' (KM : Set M) := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩; simpa [Set.mem_preimage] using hk
    · intro hy; exact ⟨m₀⁻¹ * y, hy, by group⟩
  have hR_eq : ∫ m, FM m * S.indicator (1 : M → ℂ) m ∂(Measure.haar : Measure M) =
      ((Measure.haar : Measure M) (KM : Set M)).toReal * FM m₀ := by
    have heq : (fun m => FM m * S.indicator (1 : M → ℂ) m) = S.indicator (fun _ => FM m₀) := by
      funext m
      by_cases hm : m ∈ S
      · obtain ⟨k, hk, rfl⟩ := hm
        have hmk : m₀ * k ∈ S := ⟨k, hk, rfl⟩
        rw [Set.indicator_of_mem hmk, Set.indicator_of_mem hmk, Pi.one_apply, mul_one,
          (hFMbi k hk m₀).2]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    rw [heq, integral_indicator_const _ hSo.measurableSet, measureReal_def, hS_pre,
      measure_preimage_mul, Complex.real_smul]
  have hmem_iff : ∀ x : G₁ × G₂,
      p x ∈ S ↔ QuotientGroup.mk (s := KM) (p x) = QuotientGroup.mk (s := KM) m₀ := fun x => by
    rw [QuotientGroup.eq]
    constructor
    · rintro ⟨k, hk, hkx⟩
      have : (p x)⁻¹ * m₀ = k⁻¹ := by rw [← hkx]; group
      rw [this]; exact KM.inv_mem hk
    · intro h
      refine ⟨m₀⁻¹ * p x, ?_, by group⟩
      have := KM.inv_mem h
      simpa [mul_inv_rev] using this
  have hG : ∀ x : G₁ × G₂,
      F x * S.indicator (1 : M → ℂ) (p x) =
        if QuotientGroup.mk (s := KM) (p x) = QuotientGroup.mk (s := KM) m₀
        then F x else 0 := fun x => by
    by_cases hx : p x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, ite_eq_left ((hmem_iff x).1 hx)]
    · rw [Set.indicator_of_notMem hx, mul_zero, ite_eq_right (mt (hmem_iff x).2 hx)]
  have hGr : ∀ x : G₁ × G₂, ∀ k ∈ K,
      F (x * k) * S.indicator (1 : M → ℂ) (p (x * k)) =
        F x * S.indicator (1 : M → ℂ) (p x) := fun x k hk => by
    rw [hG, hG, (hFbi k hk x).2, map_mul, mk_mul_eq_mk_of_mem (K := KM) ⟨k, hk, rfl⟩]
  have hGcs : HasCompactSupport fun x : G₁ × G₂ => F x * S.indicator (1 : M → ℂ) (p x) :=
    hFcs.mul_right
  have hL_eq : ∫ x, F x * S.indicator (1 : M → ℂ) (p x) ∂μP =
      ((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal *
        ((Measure.haar : Measure G₂) (K₂ : Set G₂)).toReal *
        ∑ᶠ q : (G₁ × G₂) ⧸ K,
          if QuotientGroup.mk (s := KM) (p q.out) = QuotientGroup.mk (s := KM) m₀
          then F q.out else 0 := by
    rw [integral_eq_smul_finsum_quotient (F := fun x => F x * S.indicator (1 : M → ℂ) (p x))
      hKo hKc.measure_lt_top.ne hGr hGcs]
    have hμK : (μP (K : Set (G₁ × G₂))).toReal =
        ((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal *
          ((Measure.haar : Measure G₂) (K₂ : Set G₂)).toReal := by
      rw [Subgroup.coe_prod, Measure.prod_prod, ENNReal.toReal_mul]
    rw [hμK, Complex.real_smul, Complex.ofReal_mul]
    simp_rw [hG]
  rw [← hR_eq, ← hpush_S', hL_eq]

/-- Quotient bijection `(G₁ ⧸ K₁) × (G₂ ⧸ K₂) ≃ (G₁ × G₂) ⧸ (K₁.prod K₂)`. -/
private def quotientProdEquiv (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) :
    (G₁ ⧸ K₁) × (G₂ ⧸ K₂) ≃ (G₁ × G₂) ⧸ (K₁.prod K₂) where
  toFun q := QuotientGroup.mk (q.1.out, q.2.out)
  invFun q := (QuotientGroup.mk q.out.1, QuotientGroup.mk q.out.2)
  left_inv := fun ⟨q₁, q₂⟩ => by
    obtain ⟨⟨⟨k₁, k₂⟩, hk₁, hk₂⟩, hk⟩ := QuotientGroup.mk_out_eq_mul (K₁.prod K₂) (q₁.out, q₂.out)
    have h1 : (QuotientGroup.mk (s := K₁.prod K₂) (q₁.out, q₂.out)).out.1 = q₁.out * k₁ :=
      congrArg Prod.fst hk
    have h2 : (QuotientGroup.mk (s := K₁.prod K₂) (q₁.out, q₂.out)).out.2 = q₂.out * k₂ :=
      congrArg Prod.snd hk
    refine Prod.ext ?_ ?_
    · change QuotientGroup.mk (s := K₁) _ = q₁
      rw [h1, mk_mul_eq_mk_of_mem hk₁, QuotientGroup.out_eq']
    · change QuotientGroup.mk (s := K₂) _ = q₂
      rw [h2, mk_mul_eq_mk_of_mem hk₂, QuotientGroup.out_eq']
  right_inv q := by
    obtain ⟨⟨k₁, hk₁⟩, h1⟩ := QuotientGroup.mk_out_eq_mul K₁ q.out.1
    obtain ⟨⟨k₂, hk₂⟩, h2⟩ := QuotientGroup.mk_out_eq_mul K₂ q.out.2
    change QuotientGroup.mk (s := K₁.prod K₂) _ = q
    have hpair : ((QuotientGroup.mk (s := K₁) q.out.1).out,
        (QuotientGroup.mk (s := K₂) q.out.2).out) = q.out * (k₁, k₂) :=
      Prod.ext h1 h2
    rw [hpair, mk_mul_eq_mk_of_mem (K := K₁.prod K₂) ⟨hk₁, hk₂⟩, QuotientGroup.out_eq']

omit [T2Space G₁] [SecondCountableTopology G₁] [T2Space G₂] [SecondCountableTopology G₂]
  [T2Space M] [SecondCountableTopology M] in
open Classical in
/-- Action of `heckeOp ρ FM KM` on a pure tensor under `e : ρ ∘ p ≃ ρ₁ ⊠ ρ₂`. -/
private theorem map_heckeOp_fibrePushforward
    {p : G₁ × G₂ →* M}
    {ρ : Representation ℂ M V} {ρ₁ : Representation ℂ G₁ V₁} {ρ₂ : Representation ℂ G₂ V₂}
    (e : Representation.Equiv (ρ.comp p) (ρ₁.externalTensor ρ₂))
    {K₁ : Subgroup G₁} (hK₁o : IsOpen (K₁ : Set G₁))
    {K₂ : Subgroup G₂} (hK₂o : IsOpen (K₂ : Set G₂))
    {f₁ : G₁ → ℂ} (hf₁ : f₁ ∈ testFunctions G₁) (hK₁bi : IsBiInvariant K₁ f₁)
    {f₂ : G₂ → ℂ} (hf₂ : f₂ ∈ testFunctions G₂) (hK₂bi : IsBiInvariant K₂ f₂)
    {FM : M → ℂ} (hFM : FM ∈ testFunctions M)
    (hKMo : IsOpen (((K₁.prod K₂).map p : Subgroup M) : Set M))
    (hcoset_val : ∀ m₀ : M,
      ((Measure.haar : Measure M) (((K₁.prod K₂).map p : Subgroup M) : Set M)).toReal * FM m₀ =
        ((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal *
          ((Measure.haar : Measure G₂) (K₂ : Set G₂)).toReal *
          ∑ᶠ q : (G₁ × G₂) ⧸ (K₁.prod K₂),
            if QuotientGroup.mk (s := (K₁.prod K₂).map p) (p q.out) =
                QuotientGroup.mk (s := (K₁.prod K₂).map p) m₀
            then f₁ q.out.1 * f₂ q.out.2 else 0)
    (v₁ : ↥(invariants (ρ₁.comp K₁.subtype))) (v₂ : ↥(invariants (ρ₂.comp K₂.subtype)))
    {v : V} (hv_in : v ∈ invariants (ρ.comp ((K₁.prod K₂).map p).subtype))
    (hev : e v = (v₁ : V₁) ⊗ₜ (v₂ : V₂)) :
    e (heckeOp ρ FM ((K₁.prod K₂).map p) v) =
      heckeOp ρ₁ f₁ K₁ v₁ ⊗ₜ heckeOp ρ₂ f₂ K₂ v₂ := by
  set K := K₁.prod K₂
  set KM := K.map p
  let F : G₁ × G₂ → ℂ := fun x => f₁ x.1 * f₂ x.2
  have hKo : IsOpen (K : Set (G₁ × G₂)) := by rw [Subgroup.coe_prod]; exact hK₁o.prod hK₂o
  have hFcs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    (hf₁.2.prod hf₂.2) fun x hx =>
      ⟨subset_tsupport f₁ (left_ne_zero_of_mul hx), subset_tsupport f₂ (right_ne_zero_of_mul hx)⟩
  set SM := (finite_setOf_out_ne_zero (K := KM) hKMo hFM.2).toFinset
  set S₁ := (finite_setOf_out_ne_zero (K := K₁) hK₁o hf₁.2).toFinset
  set S₂ := (finite_setOf_out_ne_zero (K := K₂) hK₂o hf₂.2).toFinset
  set SK := (finite_setOf_out_ne_zero (K := K) hKo hFcs).toFinset
  have hSM : ∀ c : M ⧸ KM, FM c.out ≠ 0 → c ∈ SM := fun c hc => by simpa [SM] using hc
  have hS₁ : ∀ c : G₁ ⧸ K₁, f₁ c.out ≠ 0 → c ∈ S₁ := fun c hc => by simpa [S₁] using hc
  have hS₂ : ∀ c : G₂ ⧸ K₂, f₂ c.out ≠ 0 → c ∈ S₂ := fun c hc => by simpa [S₂] using hc
  have hSK : ∀ q : (G₁ × G₂) ⧸ K, F q.out ≠ 0 → q ∈ SK := fun q hq => by simpa [SK] using hq
  set SM' : Finset (M ⧸ KM) := SM ∪ SK.image (fun q => QuotientGroup.mk (s := KM) (p q.out))
  have hSM' : ∀ c : M ⧸ KM, FM c.out ≠ 0 → c ∈ SM' := fun c hc =>
    Finset.mem_union_left _ (hSM c hc)
  -- Step 1: Expand `heckeOp ρ FM KM v` over `M ⧸ KM` and regroup over `(G₁ × G₂) ⧸ K`.
  have hL_sum : heckeOp ρ FM KM v =
      ((((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal *
        ((Measure.haar : Measure G₂) (K₂ : Set G₂)).toReal : ℝ) : ℂ) •
        ∑ q ∈ SK, F q.out • ρ (p q.out) v := by
    rw [Representation.heckeOp_apply_eq_finset_sum ρ SM' hSM' v,
      ← Complex.coe_smul, Finset.smul_sum]
    have hterm : ∀ c ∈ SM',
        (((Measure.haar : Measure M) (KM : Set M)).toReal : ℂ) • (FM c.out • ρ c.out v) =
          ((((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal *
            ((Measure.haar : Measure G₂) (K₂ : Set G₂)).toReal : ℝ) : ℂ) •
            ∑ q ∈ SK, (if QuotientGroup.mk (s := KM) (p q.out) = c then
              F q.out • ρ (p q.out) v else 0) := fun c _ => by
      rw [smul_smul, hcoset_val c.out, QuotientGroup.out_eq']
      rw [finsum_eq_sum_of_support_subset _ (s := SK) (fun q hq => by
        by_contra hnot
        have hFq0 : F q.out = 0 := by by_contra hne; exact hnot (hSK q hne)
        simp [F] at hFq0
        simp [hFq0] at hq)]
      rw [Complex.ofReal_mul, mul_smul]
      congr 1
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · have hρq : ρ (p q.out) v = ρ c.out v := by
          have hrel : (c.out)⁻¹ * p q.out ∈ KM := by
            rw [← QuotientGroup.eq, QuotientGroup.out_eq', hq]
          have := (mem_invariants _ _).1 hv_in ⟨(c.out)⁻¹ * p q.out, hrel⟩
          change ρ ((c.out)⁻¹ * p q.out) v = v at this
          calc ρ (p q.out) v = ρ (c.out * ((c.out)⁻¹ * p q.out)) v := by group
            _ = ρ c.out (ρ ((c.out)⁻¹ * p q.out) v) := by rw [map_mul]; rfl
            _ = ρ c.out v := by rw [this]
        rw [hρq]
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_ite_eq SM' (QuotientGroup.mk (s := KM) (p q.out))]
    exact ite_eq_left_iff.2 fun h =>
      absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)) h
  rw [hL_sum, map_smul, map_sum]
  -- Step 2: Reindex `SK` along `quotientProdEquiv K₁ K₂` and factor the tensor sum.
  let qProd := quotientProdEquiv K₁ K₂
  have hqProd_term : ∀ q₁ : G₁ ⧸ K₁, ∀ q₂ : G₂ ⧸ K₂,
      e (F (qProd (q₁, q₂)).out • ρ (p (qProd (q₁, q₂)).out) v) =
        (f₁ q₁.out • ρ₁ q₁.out (v₁ : V₁)) ⊗ₜ (f₂ q₂.out • ρ₂ q₂.out (v₂ : V₂)) := by
    intro q₁ q₂
    obtain ⟨⟨⟨k₁, k₂⟩, hk₁, hk₂⟩, hk⟩ := QuotientGroup.mk_out_eq_mul K (q₁.out, q₂.out)
    have hout : (qProd (q₁, q₂)).out = (q₁.out * k₁, q₂.out * k₂) := hk
    rw [map_smul, hout]
    have hF_eq : F (q₁.out * k₁, q₂.out * k₂) = f₁ q₁.out * f₂ q₂.out :=
      congrArg₂ (· * ·) (hK₁bi k₁ hk₁ q₁.out).2 (hK₂bi k₂ hk₂ q₂.out).2
    have heρ : e (ρ (p (q₁.out * k₁, q₂.out * k₂)) v) =
        ρ₁ q₁.out (v₁ : V₁) ⊗ₜ ρ₂ q₂.out (v₂ : V₂) := by
      have h1 := e.toIntertwiningMap.isIntertwining (ρ.comp p) (ρ₁.externalTensor ρ₂)
        (q₁.out * k₁, q₂.out * k₂) v
      change e (ρ (p (q₁.out * k₁, q₂.out * k₂)) v) =
        (ρ₁.externalTensor ρ₂) (q₁.out * k₁, q₂.out * k₂) (e v) at h1
      rw [h1, hev, externalTensor_apply_tmul, map_mul, map_mul]
      have hv1 : ρ₁ k₁ (v₁ : V₁) = (v₁ : V₁) := (mem_invariants _ _).1 v₁.property ⟨k₁, hk₁⟩
      have hv2 : ρ₂ k₂ (v₂ : V₂) = (v₂ : V₂) := (mem_invariants _ _).1 v₂.property ⟨k₂, hk₂⟩
      change ρ₁ q₁.out (ρ₁ k₁ (v₁ : V₁)) ⊗ₜ ρ₂ q₂.out (ρ₂ k₂ (v₂ : V₂)) = _
      rw [hv1, hv2]
    rw [hF_eq, heρ, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      mul_comm (f₁ q₁.out), mul_smul, TensorProduct.smul_tmul']
  have hSK_sub : SK ⊆ (S₁ ×ˢ S₂).map qProd.toEmbedding := by
    intro q hq
    have hFq : F q.out ≠ 0 := by simpa [SK] using hq
    obtain ⟨⟨⟨k₁, k₂⟩, hk₁, hk₂⟩, hk⟩ :=
      QuotientGroup.mk_out_eq_mul K ((qProd.symm q).1.out, (qProd.symm q).2.out)
    have hout : q.out = ((qProd.symm q).1.out * k₁, (qProd.symm q).2.out * k₂) := by
      have hq' : qProd (qProd.symm q) = q := qProd.apply_symm_apply q
      rw [← hq']
      change (QuotientGroup.mk (s := K) ((qProd.symm q).1.out, (qProd.symm q).2.out)).out = _
      simpa using hk
    have hF_eq : F q.out = f₁ (qProd.symm q).1.out * f₂ (qProd.symm q).2.out := by
      rw [hout]; exact congrArg₂ (· * ·) (hK₁bi k₁ hk₁ _).2 (hK₂bi k₂ hk₂ _).2
    rw [hF_eq] at hFq
    refine Finset.mem_map.mpr ⟨qProd.symm q,
      Finset.mem_product.mpr ⟨hS₁ _ (left_ne_zero_of_mul hFq),
        hS₂ _ (right_ne_zero_of_mul hFq)⟩, qProd.apply_symm_apply q⟩
  have hsum_eq : ∑ q ∈ SK, e (F q.out • ρ (p q.out) v) =
      ∑ q ∈ (S₁ ×ˢ S₂).map qProd.toEmbedding, e (F q.out • ρ (p q.out) v) := by
    refine Finset.sum_subset hSK_sub fun q _ hq => ?_
    have hFq : F q.out = 0 := by by_contra hne; exact hq (hSK q hne)
    simp [hFq]
  rw [hsum_eq, Finset.sum_map]
  have hsum_prod :
      ∑ x ∈ S₁ ×ˢ S₂, e (F (qProd.toEmbedding x).out • ρ (p (qProd.toEmbedding x).out) v) =
        (∑ q₁ ∈ S₁, f₁ q₁.out • ρ₁ q₁.out (v₁ : V₁)) ⊗ₜ
          (∑ q₂ ∈ S₂, f₂ q₂.out • ρ₂ q₂.out (v₂ : V₂)) := by
    rw [Finset.sum_product, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun q₂ _ => hqProd_term q₁ q₂
  rw [hsum_prod, Representation.heckeOp_apply_eq_finset_sum ρ₁ S₁ hS₁ v₁,
    Representation.heckeOp_apply_eq_finset_sum ρ₂ S₂ hS₂ v₂,
    ← Complex.coe_smul, ← Complex.coe_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    Complex.ofReal_mul, mul_comm (((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal : ℂ),
    mul_smul, TensorProduct.smul_tmul']

omit [T2Space G₁] [SecondCountableTopology G₁] [T2Space G₂] [SecondCountableTopology G₂] in
open Classical in
/-- Trace multiplicativity `tr ρ(FM) = tr ρ₁(f₁) * tr ρ₂(f₂)` for the fibre pushforward `FM`. -/
private theorem traceOf_fibrePushforward_eq
    {p : G₁ × G₂ →* M} (hp : IsOpenQuotientMap p)
    {ρ : Representation ℂ M V} (hρ : ρ.IsAdmissible)
    {ρ₁ : Representation ℂ G₁ V₁} (hρ₁ : ρ₁.IsAdmissible)
    {ρ₂ : Representation ℂ G₂ V₂} (hρ₂ : ρ₂.IsAdmissible)
    (e : Representation.Equiv (ρ.comp p) (ρ₁.externalTensor ρ₂))
    {K₁ : Subgroup G₁} (hK₁o : IsOpen (K₁ : Set G₁)) (hK₁c : IsCompact (K₁ : Set G₁))
    {K₂ : Subgroup G₂} (hK₂o : IsOpen (K₂ : Set G₂)) (hK₂c : IsCompact (K₂ : Set G₂))
    {f₁ : G₁ → ℂ} (hf₁ : f₁ ∈ testFunctions G₁) (hK₁bi : IsBiInvariant K₁ f₁)
    {f₂ : G₂ → ℂ} (hf₂ : f₂ ∈ testFunctions G₂) (hK₂bi : IsBiInvariant K₂ f₂)
    {FM : M → ℂ} (hFM : FM ∈ testFunctions M)
    (hFMbi : IsBiInvariant ((K₁.prod K₂).map p) FM)
    (hcoset_val : ∀ m₀ : M,
      ((Measure.haar : Measure M) (((K₁.prod K₂).map p : Subgroup M) : Set M)).toReal * FM m₀ =
        ((Measure.haar : Measure G₁) (K₁ : Set G₁)).toReal *
          ((Measure.haar : Measure G₂) (K₂ : Set G₂)).toReal *
          ∑ᶠ q : (G₁ × G₂) ⧸ (K₁.prod K₂),
            if QuotientGroup.mk (s := (K₁.prod K₂).map p) (p q.out) =
                QuotientGroup.mk (s := (K₁.prod K₂).map p) m₀
            then f₁ q.out.1 * f₂ q.out.2 else 0) :
    Representation.traceOf ρ FM =
      Representation.traceOf ρ₁ f₁ * Representation.traceOf ρ₂ f₂ := by
  have := hρ.1
  have := hρ₁.1
  have := hρ₂.1
  have : Representation.IsSmooth (ρ.comp p) := IsSmooth.comp (ρ := ρ) hp.continuous
  have : Representation.IsSmooth (ρ₁.externalTensor ρ₂) :=
    IsSmooth.of_injective e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective
  set K := K₁.prod K₂
  set KM := K.map p
  have hKo : IsOpen (K : Set (G₁ × G₂)) := by rw [Subgroup.coe_prod]; exact hK₁o.prod hK₂o
  have hKc : IsCompact (K : Set (G₁ × G₂)) := by rw [Subgroup.coe_prod]; exact hK₁c.prod hK₂c
  have hKMo : IsOpen (KM : Set M) := by rw [Subgroup.coe_map]; exact hp.isOpenMap _ hKo
  have hKMc : IsCompact (KM : Set M) := by rw [Subgroup.coe_map]; exact hKc.image hp.continuous
  have : CompactSpace K₁ := isCompact_iff_compactSpace.1 hK₁c
  have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂c
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : CompactSpace KM := isCompact_iff_compactSpace.1 hKMc
  have := hρ₁.2 K₁ hK₁o hK₁c
  have := hρ₂.2 K₂ hK₂o hK₂c
  have hDM : Representation.TraceDatum ρ FM KM :=
    ⟨hKMo, hKMc, hFMbi, hρ.2 KM hKMo hKMc, fun v hv =>
      heckeOp_mem_invariants ρ hKMo hFM.2 (fun g k hk => (hFMbi k hk g).2)
        (fun l hl g => (hFMbi l hl g).1) hv⟩
  have hD₁ : Representation.TraceDatum ρ₁ f₁ K₁ :=
    ⟨hK₁o, hK₁c, hK₁bi, hρ₁.2 K₁ hK₁o hK₁c, fun v hv =>
      heckeOp_mem_invariants ρ₁ hK₁o hf₁.2 (fun g k hk => (hK₁bi k hk g).2)
        (fun l hl g => (hK₁bi l hl g).1) hv⟩
  have hD₂ : Representation.TraceDatum ρ₂ f₂ K₂ :=
    ⟨hK₂o, hK₂c, hK₂bi, hρ₂.2 K₂ hK₂o hK₂c, fun v hv =>
      heckeOp_mem_invariants ρ₂ hK₂o hf₂.2 (fun g k hk => (hK₂bi k hk g).2)
        (fun l hl g => (hK₂bi l hl g).1) hv⟩
  rw [Representation.traceOf_eq ρ hFM KM hDM,
    Representation.traceOf_eq ρ₁ hf₁ K₁ hD₁,
    Representation.traceOf_eq ρ₂ hf₂ K₂ hD₂,
    ← LinearMap.trace_tensorProduct']
  have hinv_eq : invariants (ρ.comp KM.subtype) = invariants ((ρ.comp p).comp K.subtype) :=
    (invariants_comp_comp_subtype ρ p K).symm
  let E : ↥(invariants (ρ.comp KM.subtype)) ≃ₗ[ℂ]
      ↥(invariants (ρ₁.comp K₁.subtype)) ⊗[ℂ] ↥(invariants (ρ₂.comp K₂.subtype)) :=
    ((LinearEquiv.ofEq _ _ hinv_eq).trans (e.res K.subtype).invariantsLinearEquiv).trans
      (fixedTensorEquiv ρ₁ ρ₂ K₁ K₂).symm
  rw [← LinearMap.trace_conj' _ E]
  refine congrArg _ (TensorProduct.ext' fun v₁ v₂ => ?_)
  apply E.symm.injective
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  apply e.toLinearEquiv.injective
  have hE_val : ∀ (u₁ : ↥(invariants (ρ₁.comp K₁.subtype)))
      (u₂ : ↥(invariants (ρ₂.comp K₂.subtype))),
      e ((E.symm (u₁ ⊗ₜ u₂) : ↥(invariants (ρ.comp KM.subtype))) : V) =
        (u₁ : V₁) ⊗ₜ (u₂ : V₂) := fun u₁ u₂ => by
    have h1 :
        (fixedTensorEquiv ρ₁ ρ₂ K₁ K₂ (u₁ ⊗ₜ u₂) : V₁ ⊗[ℂ] V₂) = (u₁ : V₁) ⊗ₜ (u₂ : V₂) := by
      change ((ρ₁.externalTensor ρ₂).fixedProj (K₁.prod K₂) ((u₁ : V₁) ⊗ₜ (u₂ : V₂)) :
        V₁ ⊗[ℂ] V₂) = _
      rw [fixedProj_externalTensor, TensorProduct.map_tmul]
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, fixedProj_apply_coe]
    exact (congrArg Subtype.val
      ((e.res K.subtype).invariantsLinearEquiv.apply_symm_apply _)).trans h1
  change e (heckeOp ρ FM KM (E.symm (v₁ ⊗ₜ v₂) : V)) =
    e ((E.symm (⟨heckeOp ρ₁ f₁ K₁ v₁, hD₁.2.2.2.2 v₁ v₁.property⟩ ⊗ₜ
      ⟨heckeOp ρ₂ f₂ K₂ v₂, hD₂.2.2.2.2 v₂ v₂.property⟩) :
        ↥(invariants (ρ.comp KM.subtype))) : V)
  rw [hE_val]
  exact map_heckeOp_fibrePushforward e hK₁o hK₂o hf₁ hK₁bi hf₂ hK₂bi hFM hKMo
    hcoset_val v₁ v₂ (E.symm (v₁ ⊗ₜ v₂)).property (hE_val v₁ v₂)

/-- **Character of the first factor of an external tensor product**: given a central open quotient
`p : G₁ × G₂ →* M`, admissible representations with `ρ ∘ p ≃ ρ₁ ⊠ ρ₂`, a character function `θ` of
`ρ`, and a test function `f₂` on `G₂` with `tr ρ₂(f₂) ≠ 0`, the averaged function
`θ₁(g₁) = (tr ρ₂(f₂))⁻¹ ∫_{G₂} f₂(g₂) θ(p(g₁, g₂)) dg₂` is a character function of `ρ₁`. -/
theorem isCharacterOf_of_equiv_externalTensor
    (hG₁ : ∀ U ∈ 𝓝 (1 : G₁), ∃ K : Subgroup G₁,
      IsOpen (K : Set G₁) ∧ IsCompact (K : Set G₁) ∧ (K : Set G₁) ⊆ U)
    (hG₂ : ∀ U ∈ 𝓝 (1 : G₂), ∃ K : Subgroup G₂,
      IsOpen (K : Set G₂) ∧ IsCompact (K : Set G₂) ∧ (K : Set G₂) ⊆ U)
    {p : G₁ × G₂ →* M} (hp : IsOpenQuotientMap p)
    (hcent : ∀ z ∈ p.ker, ∀ x : G₁ × G₂, z * x = x * z)
    {ρ : Representation ℂ M V} (hρ : ρ.IsAdmissible)
    {ρ₁ : Representation ℂ G₁ V₁} (hρ₁ : ρ₁.IsAdmissible)
    {ρ₂ : Representation ℂ G₂ V₂} (hρ₂ : ρ₂.IsAdmissible)
    (e : Representation.Equiv (ρ.comp p) (ρ₁.externalTensor ρ₂))
    {θ : M → ℂ} (hθ : ρ.IsCharacterOf θ)
    {f₂ : G₂ → ℂ} (hf₂ : f₂ ∈ testFunctions G₂)
    (ht₂ : Representation.traceOf ρ₂ f₂ ≠ 0) :
    ρ₁.IsCharacterOf fun g₁ =>
      (Representation.traceOf ρ₂ f₂)⁻¹ *
        ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂(Measure.haar : Measure G₂) := by
  set μ₁ : Measure G₁ := Measure.haar
  set μ₂ : Measure G₂ := Measure.haar
  set μP : Measure (G₁ × G₂) := μ₁.prod μ₂
  obtain ⟨μZ, _, c, -, hctop, hlin⟩ := exists_lintegral_central_quotient hp hcent μP
  let s : M → G₁ × G₂ := Function.surjInv hp.surjective
  have hs : ∀ m, p (s m) = m := Function.surjInv_eq hp.surjective
  have hθp_loc : LocallyIntegrable (θ ∘ p) μP :=
    locallyIntegrable_comp_of_central_quotient hp hcent μP hθ.1
  set t₂ : ℂ := Representation.traceOf ρ₂ f₂
  refine ⟨locallyIntegrable_characterFactor hθp_loc hf₂ t₂, fun f₁ hf₁ => ?_⟩
  obtain ⟨K₁, hK₁o, hK₁c, hK₁bi⟩ := exists_biInvariant hG₁ hf₁
  obtain ⟨K₂, hK₂o, hK₂c, hK₂bi⟩ := exists_biInvariant hG₂ hf₂
  set K : Subgroup (G₁ × G₂) := K₁.prod K₂
  have hKo : IsOpen (K : Set (G₁ × G₂)) := by rw [Subgroup.coe_prod]; exact hK₁o.prod hK₂o
  set KM : Subgroup M := K.map p
  have hKMo : IsOpen (KM : Set M) := by rw [Subgroup.coe_map]; exact hp.isOpenMap _ hKo
  let F : G₁ × G₂ → ℂ := fun x => f₁ x.1 * f₂ x.2
  have hFc : Continuous F := (hf₁.1.continuous.comp continuous_fst).mul
    (hf₂.1.continuous.comp continuous_snd)
  have hFcs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    (hf₁.2.prod hf₂.2) fun x hx =>
      ⟨subset_tsupport f₁ (left_ne_zero_of_mul hx), subset_tsupport f₂ (right_ne_zero_of_mul hx)⟩
  have hFbi : IsBiInvariant K F := fun ⟨k₁, k₂⟩ ⟨hk₁, hk₂⟩ ⟨g₁, g₂⟩ =>
    ⟨congrArg₂ (· * ·) (hK₁bi k₁ hk₁ g₁).1 (hK₂bi k₂ hk₂ g₂).1,
     congrArg₂ (· * ·) (hK₁bi k₁ hk₁ g₁).2 (hK₂bi k₂ hk₂ g₂).2⟩
  let FM : M → ℂ := fun m => (c.toReal : ℂ) * ∫ z : ↥p.ker, F (s m * (z : G₁ × G₂)) ∂μZ
  have hFM_fib : ∀ x : G₁ × G₂,
      FM (p x) = (c.toReal : ℂ) * ∫ z : ↥p.ker, F (x * (z : G₁ × G₂)) ∂μZ := fun x => by
    refine congrArg ((c.toReal : ℂ) * ·) ?_
    let z₀ : ↥p.ker := ⟨(s (p x))⁻¹ * x, by
      change p ((s (p x))⁻¹ * x) = 1; rw [map_mul, map_inv, hs, inv_mul_cancel]⟩
    have heq : (fun z : ↥p.ker => F (x * (z : G₁ × G₂))) =
        fun z => F (s (p x) * ((z₀ * z : ↥p.ker) : G₁ × G₂)) := funext fun z => by
      change F (x * z.val) = F (s (p x) * ((s (p x))⁻¹ * x * z.val))
      rw [← mul_assoc, mul_inv_cancel_left]
    rw [heq]
    exact (integral_mul_left_eq_self (μ := μZ)
      (fun w : ↥p.ker => F (s (p x) * (w : G₁ × G₂))) z₀).symm
  have hFMbi : IsBiInvariant KM FM := by
    rintro _ ⟨k, hk, rfl⟩ m
    rw [← hs m, ← map_mul, ← map_mul, hFM_fib, hFM_fib, hFM_fib]
    refine ⟨congrArg _ (integral_congr_ae (.of_forall fun z => ?_)),
      congrArg _ (integral_congr_ae (.of_forall fun z => ?_))⟩
    · dsimp only; rw [mul_assoc]; exact (hFbi k hk _).1
    · dsimp only; rw [mul_assoc, ← hcent z.val z.property k, ← mul_assoc]; exact (hFbi k hk _).2
  have hFM_mem : FM ∈ testFunctions M :=
    mem_testFunctions_of_mul_right hKMo (fun m k hk => (hFMbi k hk m).2)
      (hFcs.isCompact.image hp.continuous) fun m hm => by
        by_contra hnot
        refine hm (mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun z => ?_)))
        exact image_eq_zero_of_notMem_tsupport fun hmem => hnot ⟨s m * (z : G₁ × G₂), hmem, by
          rw [map_mul, MonoidHom.mem_ker.mp z.property, mul_one, hs]⟩
  have hFθ_int : Integrable (fun x : G₁ × G₂ => F x * θ (p x)) μP :=
    hθp_loc.integrable_smul_left_of_hasCompactSupport hFc hFcs
  have hFub : ∫ g₁, (t₂⁻¹ * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂μ₂) * f₁ g₁ ∂μ₁ =
      t₂⁻¹ * ∫ x, F x * θ (p x) ∂μP := by
    have hrearr : (fun g₁ => (t₂⁻¹ * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂μ₂) * f₁ g₁) =
        fun g₁ => t₂⁻¹ * ∫ g₂, F (g₁, g₂) * θ (p (g₁, g₂)) ∂μ₂ := funext fun g₁ => by
      rw [mul_comm _ (f₁ g₁), ← mul_assoc, mul_comm (f₁ g₁) t₂⁻¹, mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g₂ => ?_)
      simp [F, mul_assoc]
    rw [hrearr, integral_const_mul, ← integral_prod _ hFθ_int]
  have hpush_θ : ∫ x, F x * θ (p x) ∂μP = ∫ m, θ m * FM m ∂(Measure.haar : Measure M) := by
    rw [integral_mul_comp_eq_integral_fibrePushforward hp hcent μP μZ hctop hlin s hs hFc hFcs hθ.1]
    exact integral_congr_ae (.of_forall fun m => mul_comm _ _)
  have hcoset := measure_mul_fibrePushforward_eq hp hcent μZ hctop hlin s hs hK₁o hK₁c hK₂o hK₂c
    hFc hFcs hFbi (fun _ => rfl) hFMbi
  have htr_FM := traceOf_fibrePushforward_eq hp hρ hρ₁ hρ₂ e hK₁o hK₁c hK₂o hK₂c hf₁ hK₁bi
    hf₂ hK₂bi hFM_mem hFMbi hcoset
  rw [hFub, hpush_θ, hθ.2 FM hFM_mem, htr_FM, mul_comm _ t₂, ← mul_assoc,
    inv_mul_cancel₀ ht₂, one_mul]

omit [IsTopologicalGroup G₁] [T2Space G₁] [SecondCountableTopology G₁]
  [MeasurableSpace G₁] [BorelSpace G₁] [T2Space G₂] [SecondCountableTopology G₂]
  [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
/-- **Continuity of the averaged character factor**: if `θ` is continuous on `U_M`, `U₁` is open,
and `p (g₁, g₂) ∈ U_M` for all `g₁ ∈ U₁` and `g₂ ∈ tsupport f₂`, then
`g₁ ↦ c * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) dg₂` is continuous on `U₁`. -/
theorem continuousOn_characterFactor
    {p : G₁ × G₂ →* M} (hpc : Continuous p)
    {θ : M → ℂ} {U_M : Set M} (hθ : ContinuousOn θ U_M)
    {U₁ : Set G₁} (hU₁ : IsOpen U₁)
    {f₂ : G₂ → ℂ} (hf₂ : f₂ ∈ testFunctions G₂)
    (hmaps : ∀ g₁ ∈ U₁, ∀ g₂ ∈ tsupport f₂, p (g₁, g₂) ∈ U_M) (c : ℂ) :
    ContinuousOn (fun g₁ => c * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂(Measure.haar : Measure G₂)) U₁ := by
  have hsupp_cl : IsClosed (Function.support f₂) := by
    have hpre : Function.support f₂ = (f₂ ⁻¹' {0})ᶜ := by ext x; simp
    rw [hpre]
    exact (hf₂.1 {0}).isClosed_compl
  have htsupp_open : IsOpen (tsupport f₂) := by
    rw [tsupport, hsupp_cl.closure_eq]
    exact hf₂.1 ({0}ᶜ)
  intro g₀ hg₀
  obtain ⟨N₁, hN₁c, hN₁int, hN₁sub⟩ := exists_compact_subset hU₁ hg₀
  have hN₁nhds : N₁ ∈ 𝓝 g₀ := mem_interior_iff_mem_nhds.1 hN₁int
  have hcont_prod : ContinuousOn
      (Function.uncurry fun g₁ g₂ => f₂ g₂ * θ (p (g₁, g₂))) (N₁ ×ˢ Set.univ) := by
    rintro ⟨g₁, g₂⟩ ⟨hg₁, -⟩
    by_cases hg₂ : g₂ ∈ tsupport f₂
    · have h1 : ContinuousOn (fun q : G₁ × G₂ => f₂ q.2 * θ (p q)) (U₁ ×ˢ tsupport f₂) :=
        (hf₂.1.continuous.comp continuous_snd).continuousOn.mul
          (hθ.comp hpc.continuousOn fun q hq => hmaps q.1 hq.1 q.2 hq.2)
      exact (h1.continuousAt ((hU₁.prod htsupp_open).mem_nhds ⟨hN₁sub hg₁, hg₂⟩)).continuousWithinAt
    · have hopen : IsOpen (Set.univ ×ˢ (tsupport f₂)ᶜ : Set (G₁ × G₂)) :=
        isOpen_univ.prod (isClosed_tsupport f₂).isOpen_compl
      have h0 : (fun q : G₁ × G₂ => f₂ q.2 * θ (p q)) =ᶠ[𝓝 (g₁, g₂)] 0 := by
        filter_upwards [hopen.mem_nhds ⟨trivial, hg₂⟩] with q hq
        simp [image_eq_zero_of_notMem_tsupport hq.2]
      exact (continuousAt_const.congr h0.symm).continuousWithinAt
  have hint_cont :
      ContinuousOn (fun g₁ => ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂(Measure.haar : Measure G₂)) N₁ := by
    refine continuousOn_integral_of_compact_support hf₂.2 hcont_prod ?_
    intro g₁ g₂ _ hg₂
    rw [image_eq_zero_of_notMem_tsupport hg₂, zero_mul]
  exact ((continuousOn_const.mul hint_cont).continuousAt hN₁nhds).continuousWithinAt

end ExternalTensorCharacter

end GSpinGGP
