/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FixedTrace

/-!
# Character of a factor of an external tensor product

Let `p : G₁ × G₂ →* M` be a continuous open homomorphism of locally compact Hausdorff second
countable groups, `G₁`, `G₂` with bases of compact open subgroups.  If `ρ`, `ρ₁`, `ρ₂` are
admissible with `ρ ∘ p ≃ ρ₁ ⊠ ρ₂`, `θ` is a character function of `ρ`, and `f₂` is a test function
on `G₂` with `tr ρ₂(f₂) ≠ 0`, then

  `θ₁(g₁) = (tr ρ₂(f₂))⁻¹ ∫_{G₂} f₂(g₂) θ(p(g₁, g₂)) dg₂`

is a character function of `ρ₁` (`isCharacterOf_of_equiv_externalTensor`), continuous on `U₁` if
`θ` is continuous on `U_M ⊇ p(U₁ × tsupport f₂)` (`continuousOn_characterFactor`).

Proof: `p` carries Haar measure on a coset `xK`, `K` compact open, to a multiple of Haar measure
on `p(x)p(K)` (`exists_map_restrict_smul_eq`), so test functions push forward along `p`
(`exists_pushforward_testFunctions`); and `tr ρ(f) = ∫ f(g) tr(e_K ρ(g) | V^K) dg`
(`traceOf_eq_integral_fixedTrace`), where the integrand is multiplicative
(`Representation.fixedTrace_externalTensor`).
-/

noncomputable section

open MeasureTheory Topology Filter Representation
open scoped ENNReal Pointwise TensorProduct

namespace GSpinGGP

/-! ## 1. Pushforward of test functions along an open homomorphism -/

section Pushforward

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

omit [SecondCountableTopology M] in
private theorem restrict_smul_eq_map (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (S : Set G) :
    μ.restrict (x • S) = (μ.restrict S).map (x * ·) := by
  have h := (measurableEmbedding_mulLeft x).restrict_map μ (x • S)
  rwa [map_mul_left_eq_self, show (x * ·) ⁻¹' (x • S) = S from by
    ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]] at h

/-- A continuous open homomorphism `p` carries the restriction of a Haar measure to `xK`, `K`
compact open, to a finite multiple (independent of `x`) of the restriction to `p(x)p(K)`. -/
theorem exists_map_restrict_smul_eq {p : G →* M} (hpc : Continuous p) (hpo : IsOpenMap p)
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure M) [ν.IsHaarMeasure]
    {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) :
    ∃ r : ℝ≥0∞, r ≠ ⊤ ∧ ∀ x : G, (μ.restrict (x • (K : Set G))).map p =
      r • ν.restrict (p x • ((K.map p : Subgroup M) : Set M)) := by
  have hKMo : IsOpen ((K.map p : Subgroup M) : Set M) := by
    rw [Subgroup.coe_map]; exact hpo _ hKo
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : CompactSpace ↥(K.map p) := isCompact_iff_compactSpace.1
    (by rw [Subgroup.coe_map]; exact hKc.image hpc)
  have : SecondCountableTopology ↥(K.map p) := IsEmbedding.subtypeVal.secondCountableTopology
  let φ : K →* ↥(K.map p) := p.subgroupMap K
  have hφ : Continuous φ := (hpc.comp continuous_subtypeVal).subtype_mk _
  let μK : Measure K := μ.comap K.subtype
  let νK : Measure ↥(K.map p) := ν.comap (K.map p).subtype
  have : μK.IsHaarMeasure := .comap (mH := inferInstance) μ hKo.isOpenEmbedding_subtypeVal
  have : νK.IsHaarMeasure := .comap (mH := inferInstance) ν hKMo.isOpenEmbedding_subtypeVal
  have : (μK.map φ).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure μK φ hφ (p.subgroupMap_surjective K)
  -- the case `x = 1`, by uniqueness of Haar measure on the compact group `p(K)`
  have h1 : (μ.restrict K).map p =
      (Measure.haarScalarFactor (μK.map φ) νK : ℝ≥0∞) •
        ν.restrict ((K.map p : Subgroup M) : Set M) := by
    rw [← map_comap_subtypeVal hKo.measurableSet, ← map_comap_subtypeVal hKMo.measurableSet,
      Measure.map_map hpc.measurable measurable_subtypeVal,
      ← Measure.map_smul _ measurable_subtypeVal.aemeasurable]
    have h := Measure.isMulLeftInvariant_eq_smul (μK.map φ) νK
    exact (Measure.map_map measurable_subtypeVal hφ.measurable).symm.trans
      (congrArg (Measure.map Subtype.val) h)
  refine ⟨(Measure.haarScalarFactor (μK.map φ) νK : ℝ≥0∞), ENNReal.coe_ne_top, fun x => ?_⟩
  rw [restrict_smul_eq_map, restrict_smul_eq_map,
    ← Measure.map_smul _ (measurable_const_mul _).aemeasurable, ← h1,
    Measure.map_map hpc.measurable (measurable_const_mul x),
    Measure.map_map (measurable_const_mul _) hpc.measurable]
  exact congrArg (Measure.map · _) (funext fun y => map_mul p x y)

/-- Local integrability pulls back along a continuous open homomorphism, if the source has a
compact open subgroup. -/
theorem locallyIntegrable_comp_of_isOpenMap {p : G →* M} (hpc : Continuous p) (hpo : IsOpenMap p)
    (μ : Measure G) [μ.IsHaarMeasure] {ν : Measure M} [ν.IsHaarMeasure]
    {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {h : M → ℂ} (hh : LocallyIntegrable h ν) : LocallyIntegrable (h ∘ p) μ := by
  obtain ⟨r, hr, hmap⟩ := exists_map_restrict_smul_eq hpc hpo μ ν hKo hKc
  refine fun x => ⟨x • (K : Set G), (hKo.smul x).mem_nhds ⟨1, K.one_mem, mul_one x⟩, ?_⟩
  have hi : Integrable h ((μ.restrict (x • (K : Set G))).map p) := by
    rw [hmap]
    refine (hh.integrableOn_isCompact ?_).smul_measure hr
    rw [Subgroup.coe_map]
    exact (hKc.image hpc).smul (p x)
  exact hi.comp_measurable hpc.measurable

/-- **Pushforward of test functions**: along a continuous open homomorphism `p : G →* M`, every
test function `F` on `G` has a test function `P` on `M` with `∫ F (h ∘ p) = ∫ P h` for all
locally integrable `h`. -/
theorem exists_pushforward_testFunctions {p : G →* M} (hpc : Continuous p) (hpo : IsOpenMap p)
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure M) [ν.IsHaarMeasure]
    {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {F : G → ℂ} (hF : F ∈ testFunctions G) (hFK : ∀ g, ∀ k ∈ K, F (g * k) = F g) :
    ∃ P ∈ testFunctions M, ∀ h : M → ℂ, LocallyIntegrable h ν →
      ∫ x, F x * h (p x) ∂μ = ∫ m, P m * h m ∂ν := by
  classical
  obtain ⟨r, hr, hmap⟩ := exists_map_restrict_smul_eq hpc hpo μ ν hKo hKc
  set KM : Subgroup M := K.map p
  have hKMo : IsOpen (KM : Set M) := by rw [Subgroup.coe_map]; exact hpo _ hKo
  have hKMc : IsCompact (KM : Set M) := by rw [Subgroup.coe_map]; exact hKc.image hpc
  set S := (finite_setOf_out_ne_zero hKo hF.2).toFinset
  have hmem : ∀ (c : G ⧸ K) x, x ∈ c.out • (K : Set G) ↔ (x : G ⧸ K) = c := fun c x => by
    rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  -- `F = ∑ F(c) 1_{cK}`
  have hsum : ∀ x, F x = ∑ c ∈ S, (c.out • (K : Set G)).indicator (fun _ => F c.out) x := by
    intro x
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
    have hx : F (x : G ⧸ K).out = F x := by rw [hk, hFK x k k.property]
    simp only [Set.indicator_apply, hmem, Finset.sum_ite_eq, hx]
    split_ifs with h
    · rfl
    · by_contra hne; exact h (by simpa [S, hx] using hne)
  refine ⟨∑ c ∈ S, (r.toReal * F c.out : ℂ) • (p c.out • (KM : Set M)).indicator 1,
    Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_, fun h hh => ?_⟩
  · refine mem_testFunctions_of_mul_right hKMo (fun g k hk => ?_) (hKMc.smul (p c.out))
      fun x hx => Set.mem_of_indicator_ne_zero hx
    simp only [Set.indicator_apply, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← mul_assoc,
      SetLike.mem_coe, KM.mul_mem_cancel_right hk, Pi.one_apply]
  · have hh' := locallyIntegrable_comp_of_isOpenMap hpc hpo μ hKo hKc hh
    have e1 : ∀ c : G ⧸ K,
        (fun x => (c.out • (K : Set G)).indicator (fun _ => F c.out) x * h (p x)) =
        (c.out • (K : Set G)).indicator fun x => F c.out * h (p x) := fun c => by
      funext x; by_cases hx : x ∈ c.out • (K : Set G) <;> simp [hx]
    have e2 : ∀ c : G ⧸ K,
        (fun m => r.toReal * F c.out * (p c.out • (KM : Set M)).indicator 1 m * h m) =
        (p c.out • (KM : Set M)).indicator fun m => r.toReal * F c.out * h m := fun c => by
      funext m; by_cases hm : m ∈ p c.out • (KM : Set M) <;> simp [hm]
    have m1 : ∀ c : G ⧸ K, MeasurableSet (c.out • (K : Set G)) := fun c =>
      (hKo.smul c.out).measurableSet
    have m2 : ∀ c : G ⧸ K, MeasurableSet (p c.out • (KM : Set M)) := fun c =>
      (hKMo.smul (p c.out)).measurableSet
    have eL : ∀ x, F x * h (p x) =
        ∑ c ∈ S, (c.out • (K : Set G)).indicator (fun x => F c.out * h (p x)) x := fun x => by
      conv_lhs => rw [hsum x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => congrFun (e1 c) x
    have eR : ∀ m,
        (∑ c ∈ S, (r.toReal * F c.out : ℂ) • (p c.out • (KM : Set M)).indicator 1) m * h m =
        ∑ c ∈ S, (p c.out • (KM : Set M)).indicator (fun m => r.toReal * F c.out * h m) m := by
      intro m
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => congrFun (e2 c) m
    simp only [eL, eR]
    rw [integral_finsetSum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_indicator (m1 c), integral_indicator (m2 c), integral_const_mul,
        integral_const_mul, ← integral_map (φ := p) hpc.aemeasurable, hmap, integral_smul_measure,
        Complex.real_smul]
      · ring
      · rw [hmap]
        exact hh.aestronglyMeasurable.restrict.smul_measure r
    · intro c _
      rw [integrable_indicator_iff (m2 c)]
      exact (hh.integrableOn_isCompact (hKMc.smul _)).const_mul _
    · intro c _
      rw [integrable_indicator_iff (m1 c)]
      exact (hh'.integrableOn_isCompact (hKc.smul _)).const_mul _

end Pushforward

/-! ## 2. The character function of the first factor -/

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

omit [T2Space G₁] [T2Space G₂] [T2Space M] [SecondCountableTopology M] in
/-- **Trace on a pushforward**: for `p : G₁ × G₂ →* M` continuous and open with
`ρ ∘ p ≃ ρ₁ ⊠ ρ₂` and `P` the pushforward of `f₁ ⊗ f₂` (in the sense of
`exists_pushforward_testFunctions`), `tr ρ(P) = tr ρ₁(f₁) tr ρ₂(f₂)`. -/
private theorem traceOf_pushforward_eq_mul
    (hG₁ : ∀ U ∈ 𝓝 (1 : G₁), ∃ K : Subgroup G₁,
      IsOpen (K : Set G₁) ∧ IsCompact (K : Set G₁) ∧ (K : Set G₁) ⊆ U)
    (hG₂ : ∀ U ∈ 𝓝 (1 : G₂), ∃ K : Subgroup G₂,
      IsOpen (K : Set G₂) ∧ IsCompact (K : Set G₂) ∧ (K : Set G₂) ⊆ U)
    {p : G₁ × G₂ →* M} (hpc : Continuous p) (hpo : IsOpenMap p)
    {ρ : Representation ℂ M V} (hρ : ρ.IsAdmissible)
    {ρ₁ : Representation ℂ G₁ V₁} (hρ₁ : ρ₁.IsAdmissible)
    {ρ₂ : Representation ℂ G₂ V₂} (hρ₂ : ρ₂.IsAdmissible)
    (e : Representation.Equiv (ρ.comp p) (ρ₁.externalTensor ρ₂))
    {f₁ : G₁ → ℂ} (hf₁ : f₁ ∈ testFunctions G₁) {f₂ : G₂ → ℂ} (hf₂ : f₂ ∈ testFunctions G₂)
    {P : M → ℂ} (hP : P ∈ testFunctions M)
    (hPint : ∀ h : M → ℂ, LocallyIntegrable h (Measure.haar : Measure M) →
      ∫ x, f₁ x.1 * f₂ x.2 * h (p x) ∂((Measure.haar : Measure G₁).prod
          (Measure.haar : Measure G₂)) =
        ∫ m, P m * h m ∂(Measure.haar : Measure M)) :
    Representation.traceOf ρ P =
      Representation.traceOf ρ₁ f₁ * Representation.traceOf ρ₂ f₂ := by
  have := hρ.1
  have := hρ₁.1
  have := hρ₂.1
  have : Representation.IsSmooth (ρ.comp p) := IsSmooth.comp (ρ := ρ) hpc
  have : (ρ₁.externalTensor ρ₂).IsSmooth :=
    IsSmooth.of_injective e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective
  -- `K₁`, `K₂` small enough that `f₁`, `f₂`, `P` are bi-invariant under `K₁`, `K₂`, `p(K₁ × K₂)`
  have hM : ∀ U ∈ 𝓝 (1 : M), ∃ (K₁ : Subgroup G₁) (K₂ : Subgroup G₂),
      IsOpen (K₁ : Set G₁) ∧ IsCompact (K₁ : Set G₁) ∧
      IsOpen (K₂ : Set G₂) ∧ IsCompact (K₂ : Set G₂) ∧
      IsBiInvariant K₁ f₁ ∧ IsBiInvariant K₂ f₂ ∧
      (((K₁.prod K₂).map p : Subgroup M) : Set M) ⊆ U := by
    intro U hU
    obtain ⟨L₁, hL₁o, -, hL₁⟩ := exists_biInvariant hG₁ hf₁
    obtain ⟨L₂, hL₂o, -, hL₂⟩ := exists_biInvariant hG₂ hf₂
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := mem_nhds_prod_iff.1
      (hpc.continuousAt.preimage_mem_nhds (x := (1 : G₁ × G₂)) (by rwa [map_one]))
    obtain ⟨K₁, hK₁o, hK₁c, hK₁⟩ := hG₁ _ (inter_mem hU₁ (hL₁o.mem_nhds L₁.one_mem))
    obtain ⟨K₂, hK₂o, hK₂c, hK₂⟩ := hG₂ _ (inter_mem hU₂ (hL₂o.mem_nhds L₂.one_mem))
    refine ⟨K₁, K₂, hK₁o, hK₁c, hK₂o, hK₂c, fun k hk => hL₁ k (hK₁ hk).2,
      fun k hk => hL₂ k (hK₂ hk).2, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hU₁₂ ⟨(hK₁ hk.1).1, (hK₂ hk.2).1⟩
  have hprod : ∀ {K₁ : Subgroup G₁} {K₂ : Subgroup G₂},
      IsOpen (K₁ : Set G₁) → IsCompact (K₁ : Set G₁) →
      IsOpen (K₂ : Set G₂) → IsCompact (K₂ : Set G₂) →
      IsCompact ((K₁.prod K₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) ∧
      IsOpen (((K₁.prod K₂).map p : Subgroup M) : Set M) ∧
      IsCompact (((K₁.prod K₂).map p : Subgroup M) : Set M) := fun h1 h2 h3 h4 => by
    rw [Subgroup.coe_map, Subgroup.coe_prod]
    exact ⟨h2.prod h4, hpo _ (h1.prod h3), (h2.prod h4).image hpc⟩
  obtain ⟨K₀, hK₀o, -, hPK₀⟩ := exists_biInvariant (fun U hU => by
    obtain ⟨K₁, K₂, h1, h2, h3, h4, -, -, h⟩ := hM U hU
    exact ⟨_, (hprod h1 h2 h3 h4).2.1, (hprod h1 h2 h3 h4).2.2, h⟩) hP
  obtain ⟨K₁, K₂, hK₁o, hK₁c, hK₂o, hK₂c, hb₁, hb₂, hK⟩ := hM _ (hK₀o.mem_nhds K₀.one_mem)
  obtain ⟨hKc, hKMo, hKMc⟩ := hprod hK₁o hK₁c hK₂o hK₂c
  have := isCompact_iff_compactSpace.1 hK₁c
  have := isCompact_iff_compactSpace.1 hK₂c
  have := isCompact_iff_compactSpace.1 hKc
  have := isCompact_iff_compactSpace.1 hKMc
  have := hρ₁.2 K₁ hK₁o hK₁c
  have := hρ₂.2 K₂ hK₂o hK₂c
  -- `tr ρ(P) = ∫ P T = ∫ (f₁ ⊗ f₂) (T ∘ p)`, and `T ∘ p = T₁ ⊗ T₂` for the traces on fixed vectors
  rw [traceOf_eq_integral_fixedTrace hρ hKMo hP fun k hk => hPK₀ k (hK hk),
    traceOf_eq_integral_fixedTrace hρ₁ hK₁o hf₁ hb₁,
    traceOf_eq_integral_fixedTrace hρ₂ hK₂o hf₂ hb₂,
    ← hPint _ (isLocallyConstant_of_mul_right hKMo fun g k hk =>
      ρ.fixedTrace_mul_right _ g hk).continuous.locallyIntegrable, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← fixedTrace_comp, e.fixedTrace_eq, fixedTrace_externalTensor]
  ring

omit [T2Space M] in
/-- **Character of the first factor of an external tensor product**: given a continuous open
homomorphism `p : G₁ × G₂ →* M`, admissible representations with `ρ ∘ p ≃ ρ₁ ⊠ ρ₂`, a character
function `θ` of `ρ`, and a test function `f₂` on `G₂` with `tr ρ₂(f₂) ≠ 0`, the averaged function
`θ₁(g₁) = (tr ρ₂(f₂))⁻¹ ∫_{G₂} f₂(g₂) θ(p(g₁, g₂)) dg₂` is a character function of `ρ₁`. -/
theorem isCharacterOf_of_equiv_externalTensor
    (hG₁ : ∀ U ∈ 𝓝 (1 : G₁), ∃ K : Subgroup G₁,
      IsOpen (K : Set G₁) ∧ IsCompact (K : Set G₁) ∧ (K : Set G₁) ⊆ U)
    (hG₂ : ∀ U ∈ 𝓝 (1 : G₂), ∃ K : Subgroup G₂,
      IsOpen (K : Set G₂) ∧ IsCompact (K : Set G₂) ∧ (K : Set G₂) ⊆ U)
    {p : G₁ × G₂ →* M} (hpc : Continuous p) (hpo : IsOpenMap p)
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
  -- `F = f₁ ⊗ f₂` is a test function, right invariant under some `K₁ × K₂`
  have hF : ∀ f₁ ∈ testFunctions G₁, ∃ K : Subgroup (G₁ × G₂), IsOpen (K : Set (G₁ × G₂)) ∧
      IsCompact (K : Set (G₁ × G₂)) ∧
      (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2) ∈ testFunctions (G₁ × G₂) ∧
      ∀ g, ∀ k ∈ K, f₁ (g * k).1 * f₂ (g * k).2 = f₁ g.1 * f₂ g.2 := fun f₁ hf₁ => by
    obtain ⟨K₁, hK₁o, hK₁c, hb₁⟩ := exists_biInvariant hG₁ hf₁
    obtain ⟨K₂, hK₂o, hK₂c, hb₂⟩ := exists_biInvariant hG₂ hf₂
    have hinv : ∀ g : G₁ × G₂, ∀ k ∈ K₁.prod K₂,
        f₁ (g * k).1 * f₂ (g * k).2 = f₁ g.1 * f₂ g.2 :=
      fun g k hk => congrArg₂ (· * ·) (hb₁ k.1 hk.1 g.1).2 (hb₂ k.2 hk.2 g.2).2
    have hKo : IsOpen ((K₁.prod K₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) := by
      rw [Subgroup.coe_prod]; exact hK₁o.prod hK₂o
    refine ⟨K₁.prod K₂, hKo, by rw [Subgroup.coe_prod]; exact hK₁c.prod hK₂c,
      mem_testFunctions_of_mul_right hKo hinv (hf₁.2.prod hf₂.2) fun x hx =>
        ⟨subset_tsupport f₁ (left_ne_zero_of_mul hx),
          subset_tsupport f₂ (right_ne_zero_of_mul hx)⟩, hinv⟩
  have hθp : LocallyIntegrable (θ ∘ p) (μ₁.prod μ₂) := by
    obtain ⟨K, hKo, hKc, -⟩ := hF 0 (Submodule.zero_mem _)
    exact locallyIntegrable_comp_of_isOpenMap hpc hpo _ hKo hKc hθ.1
  have hint : ∀ f₁ ∈ testFunctions G₁,
      Integrable (fun x : G₁ × G₂ => f₁ x.1 * f₂ x.2 * θ (p x)) (μ₁.prod μ₂) := fun f₁ hf₁ => by
    obtain ⟨-, -, -, hFt, -⟩ := hF f₁ hf₁
    exact hθp.integrable_smul_left_of_hasCompactSupport hFt.1.continuous hFt.2
  have hfub : ∀ (f₁ : G₁ → ℂ) g₁, ∫ g₂, f₁ g₁ * f₂ g₂ * θ (p (g₁, g₂)) ∂μ₂ =
      f₁ g₁ * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂μ₂ := fun f₁ g₁ => by
    simp only [mul_assoc, integral_const_mul]
  classical
  refine ⟨fun g => ?_, fun f₁ hf₁ => ?_⟩
  · -- on a coset `gK` the average is the integral of `(1_{gK} ⊗ f₂) (θ ∘ p)` over `G₂`
    obtain ⟨K, hKo, hKc, -⟩ := hG₁ _ univ_mem
    have hgo : IsOpen (g • (K : Set G₁)) := hKo.smul g
    have hinv : ∀ x, ∀ k ∈ K, (g • (K : Set G₁)).indicator (1 : G₁ → ℂ) (x * k) =
        (g • (K : Set G₁)).indicator 1 x := fun x k hk => by
      simp only [Set.indicator_apply, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← mul_assoc,
        SetLike.mem_coe, K.mul_mem_cancel_right hk, Pi.one_apply]
    have hf₁ : (g • (K : Set G₁)).indicator (1 : G₁ → ℂ) ∈ testFunctions G₁ :=
      mem_testFunctions_of_mul_right hKo hinv (hKc.smul g) fun x hx =>
        Set.mem_of_indicator_ne_zero hx
    refine ⟨g • (K : Set G₁), hgo.mem_nhds ⟨1, K.one_mem, mul_one g⟩,
      Integrable.const_mul ?_ _⟩
    refine (hint _ hf₁).integral_prod_left.integrableOn.congr_fun
      (fun g₁ hg₁ => ?_) hgo.measurableSet
    dsimp only
    rw [hfub, Set.indicator_of_mem hg₁, Pi.one_apply, one_mul]
  · obtain ⟨K, hKo, hKc, hFt, hFK⟩ := hF f₁ hf₁
    obtain ⟨P, hP, hPint⟩ := exists_pushforward_testFunctions hpc hpo (μ₁.prod μ₂)
      (Measure.haar : Measure M) hKo hKc hFt hFK
    have h1 : ∫ x : G₁ × G₂, f₁ x.1 * f₂ x.2 * θ (p x) ∂(μ₁.prod μ₂) =
        Representation.traceOf ρ₁ f₁ * Representation.traceOf ρ₂ f₂ := by
      rw [hPint θ hθ.1,
        ← traceOf_pushforward_eq_mul hG₁ hG₂ hpc hpo hρ hρ₁ hρ₂ e hf₁ hf₂ hP hPint,
        ← hθ.2 P hP]
      exact integral_congr_ae (.of_forall fun m => mul_comm _ _)
    rw [integral_prod _ (hint f₁ hf₁)] at h1
    simp only [hfub] at h1
    calc _ = (Representation.traceOf ρ₂ f₂)⁻¹ *
          ∫ g₁, f₁ g₁ * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂μ₂ ∂μ₁ := by
          rw [← integral_const_mul]; congr 1; funext g₁; ring
      _ = _ := by rw [h1]; field_simp

omit [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
  [MeasurableSpace G₁] [BorelSpace G₁] [T2Space G₂] [SecondCountableTopology G₂]
  [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
/-- **Continuity of the averaged character factor**: if `θ` is continuous on `U_M` and
`p (g₁, g₂) ∈ U_M` for all `g₁ ∈ U₁` and `g₂ ∈ tsupport f₂`, then
`g₁ ↦ c * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) dg₂` is continuous on `U₁`. -/
theorem continuousOn_characterFactor
    {p : G₁ × G₂ →* M} (hpc : Continuous p)
    {θ : M → ℂ} {U_M : Set M} (hθ : ContinuousOn θ U_M) {U₁ : Set G₁}
    {f₂ : G₂ → ℂ} (hf₂ : f₂ ∈ testFunctions G₂)
    (hmaps : ∀ g₁ ∈ U₁, ∀ g₂ ∈ tsupport f₂, p (g₁, g₂) ∈ U_M) (c : ℂ) :
    ContinuousOn (fun g₁ => c * ∫ g₂, f₂ g₂ * θ (p (g₁, g₂)) ∂(Measure.haar : Measure G₂)) U₁ := by
  have hts : tsupport f₂ = Function.support f₂ := (hf₂.1.isClosed_fiber 0 |> fun _ =>
    ((hf₂.1 {0}).isClosed_compl).closure_eq)
  have hto : IsOpen (tsupport f₂) := hts ▸ hf₂.1 {0}ᶜ
  refine continuousOn_const.mul (continuousOn_integral_of_compact_support hf₂.2 ?_
    fun g₁ g₂ _ hg₂ => by rw [image_eq_zero_of_notMem_tsupport hg₂, zero_mul])
  rintro ⟨g₁, g₂⟩ ⟨hg₁, -⟩
  by_cases hg₂ : g₂ ∈ tsupport f₂
  · refine ((hf₂.1.continuous.comp continuous_snd).continuousOn.mul
      (hθ.comp hpc.continuousOn
        fun q (hq : q ∈ U₁ ×ˢ tsupport f₂) => hmaps q.1 hq.1 q.2 hq.2) _
      ⟨hg₁, hg₂⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Set.univ ×ˢ tsupport f₂, isOpen_univ.prod hto, ⟨trivial, hg₂⟩,
      fun q hq => ⟨hq.2.1, hq.1.2⟩⟩
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_ |>.continuousWithinAt
    filter_upwards [(isOpen_univ.prod (isClosed_tsupport f₂).isOpen_compl).mem_nhds
      (show (g₁, g₂) ∈ Set.univ ×ˢ (tsupport f₂)ᶜ from ⟨trivial, hg₂⟩)] with q hq
    simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hq.2]

end ExternalTensorCharacter

end GSpinGGP
