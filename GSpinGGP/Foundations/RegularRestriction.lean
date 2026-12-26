/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations

/-!
# Restriction of the regular representation along a proper homomorphism

For a proper continuous homomorphism `ι : H → M` of locally compact Hausdorff groups (for example
the inclusion of a closed subgroup), the restriction `λ_M ∘ ι` of the left regular representation
of `M` is weakly contained in the left regular representation of `H`
(`weaklyContainedIn_comap_leftRegular`).  Only left Haar measures are used: no unimodularity, no
quotient measure on `ι(H)\M`, no countability assumption.  By transitivity, `π ∘ ι` is weakly
contained in `λ_H` for every `π` weakly contained in `λ_M` (`WeaklyContainedIn.comap_leftRegular`).
For closed subgroups this is Bekka–de la Harpe–Valette, *Kazhdan's Property (T)*, Prop. F.1.10.

* `regCoeff f`: the diagonal coefficient `y ↦ ⟨λ(y) f, f⟩` of the left regular representation;
  every diagonal coefficient is a uniform limit of those of `f ∈ C_c(G)`
  (`exists_hasCompactSupport_norm_inner_leftRegular_sub_le`).
* (private) a cutoff `β ∈ C_c(M)`, `β ≥ 0`, with `∫_H β(ι(h)⁻¹ x) dh = 1` on a given compact set,
  and the resulting formula `∫_M Φ = ∫_M β(y) ∫_H Φ(ι(h) y) dh dy`.
* `exists_mem_testFunctions_eLpNorm_sub_le`: test functions are dense in `L²(M)` when `M` has
  arbitrarily small compact open subgroups.
-/

open MeasureTheory Topology Filter
open scoped Pointwise ENNReal

namespace GSpinGGP

section Coeff

open scoped InnerProductSpace

/-- Coefficients of a unitary operator depend continuously on the vector, uniformly in the
operator. -/
theorem norm_inner_map_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) (hU : ∀ x, ‖U x‖ = ‖x‖) (v φ : E) :
    ‖⟪U v, v⟫_ℂ - ⟪U φ, φ⟫_ℂ‖ ≤ ‖v - φ‖ * (2 * ‖v‖ + ‖v - φ‖) := by
  have h : ⟪U v, v⟫_ℂ - ⟪U φ, φ⟫_ℂ = ⟪U (v - φ), v⟫_ℂ + ⟪U φ, v - φ⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have hφ : ‖φ‖ ≤ ‖v‖ + ‖v - φ‖ := by
    calc ‖φ‖ = ‖v - (v - φ)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - φ‖ := norm_sub_le _ _
  rw [h]
  calc ‖⟪U (v - φ), v⟫_ℂ + ⟪U φ, v - φ⟫_ℂ‖
      ≤ ‖U (v - φ)‖ * ‖v‖ + ‖U φ‖ * ‖v - φ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ = ‖v - φ‖ * ‖v‖ + ‖φ‖ * ‖v - φ‖ := by rw [hU, hU]
    _ ≤ ‖v - φ‖ * ‖v‖ + (‖v‖ + ‖v - φ‖) * ‖v - φ‖ := by gcongr
    _ = ‖v - φ‖ * (2 * ‖v‖ + ‖v - φ‖) := by ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The diagonal coefficient `y ↦ ⟨λ(y) f, f⟩ = ∫_G conj f(y⁻¹ x) f(x) dx` in the regular
representation. -/
noncomputable def regCoeff (f : G → ℂ) (y : G) : ℂ := ∫ x, star (f (y⁻¹ * x)) * f x ∂Measure.haar

/-- `regCoeff f` is the diagonal coefficient of the class of `f` in `L²(G)`. -/
theorem inner_leftRegular_toLp {f : G → ℂ} (hf : MemLp f 2 (Measure.haar : Measure G))
    (y : G) :
    ⟪(Measure.haar : Measure G).leftRegular ℂ ℂ 2 y (hf.toLp f), hf.toLp f⟫_ℂ = regCoeff f y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.coeFn_leftRegular (Measure.haar : Measure G) (𝕜 := ℂ) (E := ℂ) 2 y
    (hf.toLp f), (measurePreserving_mul_left Measure.haar y⁻¹).quasiMeasurePreserving.ae_eq_comp
    hf.coeFn_toLp, hf.coeFn_toLp] with x h1 h2 h3
  rw [h1, show (hf.toLp f : G → ℂ) (y⁻¹ * x) = _ from h2, h3, RCLike.inner_apply, mul_comm]
  rfl

/-- The diagonal coefficient of `f ∈ L²(G)` is continuous. -/
theorem continuous_regCoeff {f : G → ℂ} (hf : MemLp f 2 (Measure.haar : Measure G)) :
    Continuous (regCoeff f) :=
  (((Measure.haar : Measure G).continuous_leftRegular_apply 2 (by norm_num)
    (hf.toLp f)).inner continuous_const).congr (inner_leftRegular_toLp hf)

/-- Every diagonal coefficient of the left regular representation is a uniform limit of diagonal
coefficients of functions in `C_c(G)`. -/
theorem exists_hasCompactSupport_norm_inner_leftRegular_sub_le
    (W : Lp ℂ 2 (Measure.haar : Measure G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      ∀ y, ‖⟪(Measure.haar : Measure G).leftRegular ℂ ℂ 2 y W, W⟫_ℂ - regCoeff f y‖ ≤ ε := by
  set δ : ℝ := min 1 (ε / (2 * ‖W‖ + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨f, hfs, hfW, hf, hfm⟩ := (Lp.memLp W).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal δ) (by simpa using hδ)
  refine ⟨f, hf, hfs, fun y => ?_⟩
  have hdist : ‖W - hfm.toLp f‖ ≤ δ := by
    rw [show W - hfm.toLp f = ((Lp.memLp W).sub hfm).toLp _ by
      rw [MemLp.toLp_sub (Lp.memLp W) hfm, Lp.toLp_coeFn], Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hfW
  rw [← inner_leftRegular_toLp hfm]
  calc _ ≤ ‖W - hfm.toLp f‖ * (2 * ‖W‖ + ‖W - hfm.toLp f‖) :=
        norm_inner_map_sub_le ((Measure.haar : Measure G).leftRegular ℂ ℂ 2 y)
          (Measure.norm_leftRegular_apply _ _ y) W _
    _ ≤ δ * (2 * ‖W‖ + 1) := by gcongr; exact hdist.trans (min_le_left _ _)
    _ ≤ ε / (2 * ‖W‖ + 1) * (2 * ‖W‖ + 1) := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp

end Coeff

section Cutoff

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M]

/-- A cutoff function for a proper homomorphism `ι : H → M`: for `K ⊆ M` compact there is
`β ∈ C_c(M)`, `β ≥ 0`, with `∫_H β(ι(h)⁻¹ x) dh = 1` for `x ∈ K`. -/
private theorem exists_integral_comap_inv_mul_eq_one (ι : H →* M) (hι : IsProperMap ι) {K : Set M}
    (hK : IsCompact K) :
    ∃ β : M → ℝ, Continuous β ∧ HasCompactSupport β ∧ (∀ x, 0 ≤ β x) ∧
      ∀ x ∈ K, ∫ h, β ((ι h)⁻¹ * x) ∂(Measure.haar : Measure H) = 1 := by
  obtain ⟨f, hfK, -, hfs, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  have hιc := hι.continuous
  -- the orbit integral of `f` is continuous, `ι(H)`-invariant, and positive on `K`
  let F : M → ℝ := fun x => ∫ h, f ((ι h)⁻¹ * x) ∂(Measure.haar : Measure H)
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨N, hN, hNx⟩ := exists_compact_mem_nhds x
    have hu : Continuous (Function.uncurry fun (y : M) (h : H) => f ((ι h)⁻¹ * y)) := by fun_prop
    refine (continuousOn_integral_of_compact_support
      (hι.isCompact_preimage (hN.mul hfs.isCompact.inv)) hu.continuousOn
      fun y h hy hh => ?_).continuousAt hNx
    contrapose! hh
    exact ⟨y, hy, ((ι h)⁻¹ * y)⁻¹, Set.inv_mem_inv.2 (subset_tsupport _ hh), by simp⟩
  have hFinv : ∀ a x, F ((ι a)⁻¹ * x) = F x := fun a x => by
    simpa [F, mul_assoc] using integral_mul_left_eq_self (μ := (Measure.haar : Measure H))
      (fun h => f ((ι h)⁻¹ * x)) a
  have hFpos : ∀ x ∈ K, 0 < F x := fun x hx => by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) (by fun_prop) ?_
      (fun h => (hf01 _).1) (by simp [hfK hx])
    refine HasCompactSupport.intro
      (hι.isCompact_preimage ((isCompact_singleton (x := x)).mul hfs.isCompact.inv))
      fun h hh => ?_
    contrapose! hh
    exact ⟨x, rfl, ((ι h)⁻¹ * x)⁻¹, Set.inv_mem_inv.2 (subset_tsupport _ hh), by simp⟩
  obtain ⟨δ, hδ, hδF⟩ := hK.exists_forall_le' hFc.continuousOn hFpos
  have hpos : ∀ x, 0 < max (F x) δ := fun x => lt_max_of_lt_right hδ
  refine ⟨fun x => f x / max (F x) δ, by fun_prop (disch := exact fun x => (hpos x).ne'), ?_,
    fun x => div_nonneg (hf01 x).1 (hpos x).le, fun x hx => ?_⟩
  · simp only [div_eq_mul_inv]
    exact hfs.mul_right
  · simp only [hFinv, max_eq_left (hδF x hx), integral_div]
    exact div_self (hFpos x hx).ne'

variable [MeasurableSpace M] [BorelSpace M]

/-- **Integration along the fibres of `M → ι(H)\M` with a cutoff**: if `β ∈ C_c(M)` satisfies
`∫_H β(ι(h)⁻¹ x) dh = 1` on the compact set `K`, then `∫_M Φ = ∫_M β(y) ∫_H Φ(ι(h) y) dh dy` for `Φ`
continuous and supported in `K`. -/
private theorem integral_eq_integral_smul_integral_comap (ι : H →* M) (hι : IsProperMap ι)
    {K : Set M} (hK : IsCompact K) {β : M → ℝ} (hβ : Continuous β) (hβs : HasCompactSupport β)
    (hβK : ∀ x ∈ K, ∫ h, β ((ι h)⁻¹ * x) ∂(Measure.haar : Measure H) = 1)
    {Φ : M → ℂ} (hΦ : Continuous Φ) (hΦK : ∀ x ∉ K, Φ x = 0) :
    ∫ x, Φ x ∂(Measure.haar : Measure M) =
      ∫ y, β y • ∫ h, Φ (ι h * y) ∂(Measure.haar : Measure H) ∂(Measure.haar : Measure M) := by
  have hιc := hι.continuous
  have hC := hι.isCompact_preimage (hK.mul hβs.isCompact.inv)
  calc ∫ x, Φ x ∂(Measure.haar : Measure M)
      = ∫ x, ∫ h, β ((ι h)⁻¹ * x) • Φ x ∂(Measure.haar : Measure H) ∂Measure.haar := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ K
        · simp only [integral_smul_const, hβK x hx, one_smul]
        · simp [hΦK x hx]
    _ = ∫ h, ∫ x, β ((ι h)⁻¹ * x) • Φ x ∂Measure.haar ∂(Measure.haar : Measure H) := by
        refine integral_integral_swap_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.intro (hK.prod hC) ?_)
        rintro ⟨x, h⟩ hxh
        contrapose! hxh
        have hx : x ∈ K := by_contra fun hx => hxh (by simp [hΦK x hx])
        have hb : β ((ι h)⁻¹ * x) ≠ 0 := fun hb => hxh (by simp [hb])
        exact ⟨hx, x, hx, ((ι h)⁻¹ * x)⁻¹, Set.inv_mem_inv.2 (subset_tsupport _ hb), by simp⟩
    _ = ∫ h, ∫ y, β y • Φ (ι h * y) ∂Measure.haar ∂(Measure.haar : Measure H) := by
        refine integral_congr_ae (.of_forall fun h => ?_)
        simpa using (integral_mul_left_eq_self (μ := (Measure.haar : Measure M))
          (fun x => β ((ι h)⁻¹ * x) • Φ x) (ι h)).symm
    _ = ∫ y, ∫ h, β y • Φ (ι h * y) ∂(Measure.haar : Measure H) ∂Measure.haar := by
        refine integral_integral_swap_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.intro (hC.prod hβs.isCompact) ?_)
        rintro ⟨h, y⟩ hhy
        contrapose! hhy
        have hy : y ∈ tsupport β := subset_tsupport _ fun hb => hhy (by simp [hb])
        have hx : ι h * y ∈ K := by_contra fun hx => hhy (by simp [hΦK _ hx])
        exact ⟨⟨ι h * y, hx, y⁻¹, Set.inv_mem_inv.2 hy, by simp⟩, hy⟩
    _ = _ := by simp only [integral_smul]

end Cutoff

section Density

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

/-- A compact open set between a compact set and an open neighbourhood of it, invariant under
right translation by a compact open subgroup, when `M` has arbitrarily small compact open
subgroups. -/
private theorem exists_isCompact_isOpen_rightInvariant_between
    (hvd : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ V : Set M, ∃ K : Subgroup M, IsCompact V ∧ IsOpen V ∧ C ⊆ V ∧ V ⊆ U ∧
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ ∀ x, ∀ k ∈ K, (x * k ∈ V ↔ x ∈ V) := by
  have hloc : ∀ x ∈ C, ∃ L : Subgroup M, IsOpen (L : Set M) ∧ IsCompact (L : Set M) ∧
      x • (L : Set M) ⊆ U := by
    intro x hx
    have : (fun y => x * y) ⁻¹' U ∈ 𝓝 (1 : M) :=
      (hU.preimage (by fun_prop : Continuous fun y : M => x * y)).mem_nhds (by simpa using hCU hx)
    obtain ⟨L, hLo, hLc, hLU⟩ := hvd _ this
    refine ⟨L, hLo, hLc, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hLU hy
  choose! L hLo hLc hLU using hloc
  obtain ⟨t, htC, hcover⟩ := hC.elim_nhds_subcover (fun x => x • (L x : Set M))
    (fun x hx => ((hLo x hx).smul x).mem_nhds ⟨1, (L x).one_mem, mul_one x⟩)
  obtain ⟨K₀, hK₀o, hK₀c, -⟩ := hvd Set.univ Filter.univ_mem
  let K : Subgroup M := K₀ ⊓ ⨅ x : t, L x
  have hKL : ∀ x ∈ t, K ≤ L x := fun x hx =>
    inf_le_right.trans (iInf_le (fun x : t => L x) ⟨x, hx⟩)
  have hKo : IsOpen (K : Set M) := by
    have : (K : Set M) = (K₀ : Set M) ∩ ⋂ x : t, (L x : Set M) := by
      simp [K, Subgroup.coe_inf, Subgroup.coe_iInf]
    rw [this]
    exact hK₀o.inter (isOpen_iInter_of_finite fun x : t => hLo x (htC x x.property))
  refine ⟨⋃ x ∈ t, x • (L x : Set M), K,
    t.isCompact_biUnion fun x hx => (hLc x (htC x hx)).smul x,
    isOpen_biUnion fun x hx => (hLo x (htC x hx)).smul x, hcover,
    Set.iUnion₂_subset fun x hx => hLU x (htC x hx), hKo,
    hK₀c.of_isClosed_subset (Subgroup.isClosed_of_isOpen K hKo) inf_le_left, ?_⟩
  intro y k hk
  simp only [Set.mem_iUnion, mem_leftCoset_iff, exists_prop]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    have := (L x).mul_mem h ((L x).inv_mem (hKL x hx hk))
    simpa [mul_assoc] using this
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    simpa [mul_assoc] using (L x).mul_mem h (hKL x hx hk)

/-- **Density of test functions in `L²`**, for a regular measure on a locally compact group with
arbitrarily small compact open subgroups. -/
theorem exists_mem_testFunctions_eLpNorm_sub_le [LocallyCompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    (hvd : ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U)
    (μ : Measure M) [μ.Regular] {f : M → ℂ} (hf : MemLp f 2 μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : M → ℂ, eLpNorm (f - g) 2 μ ≤ ε ∧ g ∈ testFunctions M := by
  refine hf.induction_dense (by norm_num) (· ∈ testFunctions M) ?_
    (fun f g hf hg => add_mem hf hg) hε
  intro c s hs hμs ε hε
  by_cases hc : c = 0
  · refine ⟨0, ?_, zero_mem _⟩
    simp [hc]
  obtain ⟨η, hη, hηs⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 2) (by norm_num) c hε
  have hη2 : ((η : ℝ≥0∞) / 2) ≠ 0 := by simpa using hη.ne'
  obtain ⟨U, hsU, hUo, hU⟩ := s.exists_isOpen_lt_add (μ := μ) hμs.ne hη2
  obtain ⟨C, hCs, hCc, hC⟩ := hs.exists_isCompact_lt_add (μ := μ) hμs.ne hη2
  obtain ⟨V, -, hVc, hVo, hCV, hVU, -⟩ :=
    exists_isCompact_isOpen_rightInvariant_between hvd hCc hUo (hCs.trans hsU)
  refine ⟨V.indicator fun _ => c, ?_, ?_,
    HasCompactSupport.intro hVc fun x hx => Set.indicator_of_notMem hx _⟩
  · have hmeas : μ (U \ C) ≤ η := by
      rw [measure_sdiff (hCs.trans hsU) hCc.measurableSet.nullMeasurableSet
        (hCc.measure_lt_top.ne), tsub_le_iff_right]
      calc μ U ≤ μ s + η / 2 := hU.le
        _ ≤ μ C + η / 2 + η / 2 := by gcongr
        _ = η + μ C := by rw [add_assoc, ENNReal.add_halves, add_comm]
    refine le_trans (eLpNorm_mono ?_ fun x => ?_)
      (hηs _ hmeas (hUo.measurableSet.diff hCc.measurableSet).nullMeasurableSet)
    · exact ((stronglyMeasurable_const.indicator hVo.measurableSet).sub
        (stronglyMeasurable_const.indicator hs)).aestronglyMeasurable
    · by_cases hxC : x ∈ C
      · simp [Set.indicator_of_mem (hCV hxC), Set.indicator_of_mem (hCs hxC)]
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem (⟨hxU, hxC⟩ : x ∈ U \ C)]
        by_cases hxV : x ∈ V <;> by_cases hxs : x ∈ s <;> simp [hxV, hxs]
      · have hxV : x ∉ V := fun h => hxU (hVU h)
        have hxs : x ∉ s := fun h => hxU (hsU h)
        simp [hxV, hxs]
  · refine IsLocallyConstant.iff_exists_open _ |>.2 fun x => ?_
    by_cases hx : x ∈ V
    · exact ⟨V, hVo, hx, fun y hy => by rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]⟩
    · exact ⟨Vᶜ, hVc.isClosed.isOpen_compl, hx, fun y hy => by
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩

end Density

section Main

universe v

open scoped InnerProductSpace

/-- The integral of an integrable function with values in a convex set stable under nonnegative
scaling, and vanishing outside a set of finite measure, lies in the closure of the set. -/
private theorem integral_mem_closure_of_smul_mem {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Set E} (hS : Convex ℝ S)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ S, c • x ∈ S) (h0 : (0 : E) ∈ S) {t : Set X} (ht : μ t ≠ ∞)
    {f : X → E} (hf : Integrable f μ) (hfS : ∀ x, f x ∈ S) (hft : ∀ x ∉ t, f x = 0) :
    ∫ x, f x ∂μ ∈ closure S := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hft]
  by_cases hμ : μ t = 0
  · simpa [Measure.restrict_eq_zero.2 hμ] using subset_closure h0
  have h := hS.set_average_mem_closure hμ ht
    (.of_forall fun x => hsmul (μ.real t) measureReal_nonneg _ (hfS x))
    (hf.integrableOn.smul (μ.real t))
  rwa [setAverage_eq, integral_smul, inv_smul_smul₀ ((measureReal_ne_zero_iff ht).2 hμ)] at h

section

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- The restrictions to `C` of finite sums of diagonal coefficients of `σ`. -/
private def coeffSums (σ : UnitaryRep G) (C : Set G) : Set C(C, ℂ) :=
  {F | ∃ (n : ℕ) (w : Fin n → σ.H), ∀ g : C, F g = ∑ i, ⟪σ.ρ g (w i), w i⟫_ℂ}

private theorem smul_mem_coeffSums {σ : UnitaryRep G} {C : Set G} {c : ℝ} (hc : 0 ≤ c)
    {F : C(C, ℂ)} (hF : F ∈ coeffSums σ C) : c • F ∈ coeffSums σ C := by
  obtain ⟨n, w, hw⟩ := hF
  refine ⟨n, fun i => ((√c : ℝ) : ℂ) • w i, fun g => ?_⟩
  simp only [_root_.smul_apply, hw, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hc,
    ← Finset.mul_sum, Complex.real_smul]

private theorem convex_coeffSums (σ : UnitaryRep G) (C : Set G) : Convex ℝ (coeffSums σ C) := by
  intro F₁ h₁ F₂ h₂ a b ha hb _
  obtain ⟨n₁, w₁, hw₁⟩ := smul_mem_coeffSums ha h₁
  obtain ⟨n₂, w₂, hw₂⟩ := smul_mem_coeffSums hb h₂
  exact ⟨n₁ + n₂, Fin.append w₁ w₂, fun g => by
    rw [_root_.add_apply, hw₁, hw₂, Fin.sum_univ_add]; simp⟩

end

variable {H M : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- For `φ ∈ C_c(M)`, the restriction of `⟨λ_M(·)φ, φ⟩` along a proper homomorphism `ι : H → M` is
a limit, uniformly on compact sets, of finite sums of diagonal coefficients of `λ_H`. -/
private theorem exists_norm_regCoeff_comap_sub_lt (ι : H →* M) (hι : IsProperMap ι) {φ : M → ℂ}
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) {C : Set H} (hC : IsCompact C) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (w : Fin n → (leftRegular H).H), ∀ g ∈ C,
      ‖regCoeff φ (ι g) - ∑ i, ⟪(leftRegular H).ρ g (w i), w i⟫_ℂ‖ < ε := by
  have hιc := hι.continuous
  obtain ⟨β, hβ, hβs, hβ0, hβK⟩ := exists_integral_comap_inv_mul_eq_one ι hι hφs.isCompact
  -- the translates `φ_y(h) = φ(ι(h) y)` are in `C_c(H)`
  have hφy : ∀ y, HasCompactSupport fun h => φ (ι h * y) := fun y =>
    HasCompactSupport.intro (hι.isCompact_preimage (hφs.isCompact.mul isCompact_singleton))
      fun h hh => by
        contrapose! hh
        exact ⟨ι h * y, subset_tsupport _ hh, y⁻¹, rfl, by simp⟩
  -- `P(y, g) = β(y) ⟨λ_H(g) φ_y, φ_y⟩` is jointly continuous
  have hP : Continuous fun p : M × C => β p.1 • regCoeff (fun h => φ (ι h * p.1)) (p.2 : H) := by
    have hu : Continuous (Function.uncurry fun (p : M × C) (h : H) =>
        β p.1 • (star (φ (ι ((p.2 : H)⁻¹ * h) * p.1)) * φ (ι h * p.1))) := by fun_prop
    simp only [regCoeff, ← integral_smul]
    refine continuousOn_univ.1 (continuousOn_integral_of_compact_support
      (hι.isCompact_preimage (hφs.isCompact.mul hβs.isCompact.inv)) hu.continuousOn
      fun p h _ hh => ?_)
    contrapose! hh
    have hy : p.1 ∈ tsupport β := subset_tsupport _ fun hb => hh (by simp [hb])
    have hx : ι h * p.1 ∈ tsupport φ := subset_tsupport _ fun hb => hh (by simp [hb])
    exact ⟨ι h * p.1, hx, p.1⁻¹, Set.inv_mem_inv.2 hy, by simp⟩
  -- as a function of `y` with values in `C(C, ℂ)`, it is integrable with integral `⟨λ_M(ι ·)φ, φ⟩`
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let P : C(M, C(C, ℂ)) := ContinuousMap.curry ⟨_, hP⟩
  have hP0 : ∀ y ∉ tsupport β, P y = 0 := fun y hy => by
    ext g
    simp [P, image_eq_zero_of_notMem_tsupport hy]
  have hPi : Integrable P (Measure.haar : Measure M) :=
    P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hβs.isCompact hP0)
  have hPint : ∀ g : C, (∫ y, P y ∂(Measure.haar : Measure M)) g = regCoeff φ (ι g) := fun g => by
    rw [← ContinuousMap.evalCLM_apply (R := ℝ), ← ContinuousLinearMap.integral_comp_comm _ hPi,
      regCoeff, integral_eq_integral_smul_integral_comap ι hι hφs.isCompact hβ hβs hβK
        (Φ := fun x => star (φ ((ι g)⁻¹ * x)) * φ x) (by fun_prop)
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]]
    simp [P, regCoeff, mul_assoc]
  -- its values are coefficients of `λ_H`, so the integral is a limit of finite sums of them
  have hPS : ∀ y, P y ∈ coeffSums (leftRegular H) C := fun y => by
    have hm : MemLp (fun h => φ (ι h * y)) 2 (Measure.haar : Measure H) :=
      Continuous.memLp_of_hasCompactSupport (by fun_prop) (hφy y)
    exact smul_mem_coeffSums (F := ⟨fun g : C => regCoeff (fun h => φ (ι h * y)) (g : H),
      (continuous_regCoeff hm).comp continuous_subtypeVal⟩) (hβ0 y)
      ⟨1, fun _ => hm.toLp _, fun g => by
        rw [Fin.sum_univ_one]; exact (inner_leftRegular_toLp hm g).symm⟩
  obtain ⟨F, ⟨n, w, hw⟩, hF⟩ := Metric.mem_closure_iff.1
    (integral_mem_closure_of_smul_mem (convex_coeffSums _ C) (fun _ hc _ => smul_mem_coeffSums hc)
      ⟨0, Fin.elim0, by simp⟩ hβs.isCompact.measure_lt_top.ne hPi hPS hP0) ε hε
  refine ⟨n, w, fun g hg => ?_⟩
  rw [← hPint ⟨g, hg⟩, ← hw ⟨g, hg⟩, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist _).trans_lt hF

/-- **Restriction of the regular representation to a closed subgroup**: for a proper continuous
homomorphism `ι : H → M` of locally compact Hausdorff groups (e.g. the inclusion of a closed
subgroup), `λ_M ∘ ι` is weakly contained in `λ_H` (for closed subgroups: Bekka–de la Harpe–Valette,
*Kazhdan's Property (T)*, Prop. F.1.10).

Proof: `C_c(M)` is dense in `L²(M)`, and coefficients depend continuously on the vector, uniformly
in the group element. For `φ ∈ C_c(M)` and `β ∈ C_c(M)`, `β ≥ 0`, with `∫_H β(ι(h)⁻¹ x) dh = 1` on
the support of `φ`, one has `⟨λ_M(ι g)φ, φ⟩ = ∫_M β(y) ⟨λ_H(g)φ_y, φ_y⟩ dy` with
`φ_y(h) = φ(ι(h) y)`. On a compact set `C ⊆ H` the right side is the integral of a compactly
supported continuous function with values in the convex cone in `C(C, ℂ)` of finite sums of
diagonal coefficients of `λ_H`, so it lies in the closure of that cone. -/
theorem weaklyContainedIn_comap_leftRegular (ι : H →* M) (hι : IsProperMap ι) :
    WeaklyContainedIn ((leftRegular M).comap ι hι.continuous) (leftRegular H) := by
  intro v C hC ε hε
  obtain ⟨φ, hφ, hφs, hφv⟩ :=
    exists_hasCompactSupport_norm_inner_leftRegular_sub_le (G := M) v (half_pos hε)
  obtain ⟨n, w, hw⟩ := exists_norm_regCoeff_comap_sub_lt ι hι hφ hφs hC (half_pos hε)
  refine ⟨n, w, fun g hg => ?_⟩
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (regCoeff φ (ι g)) _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hφv (ι g)) (hw g hg)
    _ = ε := add_halves ε

/-- **Restriction along a proper homomorphism preserves weak containment in the regular
representation**: if `π ≺ λ_M` and `ι : H → M` is proper, then `π ∘ ι ≺ λ_H`
(`weaklyContainedIn_comap_leftRegular` and transitivity). -/
theorem WeaklyContainedIn.comap_leftRegular {π : UnitaryRep M}
    (hπ : WeaklyContainedIn π (leftRegular M)) (ι : H →* M) (hι : IsProperMap ι) :
    WeaklyContainedIn (π.comap ι hι.continuous) (leftRegular H) :=
  (hπ.comap ι hι.continuous).trans (weaklyContainedIn_comap_leftRegular ι hι)

end Main

end GSpinGGP
