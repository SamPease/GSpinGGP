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
(`weaklyContainedIn_comap_leftRegular`).  By transitivity, `π ∘ ι` is weakly contained in `λ_H` for
every `π` weakly contained in `λ_M` (`WeaklyContainedIn.comap_leftRegular`).  Only left Haar
measures are used: no unimodularity, no countability assumption, no quotient measure on `ι(H)\M`.

For closed subgroups this is Bekka–de la Harpe–Valette, *Kazhdan's Property (T)* (2008),
Prop. F.1.10.  The proof here is direct.

* `regCoeff`: the diagonal coefficient `y ↦ ⟨λ(y) f, f⟩`, and
  `exists_norm_inner_leftRegular_sub_regCoeff_le`: every diagonal coefficient of `λ` is a uniform
  limit of those of functions in `C_c(G)`.
* (private) an integral of diagonal coefficients of `σ` over a continuous compactly supported family
  is a limit, uniformly on compact sets, of finite sums of diagonal coefficients of `σ`.
* (private) a cutoff function `β ∈ C_c(M)`, `∫_H β(ι(h)⁻¹ x) dh = 1` on a given compact set, and the
  unfolding `∫_M F(x) dx = ∫_M β(y) ∫_H F(ι(h) y) dh dy`.
* `exists_mem_testFunctions_eLpNorm_sub_le`: for totally disconnected groups, locally constant
  functions with compact support are dense in `L²`.
-/

open MeasureTheory Topology Filter
open scoped Pointwise ENNReal InnerProductSpace

namespace GSpinGGP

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

section Coefficients

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Scaling a vector by `√t` scales its diagonal coefficients by `t`. -/
private theorem inner_sqrt_smul (σ : UnitaryRep G) {t : ℝ} (ht : 0 ≤ t) (g : G) (v : σ.H) :
    ⟪σ.ρ g ((√t : ℂ) • v), (√t : ℂ) • v⟫_ℂ = t • ⟪σ.ρ g v, v⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ht, Complex.real_smul]

/-- An integral `∫ ⟨σ(g) w(x), w(x)⟩ dx` of diagonal coefficients of `σ`, over a continuous
compactly supported family, is a limit, uniformly for `g` in a compact set, of finite sums of
diagonal coefficients of `σ`: as a function of `g` it is a multiple of an average of points of a
convex set, so it lies in the closure of that set. -/
private theorem exists_norm_integral_inner_sub_sum_lt (σ : UnitaryRep G) {X : Type*}
    [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {w : X → σ.H} {S : Set X} (hS : IsCompact S)
    (hwS : ∀ x ∉ S, w x = 0) (hc : Continuous fun p : X × G => ⟪σ.ρ p.2 (w p.1), w p.1⟫_ℂ)
    {C : Set G} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → σ.H), ∀ g ∈ C,
      ‖∫ x, ⟪σ.ρ g (w x), w x⟫_ℂ ∂μ - ∑ i, ⟪σ.ρ g (u i), u i⟫_ℂ‖ < ε := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  -- the coefficients on `C`, as a continuous family in `C(C, ℂ)`
  let c : σ.H → C(C, ℂ) := fun v =>
    ⟨fun g => ⟪σ.ρ (g : G) v, v⟫_ℂ,
      ((σ.strongCont v).comp continuous_subtypeVal).inner continuous_const⟩
  have hcsmul : ∀ {t : ℝ}, 0 ≤ t → ∀ v, c ((√t : ℂ) • v) = t • c v := fun ht v =>
    ContinuousMap.ext fun g => inner_sqrt_smul σ ht (g : G) v
  have hΦ : Continuous fun x => c (w x) :=
    (ContinuousMap.curry ⟨fun p : X × C => ⟪σ.ρ (p.2 : G) (w p.1), w p.1⟫_ℂ,
      hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩).continuous
  have hΦS : ∀ x ∉ S, c (w x) = 0 := fun x hx => by ext g; simp [c, hwS x hx]
  have hint : Integrable (fun x => c (w x)) μ :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.intro hS hΦS)
  -- the integral is in the closed convex hull of the coefficients
  have hmem : ∫ x, c (w x) ∂μ ∈ closure (convexHull ℝ (Set.range c)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hΦS]
    by_cases h0 : μ S = 0
    · rw [setIntegral_measure_zero _ h0]
      exact subset_closure (subset_convexHull ℝ _ ⟨0, by ext g; simp [c]⟩)
    rw [← measure_smul_setAverage _ hS.measure_lt_top.ne, ← average_const_smul]
    refine (convex_convexHull ℝ _).set_average_mem_closure h0 hS.measure_lt_top.ne
      (.of_forall fun x => ?_) (hint.integrableOn.smul (μ.real S))
    exact subset_convexHull ℝ _ ⟨_, hcsmul measureReal_nonneg (w x)⟩
  obtain ⟨f, hf, hfε⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨κ, _, t, z, ht, -, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hf
  choose v hv using hz
  refine ⟨Fintype.card κ, fun i => (√(t ((Fintype.equivFin κ).symm i)) : ℂ) •
    v ((Fintype.equivFin κ).symm i), fun g hg => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (⟨g, hg⟩ : C)).trans_lt hfε
  rw [dist_eq_norm, ContinuousMap.integral_apply hint, _root_.sum_apply] at h
  rw [(Fintype.equivFin κ).symm.sum_comp
    fun k => ⟪σ.ρ g ((√(t k) : ℂ) • v k), (√(t k) : ℂ) • v k⟫_ℂ]
  convert h using 4 with k
  rw [← hv k, ← hcsmul (ht k)]
  rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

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

/-- Coefficients of a unitary operator depend continuously on the vector, uniformly in the
operator. -/
private theorem norm_inner_map_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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

/-- A diagonal coefficient of the regular representation is approximated, uniformly on `G`, by
the diagonal coefficient of a function in `C_c(G)`. -/
theorem exists_norm_inner_leftRegular_sub_regCoeff_le [T2Space G] (w : (leftRegular G).H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      ∀ y, ‖⟪(leftRegular G).ρ y w, w⟫_ℂ - regCoeff f y‖ ≤ ε := by
  let W : Lp ℂ 2 (Measure.haar : Measure G) := w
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

end Coefficients

section Unfolding

variable {H M : Type*} [Group H] [TopologicalSpace H] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M]

/-- For `ι` proper and `A`, `B` compact, the `h` with `ι(h) B ∩ A ≠ ∅` form a relatively compact
set. -/
private theorem isCompact_preimage_mul_inv {ι : H →* M} (hι : IsProperMap ι) {A B : Set M}
    (hA : IsCompact A) (hB : IsCompact B) : IsCompact (ι ⁻¹' (A * B⁻¹)) :=
  hι.isCompact_preimage (hA.mul hB.inv)

variable [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [LocallyCompactSpace M]

/-- **Cutoff function** for a proper homomorphism `ι : H → M` and a compact `A ⊆ M`: a nonnegative
`β ∈ C_c(M)` with `∫_H β(ι(h)⁻¹ x) dh = 1` for `x ∈ A`. -/
private theorem exists_cutoff (ι : H →* M) (hι : IsProperMap ι) {A : Set M} (hA : IsCompact A) :
    ∃ β : M → ℝ, Continuous β ∧ HasCompactSupport β ∧ (∀ x, 0 ≤ β x) ∧
      ∀ x ∈ A, ∫ h, β ((ι h)⁻¹ * x) ∂Measure.haar = 1 := by
  have hιc := hι.continuous
  obtain ⟨f, hfA, -, hfs, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hA isClosed_empty (Set.disjoint_empty A)
  -- `J x = ∫_H f(ι(h)⁻¹ x) dh` is continuous, invariant under `ι(H)` and positive on `A`
  let J : M → ℝ := fun x => ∫ h, f ((ι h)⁻¹ * x) ∂Measure.haar
  have hJ : Continuous J := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨N, hN, hx₀⟩ := exists_compact_mem_nhds x₀
    refine ContinuousOn.continuousAt (s := N) ?_ hx₀
    refine continuousOn_integral_of_compact_support (f := fun x h => f ((ι h)⁻¹ * x))
      (isCompact_preimage_mul_inv hι hN hfs) (Continuous.continuousOn (by fun_prop))
      fun x h hx hh => ?_
    contrapose! hh
    exact ⟨x, hx, _, Set.inv_mem_inv.2 (subset_tsupport _ hh), by simp⟩
  have hJinv : ∀ h x, J ((ι h)⁻¹ * x) = J x := fun h x => by
    simpa [J, mul_assoc] using integral_mul_left_eq_self (μ := (Measure.haar : Measure H))
      (fun h' => f ((ι h')⁻¹ * x)) h
  have hJpos : ∀ x ∈ A, 0 < J x := fun x hx => by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) (by fun_prop)
      (HasCompactSupport.intro (isCompact_preimage_mul_inv hι (isCompact_singleton (x := x)) hfs)
        fun h hh => ?_) (fun h => (hf01 _).1) (by simp [hfA hx])
    contrapose! hh
    exact ⟨x, rfl, _, Set.inv_mem_inv.2 (subset_tsupport _ hh), by simp⟩
  -- divide by `J`, cut off below by its minimum `δ > 0` on `A`
  obtain ⟨δ, hδ, hδJ⟩ := hA.exists_forall_le' hJ.continuousOn hJpos
  have hmax : ∀ x, 0 < max (J x) δ := fun x => lt_max_of_lt_right hδ
  refine ⟨fun x => f x * (max (J x) δ)⁻¹,
    f.continuous.mul ((hJ.max continuous_const).inv₀ fun x => (hmax x).ne'), hfs.mul_right,
    fun x => mul_nonneg (hf01 x).1 (inv_nonneg.2 (hmax x).le), fun x hx => ?_⟩
  simp only [hJinv, max_eq_left (hδJ x hx)]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ (hJpos x hx).ne'

variable [MeasurableSpace M] [BorelSpace M]

/-- **Unfolding**: `∫_M F(x) dx = ∫_M β(y) ∫_H F(ι(h) y) dh dy` for `F ∈ C_c(M)` supported in `A`
and `β` a cutoff function for `A`. -/
private theorem integral_eq_integral_cutoff_smul (ι : H →* M) (hι : IsProperMap ι) {A : Set M}
    (hA : IsCompact A) {F : M → ℂ} (hF : Continuous F) (hFA : ∀ x ∉ A, F x = 0) {β : M → ℝ}
    (hβ : Continuous β) (hβs : HasCompactSupport β)
    (hβ1 : ∀ x ∈ A, ∫ h, β ((ι h)⁻¹ * x) ∂Measure.haar = 1) :
    ∫ x, F x ∂Measure.haar =
      ∫ y, β y • ∫ h, F (ι h * y) ∂(Measure.haar : Measure H) ∂Measure.haar := by
  have hιc := hι.continuous
  have hL := isCompact_preimage_mul_inv hι hA hβs
  calc ∫ x, F x ∂Measure.haar
      = ∫ x, ∫ h, β ((ι h)⁻¹ * x) • F x ∂(Measure.haar : Measure H) ∂Measure.haar := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ A
        · simp only [integral_smul_const, hβ1 x hx, one_smul]
        · simp [hFA x hx]
    _ = ∫ h, ∫ x, β ((ι h)⁻¹ * x) • F x ∂Measure.haar ∂(Measure.haar : Measure H) := by
        refine integral_integral_swap_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.intro (hA.prod hL) ?_)
        rintro ⟨x, h⟩ hxh
        contrapose! hxh
        obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 hxh
        have hx : x ∈ A := not_not.1 fun hx => h2 (hFA x hx)
        exact ⟨hx, x, hx, _, Set.inv_mem_inv.2 (subset_tsupport _ h1), by simp⟩
    _ = ∫ h, ∫ y, β y • F (ι h * y) ∂Measure.haar ∂(Measure.haar : Measure H) := by
        refine integral_congr_ae (.of_forall fun h => ?_)
        simpa using (integral_mul_left_eq_self (μ := (Measure.haar : Measure M))
          (fun x => β ((ι h)⁻¹ * x) • F x) (ι h)).symm
    _ = ∫ y, ∫ h, β y • F (ι h * y) ∂(Measure.haar : Measure H) ∂Measure.haar := by
        refine integral_integral_swap_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.intro (hL.prod hβs) ?_)
        rintro ⟨h, y⟩ hhy
        contrapose! hhy
        obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 hhy
        have hy := subset_tsupport _ h1
        exact ⟨⟨_, not_not.1 fun hx => h2 (hFA _ hx), _, Set.inv_mem_inv.2 hy, by simp⟩, hy⟩
    _ = _ := by simp only [integral_smul]

end Unfolding

section Main

universe v

variable {H M : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- For `φ ∈ C_c(M)`, the coefficient `g ↦ ⟨λ_M(ι g) φ, φ⟩` is a limit, uniformly on compact sets,
of finite sums of diagonal coefficients of `λ_H`: it is `∫_M β(y) ⟨λ_H(g) φ_y, φ_y⟩ dy` with
`φ_y(h) = φ(ι(h) y)` and `β` a cutoff function for the support of `φ`. -/
private theorem exists_norm_regCoeff_comp_sub_sum_lt (ι : H →* M) (hι : IsProperMap ι) {φ : M → ℂ}
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) {C : Set H} (hC : IsCompact C) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → (leftRegular H).H), ∀ g ∈ C,
      ‖regCoeff φ (ι g) - ∑ i, ⟪(leftRegular H).ρ g (u i), u i⟫_ℂ‖ < ε := by
  have hιc := hι.continuous
  obtain ⟨β, hβ, hβs, hβ0, hβ1⟩ := exists_cutoff ι hι hφs
  have hm : ∀ y, MemLp (fun h => φ (ι h * y)) 2 (Measure.haar : Measure H) := fun y =>
    Continuous.memLp_of_hasCompactSupport (by fun_prop) <| HasCompactSupport.intro
      (isCompact_preimage_mul_inv hι hφs (isCompact_singleton (x := y))) fun h hh => by
        contrapose! hh
        exact ⟨_, subset_tsupport _ hh, y⁻¹, by simp, by simp⟩
  -- the family `√β(y) φ_y` in `L²(H)` and its coefficients
  let φ' : M → (leftRegular H).H := fun y => (hm y).toLp _
  let w : M → (leftRegular H).H := fun y => (√(β y) : ℂ) • φ' y
  have hw : ∀ y g, ⟪(leftRegular H).ρ g (w y), w y⟫_ℂ =
      ∫ h, β y • (star (φ ((ι g)⁻¹ * (ι h * y))) * φ (ι h * y)) ∂Measure.haar := by
    intro y g
    rw [inner_sqrt_smul _ (hβ0 y), integral_smul]
    congr 1
    refine (inner_leftRegular_toLp (hm y) g).trans ?_
    simp only [regCoeff, map_mul, map_inv, mul_assoc]
  have hwc : Continuous fun p : M × H => ⟪(leftRegular H).ρ p.2 (w p.1), w p.1⟫_ℂ := by
    simp only [hw]
    refine continuousOn_univ.1 (continuousOn_integral_of_compact_support
      (f := fun (p : M × H) h => β p.1 • (star (φ ((ι p.2)⁻¹ * (ι h * p.1))) * φ (ι h * p.1)))
      (isCompact_preimage_mul_inv hι hφs hβs) (Continuous.continuousOn (by fun_prop))
      fun p h _ hh => ?_)
    contrapose! hh
    obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 hh
    exact ⟨_, subset_tsupport _ (right_ne_zero_of_mul h2), _,
      Set.inv_mem_inv.2 (subset_tsupport _ h1), by simp⟩
  obtain ⟨n, u, hu⟩ := exists_norm_integral_inner_sub_sum_lt (leftRegular H)
    (Measure.haar : Measure M) (w := w) hβs
    (fun y hy => by simp [w, image_eq_zero_of_notMem_tsupport hy]) hwc hC hε
  refine ⟨n, u, fun g hg => ?_⟩
  convert hu g hg using 3
  simp only [hw, integral_smul]
  exact integral_eq_integral_cutoff_smul ι hι hφs (F := fun x => star (φ ((ι g)⁻¹ * x)) * φ x)
    (by fun_prop) (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hβ hβs hβ1

/-- **Restriction of the regular representation along a proper homomorphism**: for a proper
continuous homomorphism `ι : H → M` of locally compact Hausdorff groups (e.g. the inclusion of a
closed subgroup), `λ_M ∘ ι` is weakly contained in `λ_H`.  For closed subgroups this is
Bekka–de la Harpe–Valette, *Kazhdan's Property (T)* (2008), Prop. F.1.10.

Proof: for `φ ∈ C_c(M)` and a cutoff function `β`,
`⟨λ_M(ι g)φ, φ⟩ = ∫_M β(y) ⟨λ_H(g) φ_y, φ_y⟩ dy` with `φ_y(h) = φ(ι(h) y)`, and the integral is a
limit of finite sums, uniformly for `g` in a compact set; `C_c(M)` is dense in `L²(M)`, and
coefficients depend continuously on the vector, uniformly in `g`. -/
theorem weaklyContainedIn_comap_leftRegular (ι : H →* M) (hι : IsProperMap ι) :
    WeaklyContainedIn ((leftRegular M).comap ι hι.continuous) (leftRegular H) := by
  intro v C hC ε hε
  obtain ⟨φ, hφ, hφs, hvφ⟩ := exists_norm_inner_leftRegular_sub_regCoeff_le v (half_pos hε)
  obtain ⟨n, u, hu⟩ := exists_norm_regCoeff_comp_sub_sum_lt ι hι hφ hφs hC (half_pos hε)
  refine ⟨n, u, fun g hg => ?_⟩
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (regCoeff φ (ι g)) _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hvφ (ι g)) (hu g hg)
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
