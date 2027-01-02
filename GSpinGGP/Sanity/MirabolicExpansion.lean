/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.MirabolicAudit
import GSpinGGP.Sanity.XiIntegral
import GSpinGGP.TraceFormula.MirabolicExpansion

/-!
# Sanity checks for the Whittaker expansion over the mirabolic group

* `exists_mirabolicIntegral_eq_of_r_eq_zero`: for `r = 0` the mirabolic group `P_{Z'} ⊂ GL₁` is
  trivial and `H_Q̄/F^× = H̃/A_{G̃,H̃}`, so that `𝒫²_{w,w'}` is a positive multiple of
  `(w, w') 𝓛_π(v, v')` on the coefficients of `π`.
* `rankOne_lintegral_xiHG_eq_top`: for `W̃ = 0` and `dim Ṽ = 3` the integral of
  `Ξ^{H̃\G̃}(γ) δ(γ)^{-1/2}` over `N_1\GL_1` diverges.  The convergence of
  `GGPData.lintegral_whittakerFn_mul_xiHG_lt_top` is thus due to the Whittaker function.
* `exists_mirabolicIntegral_ne_zero`, `exists_whittakerExpansion_ne_zero`: for `r ≥ 1` and every
  smooth `w ≠ 0` there is `f` of compact support modulo `A_G̃` with `𝒫²_{w,w}(f) ≠ 0`, and then
  `𝒫¹_{w,w}(f) ≠ 0`.  So neither form is zero by convention.

The exponent of `δ` is checked by `GGPData.exists_le_xiHG_mirabLift_diagonal`: with
`GGPData.exists_xiHG_mirabLift_le` for `N = 0` and `k = 1`, `Ξ^{H̃\G̃}(a) δ(a)^{-1/2}` equals
`δ_B(a)^{1/2}` up to a constant and powers of the logarithm.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. The case `r = 0` -/

/-- For `r = 0` the isomorphism `H̃/A_{G̃,H̃} ≅ H_Q̄/F^×`, on the integrands. -/
private theorem exists_auxBar_equiv_of_r_eq_zero (d : GGPData F) (hr : d.r = 0) :
    ∃ e : d.HmodAGH ≃ₜ* d.auxBar, ∀ {χ : CentralCharOn d} {f : ↥d.G → ℂ},
      IsChiEquivariant d χ f → ∀ q : d.HmodAGH,
        f (d.auxToG (Quotient.out (e q))) = f (Quotient.out q : ↥d.H) := by
  have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  have htop : ∀ y : d.auxBar, y ∈ d.auxBarH := fun y => by
    rw [Subgroup.mem_comap, Subsingleton.elim (d.auxBarProj y) 1]
    exact one_mem _
  obtain ⟨(e : ↥d.auxBarH ≃ₜ* d.HmodAGH), he⟩ := d.exists_auxBarH_equiv
  let i : ↥d.auxBarH ≃ₜ* d.auxBar :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, htop y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  refine ⟨e.symm.trans i, fun {χ f} hχ q => ?_⟩
  obtain ⟨y₀, hy₀, hh, hs⟩ := d.exists_symm_eq_mk he q
  have hi : e.symm.trans i q = QuotientGroup.mk y₀ := hs
  rw [hi, GGPData.apply_auxToG_out hχ, hh]

/-- For `r = 0` the mirabolic group is trivial, and `𝒫²` is `(w, w') 𝓛_π`. -/
theorem exists_mirabolicIntegral_eq_of_r_eq_zero {d : GGPData F} (hr : d.r = 0)
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) :
    ∃ c : ℝ, 0 < c ∧ ∀ w w' : μ.H, ∀ v ∈ localSmoothVectors F π, ∀ v' ∈ localSmoothVectors F π,
      d.mirabolicIntegral μ w w' (d.matCoeff π v v') =
        c * ⟪w', w⟫_ℂ * d.Lpi χ ψ IW π v v' := by
  have h0 : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  obtain ⟨e, he⟩ := exists_auxBar_equiv_of_r_eq_zero d hr
  let ν : Measure d.auxBar := (haar : Measure d.HmodAGH).map e
  have : ν.IsHaarMeasure := e.isHaarMeasure_map haar
  obtain ⟨κ, hκ, hν⟩ : ∃ κ : NNReal, 0 < κ ∧ (haar : Measure d.auxBar) =
      κ • (haar : Measure d.HmodAGH).map e.toHomeomorph :=
    ⟨_, haarScalarFactor_pos_of_isHaarMeasure haar ν, isMulLeftInvariant_eq_smul haar ν⟩
  refine ⟨κ, hκ, fun w w' v hv v' hv' => ?_⟩
  have hμ : ∀ y : ↥d.auxStab, (d.auxProj y).1 = 1 := fun y => by
    have h := mem_glMirabolic_iff.1 (d.auxProj_fst_mem y)
    have hl : ∀ i : Fin (d.r + 1), i = Fin.last d.r := fun i =>
      Fin.lastCases rfl (fun i => h0.elim i) i
    ext i j
    rw [hl i, h j, hl j]
    simp
  have hδ : ∀ y : d.auxBar, (modularCharacter y : ℝ) = 1 := fun y => by
    rw [GGPData.modularCharacter_auxBar, Matrix.det_isEmpty, absF_one, one_pow]
  have hmem := d.matCoeff_mem_weakSchwartzChi IW hπ hv hv'
  rw [GGPData.mirabolicIntegral, hν, integral_smul_nnreal_measure,
    e.toHomeomorph.measurableEmbedding.integral_map, GGPData.Lpi,
    GGPData.xiIntegral_eq_integral_of_r_eq_zero ψ hr hmem]
  simp only [hμ, hδ, map_one, Real.sqrt_one, Complex.ofReal_one, mul_one]
  rw [integral_mul_const, NNReal.smul_def, Complex.real_smul, mul_assoc, mul_comm ⟪w', w⟫_ℂ]
  congr 2
  exact integral_congr_ae (.of_forall fun q => he hmem.1 q)

/-! ## 2. Divergence without the Whittaker function -/

/-- `N_1\GL_1` has infinite volume. -/
private theorem measure_univ_eq_top {n : ℕ} (hn : n = 1)
    {μU : Measure ↥(upperUnitriangularGroup (Fin n) F)}
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin n) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin n) F).subtype haar μU m) :
    m Set.univ = ∞ := by
  subst hn
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hU : IsClosed (upperUnitriangularGroup (Fin 1) F : Set (GL (Fin 1) F)) :=
    isClosed_upperUnitriangularGroup _ _
  have := isMulRightInvariant_unitriangular μU
  -- `GL_1` is not compact
  have hnc : NoncompactSpace (GL (Fin 1) F) := by
    rw [← not_compactSpace_iff]
    intro hc
    obtain ⟨M, hM⟩ := (isCompact_univ (X := GL (Fin 1) F)).exists_bound_of_continuousOn
      (f := fun g => (g : Matrix (Fin 1) (Fin 1) F).det)
      (Units.continuous_val.matrix_det).continuousOn
    obtain ⟨x, hx⟩ := NormedField.exists_lt_norm F (max M 0)
    have hx0 : x ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hx)
    have h := hM (GeneralLinearGroup.scalar (Fin 1) (Units.mk0 x hx0)) trivial
    rw [Matrix.det_fin_one] at h
    exact absurd ((le_max_left M 0).trans_lt hx) (not_lt.2 (by simpa using h))
  have h := hm.lintegral_eq_of_measurable hU.isClosedEmbedding_subtypeVal
    (f := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul] at h
  rw [measure_univ_of_isMulLeftInvariant] at h
  by_contra hne
  exact ENNReal.mul_ne_top (isCompact_univ.measure_lt_top).ne hne h.symm

/-- **Negative check**, `W̃ = 0`, `dim Ṽ = 3`: without the Whittaker function the integral of
`GGPData.lintegral_whittakerFn_mul_xiHG_lt_top` diverges. -/
theorem rankOne_lintegral_xiHG_eq_top
    [MeasurableSpace (GL (Fin (rankOne (K := F)).r) F)]
    [BorelSpace (GL (Fin (rankOne (K := F)).r) F)]
    {C₀ : Set ↥(rankOne (K := F)).G} (hC₀ : IsCompact C₀) (hC₀' : (interior C₀).Nonempty)
    (μU : Measure ↥(upperUnitriangularGroup (Fin (rankOne (K := F)).r) F)) [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin (rankOne (K := F)).r) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin (rankOne (K := F)).r) F).subtype haar μU m) :
    ∫⁻ q, ENNReal.ofReal ((rankOne (K := F)).xiHG C₀
        ((rankOne (K := F)).mkHG ((rankOne (K := F)).mirabLift (CosetSpace.out _ q))) *
      (rankOne (K := F)).mirabWeight (CosetSpace.out _ q)) ∂m = ∞ := by
  obtain ⟨c, hc, h⟩ := (rankOne (K := F)).exists_le_xiHG_mirabLift_diagonal hC₀ hC₀'
  have hle : ∀ γ : GL (Fin (rankOne (K := F)).r) F, c ≤ (rankOne (K := F)).xiHG C₀
      ((rankOne (K := F)).mkHG ((rankOne (K := F)).mirabLift γ)) *
        (rankOne (K := F)).mirabWeight γ := fun γ => by
    have hs : Subsingleton (Fin (rankOne (K := F)).r) := inferInstanceAs (Subsingleton (Fin 1))
    have hγ : γ = GeneralLinearGroup.diagonal fun _ => GeneralLinearGroup.det γ := by
      ext i j
      obtain rfl := Subsingleton.elim i j
      change _ = Matrix.diagonal _ i i
      rw [Matrix.diagonal_apply_eq]
      exact (Matrix.det_eq_elem_of_subsingleton _ i).symm
    have hB : diagModulus (fun _ : Fin (rankOne (K := F)).r => GeneralLinearGroup.det γ) = 1 :=
      Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj =>
        absurd (Subsingleton.elim i j) (Finset.mem_Ioi.1 hj).ne
    have h1 := h fun _ => GeneralLinearGroup.det γ
    rwa [← hγ, hB, Real.sqrt_one, mul_one] at h1
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = ∫⁻ _, ENNReal.ofReal c ∂m := by
        rw [lintegral_const,
          show m Set.univ = ∞ from measure_univ_eq_top (n := (rankOne (K := F)).r) rfl hm,
          ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    _ ≤ _ := lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hle _)

/-! ## 3. A nonzero value for `r ≥ 1` -/

/-- The trivial character of `A_G̃`. -/
private def trivialCentralChar (d : GGPData F) : CentralCharOn d where
  toHom := 1
  continuous := continuous_const
  trivial_AGH _ _ := rfl

/-- For `r ≥ 1` the space `Ṽ` is not a hyperbolic plane, so `A_G̃` consists of scalars on `Ṽ`: if
`y ∈ H_Q̄` lies in `A_G̃ K'`, then modulo the scalars it is an element of the projection of `K'`. -/
private theorem exists_mk_eq_of_auxToG_mem {d : GGPData F} (hr : 0 < d.r) {K' : Subgroup ↥d.G}
    {y : ↥d.auxStab} {a k : ↥d.G} (ha : a ∈ d.AG) (hk : k ∈ K') (h : a * k = d.auxToG y) :
    ∃ y' : ↥d.auxStab, (y' : GSpin d.QV) ∈ K'.map d.snd ∧
      (QuotientGroup.mk y : d.auxBar) = QuotientGroup.mk y' := by
  have hV : ¬ IsHypPlane d.QV := fun h => by
    have h1 : Module.finrank F d.V = d.m + (2 * d.r + 1) := by simp
    have h2 := h.1
    omega
  obtain ⟨⟨a₁, a₂⟩, ⟨-, ha₂⟩, rfl⟩ := ha
  have ha' : a₂ ∈ (scalarGSpin d.QV).range := by
    unfold splitCentralGSpin at ha₂; rwa [ite_eq_right_of_eq_false _ _ (eq_false hV)] at ha₂
  obtain ⟨c, rfl⟩ := ha'
  let z : ↥d.auxStab := ⟨d.incl (scalarGSpin d.QW c), d.incl_mem_auxStab _⟩
  have hz : (z : GSpin d.QV) = scalarGSpin d.QV c := d.incl_scalarGSpin c
  have hzc : z ∈ d.auxCent := ⟨c, hz.symm⟩
  have hs : scalarGSpin d.QV c * d.snd k = y := by
    rw [← d.snd_auxToG y, ← h, map_mul]
    exact congrArg (· * d.snd k) (d.snd_pair (a₁, scalarGSpin d.QV c)).symm
  refine ⟨z⁻¹ * y, ⟨k, hk, ?_⟩, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, hz, ← hs, inv_mul_cancel_left]
  · refine QuotientGroup.eq.2 ?_
    have hc := Subgroup.mem_center_iff.1 (d.auxCent_le_center (inv_mem hzc)) y
    rw [← hc, inv_mul_cancel_left]
    exact inv_mem hzc

/-- A compact open subgroup of `G̃` whose projection to `Ṽ` acts trivially on a smooth vector. -/
private theorem exists_compactOpen_fix {d : GGPData F} {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
    {w : μ.H} (hw : w ∈ smoothVectors μ) :
    ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ IsCompact (K' : Set ↥d.G) ∧
      ∀ y : ↥d.auxStab, (y : GSpin d.QV) ∈ K'.map d.snd → μ.ρ (d.auxProj y).1 w = w := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hU, hUw⟩ := (mem_smoothVectors_iff μ).1 hw
  have h1 : (fun y : ↥d.auxStab => (d.auxProj y).1) ⁻¹' (U : Set _) ∈ 𝓝 (1 : ↥d.auxStab) :=
    (continuous_fst.comp d.continuous_auxProj).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simp [U.one_mem]))
  obtain ⟨O, hO, hOU⟩ := (mem_nhds_subtype _ _ _).1 h1
  have h2 : d.snd ⁻¹' O ∈ 𝓝 (1 : ↥d.G) :=
    d.continuous_snd.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨K', ho, hc, hK⟩ := exists_compactOpenSubgroup_subset _ h2
  refine ⟨K', ho, hc, fun y hy => hUw _ (hOU ?_)⟩
  obtain ⟨k, hk, hky⟩ := hy
  change (y : GSpin d.QV) ∈ O
  rw [← hky]
  exact hK hk

/-- The indicator function of `A_G̃ K'`, for `K'` a compact open subgroup. -/
private theorem exists_indicator_mem_weakSchwartzChi {d : GGPData F} (IW : d.IwasawaDatum)
    {K' : Subgroup ↥d.G} (ho : IsOpen (K' : Set ↥d.G)) (hc : IsCompact (K' : Set ↥d.G)) :
    ∃ f ∈ d.WeakSchwartzChi (trivialCentralChar d) IW, HasCompactSupportModAG d f ∧
      IsLocallyConstant f ∧ f 1 = 1 ∧
      ∀ g, f g ≠ 0 → f g = 1 ∧ ∃ a ∈ d.AG, ∃ k ∈ K', a * k = g := by
  have : d.AG.Normal := Subgroup.normal_of_le_center d.AG_le_center
  let A : Subgroup ↥d.G := d.AG ⊔ K'
  have hAo : IsOpen (A : Set ↥d.G) := Subgroup.isOpen_mono le_sup_right ho
  let f : ↥d.G → ℂ := (A : Set ↥d.G).indicator 1
  have hfl : IsLocallyConstant f := isLocallyConstant_indicator_of_isClopen
    ⟨A.isClosed_of_isOpen hAo, hAo⟩ (.const 1)
  have hf1 : ∀ {g}, g ∈ A → f g = 1 := fun h => Set.indicator_of_mem (s := (A : Set ↥d.G)) h 1
  have hf0 : ∀ {g}, g ∉ A → f g = 0 := fun h => Set.indicator_of_notMem (s := (A : Set ↥d.G)) h 1
  have hA : ∀ g, f g ≠ 0 → f g = 1 ∧ ∃ a ∈ d.AG, ∃ k ∈ K', a * k = g := fun g hg => by
    have h : g ∈ A := by_contra fun h => hg (hf0 h)
    exact ⟨hf1 h, Subgroup.mem_sup_of_normal_left.1 h⟩
  have hχ : IsChiEquivariant d (trivialCentralChar d) f := fun a g => by
    have h : (a : ↥d.G) * g ∈ A ↔ g ∈ A :=
      A.mul_mem_cancel_left (Subgroup.mem_sup_left a.property)
    by_cases hg : g ∈ A
    · rw [hf1 (h.2 hg), hf1 hg]; simp [trivialCentralChar]
    · rw [hf0 (mt h.1 hg), hf0 hg, mul_zero]
  have hfc : HasCompactSupportModAG d f := ⟨K', hc, fun g hg => by
    obtain ⟨-, a, ha, k, hk, h⟩ := hA g hg
    exact ⟨a, ha, k, hk, h⟩⟩
  exact ⟨f, GGPData.HCSchwartzChi_subset_weakSchwartzChi d _ IW
    (GGPData.mem_HCSchwartzChi_of_hasCompactSupportModAG d _ IW hfl hχ hfc), hfc, hfl,
    hf1 A.one_mem, hA⟩

/-- **`𝒫²_{w,w} ≠ 0` for `r ≥ 1` and every smooth `w ≠ 0`**: on the indicator function of `A_G̃ K'`,
for `K'` small, the integral is `‖w‖²` times the volume of a nonempty open set. -/
theorem exists_mirabolicIntegral_ne_zero {d : GGPData F} (hr : 0 < d.r) (IW : d.IwasawaDatum)
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} {w : μ.H} (hw : w ∈ smoothVectors μ) (hw0 : w ≠ 0) :
    ∃ χ : CentralCharOn d, ∃ f ∈ d.WeakSchwartzChi χ IW, HasCompactSupportModAG d f ∧
      d.mirabolicIntegral μ w w f ≠ 0 := by
  obtain ⟨K', ho, hc, hK'⟩ := exists_compactOpen_fix hw
  obtain ⟨f, hf, hfc, hfl, hf1, hfA⟩ := exists_indicator_mem_weakSchwartzChi IW ho hc
  have hχ := (GGPData.mem_weakSchwartzChi_iff.1 hf).2.1
  refine ⟨_, f, hf, hfc, ?_⟩
  -- the image `Kᵥ` of `K'` in `H_Q̄`, a compact subgroup
  let Kv : Subgroup ↥d.auxStab := (K'.map d.snd).subgroupOf d.auxStab
  have hKv : IsCompact (Kv : Set ↥d.auxStab) :=
    d.isClosed_auxStab.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hc.image d.continuous_snd)
  -- the support `S` of the integrand
  let S : Set d.auxBar := {q | f (d.auxToG (Quotient.out q)) ≠ 0}
  have hS : ∀ q ∈ S, ∃ y ∈ Kv, q = QuotientGroup.mk y := fun q hq => by
    obtain ⟨-, a, ha, k, hk, h⟩ := hfA _ hq
    obtain ⟨y, hy, h'⟩ := exists_mk_eq_of_auxToG_mem hr ha hk h
    exact ⟨y, hy, (Quotient.out_eq q).symm.trans h'⟩
  have hSo : IsOpen S := by
    refine (QuotientGroup.isOpenQuotientMap_mk (N := d.auxCent)).isQuotientMap.isOpen_preimage.1 ?_
    have h : QuotientGroup.mk ⁻¹' S = d.auxToG ⁻¹' (f ⁻¹' {0}ᶜ) := Set.ext fun y =>
      not_congr (by rw [GGPData.apply_auxToG_out hχ y]; rfl)
    rw [h]
    exact (hfl _).preimage d.isClosedEmbedding_auxToG.continuous
  have hS1 : S.Nonempty := ⟨QuotientGroup.mk 1, by
    change f _ ≠ 0
    rw [GGPData.apply_auxToG_out hχ, map_one, hf1]; exact one_ne_zero⟩
  have hSfin : (haar : Measure d.auxBar) S ≠ ∞ :=
    ((measure_mono fun q hq => by
      obtain ⟨y, hy, rfl⟩ := hS q hq
      exact Set.mem_image_of_mem _ hy).trans_lt
        (hKv.image QuotientGroup.continuous_mk).measure_lt_top).ne
  have hint : d.mirabolicIntegral μ w w f =
      ∫ q : d.auxBar, S.indicator (fun _ => ⟪w, w⟫_ℂ) q ∂haar := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    by_cases hq : q ∈ S
    · obtain ⟨y, hy, hqy⟩ := hS q hq
      have h1 : (d.auxProj (Quotient.out q)).1 = (d.auxProj y).1 := by
        rw [d.auxProj_out_fst, hqy]; rfl
      have h2 : (modularCharacter q : ℝ) = 1 := by
        have h := TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hKv hy
        rw [hqy, ← NNReal.coe_one, ← h, GGPData.modularCharacter_auxBar,
          GGPData.modularCharacter_auxStab]
        rfl
      simp only [Set.indicator_of_mem hq, h1, h2, (hfA _ hq).1, hK' y hy, Real.sqrt_one,
        Complex.ofReal_one, one_mul, mul_one]
    · simp only [Set.indicator_of_notMem hq, not_not.1 hq, zero_mul]
  rw [hint, integral_indicator hSo.measurableSet, setIntegral_const]
  refine smul_ne_zero ?_ (inner_self_ne_zero.2 hw0)
  exact (ENNReal.toReal_pos (hSo.measure_pos _ hS1).ne' hSfin).ne'

/-- Hence `𝒫¹_{w,w} ≠ 0` for `r ≥ 1`, `μ` tempered and every smooth `w ≠ 0`. -/
theorem exists_whittakerExpansion_ne_zero {d : GGPData F} (hr : 0 < d.r) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) [MeasurableSpace (GL (Fin (d.r + 1)) F)]
    [BorelSpace (GL (Fin (d.r + 1)) F)] [MeasurableSpace (GL (Fin d.r) F)]
    [BorelSpace (GL (Fin d.r) F)] {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ)
    {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
    (hℓ0 : ℓ ≠ 0) (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype haar μU m)
    {w : ↥(smoothVectors μ)} (hw0 : w ≠ 0) :
    ∃ χ : CentralCharOn d, ∃ f ∈ d.WeakSchwartzChi χ IW, d.whittakerExpansion χ ψ IW m
      (fun γ => whittakerFn ℓ w (leftCornerGL γ 0)) (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
        f ≠ 0 := by
  obtain ⟨χ, f, hf, hfc, h⟩ := exists_mirabolicIntegral_ne_zero hr IW w.property
    fun h => hw0 (Subtype.ext h)
  obtain ⟨c, -, hc⟩ := GGPData.exists_mirabolicIntegral_eq_of_hasCompactSupportModAG hμ ψ hℓ μU hm
    hℓ0
  exact ⟨χ, f, hf, fun h0 => h (by rw [hc χ IW w w f hf hfc, h0, mul_zero])⟩

end GSpinGGP.Sanity
