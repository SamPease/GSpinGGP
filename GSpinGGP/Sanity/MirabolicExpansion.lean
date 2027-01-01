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
  obtain ⟨y₀, hy₀, hh⟩ : ((Quotient.out q : ↥d.H) : ↥d.G) ∈ d.auxH.map d.auxToG :=
    d.map_auxToG_auxH.symm ▸ (Quotient.out q : ↥d.H).property
  have hm : (QuotientGroup.mk y₀ : d.auxBar) ∈ d.auxBarH := d.mk_mem_auxBarH_iff.2 hy₀
  have hs : e.symm q = ⟨QuotientGroup.mk y₀, hm⟩ := by
    rw [ContinuousMulEquiv.symm_apply_eq, he y₀ hm (Quotient.out q) hh.symm]
    exact (Quotient.out_eq q).symm
  have hi : e.symm.trans i q = QuotientGroup.mk y₀ := congrArg Subtype.val hs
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
    xiIntegral_eq_integral_of_r_eq_zero ψ χ IW hr hmem]
  simp only [hμ, hδ, map_one, Real.sqrt_one, Complex.ofReal_one, mul_one]
  rw [integral_mul_const, NNReal.smul_def, Complex.real_smul, mul_assoc, mul_comm ⟪w', w⟫_ℂ]
  congr 2
  exact integral_congr_ae (.of_forall fun q => he hmem.1 q)

/-! ## 2. Divergence without the Whittaker function -/

/-- `Ξ^{H̃\G̃}(a) δ(a)^{-1/2} ≥ c δ_B(a)^{1/2}` on the diagonal torus of `GL_r`. -/
theorem exists_le_xiHG_mirabLift_diagonal (d : GGPData F) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Fin d.r → Fˣ, c * √(diagModulus a) ≤
      d.xiHG C₀ (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a))) *
        d.mirabWeight (GeneralLinearGroup.diagonal a) := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  obtain ⟨IW₀⟩ := d.base.exists_iwasawaDatum
  obtain ⟨D, C, hC, h⟩ := GGPData.prop_8_4_1_ii_a_lower hb hf h0 C₀ hC₀ hC₀' IW₀
  have hX : 0 < IW₀.xiHC 1 := IW₀.toIwasawaDecomp.xi_pos 1
  have hL : 0 < d.base.logNormModAG 1 :=
    zero_lt_one.trans_le (d.base.isLogNorm_logNormModAG.one_le 1)
  refine ⟨IW₀.xiHC 1 / (C * d.base.logNormModAG 1 ^ D), by positivity, fun a => ?_⟩
  set t := GeneralLinearGroup.diagonal a
  have ht := d.Pbar_mirabLift_diagonal_snd a
  have hM : d.mirabLift t ∈ d.flagLeviZ.M := GGPData.mem_flagLeviZ_of_torusZ ht
  have h1 := h _ (d.mirabLift_diagonal_mem_cone hb hf a) ⟨_, hM⟩ 1 _
    (d.Pbar_mirabLift_fst t) ht (by rw [map_one, mul_one])
  have hp : 0 < ∏ i, absF (a i : F) ^ (d.m + d.r) :=
    Finset.prod_pos fun i _ => pow_pos (absF_pos (a i).ne_zero) _
  rw [d.modularCharacter_mirabLift_diagonal a hM, Real.sqrt_mul (diagModulus_pos a).le] at h1
  rw [d.mirabWeight_diagonal a, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hp)]
  linarith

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
  have hs : Subsingleton ↥(upperUnitriangularGroup (Fin 1) F) := by
    refine ⟨fun a b => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
    rw [Subsingleton.elim j i]
    exact ((UpperUnitriangularGroup.mem_iff.1 a.property).2 i).trans
      ((UpperUnitriangularGroup.mem_iff.1 b.property).2 i).symm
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
  obtain ⟨c, hc, h⟩ := exists_le_xiHG_mirabLift_diagonal (rankOne (K := F)) hC₀ hC₀'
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

end GSpinGGP.Sanity
