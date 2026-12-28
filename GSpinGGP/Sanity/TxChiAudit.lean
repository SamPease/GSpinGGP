/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.TxHarmonic
import GSpinGGP.Sanity.TxHarmonicAudit
import GSpinGGP.TraceFormula.TxChiKernel
import GSpinGGP.TraceFormula.TxChiLift
import GSpinGGP.TraceFormula.TxExpDomain
import TauCeti.Analysis.Normed.Ring.CompactMonoid

/-!
# Sanity checks for the harmonic analysis on `T_x` with central character

At `x = 1`, on every datum: `T_1(F) = F^×`, so `T_1(F)/F^×` is a point and every function on
`T_1(F)` is strongly cuspidal.  For `χ = 1` and `f₁ = f₂ = 1`, with `m` the mass of the point:

* `txThetaEll_one`: `θ_1 = m > 0`; `txKernelChi_one`: the kernel is the constant `m`.
* `one_mem_txScuspTestFn_one`, `coe_mem_txSat_one`: the hypotheses of `txKernelChi_spec` hold, so
  the theorem applies; `txEllInt_one`: it gives `m²` for the elliptic integral, which is not `0`.
* `txChiProj_indicator_one`: the average of `1_{Ω''}` over `F^×` is `vol(C) > 0`, so `txChiProj` and
  `txCutVol` are not degenerate.

For a character that is not its own inverse: `testEta` is the unramified character of `F^×` with
`η(c₀) = i` for a chosen `c₀` with `|c₀| > 1`, and `testChi` a central character of `G(F)` with
`χ_W = η`, `χ_V = η⁻¹`.  Then `η` and `η⁻¹` are told apart:

* `txEllInt_of_mul_eq_one`: `m²` for the elliptic integral of `f₁`, `f₂` with `f₁ f₂ = 1`, computed
  from the definition, without the theorem; `integral_txKernelChi_testChi`: `txKernelChi_spec` gives
  the same value for the kernel of `f₁(c) = η(c)⁻¹`, `f₂(c) = η(c)`.
* `txChiProj_testEta`: the average of `1_{Ω''}` against `η` is `−i vol(C)` at `c₀`.
* `exists_txLift_testEta`: `exists_nhds_txLift_chi` applies to `b = 1_{ω''} ≠ 0`, and gives `f` with
  `θ_f(1) = 1` and `f(c₀) = −i f(1)`.
-/

noncomputable section

open Filter MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

open GGPData AxiomRedTeam.TxHarmonicCheck

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  (d : GGPData F)

private theorem compactSpace_one : CompactSpace (d.TorusQuot (d.torusOf 1)) :=
  have := torusQuot_one_subsingleton (d := d)
  Finite.compactSpace

theorem txQuotMeasure_one_univ_pos : 0 < (d.txQuotMeasure 1).real Set.univ :=
  have := compactSpace_one d
  ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
    isCompact_univ.measure_lt_top.ne

/-- Every element of `T_1(F)` is a scalar. -/
theorem exists_txScalar_eq_one (t : ↥(d.torusOf 1)) : ∃ c : Fˣ, d.txScalar 1 c = t := by
  have ht : t ∈ d.scalarsIn (d.torusOf 1) := by
    rw [scalarsIn_torusOf_one_eq_top]; exact Subgroup.mem_top t
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ht
  exact ⟨c, Subtype.ext hc⟩

/-- `θ_f = m f` on `T_1(F)`, which is commutative. -/
theorem txThetaEll_eq_mul (f : ↥(d.torusOf 1) → ℂ) (t : ↥(d.torusOf 1)) :
    d.txThetaEll 1 f t = ((d.txQuotMeasure 1).real Set.univ : ℂ) * f t := by
  have e : d.txOrbitFn 1 f t = fun _ => f t := by
    funext q
    induction q using QuotientGroup.induction_on with | H y => ?_
    obtain ⟨c, rfl⟩ := exists_txScalar_eq_one d t
    rw [txOrbitFn_mk, mul_assoc, (d.txScalar_commute c y).eq, inv_mul_cancel_left]
  rw [txThetaEll, e, integral_const, Complex.real_smul]

/-- `θ_1 = m`. -/
theorem txThetaEll_one (t : ↥(d.torusOf 1)) :
    d.txThetaEll 1 (fun _ => 1) t = ((d.txQuotMeasure 1).real Set.univ : ℂ) := by
  rw [txThetaEll_eq_mul, mul_one]

/-- The kernel of `f₁ = f₂ = 1` is the constant `m`. -/
theorem txKernelChi_one (q : d.TorusQuot (d.torusOf 1)) :
    d.txKernelChi 1 (fun _ => 1) (fun _ => 1) q = ((d.txQuotMeasure 1).real Set.univ : ℂ) := by
  simp [txKernelChi]

/-- `1 ∈ TxScuspTestFn 1 1`. -/
theorem one_mem_txScuspTestFn_one {η : Fˣ →* Circle} (hη : ∀ c, η c = 1) :
    (fun _ => 1 : ↥(d.torusOf 1) → ℂ) ∈ d.TxScuspTestFn 1 η := by
  refine ⟨IsLocallyConstant.const 1, fun c t => by simp [hη], ⟨{1}, isCompact_singleton,
    fun t _ => ?_⟩, isTxStronglyCuspidal_one d _⟩
  exact ⟨t, exists_txScalar_eq_one d t, 1, rfl, mul_one t⟩

/-- `F^× Ω'' = T_1(F)` if `1 ∈ Ω''`. -/
theorem coe_mem_txSat_one {Ω'' : Set ↥(d.torusOf 1)} (h1 : 1 ∈ Ω'') (t : ↥(d.torusOf 1)) :
    (t : ↥(GSpin d.QW)) ∈ d.txSat 1 Ω'' := by
  obtain ⟨c, rfl⟩ := exists_txScalar_eq_one d t
  exact ⟨c, 1, h1, by simp⟩

/-- **`txKernelChi_spec` at `x = 1`, `χ = 1`, `f₁ = f₂ = 1`** gives `m² ≠ 0` for the elliptic
integral. -/
theorem txEllInt_one :
    d.txEllInt 1 (d.txThetaEll 1 fun _ => 1) (d.txThetaEll 1 fun _ => 1) =
      ((d.txQuotMeasure 1).real Set.univ : ℂ) ^ 2 ∧
    d.txEllInt 1 (d.txThetaEll 1 fun _ => 1) (d.txThetaEll 1 fun _ => 1) ≠ 0 := by
  have hx := isNondeg_fixedSub_of_isSS d.nondeg 1 (isSS_one_W d)
  obtain ⟨C, Ω', Ω'', hp, -, hc⟩ :=
    d.exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain hx (isSS_one_W d)
      Filter.univ_mem Filter.univ_mem Filter.univ_mem
  have h := (txKernelChi_spec (χ := CentralCharOn.one d) (isSS_one_W d) (hell_one d) hp hc
    (one_mem_txScuspTestFn_one d fun _ => rfl) (one_mem_txScuspTestFn_one d fun _ => rfl)
    fun t _ => coe_mem_txSat_one d hp.self_mem_right t).2.2
  simp only [txKernelChi_one, integral_const, Complex.real_smul] at h
  rw [← h, ← sq]
  exact ⟨rfl, pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (txQuotMeasure_one_univ_pos d).ne')⟩

/-- **The average of `1_{Ω''}` over `F^×`** is `vol(C) > 0` at `x = 1`, `η = 1`. -/
theorem txChiProj_indicator_one {hx : IsNondeg (d.QW.comp (fixedSub 1).subtype)}
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix 1 hx).G} {N'' : Set ↥(d.torusOf 1)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix 1 hx).G} {Ω'' : Set ↥(d.torusOf 1)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (t : ↥(d.torusOf 1)) :
    d.txChiProj 1 1 (Ω''.indicator fun _ => 1) t = (d.txCutVol 1 C : ℂ) ∧ 0 < d.txCutVol 1 C := by
  refine ⟨?_, txCutVol_pos hc.isOpen_scalars hc.isCompact_scalars⟩
  have h := hc.integral_indicator_mul (φ := fun _ => (1 : ℂ)) (fun _ _ => rfl)
    (fun t _ => coe_mem_txSat_one d hp.self_mem_right t) t
  rw [Complex.real_smul, mul_one] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun a => ?_)
  change (1 : ℂ) * Ω''.indicator _ (a * t) = _
  rw [one_mul, scalarsIn_commute]

/-! ## A character that is not its own inverse -/

/-- An element `c₀ ∈ F^×` with `|c₀| > 1`. -/
def testUnit (F : Type) [NontriviallyNormedField F] : Fˣ :=
  Units.mk0 (NormedField.exists_one_lt_norm F).choose
    (norm_pos_iff.1 (one_pos.trans (NormedField.exists_one_lt_norm F).choose_spec))

omit [LocalField F] [IsUltrametricDist F] in
theorem log_norm_testUnit_pos : 0 < Real.log ‖(testUnit F : F)‖ :=
  Real.log_pos (NormedField.exists_one_lt_norm F).choose_spec

/-- `(π / 2) / log |c₀|`. -/
def testExponent (F : Type) [NontriviallyNormedField F] : ℝ :=
  (Real.pi / 2) / Real.log ‖(testUnit F : F)‖

/-- The unramified character `η(c) = exp(i α log |c|)`, `α = (π / 2) / log |c₀|`. -/
def testEta (F : Type) [NontriviallyNormedField F] : Fˣ →* Circle where
  toFun c := Circle.exp (testExponent F * Real.log ‖(c : F)‖)
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 a.ne_zero)
      (norm_ne_zero_iff.2 b.ne_zero), mul_add, Circle.exp_add]

omit [LocalField F] [IsUltrametricDist F] in
theorem continuous_testEta : Continuous (testEta F) :=
  Circle.exp.continuous.comp (continuous_const.mul
    ((continuous_norm.comp Units.continuous_val).log fun c => norm_ne_zero_iff.2 c.ne_zero))

omit [LocalField F] [IsUltrametricDist F] in
/-- `η(c₀) = i`. -/
theorem testEta_testUnit : (testEta F (testUnit F) : ℂ) = Complex.I := by
  simp only [testEta, MonoidHom.coe_mk, OneHom.coe_mk, testExponent]
  rw [div_mul_cancel₀ _ (log_norm_testUnit_pos (F := F)).ne']
  simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

omit [LocalField F] [IsUltrametricDist F] in
/-- `η(c₀)⁻¹ = −i`. -/
theorem testEta_testUnit_inv : (((testEta F (testUnit F))⁻¹ : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_inv_eq_conj, testEta_testUnit, Complex.conj_I]

omit [LocalField F] in
theorem isLocallyConstant_testEta : IsLocallyConstant (testEta F) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro c
  filter_upwards [((IsUltrametricDist.isOpen_sphere (0 : F)
    (norm_ne_zero_iff.2 c.ne_zero)).preimage Units.continuous_val).mem_nhds (by simp)] with y hy
  have hy' : ‖(y : F)‖ = ‖(c : F)‖ := by simpa using hy
  simp [testEta, hy']

omit [LocalField F] [IsUltrametricDist F] in
/-- `η = 1` on every compact subgroup of `F^×`. -/
theorem testEta_eq_one_of_mem {C : Subgroup Fˣ} (hC : IsCompact (C : Set Fˣ)) {c : Fˣ}
    (hc : c ∈ C) : testEta F c = 1 := by
  have := isCompact_iff_compactSpace.1 hC
  have h : ‖(c : F)‖ = 1 := ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace
    (⟨C.subtype, continuous_subtypeVal⟩ : ↥C →ₜ* Fˣ) ⟨c, hc⟩
  simp [testEta, h]

/-- A central character `χ` of `G(F)`, on every datum, with `χ_W = η`, `χ_V = η⁻¹`:
`exp(i α (log |det g_W| / dim C(W) − log |det g_V| / dim C(V)))`, `det` the determinant of left
multiplication on the Clifford algebra. -/
def testChi (d : GGPData F) : CentralCharOn d where
  toHom :=
    { toFun := fun a =>
        Circle.exp (testExponent F *
          (Real.log ‖((detChar d.QW (d.fst a.1) : Fˣ) : F)‖ /
              (Module.finrank F (CliffordAlgebra d.QW) : ℝ) -
           Real.log ‖((detChar d.QV (d.snd a.1) : Fˣ) : F)‖ /
              (Module.finrank F (CliffordAlgebra d.QV) : ℝ)))
      map_one' := by simp
      map_mul' := fun a b => by
        have h1 : ‖((detChar d.QW (d.fst (a * b).1) : Fˣ) : F)‖ =
            ‖((detChar d.QW (d.fst a.1) : Fˣ) : F)‖ * ‖((detChar d.QW (d.fst b.1) : Fˣ) : F)‖ := by
          simp [map_mul, Units.val_mul, norm_mul]
        have h2 : ‖((detChar d.QV (d.snd (a * b).1) : Fˣ) : F)‖ =
            ‖((detChar d.QV (d.snd a.1) : Fˣ) : F)‖ * ‖((detChar d.QV (d.snd b.1) : Fˣ) : F)‖ := by
          simp [map_mul, Units.val_mul, norm_mul]
        rw [h1, h2,
          Real.log_mul (norm_ne_zero_iff.2 (Units.ne_zero _))
            (norm_ne_zero_iff.2 (Units.ne_zero _)),
          Real.log_mul (norm_ne_zero_iff.2 (Units.ne_zero _))
            (norm_ne_zero_iff.2 (Units.ne_zero _))]
        rw [← Circle.exp_add]
        congr 1
        ring }
  continuous := by
    refine Circle.exp.continuous.comp (continuous_const.mul (Continuous.sub ?_ ?_))
    · exact (((continuous_detChar d.QW).comp (d.continuous_fst.comp continuous_subtypeVal)).norm.log
        fun _ => norm_ne_zero_iff.2 (Units.ne_zero _)).div_const _
    · exact (((continuous_detChar d.QV).comp (d.continuous_snd.comp continuous_subtypeVal)).norm.log
        fun _ => norm_ne_zero_iff.2 (Units.ne_zero _)).div_const _
  trivial_AGH := by
    rintro a ⟨c, rfl⟩
    have hW : (Module.finrank F (CliffordAlgebra d.QW) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (finrank_cliffordAlgebra_ne_zero d.QW)
    have hV : (Module.finrank F (CliffordAlgebra d.QV) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (finrank_cliffordAlgebra_ne_zero d.QV)
    have h1 : d.fst ((d.diag.comp (scalarGSpin d.QW)) c) = scalarGSpin d.QW c := rfl
    have h2 : d.snd ((d.diag.comp (scalarGSpin d.QW)) c) = scalarGSpin d.QV c := by
      change d.incl (scalarGSpin d.QW c) = scalarGSpin d.QV c
      exact d.incl_scalarGSpin c
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, h1, h2, detChar_scalarGSpin, norm_pow, Real.log_pow]
    rw [mul_div_cancel_left₀ _ hW, mul_div_cancel_left₀ _ hV, sub_self, mul_zero, Circle.exp_zero]

/-- `χ_W = η`. -/
theorem testChi_chiW (d : GGPData F) : (testChi d).chiW = testEta F := by
  ext c
  have hW : (Module.finrank F (CliffordAlgebra d.QW) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (finrank_cliffordAlgebra_ne_zero d.QW)
  have h1 : d.fst (d.scalarPair c 1) = scalarGSpin d.QW c := rfl
  have h2 : d.snd (d.scalarPair c 1) = 1 := map_one (scalarGSpin d.QV)
  simp only [CentralCharOn.chiW_apply, testChi, testEta, MonoidHom.coe_mk, OneHom.coe_mk,
    h1, h2, map_one, detChar_scalarGSpin, Units.val_one, norm_one,
    Real.log_one, zero_div, sub_zero, norm_pow, Real.log_pow, mul_div_cancel_left₀ _ hW]

/-- `χ_V = η⁻¹`. -/
theorem testChi_chiV (d : GGPData F) : (testChi d).chiV = (testEta F)⁻¹ := by
  ext c
  have hV : (Module.finrank F (CliffordAlgebra d.QV) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (finrank_cliffordAlgebra_ne_zero d.QV)
  have h1 : d.fst (d.scalarPair 1 c) = 1 := map_one (scalarGSpin d.QW)
  have h2 : d.snd (d.scalarPair 1 c) = scalarGSpin d.QV c := rfl
  simp only [CentralCharOn.chiV_apply, testChi, testEta, MonoidHom.coe_mk, OneHom.coe_mk,
    MonoidHom.inv_apply, h1, h2, map_one, detChar_scalarGSpin, Units.val_one, norm_one,
    Real.log_one, zero_div, zero_sub, norm_pow, Real.log_pow, mul_div_cancel_left₀ _ hV,
    mul_neg, Circle.exp_neg]

/-- The function `c ↦ η(c)⁻¹` on `T_1(F) = F^×`. -/
def charFn (η : Fˣ →* Circle) (t : ↥(d.torusOf 1)) : ℂ :=
  (((η ((d.txScalarsEquiv 1).symm
    ⟨t, by rw [scalarsIn_torusOf_one_eq_top]; exact Subgroup.mem_top t⟩))⁻¹ : Circle) : ℂ)

theorem charFn_txScalar (η : Fˣ →* Circle) (c : Fˣ) :
    charFn d η (d.txScalar 1 c) = (((η c)⁻¹ : Circle) : ℂ) :=
  congrArg (fun c => (((η c)⁻¹ : Circle) : ℂ)) ((d.txScalarsEquiv 1).symm_apply_apply c)

theorem charFn_mem_txScuspTestFn {η : Fˣ →* Circle} (hη : IsLocallyConstant η) :
    charFn d η ∈ d.TxScuspTestFn 1 η := by
  refine ⟨?_, fun c t => ?_, ⟨{1}, isCompact_singleton, fun t _ =>
    ⟨t, exists_txScalar_eq_one d t, 1, rfl, mul_one t⟩⟩, isTxStronglyCuspidal_one d _⟩
  · exact (hη.comp fun c => ((c⁻¹ : Circle) : ℂ)).comp_continuous
      ((d.txScalarsEquiv 1).symm.continuous.comp (continuous_id.subtype_mk _))
  · obtain ⟨c', rfl⟩ := exists_txScalar_eq_one d t
    rw [← map_mul, charFn_txScalar, charFn_txScalar, map_mul, mul_inv, Circle.coe_mul]

theorem charFn_mul_charFn_inv (η : Fˣ →* Circle) (t : ↥(d.torusOf 1)) :
    charFn d η t * charFn d η⁻¹ t = 1 := by
  simp [charFn]

/-- The integrand of `txEllInt` at `x = 1` is the constant `m²` for `f₁ f₂ = 1`. -/
private theorem txExt_integrand_of_mul_eq_one {f₁ f₂ : ↥(d.torusOf 1) → ℂ}
    (h : ∀ t, f₁ t * f₂ t = 1) (t : ↥(d.torusOf 1)) :
    d.txExt 1 (fun t => (weylDisc (d.lieTx 1)
      ((d.txAmbEquiv 1 t : ↥(d.txAmb 1)) : (CliffordAlgebra d.QW)ˣ) : ℂ) *
        d.txThetaEll 1 f₁ t * d.txThetaEll 1 f₂ t) (t : ↥(GSpin d.QW)) =
      ((d.txQuotMeasure 1).real Set.univ : ℂ) ^ 2 := by
  rw [txExt_of_mem _ t, weylDisc_lieTx_one, txThetaEll_eq_mul, txThetaEll_eq_mul,
    Complex.ofReal_one, one_mul, mul_mul_mul_comm, h, mul_one, sq]

/-- **`txEllInt = m²`** at `x = 1` for `f₁ f₂ = 1`, computed from the definition. -/
theorem txEllInt_of_mul_eq_one {f₁ f₂ : ↥(d.torusOf 1) → ℂ} (h : ∀ t, f₁ t * f₂ t = 1) :
    d.txEllInt 1 (d.txThetaEll 1 f₁) (d.txThetaEll 1 f₂) =
      ((d.txQuotMeasure 1).real Set.univ : ℂ) ^ 2 := by
  let _ : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
  have := txEllTorusClass_one_subsingleton d
  have : Nonempty (d.TxEllTorusClass 1) :=
    let ⟨t, ht⟩ := hell_one d
    ⟨Quot.mk _ ⟨_, t, ht, rfl⟩⟩
  let c₀ : d.TxEllTorusClass 1 := Classical.arbitrary _
  refine (tsum_eq_single c₀ fun c hc => absurd (Subsingleton.elim c c₀) hc).trans ?_
  have hS : (Quot.out c₀).val = d.torusOf 1 := txEllTorus_one_val d _
  have hw : d.txWeylCardOf 1 (Quot.out c₀).val = 1 := by rw [hS]; exact txWeylCardOf_one d
  have : CompactSpace (d.TorusQuot (Quot.out c₀).val) := by rw [hS]; exact compactSpace_one d
  rw [hw, Nat.cast_one, inv_one, one_mul]
  refine (integral_congr_ae (.of_forall fun q => txExt_integrand_of_mul_eq_one d h
    ⟨_, le_torusOf_of_txEllTorus _ (Quotient.out q).property⟩)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **`txKernelChi_spec` for `χ_W = η`, `χ_V = η⁻¹`** gives the value of
`txEllInt_of_mul_eq_one`. -/
theorem integral_txKernelChi_testChi :
    ∫ q, d.txKernelChi 1 (charFn d (testEta F)) (charFn d (testEta F)⁻¹) q ∂(d.txQuotMeasure 1) =
      ((d.txQuotMeasure 1).real Set.univ : ℂ) ^ 2 := by
  have hx := isNondeg_fixedSub_of_isSS d.nondeg 1 (isSS_one_W d)
  obtain ⟨C, Ω', Ω'', hp, -, hc⟩ :=
    d.exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain hx (isSS_one_W d)
      Filter.univ_mem Filter.univ_mem Filter.univ_mem
  have h₁ : charFn d (testEta F) ∈ d.TxScuspTestFn 1 (testChi d).chiW := by
    rw [testChi_chiW]; exact charFn_mem_txScuspTestFn d isLocallyConstant_testEta
  have h₂ : charFn d (testEta F)⁻¹ ∈ d.TxScuspTestFn 1 (testChi d).chiV := by
    rw [testChi_chiV]
    exact charFn_mem_txScuspTestFn d ((isLocallyConstant_testEta (F := F)).comp fun c => c⁻¹)
  rw [(txKernelChi_spec (isSS_one_W d) (hell_one d) hp hc h₁ h₂
    fun t _ => coe_mem_txSat_one d hp.self_mem_right t).2.2,
    txEllInt_of_mul_eq_one d (charFn_mul_charFn_inv d _)]

/-- **The average of `1_{Ω''}` against `η`** is `−i vol(C)` at `c₀`. -/
theorem txChiProj_testEta {hx : IsNondeg (d.QW.comp (fixedSub 1).subtype)}
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix 1 hx).G} {N'' : Set ↥(d.torusOf 1)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix 1 hx).G} {Ω'' : Set ↥(d.torusOf 1)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hc : d.IsDiagScalarDomain hx C Ω' Ω'') :
    d.txChiProj 1 (testEta F) (Ω''.indicator fun _ => 1)
      (d.txScalar 1 (testUnit F)) = -Complex.I * (d.txCutVol 1 C : ℂ) := by
  have heq := isTxChiEquivariant_txChiProj (d := d) (x := 1) (η := testEta F)
    (f₀ := Ω''.indicator fun _ => 1) (testUnit F) 1
  rw [mul_one, testEta_testUnit_inv] at heq
  rw [heq]
  congr 1
  have h1 : d.txChiProj 1 (testEta F) (Ω''.indicator fun _ => 1) 1 =
      d.txChiProj 1 1 (Ω''.indicator fun _ => 1) 1 := by
    unfold txChiProj
    refine integral_congr_ae (.of_forall fun a => ?_)
    obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk 1 a
    change (testEta F ((d.txScalarsEquiv 1).symm (d.txScalarsMk 1 c)) : ℂ) *
        Ω''.indicator (fun _ => 1) (d.txScalar 1 c * 1) =
      ((1 : Fˣ →* Circle) ((d.txScalarsEquiv 1).symm (d.txScalarsMk 1 c)) : ℂ) *
        Ω''.indicator (fun _ => 1) (d.txScalar 1 c * 1)
    have ec : (d.txScalarsEquiv 1).symm (d.txScalarsMk 1 c) = c :=
      (d.txScalarsEquiv 1).symm_apply_apply c
    rw [ec]
    by_cases hmem : d.txScalar 1 c * 1 ∈ Ω''
    · have hcC : c ∈ C := hc.mem_of_txScalar_mul_mem_right c 1 hp.self_mem_right hmem
      simp [testEta_eq_one_of_mem hc.isCompact_scalars hcC]
    · rw [mul_one] at hmem
      simp [Set.indicator_of_notMem hmem]
  rw [h1]
  exact (txChiProj_indicator_one d hp hc 1).1

/-- **Every locally constant function on `𝔱_1(F)` is a quasi-character**: `𝔱_1` is commutative, so
the only nilpotent orbit is `0`, and `ĵ(0, ·) = 1`. -/
theorem isLieQuasiCharacter_one_of_isLocallyConstant {b : ↥(d.lieTx 1) → ℂ}
    (hb_lc : IsLocallyConstant b) (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter (d.txAmb 1) (d.lieTx 1) (cliffTraceBilin d.QW) ψ b := by
  classical
  refine ⟨fun g _ X Y _ hXY => ?_, fun X hXss => ?_⟩
  · have hgX : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * (X : CliffordAlgebra d.QW) *
        (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          X := by
      rw [← commute_of_mem_lieTx_one d X.property, mul_assoc, Units.mul_inv, mul_one]
    rw [show Y = X from Subtype.ext (hXY.trans hgX)]
  -- the centralizer `L` of `X` is `𝔱_1`, and all its elements are regular
  set L := lieCentralizer (d.lieTx 1) (X : CliffordAlgebra d.QW)
  have hL : ∀ Z ∈ L, Z ∈ d.lieTx 1 := fun Z hZ => (mem_lieCentralizer.1 hZ).1
  have hnd : (restrictForm L (cliffTraceBilin d.QW)).Nondegenerate := by
    have e : L = d.lieTx 1 := SetLike.ext fun Z =>
      ⟨hL Z, fun hZ => mem_lieCentralizer.2 ⟨hZ, (commute_of_mem_lieTx_one d hZ _).symm⟩⟩
    rw [e]
    exact d.restrictForm_cliffTraceBilin_lieTx_nondegenerate (isSS_one_W d)
  have hreg : ∀ Z ∈ L, IsRegularSS L Z := fun Z hZ => by
    obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero d.nondeg (hL Z hZ).1
      (LinearMap.ext fun w => (mem_lieTx.1 (hL Z hZ)).2.2 w (by rw [fixedSub_one_eq_top]; trivial))
    refine ⟨by rw [hr]; exact isSS_algebraMap r, ?_⟩
    rw [isLieAbelian_iff_forall_commute]
    exact fun W₁ h₁ W₂ _ => commute_of_mem_lieTx_one d (hL _ (mem_lieCentralizer.1 h₁).1) W₂
  have hopen : IsOpen {Z : ↥L | IsRegularSS L (Z : CliffordAlgebra d.QW)} := by
    rw [Set.eq_univ_of_forall (s := {Z : ↥L | IsRegularSS L (Z : CliffordAlgebra d.QW)})
      fun Z => hreg Z Z.property]
    exact isOpen_univ
  have hj : ∀ Y ∈ L, IsRegularSS L Y →
      jHat (lieGrpCentralizer (d.txAmb 1) (X : CliffordAlgebra d.QW)) L (cliffTraceBilin d.QW) ψ
        (HypVAux.zeroOrbit _ _) Y = 1 := fun Y hY hYr =>
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ hnd hopen hY hYr
  -- the germ expansion of `b` at `X` is the constant `b(X)`
  let c : NilOrbit (lieGrpCentralizer (d.txAmb 1) (X : CliffordAlgebra d.QW)) L → ℂ :=
    fun O => if O = HypVAux.zeroOrbit _ _ then b X else 0
  refine ⟨c, (Set.finite_singleton (HypVAux.zeroOrbit _ _)).subset fun O hO => ?_, ?_⟩
  · by_contra hne
    exact hO (ite_eq_right (Set.notMem_singleton_iff.1 hne))
  have hbX : {Y : ↥(d.lieTx 1) | b (X + Y) = b X} ∈ 𝓝 (0 : ↥(d.lieTx 1)) :=
    ((hb_lc.comp_continuous (f := fun Y => X + Y)
      (continuous_const.add continuous_id)).isOpen_fiber (b X)).mem_nhds (by simp)
  obtain ⟨U, hU, hUsub⟩ :=
    mem_comap.1 ((Topology.IsInducing.subtypeVal.nhds_eq_comap (0 : ↥(d.lieTx 1))) ▸ hbX)
  refine ⟨U, hU, fun Y hYU hYc hYr Z hZ => ?_⟩
  have hbc : b (X + ⟨Y, hL Y hYc⟩) = b X := hUsub hYU
  rw [show Z = X + ⟨Y, hL Y hYc⟩ from Subtype.ext hZ, hbc,
    finsum_eq_single _ (HypVAux.zeroOrbit _ _) fun O hO => by
      rw [show c O = 0 from ite_eq_right hO, zero_mul]]
  exact ((congrArg₂ (· * ·) (ite_eq_left rfl) (hj Y hYc hYr)).trans (mul_one _)).symm

/-- **`exists_nhds_txLift_chi` for `η` and `b = 1_{ω''}`** gives `f` with `θ_f(1) = 1` and
`f(c₀) = −i f(1)`. -/
theorem exists_txLift_testEta :
    ∃ f ∈ d.TxScuspTestFn 1 (testEta F),
      d.txThetaEll 1 f 1 = 1 ∧ f (d.txScalar 1 (testUnit F)) = -Complex.I * f 1 := by
  have hx := isNondeg_fixedSub_of_isSS d.nondeg 1 (isSS_one_W d)
  obtain ⟨ω₀, hω₀, ω_t, hωt, hωt_inv, hlift⟩ :=
    d.exists_nhds_txLift_chi hx (isSS_one_W d) (hell_one d)
  obtain ⟨C, Ω', Ω'', ω'', U_C, hp, -, hc, -, hE, h0ω'', hsub⟩ :=
    d.exists_isDiagProductDomain_isTxExpDomain hx (isSS_one_W d)
      Filter.univ_mem Filter.univ_mem Filter.univ_mem hω₀ hωt hωt_inv
  classical
  let b : ↥(d.lieTx 1) → ℂ := (Subtype.val ⁻¹' ω'' : Set ↥(d.lieTx 1)).indicator fun _ => 1
  have hb_lc : IsLocallyConstant b :=
    (LocallyConstant.indicator (LocallyConstant.const ↥(d.lieTx 1) (1 : ℂ))
      ⟨hE.isTxNbhd.isClosed, hE.isTxNbhd.isOpen⟩).2
  obtain ⟨f, hf, -, hθ⟩ := hlift hp hc hE hsub (testEta F) continuous_testEta b
    (isLieQuasiCharacter_one_of_isLocallyConstant d hb_lc)
    (fun Y hY => Set.indicator_of_notMem
      (show Y ∉ (Subtype.val ⁻¹' ω'' : Set ↥(d.lieTx 1)) from hY) _)
    (fun r hr c₀ hc₀ Y _ => by
      obtain ⟨c, hcC, hce⟩ := hE.exp_mem_scalars r hr
      have hc0c : c₀ = c := Units.ext (hc₀.trans hce.symm)
      rw [hc0c, testEta_eq_one_of_mem hc.isCompact_scalars hcC, inv_one, Circle.coe_one, one_mul]
      simp only [b, Set.indicator_apply, Set.mem_preimage]
      change (if (Y : CliffordAlgebra d.QW) + algebraMap F (CliffordAlgebra d.QW) r ∈ ω''
        then 1 else 0) = _
      rw [hE.add_mem_iff r hr])
  refine ⟨f, hf, ?_, ?_⟩
  · have h1 := hθ 0 1 h0ω'' (by change _ = _ * expA F 0; simp [expA_zero_eq_one])
      (one_mem_txEllRegSet_one d)
    simpa [b, h0ω''] using h1
  · have heq := hf.2.1 (testUnit F) 1
    rw [mul_one, testEta_testUnit_inv] at heq
    exact heq

end Sanity

end GSpinGGP
