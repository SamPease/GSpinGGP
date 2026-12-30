/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLiftLevi
import GSpinGGP.Sanity.GLLiftAudit
import TauCeti.NumberTheory.LocalField.Haar.Padic

/-!
# Audit of the group `H_{Q̄}`: modular character, `ξ̃`, invariant measure, Levi quotient

Small data: `rankZero` (`W̃ = 0`, `r = 0`), `rankOne` (`W̃ = 0`, `r = 1`) and `rankTwo`
(`dim W̃ = 1`, `r = 2`) of `GSpinGGP.Sanity.GLLiftAudit`.

* **Modular character.**  It is `1` for `rankZero`, `|t|` at the lift of `t ∈ GL₁` for `rankOne`,
  and `|t|³` at the lift of `diag(t, 1)` for `rankTwo`.  Its value is computed for
  `t = 2` over `ℝ`, `ℂ` and `ℚ₂` (`2`, `4` and `2⁻¹`) and for `t = 3` over `ℚ₃` (`3⁻¹`).
* **The character `ξ̃`** (`rankTwo_auxH_xi`): on a lift of the transvection `1 + c E₀₁` it is
  `ψ(c)`.
* **The invariant measure and the unfolding identity** (`rankOne_unfolding`): the hypotheses of
  `GGPData.isWeilMeasure_auxBar` and `integral_mul_coefficient_eq` hold together for `rankOne` over
  every local field.
* **The Levi quotient**: the Levi embedding of `GGPData.exists_isLeviEmbedding_auxData` satisfies
  the hypotheses of `GGPData.IsLeviEmbedding.exists_mulEquiv`, over `ℝ` and over `ℂ`.
-/

noncomputable section

open CliffordAlgebra Matrix MeasureTheory MeasureTheory.Measure QuadraticMap TauCeti
  Topology ComplexConjugate Pointwise

namespace GSpinGGP.Sanity

/-- The datum `W̃ = 0`, `Ṽ = ⟨z₀⟩`, with `r = 0` and `dim Z' = 1`. -/
def rankZero {K : Type*} [Field K] [Invertible (2 : K)] : GGPData K where
  m := 0
  QW := 0
  nondeg := (isNondeg_iff _).2 fun _ _ => Subsingleton.elim _ _
  r := 0
  ν := 1

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-! ## 1. The modular character -/

theorem rankZero_modularCharacter (y : ↥(rankZero (K := F)).auxStab) :
    (modularCharacter y : ℝ) = 1 := by
  rw [GGPData.modularCharacter_auxStab]
  simp [rankZero]

/-- The lift of `t ∈ GL₁` to `H_{Q̄}`. -/
def rankOneLift (t : Fˣ) : ↥(rankOne (K := F)).auxStab :=
  (rankOne (K := F)).auxLevi (GeneralLinearGroup.scalar (Fin 1) t, 1)

theorem rankOne_modularCharacter (t : Fˣ) :
    (modularCharacter (rankOneLift t) : ℝ) = absF (t : F) := by
  rw [GGPData.modularCharacter_auxStab, rankOneLift, GGPData.auxLeviProj_auxLevi]
  change absF ((GeneralLinearGroup.scalar (Fin 1) t : Matrix (Fin 1) (Fin 1) F).det) ^ (0 + 1) = _
  rw [Matrix.det_fin_one]
  simp

/-- The same value on the quotient by the scalars. -/
theorem rankOne_modularCharacter_auxBar (t : Fˣ) :
    (modularCharacter (QuotientGroup.mk (rankOneLift t) : (rankOne (K := F)).auxBar) : ℝ) =
      absF (t : F) := by
  rw [← rankOne_modularCharacter, GGPData.modularCharacter_auxBar, GGPData.modularCharacter_auxStab]
  rfl

/-- For `2` acting on a real vector space through a field `F ⊇ ℝ`. -/
private theorem absF_two [NormedAlgebra ℝ F] [FiniteDimensional ℝ F] :
    absF (2 : F) = 2 ^ Module.finrank ℝ F := by
  borelize F
  have hs : (2 : F) • Metric.ball (0 : F) 1 = (2 : ℝ) • Metric.ball (0 : F) 1 := by
    ext x; simp [Set.mem_smul_set, two_mul, two_smul]
  have h := (absF_haar (Measure.addHaar : Measure F) two_ne_zero (Metric.ball 0 1)).symm.trans
    ((congrArg _ hs).trans (addHaar_smul Measure.addHaar (2 : ℝ) (Metric.ball (0 : F) 1)))
  rw [ENNReal.mul_left_inj (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_eq_ofReal_iff (absF_nonneg _) (abs_nonneg _)] at h
  rw [h, abs_of_nonneg (by positivity)]

/-- Over `ℝ` the modular character is `2` at `t = 2`: `H_{Q̄}` is not unimodular. -/
example : (modularCharacter (rankOneLift (Units.mk0 (2 : ℝ) two_ne_zero)) : ℝ) = 2 := by
  rw [rankOne_modularCharacter, Units.val_mk0, absF_two]; simp

/-- Over `ℂ` it is `4 = |2|²`. -/
example : (modularCharacter (rankOneLift (Units.mk0 (2 : ℂ) two_ne_zero)) : ℝ) = 4 := by
  rw [rankOne_modularCharacter, Units.val_mk0, absF_two, Complex.finrank_real_complex]; norm_num

/-- Over `ℚ₃` it is `3⁻¹` at `t = 3`. -/
example : (modularCharacter (rankOneLift (Units.mk0 (3 : ℚ_[3]) (by norm_num))) : ℝ) = 3⁻¹ := by
  rw [rankOne_modularCharacter, Units.val_mk0, absF_of_ne_zero (by norm_num),
    Padic.distribHaarChar_eq_nnnorm]
  simpa using Padic.norm_p (p := 3)

/-- Over `ℚ₂` it is `2⁻¹` at `t = 2`. -/
example : (modularCharacter (rankOneLift (Units.mk0 (2 : ℚ_[2]) (by norm_num))) : ℝ) = 2⁻¹ := by
  rw [rankOne_modularCharacter, Units.val_mk0, absF_of_ne_zero (by norm_num),
    Padic.distribHaarChar_eq_nnnorm]
  simpa using Padic.norm_p (p := 2)

/-- `m = 1`, `r = 2`: the exponent is `m + r = 3`. -/
theorem rankTwo_modularCharacter (t : Fˣ) :
    (modularCharacter ((rankTwo (K := F)).auxLevi (GeneralLinearGroup.diagonal ![t, 1], 1)) : ℝ) =
      absF (t : F) ^ 3 := by
  rw [GGPData.modularCharacter_auxStab, GGPData.auxLeviProj_auxLevi]
  change absF (Matrix.diagonal fun i : Fin 2 => (![t, 1] i : F)).det ^ (1 + 2) = _
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp

/-! ## 2. The character `ξ̃` -/

/-- On a lift of the transvection `1 + c E₀₁` in `H̃`, `ξ̃` is `ψ(c)` and the modular character
is `1`. -/
theorem rankTwo_auxH_xi (ψ : NontrivialAddChar F) (c : F) :
    ∃ y : ↥(rankTwo (K := F)).auxH, ∃ hy : (rankTwo (K := F)).auxToG y ∈ (rankTwo (K := F)).H,
      ((rankTwo (K := F)).auxProj y).1 = transvection₀₁ c ∧
      (rankTwo (K := F)).xi ψ.toAddChar ⟨(rankTwo (K := F)).auxToG y, hy⟩ = (ψ c : ℂ) ∧
        modularCharacter (y : ↥(rankTwo (K := F)).auxStab) = 1 := by
  let d := rankTwo (K := F)
  have hN : transvection₀₁ c ∈ upperUnitriangularGroup (Fin 3) F := by
    refine UpperUnitriangularGroup.mem_iff.2 ((Matrix.isUpperUnitriangular_def _).2
      ⟨fun i j hij => ?_, fun i => ?_⟩) <;> rw [coe_transvection₀₁]
    · revert hij; fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> simp
  have hP : transvection₀₁ c ∈ glMirabolic 2 F := mem_glMirabolic_iff.2 fun j => by
    rw [coe_transvection₀₁]; fin_cases j <;> simp [Fin.ext_iff]
  obtain ⟨y, hy⟩ := d.exists_auxProj_eq hP 1
  have hyH : y ∈ d.auxH := by
    change (d.auxProj y).1 ∈ upperUnitriangularGroup (Fin 3) F
    rw [hy]; exact hN
  refine ⟨⟨y, hyH⟩, d.auxToG_mem_H_iff.2 hyH, congrArg Prod.fst hy, ?_,
    d.modularCharacter_auxH ⟨y, hyH⟩⟩
  rw [d.auxH_xi ψ ⟨y, hyH⟩, UpperUnitriangularGroup.adjacentChar_apply, ← Finset.mul_sum]
  have h1 : ∑ i : Fin d.r,
      (((d.auxProj y).1 : GL (Fin (d.r + 1)) F) : Matrix (Fin (d.r + 1)) (Fin (d.r + 1)) F)
        i.castSucc i.succ = c := by
    change ∑ i : Fin 2, (d.auxProj y).1.val i.castSucc i.succ = c
    rw [hy, coe_transvection₀₁, Fin.sum_univ_two]; simp
  rw [h1]
  exact congrArg (fun x => (ψ x : ℂ)) (one_mul c)

/-! ## 3. The invariant measure and the unfolding identity -/

/-- The preimage `S` in `B` of a closed unimodular subgroup `T` of a unimodular quotient `C` of `B`
is unimodular if the modular character of `B` is trivial on it. -/
private theorem modularCharacter_comap_eq_one {B C : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [LocallyCompactSpace C] [T1Space C] {ψ : B →* C}
    (hψ : IsOpenQuotientMap ψ) (T : Subgroup C) [LocallyCompactSpace ↥T]
    [LocallyCompactSpace ↥(T.comap ψ)] (hC : ∀ c : C, modularCharacter c = 1)
    (hT : ∀ t : ↥T, modularCharacter t = 1)
    (hB : ∀ s : ↥(T.comap ψ), modularCharacter (s : B) = 1) (s : ↥(T.comap ψ)) :
    modularCharacter s = 1 := by
  have hc : IsClosed (ψ.ker : Set B) := isClosed_singleton.preimage hψ.continuous
  have : LocallyCompactSpace ↥ψ.ker := hc.locallyCompactSpace
  borelize ↥ψ.ker
  let α := ψ.ker.normalizerConj ⟨s, by rw [Subgroup.normalizer_eq_top]; trivial⟩
  have h1 := (TopologicalGroup.IsSES.ofIsOpenQuotientMap hψ _ hc
    fun _ => Iff.rfl).modularCharacter_eq_mul_mulEquivHaarChar (s : B) α
      (Subgroup.coe_normalizerConj_apply _ _)
  have h2 := TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar_of_le hc
    (ψ.ker_le_comap T) (hψ.subgroupComap T) (fun _ => Subtype.ext_iff.trans Iff.rfl) s α
      (Subgroup.coe_normalizerConj_apply _ _)
  rw [hB, hC, one_mul] at h1
  rw [h2, hT, ← h1, one_mul]

/-- **The hypotheses of `GGPData.isWeilMeasure_auxBar` and `integral_mul_coefficient_eq` hold
together** for `rankOne`: there are Haar measures on `H_{Q̄}/F^×` and on `H̃/A` and an invariant
measure `m` on the quotient for which the unfolding identity holds. -/
theorem rankOne_unfolding : let d := rankOne (K := F)
    ∃ (μD : Measure d.auxBar) (μS : Measure ↥d.auxBarH)
      (m : Measure (CosetSpace d.auxBarH.subtype)),
      μD.IsHaarMeasure ∧ μS.IsHaarMeasure ∧ IsWeilMeasure d.auxBarH.subtype
        (μD.withDensity fun y => (modularCharacter y : ENNReal)) μS m ∧
      let o := CosetSpace.out d.auxBarH.subtype
      let δ : d.auxBar → ℝ → ℝ := fun y a => (modularCharacter y : ℝ) ^ a
      ∀ (ζ : ↥d.auxBarH →* Circle) {W W' φ : d.auxBar → ℂ},
        (∀ (s : ↥d.auxBarH) x, W (s * x) = conj (ζ s : ℂ) * W x) →
        (∀ (s : ↥d.auxBarH) x, W' (s * x) = conj (ζ s : ℂ) * W' x) →
        Measurable W → Measurable W' → Measurable φ →
        (∫⁻ q, ∫⁻ q', ‖W (o q)‖ₑ * ‖W' (o q')‖ₑ *
          (∫⁻ s : ↥d.auxBarH, ‖φ ((o q)⁻¹ * s * o q')‖ₑ ∂μS) *
          ENNReal.ofReal (δ (o q) (-(1 / 2)) * δ (o q') (-(1 / 2))) ∂m ∂m < ⊤) →
        ∫ y, φ y * (∫ q, W (o q) * conj (W' (o q * y)) ∂m) * ((δ y (1 / 2) : ℝ) : ℂ) ∂μD =
          ∫ q, ∫ q', W (o q) * conj (W' (o q')) *
            (∫ s : ↥d.auxBarH, φ ((o q)⁻¹ * s * o q') * (ζ s : ℂ) ∂μS) *
            ((δ (o q) (-(1 / 2)) * δ (o q') (-(1 / 2)) : ℝ) : ℂ) ∂m ∂m := by
  intro d
  borelize (GL (Fin d.r) F)
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let U := upperUnitriangularGroup (Fin d.r) F
  have hψ := d.isOpenQuotientMap_auxBarProj
  have hUc : IsClosed (U : Set (GL (Fin d.r) F)) := isClosed_upperUnitriangularGroup _ _
  have hSc := d.isClosed_auxBarH
  have : LocallyCompactSpace ↥U := hUc.locallyCompactSpace
  have : LocallyCompactSpace ↥d.auxBarH := hSc.locallyCompactSpace
  have : SecondCountableTopology ↥U := TopologicalSpace.Subtype.secondCountableTopology _
  -- unimodularity: `U` is trivial, and `δ = 1` on `H̃/A`
  have : Subsingleton ↥U := by
    have : Subsingleton (Fin d.r) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨fun a b => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
    rw [Subsingleton.elim j i]
    exact ((UpperUnitriangularGroup.mem_iff.1 a.property).2 i).trans
      ((UpperUnitriangularGroup.mem_iff.1 b.property).2 i).symm
  have hU : ∀ u : ↥U, modularCharacter u = 1 := fun u => by
    rw [Subsingleton.elim u 1, map_one]
  have hS := modularCharacter_comap_eq_one hψ U modularCharacter_GL_eq_one hU
    d.modularCharacter_auxBarH
  have : (haar : Measure ↥U).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular haar hU
  have : (haar : Measure (GL (Fin d.r) F)).IsMulRightInvariant := isMulRightInvariant_haar_GL
  have : (haar : Measure ↥d.auxBarH).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular haar hS
  -- the invariant measure of `U\GL_r`, transported to `(H̃/A)\(H_{Q̄}/F^×)`
  obtain ⟨m, hm, _⟩ := weil_quotient U.subtype continuous_subtypeVal
    hUc.isClosedEmbedding_subtypeVal (haar : Measure (GL (Fin d.r) F)) (haar : Measure ↥U)
  have hSES : TopologicalGroup.IsSES d.auxBarProj.ker.subtype d.auxBarProj :=
    .ofIsOpenQuotientMap hψ _ (isClosed_singleton.preimage hψ.continuous) fun _ => Iff.rfl
  let ē := (CosetSpace.quotHomeomorphOfSES hSES U).symm
  obtain ⟨c, -, -, hw⟩ := d.isWeilMeasure_auxBar haar haar haar hm ē fun y =>
    (Homeomorph.symm_apply_eq _).2 rfl
  have : IsFiniteMeasureOnCompacts (c • m.map ē) := by
    have hw' := hw
    rw [← Measure.inv_eq_withDensity_modularCharacter_of_regular] at hw'
    exact hw'.isFiniteMeasureOnCompacts continuous_subtypeVal hSc.isClosedEmbedding_subtypeVal
  have : SigmaFinite (c • m.map ē) := SigmaFinite.of_isFiniteMeasureOnCompacts _
  exact ⟨haar, haar, _, inferInstance, inferInstance, hw, fun ζ _ _ _ hW hW' hWm hWm' hφ hfin =>
    integral_mul_coefficient_eq hSc haar haar d.modularCharacter_auxBarH hw ζ hW hW' hWm hWm' hφ
      hfin⟩

/-! ## 4. The Levi quotient -/

/-- The Levi embedding of `(W̃, Ṽ)` in the triple `(Ṽ, V₁)` extends to an isomorphism of
`(GL × GL) × G̃` with the Levi quotient. -/
theorem exists_auxData_leviQuot_equiv (d : GGPData F) :
    ∃ ι : ↥d.G →* d.auxData.LeviQuot (.bot _) d.isHypFrame_aux.stepFlag,
      ∃ Ψ : ((GL (Fin (Module.finrank F ↥(IsotropicFlag.bot d.auxData.QW).top)) F ×
        GL (Fin (Module.finrank F ↥d.isHypFrame_aux.stepFlag.top)) F) × ↥d.G) ≃ₜ*
          d.auxData.LeviQuot (.bot _) d.isHypFrame_aux.stepFlag, ∀ g, Ψ (1, g) = ι g := by
  obtain ⟨ι, hι, -⟩ := d.exists_isLeviEmbedding_auxData
  obtain ⟨_, _, _, _, _, _, _, _, Ψ, -, -, h, -⟩ :=
    hι.exists_mulEquiv (Nat.zero_le 1) d.isHypFrame_aux.stepFlag_len
  exact ⟨ι, Ψ, h⟩

example := exists_auxData_leviQuot_equiv (rankOne (K := ℝ))

example := exists_auxData_leviQuot_equiv (rankTwo (K := ℂ))

example := rankOne_unfolding (F := ℝ)

end GSpinGGP.Sanity
