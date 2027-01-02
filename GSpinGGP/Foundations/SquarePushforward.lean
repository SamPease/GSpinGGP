/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.LocalFieldBridge
import GSpinGGP.Foundations.TorusIntegrability
import TauCeti.Analysis.Normed.Field.Powers
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Group.Units
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Square

/-!
# Multiplicative Haar measure and the squaring pushforward on a local field

Given an additive Haar measure `μF` on a local field `F`, pulling back `|t|_F⁻¹ dμF(t)` along
`Units.val : Fˣ → F` defines a multiplicative Haar measure `mulHaarF μF` on `Fˣ` (via
`TauCeti.MeasureTheory.Group.Units`).

## Main definitions

* `mulHaarF μF`: the multiplicative Haar measure `|t|_F⁻¹ dt` on `Fˣ`.
* `sqDensity`: the Radon–Nikodym density `w ↦ 2 / (|2|_F √|w|_F)` on `(Fˣ)²` (and `0` elsewhere)
  for the pushforward of additive Haar measure under `s ↦ s²`.

## Main results

* `isHaarMeasure_mulHaarF`, `map_val_mulHaarF`, `lintegral_eq_lintegral_mulHaarF`,
  `integral_eq_integral_mulHaarF`: basic properties of `mulHaarF μF`.
* `lintegral_inv_mul_absF_sq_inv`, `lintegral_inv_absF_sq_compl_unitBall_le`: inversion change of
  variables `∫⁻ |t|⁻² g(t⁻¹) dt = ∫⁻ g(t) dt` and the resulting tail bound outside `B(0, 1)`.
* `isOpen_isSquare_ne_zero`, `isOpen_not_isSquare_ne_zero`: openness of nonzero squares and
  nonzero non-squares in `F`.
* `map_sq_mulHaarF`, `map_sq_addHaar`, `lintegral_comp_sq`, `integral_comp_sq`: pushforward of
  multiplicative and additive Haar measures under squaring, in every residue characteristic
  (`p = 2` included).
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal Pointwise

set_option linter.style.haveILetI false

namespace GSpinGGP

section MulHaar

variable {F : Type*} [NontriviallyNormedField F]

/-- Multiplicative Haar measure `|t|_F⁻¹ dt` on `Fˣ`, pulled back from `F`. -/
def mulHaarF [LocallyCompactSpace F] [MeasurableSpace F] (μF : Measure F) : Measure Fˣ :=
  (μF.withDensity fun t : F => ENNReal.ofReal (absF t)⁻¹).comap (Units.val : Fˣ → F)

/-- Evaluation of `mulHaarF μF` on a measurable set of units. -/
theorem mulHaarF_apply [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) {s : Set Fˣ} (hs : MeasurableSet s) :
    mulHaarF μF s = ∫⁻ x in (Units.val : Fˣ → F) '' s, ENNReal.ofReal (absF x)⁻¹ ∂μF := by
  rw [mulHaarF, Units.measurableEmbedding_val₀.comap_apply,
    withDensity_apply _ (Units.measurableEmbedding_val₀.measurableSet_image.mpr hs)]

/-- Pushing `mulHaarF μF` forward along `Units.val` recovers `|t|_F⁻¹ μF`. -/
theorem map_val_mulHaarF [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    (mulHaarF μF).map (Units.val : Fˣ → F) =
      μF.withDensity fun t : F => ENNReal.ofReal (absF t)⁻¹ :=
  Units.map_val_comap_val

/-- `mulHaarF μF` is a Haar measure on `Fˣ`. -/
theorem isHaarMeasure_mulHaarF [LocalField F] [IsUltrametricDist F] [MeasurableSpace F]
    [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure] : (mulHaarF μF).IsHaarMeasure := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : IsFiniteMeasureOnCompacts (mulHaarF μF) :=
    Units.isFiniteMeasureOnCompacts_comap_val_withDensity μF fun x hx =>
      ((continuousAt_absF hx).inv₀ (absF_pos hx).ne').continuousWithinAt
  haveI : (mulHaarF μF).IsOpenPosMeasure :=
    Units.isOpenPosMeasure_comap_val_withDensity μF continuous_absF.measurable.inv
      fun x hx => inv_pos.mpr (absF_pos hx)
  haveI : (mulHaarF μF).IsMulLeftInvariant :=
    Units.isMulLeftInvariant_comap_val fun b => by
      have hd : Measurable fun t : F => ENNReal.ofReal (absF t)⁻¹ :=
        ENNReal.measurable_ofReal.comp continuous_absF.measurable.inv
      ext s hs
      rw [Measure.map_apply (measurable_const_mul (b : F)) hs,
        withDensity_apply _ (hs.preimage (measurable_const_mul (b : F))), withDensity_apply _ hs]
      have hsm := map_addHaar_smul_absF μF b.ne_zero
      have h1 := lintegral_map (μ := μF) (hd.indicator hs)
        (continuous_const_smul (b : F)).measurable
      rw [hsm, Module.finrank_self, pow_one, lintegral_smul_measure] at h1
      have hfun : (fun x : F => s.indicator (fun t => ENNReal.ofReal (absF t)⁻¹) ((b : F) • x)) =
          fun x => ENNReal.ofReal (absF (b : F))⁻¹ *
            (((b : F) * ·) ⁻¹' s).indicator (fun t => ENNReal.ofReal (absF t)⁻¹) x := by
        funext x
        by_cases hx : (b : F) * x ∈ s
        · rw [Set.indicator_of_mem (show (b : F) • x ∈ s from hx),
            Set.indicator_of_mem (show x ∈ ((b : F) * ·) ⁻¹' s from hx)]
          simp only [smul_eq_mul, absF_mul, mul_inv,
            ENNReal.ofReal_mul (inv_nonneg.mpr (absF_nonneg _))]
        · rw [Set.indicator_of_notMem (show (b : F) • x ∉ s from hx),
            Set.indicator_of_notMem (show x ∉ ((b : F) * ·) ⁻¹' s from hx), mul_zero]
      rw [hfun, lintegral_const_mul _ (hd.indicator (hs.preimage (measurable_const_mul _)))] at h1
      have hbp : ENNReal.ofReal (absF (b : F))⁻¹ ≠ 0 := by simp [absF_pos b.ne_zero]
      have heq := (ENNReal.mul_right_inj hbp ENNReal.ofReal_ne_top).mp h1
      rw [← lintegral_indicator (hs.preimage (measurable_const_mul _)), ← lintegral_indicator hs]
      exact heq.symm
  exact ⟨⟩

/-- Relating lower Lebesgue integrals over `(F, μF)` and `(Fˣ, mulHaarF μF)`. -/
theorem lintegral_eq_lintegral_mulHaarF [LocalField F] [IsUltrametricDist F] [MeasurableSpace F]
    [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure] {h : F → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ s : F, h s ∂μF =
      ∫⁻ u : Fˣ, ENNReal.ofReal (absF (u : F)) * h (u : F) ∂(mulHaarF μF) := by
  have h1 := Units.measurableEmbedding_val₀.lintegral_map (μ := mulHaarF μF)
    (f := fun s : F => ENNReal.ofReal (absF s) * h s)
  rw [map_val_mulHaarF μF,
    lintegral_withDensity_eq_lintegral_mul μF
      (f := fun t : F => ENNReal.ofReal (absF t)⁻¹)
      (g := fun s : F => ENNReal.ofReal (absF s) * h s)
      continuous_absF.measurable.inv.ennreal_ofReal
      (continuous_absF.measurable.ennreal_ofReal.mul hh)] at h1
  rw [← h1]
  refine lintegral_congr_ae ?_
  filter_upwards [μF.ae_ne 0] with s hs
  have habs : 0 < absF s := absF_pos hs
  simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr habs.le),
    inv_mul_cancel₀ habs.ne', ENNReal.ofReal_one, one_mul]

/-- Relating Bochner integrals over `(F, μF)` and `(Fˣ, mulHaarF μF)`. -/
theorem integral_eq_integral_mulHaarF [LocalField F] [IsUltrametricDist F] [MeasurableSpace F]
    [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : F → E) :
    ∫ s : F, g s ∂μF = ∫ u : Fˣ, absF (u : F) • g u ∂(mulHaarF μF) := by
  rw [← Units.measurableEmbedding_val₀.integral_map (fun s : F => absF s • g s),
    map_val_mulHaarF]
  refine Eq.trans ?_ (integral_withDensity_eq_integral_smul
    continuous_absF.measurable.inv.real_toNNReal _).symm
  refine integral_congr_ae ((μF.ae_ne 0).mono fun s hs => ?_)
  have h0 := absF_pos hs
  simp only [NNReal.smul_def, Pi.inv_apply, Real.coe_toNNReal _ (inv_nonneg.2 h0.le), smul_smul,
    inv_mul_cancel₀ h0.ne', one_smul]

/-- Inversion change of variables on `F`: `∫⁻ |t|⁻² g(t⁻¹) dt = ∫⁻ g(t) dt`. -/
theorem lintegral_inv_mul_absF_sq_inv [LocalField F] [IsUltrametricDist F] [MeasurableSpace F]
    [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure] {g : F → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, ENNReal.ofReal (absF t ^ 2)⁻¹ * g t⁻¹ ∂μF = ∫⁻ t, g t ∂μF := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : LocallyCompactSpace Fˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  haveI : SecondCountableTopology Fˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  haveI : T2Space Fˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  haveI : TopologicalSpace.PseudoMetrizableSpace Fˣ :=
    Units.isOpenEmbedding_val.isInducing.pseudoMetrizableSpace
  haveI : (mulHaarF μF).IsHaarMeasure := isHaarMeasure_mulHaarF μF
  haveI : (mulHaarF μF).IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular _
  have hinv := lintegral_inv_eq_self (μ := mulHaarF μF)
    (fun u : Fˣ => ENNReal.ofReal (absF (u : F)) * g (u : F))
  rw [lintegral_eq_lintegral_mulHaarF μF hg, ← hinv,
    lintegral_eq_lintegral_mulHaarF μF
      (h := fun t : F => ENNReal.ofReal (absF t ^ 2)⁻¹ * g t⁻¹)
      (((continuous_absF.measurable.pow_const 2).inv.ennreal_ofReal).mul (hg.comp measurable_inv))]
  refine lintegral_congr fun u => ?_
  have habs : 0 < absF (u : F) := absF_pos u.ne_zero
  simp only [Units.val_inv_eq_inv_val, absF_inv, ← mul_assoc, ← ENNReal.ofReal_mul habs.le]
  congr 2
  field_simp [habs.ne']

/-- Tail bound outside the closed unit ball: `∫⁻_{‖t‖ > 1} |t|_F⁻² dt ≤ μ_F(B(0, 1))`, proved by
inversion `t ↦ t⁻¹`. -/
theorem lintegral_inv_absF_sq_compl_unitBall_le [LocalField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure] :
    ∫⁻ t in (closedBall (0 : F) 1)ᶜ, ENNReal.ofReal (absF t ^ 2)⁻¹ ∂μF ≤
      μF (closedBall (0 : F) 1) := by
  set B1 : Set F := closedBall (0 : F) 1
  have hB1_meas : MeasurableSet B1 := isClosed_closedBall.measurableSet
  rw [← lintegral_indicator hB1_meas.compl]
  have heq : (fun t : F => B1ᶜ.indicator (fun t => ENNReal.ofReal (absF t ^ 2)⁻¹) t) =
      fun t => ENNReal.ofReal (absF t ^ 2)⁻¹ *
        (fun u : F => B1ᶜ.indicator (1 : F → ℝ≥0∞) u⁻¹) t⁻¹ := by
    funext t; dsimp only; rw [inv_inv]; by_cases ht : t ∈ B1ᶜ <;> simp [ht]
  rw [heq, lintegral_inv_mul_absF_sq_inv μF (g := fun u : F => B1ᶜ.indicator (1 : F → ℝ≥0∞) u⁻¹)
    ((measurable_one.indicator hB1_meas.compl).comp measurable_inv)]
  calc ∫⁻ t : F, B1ᶜ.indicator (1 : F → ℝ≥0∞) t⁻¹ ∂μF
      ≤ ∫⁻ t : F, B1.indicator (1 : F → ℝ≥0∞) t ∂μF := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t⁻¹ ∈ B1ᶜ
        · have ht1 : 1 < ‖t⁻¹‖ := by
            simpa [B1, mem_compl_iff, mem_closedBall_zero_iff] using ht
          have ht0 : t ≠ 0 := by
            intro h0; rw [h0, inv_zero, norm_zero] at ht1; linarith
          have htB1 : t ∈ B1 := by
            rw [mem_closedBall_zero_iff]
            rw [norm_inv] at ht1
            exact ((one_lt_inv₀ (norm_pos_iff.mpr ht0)).mp ht1).le
          simp [ht, htB1]
        · simp [ht]
    _ = μF B1 := lintegral_indicator_one hB1_meas

end MulHaar

section Squares

/-- A unit `u ∈ Fˣ` is a square in `Fˣ` iff its coercion to `F` is a square in `F`. -/
theorem mem_square_units_iff_val {K : Type*} [Field K] (u : Kˣ) :
    u ∈ Subgroup.square Kˣ ↔ IsSquare (u : K) := by
  rw [Subgroup.mem_square]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨(a : K), by simpa [Units.ext_iff] using ha⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by intro h0; rw [h0, mul_zero] at hx; exact u.ne_zero hx
    exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]

/-- The set of nonzero squares in a local field is open. -/
theorem isOpen_isSquare_ne_zero : IsOpen {w : F | IsSquare w ∧ w ≠ 0} := by
  have heq : {w : F | IsSquare w ∧ w ≠ 0} = Units.val '' (Subgroup.square Fˣ : Set Fˣ) := by
    ext w
    simp only [mem_ofPred_eq, mem_image, SetLike.mem_coe, mem_square_units_iff_val]
    exact ⟨fun ⟨hsq, hw0⟩ => ⟨Units.mk0 w hw0, by simpa using hsq, rfl⟩,
      fun ⟨u, hsq, hu⟩ => hu ▸ ⟨hsq, u.ne_zero⟩⟩
  rw [heq]
  exact Units.isOpenEmbedding_val.isOpenMap _ (TauCeti.isOpen_square_units two_ne_zero)

/-- The set of nonzero non-squares in a local field is open. -/
theorem isOpen_not_isSquare_ne_zero : IsOpen {w : F | ¬ IsSquare w ∧ w ≠ 0} := by
  have heq : {w : F | ¬ IsSquare w ∧ w ≠ 0} = Units.val '' (Subgroup.square Fˣ : Set Fˣ)ᶜ := by
    ext w
    simp only [mem_ofPred_eq, mem_image, mem_compl_iff, SetLike.mem_coe, mem_square_units_iff_val]
    exact ⟨fun ⟨hnsq, hw0⟩ => ⟨Units.mk0 w hw0, by simpa using hnsq, rfl⟩,
      fun ⟨u, hnsq, hu⟩ => hu ▸ ⟨hnsq, u.ne_zero⟩⟩
  rw [heq]
  exact Units.isOpenEmbedding_val.isOpenMap _
    (Subgroup.isClosed_of_isOpen _ (TauCeti.isOpen_square_units two_ne_zero)).isOpen_compl

open Classical in
/-- The Radon–Nikodym density of the pushforward of additive Haar measure `μ_F` under `s ↦ s²`:
`ρ(w) = 2 / (|2|_F √|w|_F)` if `w ∈ (Fˣ)²`, and `0` otherwise. -/
def sqDensity (w : F) : ℝ :=
  if IsSquare w ∧ w ≠ 0 then 2 / (absF (2 : F) * Real.sqrt (absF w)) else 0

/-- `sqDensity` is everywhere nonnegative. -/
theorem sqDensity_nonneg (w : F) : 0 ≤ sqDensity w := by
  unfold sqDensity
  split_ifs
  · exact div_nonneg (by norm_num) (mul_nonneg (absF_nonneg _) (Real.sqrt_nonneg _))
  · exact le_rfl

variable [IsUltrametricDist F]

/-- For `e = v_F(2)`, `mulHaarF μF U(F, 2e + 1) = |2|_F · mulHaarF μF U(F, e + 1)`. -/
private theorem mulHaarF_unitFiltration_scale_two [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    letI := normValuativeRel F
    haveI := NormValuativeRel.isNonarchimedeanLocalField F
    let e := TauCeti.natCastValuation F 2 two_ne_zero
    mulHaarF μF (TauCeti.unitFiltration F (2 * e + 1) : Set Fˣ) =
      ENNReal.ofReal (absF (2 : F)) *
        mulHaarF μF (TauCeti.unitFiltration F (e + 1) : Set Fˣ) := by
  letI := normValuativeRel F
  haveI := NormValuativeRel.isNonarchimedeanLocalField F
  set e : ℕ := TauCeti.natCastValuation F 2 two_ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible
    (Valuation.integer (ValuativeRel.valuation F))
  have hπ1 : ValuativeRel.valuation F (π : F) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  let idealBall : ℕ → Set F := fun n =>
    {x : F | ValuativeRel.valuation F x ≤ ValuativeRel.valuation F (π : F) ^ n}
  have h_img_uf : ∀ {n : ℕ}, n ≠ 0 →
      Units.val '' (TauCeti.unitFiltration F n : Set Fˣ) = (1 : F) +ᵥ idealBall n := by
    intro n hn
    ext y
    simp only [mem_image, SetLike.mem_coe, mem_leftAddCoset_iff, idealBall, mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [TauCeti.mem_unitFiltration_iff_valuation_sub_one_le hn hπ] at hu
      simpa [sub_eq_neg_add] using hu
    · intro hy
      have hlt : ValuativeRel.valuation F (-(1 : F) + y) < 1 :=
        hy.trans_lt (pow_lt_one₀ zero_le hπ1 hn)
      have hvy : ValuativeRel.valuation F y = 1 := by
        have h1 := (ValuativeRel.valuation F).map_add_eq_of_lt_left (x := (1 : F))
          (y := -(1 : F) + y) (by simpa using hlt)
        simpa [add_neg_cancel_left] using h1
      have hy0 : y ≠ 0 := by intro h0; rw [h0, map_zero] at hvy; exact zero_ne_one hvy
      refine ⟨Units.mk0 y hy0, ?_, rfl⟩
      rw [TauCeti.mem_unitFiltration_iff_valuation_sub_one_le hn hπ]
      simpa [sub_eq_neg_add] using hy
  have h_meas_uf : ∀ {n : ℕ}, n ≠ 0 →
      mulHaarF μF (TauCeti.unitFiltration F n : Set Fˣ) = μF (idealBall n) := by
    intro n hn
    have hopen_n : IsOpen ((1 : F) +ᵥ idealBall n) := by
      rw [← h_img_uf hn]
      exact Units.isOpenEmbedding_val.isOpenMap _ (TauCeti.isOpen_unitFiltration n)
    rw [mulHaarF_apply μF (TauCeti.isOpen_unitFiltration n).measurableSet, h_img_uf hn]
    have hcongr : EqOn (fun x : F => ENNReal.ofReal (absF x)⁻¹) (fun _ => 1)
        ((1 : F) +ᵥ idealBall n) := by
      intro x hx
      rw [← h_img_uf hn] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have hvu : ValuativeRel.valuation F (u : F) = 1 :=
        (TauCeti.mem_unitFiltration_zero u).mp (TauCeti.unitFiltration_antitone (Nat.zero_le n) hu)
      have hnorm : ‖(u : F)‖ = 1 := by
        have heq := (ValuativeRel.isEquiv (ValuativeRel.valuation F)
          (NormedField.valuation (K := F))).eq_one_iff_eq_one.mp hvu
        simpa [← NNReal.coe_inj] using heq
      dsimp only
      rw [absF_eq_one_of_norm_eq_one hnorm, inv_one, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun hopen_n.measurableSet hcongr, setLIntegral_one, measure_vadd]
  have h_ideal_scale : idealBall (2 * e + 1) = (2 : F) • idealBall (e + 1) := by
    have hv2 : ValuativeRel.valuation F (2 : F) = ValuativeRel.valuation F (π : F) ^ e :=
      TauCeti.valuation_natCast_eq_pow hπ 2 two_ne_zero
    have hvπ_pos : 0 < ValuativeRel.valuation F (π : F) := Valuation.integer.v_irreducible_pos hπ
    ext x
    simp only [idealBall, mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    constructor
    · intro hx
      refine ⟨(2 : F)⁻¹ * x, ?_, mul_inv_cancel_left₀ two_ne_zero x⟩
      refine le_of_mul_le_mul_left ?_ (pow_pos hvπ_pos e)
      rw [← hv2, ← map_mul, mul_inv_cancel_left₀ two_ne_zero, hv2, ← pow_add,
        show e + (e + 1) = 2 * e + 1 by omega]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      rw [map_mul, hv2, show 2 * e + 1 = e + (e + 1) by omega, pow_add]
      exact mul_le_mul' le_rfl hy
  dsimp only
  rw [h_meas_uf (by omega), h_meas_uf (by omega), h_ideal_scale, absF_haar μF two_ne_zero]

/-- For `e = v_F(2)`, the preimage of `U(F, 2e + 1)` under squaring is the disjoint union of
`U(F, e + 1)` and `(-1) • U(F, e + 1)`. -/
private theorem preimage_sq_unitFiltration :
    letI := normValuativeRel F
    haveI := NormValuativeRel.isNonarchimedeanLocalField F
    let e := TauCeti.natCastValuation F 2 two_ne_zero
    let B₁ : Set Fˣ := (TauCeti.unitFiltration F (e + 1) : Set Fˣ)
    let B₂ : Set Fˣ := (TauCeti.unitFiltration F (2 * e + 1) : Set Fˣ)
    Disjoint B₁ ((-1 : Fˣ) • B₁) ∧ (fun u : Fˣ => u ^ 2) ⁻¹' B₂ = B₁ ∪ (-1 : Fˣ) • B₁ := by
  letI := normValuativeRel F
  haveI := NormValuativeRel.isNonarchimedeanLocalField F
  set e : ℕ := TauCeti.natCastValuation F 2 two_ne_zero
  set B₁ : Set Fˣ := (TauCeti.unitFiltration F (e + 1) : Set Fˣ)
  set B₂ : Set Fˣ := (TauCeti.unitFiltration F (2 * e + 1) : Set Fˣ)
  refine ⟨?_, ?_⟩
  · rw [disjoint_left]
    rintro u hu1 ⟨v, hv1, huv⟩
    have hneg1_mem : (-1 : Fˣ) ∈ TauCeti.unitFiltration F (e + 1) := by
      have heq : (-1 : Fˣ) = u * v⁻¹ := by
        have huv' : (-1 : Fˣ) * v = u := huv
        rw [← huv', mul_inv_cancel_right]
      rw [heq]
      exact (TauCeti.unitFiltration F (e + 1)).mul_mem hu1
        ((TauCeti.unitFiltration F (e + 1)).inv_mem hv1)
    have hneg1_root : (-1 : Fˣ) ∈ rootsOfUnity 2 F := by rw [mem_rootsOfUnity]; simp
    have hbot : (-1 : Fˣ) = 1 :=
      (Subgroup.disjoint_def.mp (TauCeti.disjoint_rootsOfUnity_unitFiltration_of_prime
        Nat.prime_two (K := F) two_ne_zero (i := e + 1) (by omega))) hneg1_root hneg1_mem
    have hval : (-1 : F) = 1 := congrArg Units.val hbot
    exact two_ne_zero (by linear_combination -hval : (2 : F) = 0)
  · have hmap_uf := TauCeti.map_powMonoidHom_unitFiltration_of_prime Nat.prime_two
      (K := F) two_ne_zero (i := e + 1) (by omega)
    rw [show e + 1 + e = 2 * e + 1 by omega] at hmap_uf
    ext u
    simp only [mem_preimage, mem_union]
    constructor
    · intro hu
      rcases TauCeti.mem_or_neg_mem_unitFiltration_succ_of_sq_mem two_ne_zero hu with h | h
      · exact Or.inl h
      · exact Or.inr ⟨-u, h, by simp⟩
    · rintro (hu | ⟨v, hv, rfl⟩)
      · change u ^ 2 ∈ TauCeti.unitFiltration F (2 * e + 1)
        rw [← hmap_uf]; exact ⟨u, hu, rfl⟩
      · change ((-1 : Fˣ) • v) ^ 2 ∈ TauCeti.unitFiltration F (2 * e + 1)
        simp only [smul_eq_mul, mul_pow, neg_one_sq, one_mul]
        rw [← hmap_uf]; exact ⟨v, hv, rfl⟩

/-- Left multiplication invariance of `((mulHaarF μF).map (· ^ 2)).comap Subtype.val` on the open
subgroup `S = (Fˣ)²`. -/
private theorem isMulLeftInvariant_comap_map_sq [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    let S : OpenSubgroup Fˣ := ⟨Subgroup.square Fˣ, TauCeti.isOpen_square_units two_ne_zero⟩
    (((mulHaarF μF).map (fun u : Fˣ => u ^ 2)).comap
      (Subtype.val : ↥S → Fˣ)).IsMulLeftInvariant := by
  haveI : (mulHaarF μF).IsHaarMeasure := isHaarMeasure_mulHaarF μF
  set S : OpenSubgroup Fˣ := ⟨Subgroup.square Fˣ, TauCeti.isOpen_square_units two_ne_zero⟩
  have hS_memb : MeasurableEmbedding (Subtype.val : ↥S → Fˣ) :=
    S.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hsq_cont : Continuous (fun u : Fˣ => u ^ 2) := continuous_pow 2
  refine ⟨fun s => ?_⟩
  ext A hA
  rw [Measure.map_apply (continuous_const_mul s).measurable hA,
    hS_memb.comap_apply, hS_memb.comap_apply,
    Measure.map_apply hsq_cont.measurable
      (hS_memb.measurableSet_image' (hA.preimage (continuous_const_mul s).measurable)),
    Measure.map_apply hsq_cont.measurable (hS_memb.measurableSet_image' hA)]
  obtain ⟨a, ha⟩ := Subgroup.mem_square.mp s.property
  have ha' : a ^ 2 = (s : Fˣ) := by simpa [sq] using ha.symm
  have hpre_eq : (fun u : Fˣ => u ^ 2) ⁻¹' (Subtype.val '' ((s * ·) ⁻¹' A)) =
      (a * ·) ⁻¹' ((fun u : Fˣ => u ^ 2) ⁻¹' (Subtype.val '' A)) := by
    ext u
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨t, ht, htu⟩
      refine ⟨s * t, ht, ?_⟩
      change (s : Fˣ) * (t : Fˣ) = (a * u) ^ 2
      rw [mul_pow, ha', htu]
    · rintro ⟨t, ht, htu⟩
      have hst : (s : Fˣ)⁻¹ * (t : Fˣ) = u ^ 2 := by
        have : (s : Fˣ) * u ^ 2 = (t : Fˣ) := by
          calc (s : Fˣ) * u ^ 2 = a ^ 2 * u ^ 2 := by rw [ha']
            _ = (a * u) ^ 2 := (mul_pow a u 2).symm
            _ = (t : Fˣ) := htu.symm
        exact inv_mul_eq_of_eq_mul this.symm
      refine ⟨s⁻¹ * t, by simpa using ht, hst⟩
  rw [hpre_eq, measure_preimage_mul]

/-- Pushforward of the multiplicative Haar measure `mulHaarF μF` under `u ↦ u²` on `Fˣ`:
`(mulHaarF μF).map (· ^ 2) = (2 / |2|_F) • (mulHaarF μF).restrict (Fˣ)²`. -/
theorem map_sq_mulHaarF [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    (mulHaarF μF).map (fun u : Fˣ => u ^ 2) =
      ENNReal.ofReal (2 / absF (2 : F)) •
        (mulHaarF μF).restrict (Subgroup.square Fˣ : Set Fˣ) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : (mulHaarF μF).IsHaarMeasure := isHaarMeasure_mulHaarF μF
  letI := normValuativeRel F
  haveI := NormValuativeRel.isNonarchimedeanLocalField F
  set S : OpenSubgroup Fˣ := ⟨Subgroup.square Fˣ, TauCeti.isOpen_square_units two_ne_zero⟩
  have hS_emb : Topology.IsOpenEmbedding (Subtype.val : ↥S → Fˣ) :=
    S.isOpen.isOpenEmbedding_subtypeVal
  have hS_memb : MeasurableEmbedding (Subtype.val : ↥S → Fˣ) := hS_emb.measurableEmbedding
  have hsq_cont : Continuous (fun u : Fˣ => u ^ 2) := continuous_pow 2
  set e : ℕ := TauCeti.natCastValuation F 2 two_ne_zero
  set B₁ : Set Fˣ := (TauCeti.unitFiltration F (e + 1) : Set Fˣ)
  set B₂ : Set Fˣ := (TauCeti.unitFiltration F (2 * e + 1) : Set Fˣ)
  have hB₁_open : IsOpen B₁ := TauCeti.isOpen_unitFiltration (e + 1)
  have hB₂_open : IsOpen B₂ := TauCeti.isOpen_unitFiltration (2 * e + 1)
  have hB₂_sub : B₂ ⊆ (S : Set Fˣ) := by
    have hle : TauCeti.unitFiltration F (2 * e + 1) ≤ Subgroup.square Fˣ := by
      simpa only [TauCeti.dyadicLevel_def] using
        (TauCeti.unitFiltration_le_square (K := F) two_ne_zero)
    exact fun u hu => hle hu
  have hμB₂_eq : mulHaarF μF B₂ = ENNReal.ofReal (absF (2 : F)) * mulHaarF μF B₁ :=
    mulHaarF_unitFiltration_scale_two μF
  obtain ⟨hdisj, hpre⟩ := preimage_sq_unitFiltration (F := F)
  have hmap_B₂ : ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) B₂ = 2 * mulHaarF μF B₁ := by
    rw [Measure.map_apply hsq_cont.measurable hB₂_open.measurableSet, hpre,
      measure_union hdisj (hB₁_open.measurableSet.const_smul (-1 : Fˣ)), measure_smul, two_mul]
  let ν₁ : Measure ↥S := ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)).comap Subtype.val
  let ν₂ : Measure ↥S := (mulHaarF μF).comap Subtype.val
  haveI : LocallyCompactSpace Fˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  haveI : LocallyCompactSpace ↥S := hS_emb.locallyCompactSpace
  haveI : SecondCountableTopology Fˣ :=
    Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  haveI : SecondCountableTopology ↥S := hS_emb.isInducing.secondCountableTopology
  haveI : ν₂.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap (mulHaarF μF) S
  haveI : ν₁.IsMulLeftInvariant := isMulLeftInvariant_comap_map_sq μF
  set B₂' : Set ↥S := Subtype.val ⁻¹' B₂
  have hB₂'_open : IsOpen B₂' := hB₂_open.preimage continuous_subtypeVal
  have hB₂'_img : Subtype.val '' B₂' = B₂ := image_preimage_eq_iff.mpr (by simpa using hB₂_sub)
  have hν₁_B₂' : ν₁ B₂' = 2 * mulHaarF μF B₁ := by
    rw [hS_memb.comap_apply, hB₂'_img, hmap_B₂]
  have hν₂_B₂' : ν₂ B₂' = mulHaarF μF B₂ := by rw [hS_memb.comap_apply, hB₂'_img]
  have hμB₁_lt : mulHaarF μF B₁ < ∞ := (TauCeti.isCompact_unitFiltration (e + 1)).measure_lt_top
  have hμB₁_pos : 0 < mulHaarF μF B₁ := hB₁_open.measure_pos _ ⟨1, one_mem _⟩
  haveI : IsFiniteMeasureOnCompacts ν₁ := ⟨fun K hK => by
    have h1B₂' : (1 : ↥S) ∈ B₂' := (TauCeti.unitFiltration F (2 * e + 1)).one_mem
    have hcov : K ⊆ ⋃ s ∈ K, (s * ·) '' B₂' := fun s hs =>
      mem_iUnion₂.mpr ⟨s, hs, 1, h1B₂', mul_one s⟩
    obtain ⟨t, -, htf, ht⟩ := hK.elim_finite_subcover_image
      (fun s _ => (Homeomorph.mulLeft s).isOpenMap _ hB₂'_open) hcov
    let tf : Finset ↥S := htf.toFinset
    have ht' : K ⊆ ⋃ s ∈ tf, (s * ·) '' B₂' := fun x hx => by
      obtain ⟨s, hst, hxs⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion₂.mpr ⟨s, htf.mem_toFinset.mpr hst, hxs⟩
    calc ν₁ K ≤ ν₁ (⋃ s ∈ tf, (s * ·) '' B₂') := measure_mono ht'
      _ ≤ ∑ s ∈ tf, ν₁ ((s * ·) '' B₂') := measure_biUnion_finset_le _ _
      _ = ∑ _s ∈ tf, ν₁ B₂' := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have : (s * ·) '' B₂' = (s⁻¹ * ·) ⁻¹' B₂' := by ext x; simp
          rw [this, measure_preimage_mul]
      _ < ∞ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_
          rw [hν₁_B₂']
          exact ENNReal.mul_lt_top (by norm_num) hμB₁_lt⟩
  have hsmul := Measure.isMulLeftInvariant_eq_smul ν₁ ν₂
  set κ : ℝ≥0 := Measure.haarScalarFactor ν₁ ν₂
  have hκ_eq : (κ : ℝ≥0∞) = ENNReal.ofReal (2 / absF (2 : F)) := by
    have hB := congrArg (fun m : Measure ↥S => m B₂') hsmul
    rw [hν₁_B₂', smul_apply, hν₂_B₂', hμB₂_eq, ENNReal.smul_def, smul_eq_mul] at hB
    have hmul : (2 : ℝ≥0∞) = (κ : ℝ≥0∞) * ENNReal.ofReal (absF (2 : F)) := by
      have hB' : (2 : ℝ≥0∞) * mulHaarF μF B₁ =
          ((κ : ℝ≥0∞) * ENNReal.ofReal (absF (2 : F))) * mulHaarF μF B₁ := by
        rw [hB, mul_assoc]
      exact (ENNReal.mul_left_inj hμB₁_pos.ne' hμB₁_lt.ne).mp hB'
    have habs2_pos : (0 : ℝ) < absF (2 : F) := absF_pos two_ne_zero
    rw [ENNReal.ofReal_div_of_pos habs2_pos, ENNReal.ofReal_ofNat]
    exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr habs2_pos).ne' ENNReal.ofReal_ne_top).mpr
      (by rw [mul_comm]; exact hmul.symm)
  ext A hA
  have hmap_comap : ∀ (m : Measure Fˣ),
      (m.comap (Subtype.val : ↥S → Fˣ)) ((Subtype.val : ↥S → Fˣ) ⁻¹' A) = m (A ∩ (S : Set Fˣ)) := by
    intro m
    rw [hS_memb.comap_apply]
    congr 1
    ext u
    simp only [mem_image, mem_preimage, mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨t, ht, htu⟩ => ⟨htu ▸ ht, htu ▸ t.property⟩,
      fun ⟨huA, huS⟩ => ⟨⟨u, huS⟩, huA, rfl⟩⟩
  have hA_sq : ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) (A ∩ (S : Set Fˣ)) =
      ((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) A := by
    rw [Measure.map_apply hsq_cont.measurable (hA.inter S.isOpen.measurableSet),
      Measure.map_apply hsq_cont.measurable hA]
    congr 1
    ext u
    simp only [mem_preimage, mem_inter_iff, SetLike.mem_coe, and_iff_left_iff_imp]
    intro _
    exact Subgroup.mem_square.mpr ⟨u, sq u⟩
  have hval := congrArg (fun m : Measure ↥S => m (Subtype.val ⁻¹' A)) hsmul
  rw [hmap_comap, hA_sq, smul_apply, hmap_comap, ENNReal.smul_def, smul_eq_mul, hκ_eq] at hval
  rw [smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  exact hval

/-- `sqDensity` is Borel measurable. -/
theorem measurable_sqDensity [MeasurableSpace F] [BorelSpace F] :
    Measurable (sqDensity (F := F)) := by
  classical
  unfold sqDensity
  refine Measurable.ite isOpen_isSquare_ne_zero.measurableSet ?_ measurable_const
  exact measurable_const.div (measurable_const.mul (continuous_absF.measurable.sqrt))

/-- `sqDensity` is continuous away from `0`. -/
theorem continuousOn_sqDensity : ContinuousOn (sqDensity (F := F)) {w : F | w ≠ 0} := by
  classical
  intro w hw
  have hw0 : w ≠ 0 := hw
  by_cases hsq : IsSquare w
  · have hopen : {v : F | IsSquare v ∧ v ≠ 0} ∈ 𝓝 w :=
      isOpen_isSquare_ne_zero.mem_nhds ⟨hsq, hw0⟩
    have hcont_at : ContinuousAt (fun v : F => 2 / (absF (2 : F) * Real.sqrt (absF v))) w := by
      have habs_pos : 0 < absF w := absF_pos hw0
      have hden : absF (2 : F) * Real.sqrt (absF w) ≠ 0 :=
        mul_ne_zero (absF_pos two_ne_zero).ne' (Real.sqrt_pos.mpr habs_pos).ne'
      exact continuousAt_const.div
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (continuousAt_absF hw0)))
        hden
    have hev : sqDensity =ᶠ[𝓝 w] fun v : F => 2 / (absF (2 : F) * Real.sqrt (absF v)) := by
      filter_upwards [hopen] with v hv
      rw [sqDensity, ite_eq_left_iff.mpr (fun h => absurd hv h)]
    exact (hcont_at.congr hev.symm).continuousWithinAt
  · have hopen : {v : F | ¬ IsSquare v ∧ v ≠ 0} ∈ 𝓝 w :=
      isOpen_not_isSquare_ne_zero.mem_nhds ⟨hsq, hw0⟩
    have hev : sqDensity =ᶠ[𝓝 w] fun _ : F => (0 : ℝ) := by
      filter_upwards [hopen] with v hv
      have hnot : ¬ (IsSquare v ∧ v ≠ 0) := fun h => hv.1 h.1
      rw [sqDensity, ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- **1D squaring pushforward of additive Haar measure on `F`**:
`μ_F.map (s ↦ s²) = μ_F.withDensity (w ↦ ENNReal.ofReal (sqDensity w))`. -/
theorem map_sq_addHaar [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] :
    μF.map (fun s : F => s ^ 2) =
      μF.withDensity (fun w => ENNReal.ofReal (sqDensity w)) := by
  classical
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hsq_meas : Measurable (fun s : F => s ^ 2) := (continuous_pow 2).measurable
  have hsqU_meas : Measurable (fun u : Fˣ => u ^ 2) := (continuous_pow 2).measurable
  ext A hA
  rw [Measure.map_apply hsq_meas hA, withDensity_apply _ hA]
  have hL : μF ((fun s : F => s ^ 2) ⁻¹' A) = ∫⁻ s : F, A.indicator 1 (s ^ 2) ∂μF := by
    rw [← lintegral_indicator_one (hsq_meas hA)]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ^ 2 ∈ A <;> simp [hs]
  have hR : ∫⁻ w in A, ENNReal.ofReal (sqDensity w) ∂μF =
      ∫⁻ w : F, ENNReal.ofReal (sqDensity w) * A.indicator 1 w ∂μF := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ A <;> simp [hw]
  rw [hL, hR]
  rw [lintegral_eq_lintegral_mulHaarF μF (h := fun s => A.indicator 1 (s ^ 2))
        ((measurable_one.indicator hA).comp hsq_meas),
    lintegral_eq_lintegral_mulHaarF μF
      (h := fun w => ENNReal.ofReal (sqDensity w) * A.indicator 1 w)
      (measurable_sqDensity.ennreal_ofReal.mul (measurable_one.indicator hA))]
  have hLHS :
      ∫⁻ u : Fˣ, ENNReal.ofReal (absF (u : F)) * A.indicator 1 ((u : F) ^ 2) ∂(mulHaarF μF) =
      ∫⁻ v : Fˣ, ENNReal.ofReal (Real.sqrt (absF (v : F))) * A.indicator 1 (v : F)
        ∂((mulHaarF μF).map (fun u : Fˣ => u ^ 2)) := by
    rw [lintegral_map
      (f := fun v : Fˣ => ENNReal.ofReal (Real.sqrt (absF (v : F))) * A.indicator 1 (v : F))
      (((continuous_absF.comp Units.continuous_val).measurable.sqrt.ennreal_ofReal).mul
        ((measurable_one.indicator hA).comp Units.continuous_val.measurable))
      hsqU_meas]
    refine lintegral_congr fun u => ?_
    simp only [Units.val_pow_eq_pow_val, absF_pow, Real.sqrt_sq (absF_nonneg _)]
  rw [hLHS, map_sq_mulHaarF μF, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (f := fun v : Fˣ =>
      ENNReal.ofReal (Real.sqrt (absF (v : F))) * A.indicator 1 (v : F))
      (((continuous_absF.comp Units.continuous_val).measurable.sqrt.ennreal_ofReal).mul
        ((measurable_one.indicator hA).comp Units.continuous_val.measurable)),
    ← lintegral_indicator (TauCeti.isOpen_square_units two_ne_zero).measurableSet]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ (Subgroup.square Fˣ : Set Fˣ)
  · have hvsq : IsSquare (v : F) := (mem_square_units_iff_val v).mp hv
    have hcond : IsSquare (v : F) ∧ (v : F) ≠ 0 := ⟨hvsq, v.ne_zero⟩
    rw [Set.indicator_of_mem hv, sqDensity, ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    have habs_pos : 0 < absF (v : F) := absF_pos v.ne_zero
    have hsqrt_pos : 0 < Real.sqrt (absF (v : F)) := Real.sqrt_pos.mpr habs_pos
    have h2_pos : 0 < absF (2 : F) := absF_pos two_ne_zero
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) h2_pos.le),
      ← mul_assoc, ← ENNReal.ofReal_mul habs_pos.le]
    congr 2
    have hsq_eq : Real.sqrt (absF (v : F)) * Real.sqrt (absF (v : F)) = absF (v : F) :=
      Real.mul_self_sqrt habs_pos.le
    field_simp [h2_pos.ne', hsqrt_pos.ne']
    linarith [hsq_eq]
  · have hvnsq : ¬ IsSquare (v : F) := fun h => hv ((mem_square_units_iff_val v).mpr h)
    rw [Set.indicator_of_notMem hv]
    simp [sqDensity, hvnsq]

/-- Lower Lebesgue integral change of variables under `s ↦ s²`. -/
theorem lintegral_comp_sq [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {g : F → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s : F, g (s ^ 2) ∂μF = ∫⁻ w : F, ENNReal.ofReal (sqDensity w) * g w ∂μF := by
  have h1 := lintegral_map (μ := μF) hg (continuous_pow 2).measurable
  rw [map_sq_addHaar μF, lintegral_withDensity_eq_lintegral_mul _
    measurable_sqDensity.ennreal_ofReal hg] at h1
  exact h1.symm

/-- Bochner integral change of variables under `s ↦ s²`. -/
theorem integral_comp_sq [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {g : F → ℂ} (hg : Continuous g) :
    ∫ s : F, g (s ^ 2) ∂μF = ∫ w : F, ((sqDensity w : ℝ) : ℂ) * g w ∂μF := by
  have h1 := integral_map (μ := μF) (continuous_pow 2).measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [map_sq_addHaar μF,
    integral_withDensity_eq_integral_toReal_smul measurable_sqDensity.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sqDensity_nonneg w), Complex.real_smul]

end Squares

end GSpinGGP
