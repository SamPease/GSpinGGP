/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralQuotientFubini
import GSpinGGP.TraceFormula.XiIntegrableH

/-!
# Haar measure on `H/A_{G,H} = GSpin(W)/A_{G,H} ⋉ N`

`exists_lintegral_HmodAGH`: integrals over `H(F)/A_{G,H}(F)` are iterated integrals over
`GSpin(W)/F^×` and `N` (Thesis §8.2, `H/A_{G,H} = H₀/A_{G,H} ⋉ N`);
`exists_lintegral_HmodAGH_of_r_eq_zero` is the case `N = 1`. The argument is the same over
every local field.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

theorem mem_AGHinH_iff {s : ↥d.H} :
    s ∈ d.AGHinH ↔ ∃ c : Fˣ, d.diagToH (scalarGSpin d.QW c) = s :=
  exists_congr fun _ => (Subtype.ext_iff (a1 := d.diagToH _)).symm

theorem continuous_diagToH : Continuous d.diagToH := (continuous_diag d).subtype_mk _

theorem continuous_inrToH : Continuous d.inrToH :=
  (d.continuous_inr.comp continuous_subtypeVal).subtype_mk _

private theorem fst_mem_range (s : ↥d.AGHinH) :
    d.fst (s : ↥d.H) ∈ (scalarGSpin d.QW).range ∧ d.diagToH (d.fst (s : ↥d.H)) = s := by
  obtain ⟨c, hc⟩ := d.mem_AGHinH_iff.1 s.property
  rw [← hc]
  exact ⟨⟨c, rfl⟩, rfl⟩

private theorem diagToH_mem (z : ↥(scalarGSpin d.QW).range) :
    d.diagToH z ∈ d.AGHinH := by
  obtain ⟨c, hc⟩ := z.property
  exact d.mem_AGHinH_iff.2 ⟨c, congrArg d.diagToH hc⟩

/-- `A_{G,H} ≃ F^×`, as the scalars of `GSpin(W)`. -/
private def AGHinHEquiv : ↥d.AGHinH ≃ₜ* ↥(scalarGSpin d.QW).range where
  toFun s := ⟨d.fst (s : ↥d.H), (d.fst_mem_range s).1⟩
  invFun z := ⟨d.diagToH z, d.diagToH_mem z⟩
  left_inv s := Subtype.ext (d.fst_mem_range s).2
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (d.continuous_fst.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := (d.continuous_diagToH.comp continuous_subtypeVal).subtype_mk _

/-- **Haar measure on `H/A_{G,H}`**: `∫_{H/A_{G,H}} f = c ∫_{GSpin(W)/F^×} ∫_N f(a n) dn da` for
measurable `A_{G,H}`-invariant `f ≥ 0`, with one `c ∈ (0, ∞)`.

Same statement and proof over every local field; the binder is that of `isMulRightInvariant_haar_H`
and `exists_lintegral_H`. -/
theorem exists_lintegral_HmodAGH
    [MeasurableSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)]
    [BorelSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : ↥d.H → ℝ≥0∞, Measurable f →
      (∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h) →
      ∫⁻ q : d.HmodAGH, f (Quotient.out q) ∂haar =
        c * ∫⁻ q : GSpin d.QW ⧸ (scalarGSpin d.QW).range, ∫⁻ n : ↥d.N,
          f (d.diagToH (Quotient.out q) * d.inrToH n) ∂haar ∂haar := by
  have := d.isMulRightInvariant_haar_H
  have : (haar : Measure (GSpin d.QW)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular haar
      d.modularCharacter_GSpin_eq_one
  refine exists_lintegral_central_quotient_fubini d.AGHinH d.isClosed_AGHinH d.AGHinH_le_center
    _ (isClosed_range_scalarGSpin d.QW) (range_scalarGSpin_le_center d.QW)
    (p := d.fst.comp d.H.subtype) (d.continuous_fst.comp continuous_subtypeVal) d.AGHinHEquiv
    (fun _ => rfl) (j := fun x => d.diagToH x.1 * d.inrToH x.2)
    ((d.continuous_diagToH.comp _root_.continuous_fst).mul
      (d.continuous_inrToH.comp _root_.continuous_snd)).measurable (fun x => mul_one x.1)
    (fun s a n => ?_) d.exists_lintegral_H
  obtain ⟨c, hc⟩ := d.mem_AGHinH_iff.1 s.property
  rw [← hc, ← mul_assoc, ← map_mul]; rfl

/-- For `r = 0`, `H = GSpin(W)` and integration over `H/A_{G,H}` is integration over
`GSpin(W)/F^×`, up to a constant. -/
theorem exists_lintegral_HmodAGH_of_r_eq_zero (hr : d.r = 0)
    [MeasurableSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)]
    [BorelSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : ↥d.H → ℝ≥0∞, Measurable f →
      (∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h) →
      ∫⁻ q : d.HmodAGH, f (Quotient.out q) ∂haar =
        c * ∫⁻ q : GSpin d.QW ⧸ (scalarGSpin d.QW).range, f (d.diagToH (Quotient.out q)) ∂haar := by
  obtain ⟨c, hc, hct, h⟩ := d.exists_lintegral_HmodAGH
  have hκ : (haar : Measure ↥d.N) Set.univ ≠ 0 := (measure_univ_pos.2 (NeZero.ne _)).ne'
  have hκt : (haar : Measure ↥d.N) Set.univ ≠ ⊤ := by
    have := d.subsingleton_N_of_r_eq_zero hr
    exact isCompact_univ.measure_ne_top
  refine ⟨c * haar (Set.univ : Set ↥d.N), mul_ne_zero hc hκ, ENNReal.mul_ne_top hct hκt,
    fun f hf hfs => (h f hf hfs).trans ?_⟩
  rw [mul_assoc, ← lintegral_const_mul' _ _ hκt]
  congr 1
  refine lintegral_congr fun q => ?_
  have e : ∀ n : ↥d.N, f (d.diagToH (Quotient.out q) * d.inrToH n) =
      f (d.diagToH (Quotient.out q)) := fun n => by
    rw [d.eq_one_of_mem_N_of_r_eq_zero hr n, map_one, mul_one]
  rw [lintegral_congr e, lintegral_const, mul_comm]

end GGPData

end GSpinGGP
