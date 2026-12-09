/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxHarmonic
import GSpinGGP.TraceFormula.SpinorNorm
import GSpinGGP.Foundations.HaarNormalQuotient

/-!
# The measure `dt / d_c a` on `T_x(F)/F^×` exists and is unique

`txQuotMeasure` (`TraceFormula/TxHarmonic.lean`) is `txDcScale • Measure.haar`, where `txDcScale`
is chosen so that `txQuotMeasure` is the quotient of the Haar measure `dt` on `T_x(F)` by the Haar
measure `d_c a` on the scalars `F^× ⊆ T_x(F)` giving the maximal compact subgroup measure `1`
(Beuzart-Plessis, Astérisque 418, §1.6, p. 30, `p`-adic case).  This file proves that such a
constant exists and is unique, so that the epsilon choice in `txDcScale` is the intended one
(the `T_x` analogue of `TraceFormula/DcQuotient.lean`):

* `txUnitScalars`: the scalars of norm one, `{c · 1 : ‖c‖ = 1}`; compact and open
  (`isCompact_txUnitScalars`, `isOpen_txUnitScalars`) and containing every compact subgroup of the
  scalars (`le_txUnitScalars_of_isCompact`): the maximal compact subgroup;
* `txDcA`: the Haar measure on the scalars giving `txUnitScalars` measure `1`
  (`isTxDcMeasure_txDcA`); `IsTxDcMeasure.unique`: it is the only `d_c a`;
* `exists_isTxDcQuotient`: the quotient of `dt` by `d_c a` is a positive finite multiple of
  `Measure.haar` on `T_x(F)/F^×` (`exists_integral_eq_integral_quotient_smul_haar`; no
  unimodularity is needed);
* `isTxDcQuotient_txQuotMeasure`, `txDcScale_eq`, `txQuotMeasure_eq_of_isTxDcQuotient`:
  `txQuotMeasure` is that quotient, and it is the only Haar measure on `T_x(F)/F^×` that is.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped ENNReal NNReal

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-! ## The maximal compact subgroup of the scalars and `d_c a` -/

/-- The scalars `c ↦ c · 1` as a map onto the scalars `F^× ⊆ T_x(F)` (`scalarsIn`). -/
def txScalarsMk : Fˣ →* ↥(d.scalarsIn (d.torusOf x)) :=
  (d.txScalar x).codRestrict _ fun c => Subgroup.mem_subgroupOf.2 ⟨c, rfl⟩

@[simp] theorem coe_coe_txScalarsMk (c : Fˣ) :
    ((d.txScalarsMk x c : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = scalarGSpin d.QW c := rfl

theorem surjective_txScalarsMk : Function.Surjective (d.txScalarsMk x) := by
  rintro ⟨s, hs⟩
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hs
  exact ⟨c, Subtype.ext (Subtype.ext hc)⟩

theorem continuous_txScalarsMk : Continuous (d.txScalarsMk x) :=
  ((continuous_scalarGSpin d.QW).subtype_mk _).subtype_mk _

theorem finrank_cliffordAlgebra_ne_zero : Module.finrank F (CliffordAlgebra d.QW) ≠ 0 := by
  rw [finrank_cliffordAlgebra]; positivity

instance secondCountableTopology_scalarsIn_torusOf :
    SecondCountableTopology ↥(d.scalarsIn (d.torusOf x)) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

section Ultrametric

variable [IsUltrametricDist F]

/-- The norm character `s ↦ N_{C(W)/F}(s)` on the scalars of `T_x(F)` (`detChar`); on `c · 1` it
is `c^{dim C(W)}`. -/
def txScalarsNorm : ↥(d.scalarsIn (d.torusOf x)) →* Fˣ :=
  (detChar d.QW).comp (((d.torusOf x).subtype).comp (d.scalarsIn (d.torusOf x)).subtype)

theorem continuous_txScalarsNorm :
    Continuous fun s : ↥(d.scalarsIn (d.torusOf x)) => ((d.txScalarsNorm x s : Fˣ) : F) :=
  (continuous_detChar d.QW).comp (continuous_subtypeVal.comp continuous_subtypeVal)

theorem txScalarsNorm_txScalarsMk (c : Fˣ) :
    ((d.txScalarsNorm x (d.txScalarsMk x c) : Fˣ) : F) =
      (c : F) ^ Module.finrank F (CliffordAlgebra d.QW) :=
  detChar_scalarGSpin d.QW c

/-- **The scalars of norm one** `{c · 1 : ‖c‖ = 1}` in `T_x(F)` (`mem_txUnitScalars_iff`), defined
as `{s : ‖N(s)‖ = 1}` for the norm character `N(c · 1) = c^{dim C(W)}` (`txScalarsNorm`).  It is
the maximal compact subgroup of `F^×` (`le_txUnitScalars_of_isCompact`, `isCompact_txUnitScalars`),
`𝒪^×` in Beuzart-Plessis' normalization of `d_c a` (Astérisque 418, §1.6, p. 30). -/
def txUnitScalars : Subgroup ↥(d.scalarsIn (d.torusOf x)) where
  carrier := {s | ‖((d.txScalarsNorm x s : Fˣ) : F)‖ = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul, norm_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_inv, Units.val_inv_eq_inv_val, norm_inv] at ha ⊢
    rw [ha, inv_one]

/-- `txUnitScalars` is the set of `c · 1` with `‖c‖ = 1`. -/
theorem mem_txUnitScalars_iff (s : ↥(d.scalarsIn (d.torusOf x))) :
    s ∈ d.txUnitScalars x ↔ ∃ c : Fˣ, ‖(c : F)‖ = 1 ∧ d.txScalarsMk x c = s := by
  have key : ∀ c : Fˣ, d.txScalarsMk x c ∈ d.txUnitScalars x ↔ ‖(c : F)‖ = 1 := fun c => by
    change ‖((d.txScalarsNorm x (d.txScalarsMk x c) : Fˣ) : F)‖ = 1 ↔ _
    rw [txScalarsNorm_txScalarsMk, norm_pow,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) d.finrank_cliffordAlgebra_ne_zero]
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x s
    exact ⟨c, (key c).1 hs, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (key c).2 hc

theorem isOpen_txUnitScalars :
    IsOpen (d.txUnitScalars x : Set ↥(d.scalarsIn (d.torusOf x))) := by
  have h := (IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage
    (d.continuous_txScalarsNorm x)
  convert h using 1
  ext s
  simp [txUnitScalars, mem_sphere_iff_norm]

theorem isCompact_txUnitScalars :
    IsCompact (d.txUnitScalars x : Set ↥(d.scalarsIn (d.torusOf x))) := by
  have e : (d.txUnitScalars x : Set ↥(d.scalarsIn (d.torusOf x))) =
      d.txScalarsMk x '' {c : Fˣ | ‖(c : F)‖ = 1} := by
    ext s
    rw [SetLike.mem_coe, mem_txUnitScalars_iff]
    rfl
  rw [e]
  exact isCompact_unitSphere.image (d.continuous_txScalarsMk x)

/-- **`txUnitScalars` contains every compact subgroup of the scalars**: for `s` in a compact
subgroup, the powers of `s` lie in a compact set, so `‖N(s)‖ = 1`
(`norm_char_eq_one_of_zpow_mem_compact`). -/
theorem le_txUnitScalars_of_isCompact (K' : Subgroup ↥(d.scalarsIn (d.torusOf x)))
    (hK' : IsCompact (K' : Set ↥(d.scalarsIn (d.torusOf x)))) : K' ≤ d.txUnitScalars x :=
  fun _ hs => norm_char_eq_one_of_zpow_mem_compact _ (d.continuous_txScalarsNorm x) hK'
    fun k => K'.zpow_mem hs k

/-- `txUnitScalars` as a positive compact set (compact and open). -/
def txUnitScalarsPC : TopologicalSpace.PositiveCompacts ↥(d.scalarsIn (d.torusOf x)) :=
  ⟨⟨(d.txUnitScalars x : Set ↥(d.scalarsIn (d.torusOf x))), d.isCompact_txUnitScalars x⟩,
    ⟨1, mem_interior_iff_mem_nhds.2 ((d.isOpen_txUnitScalars x).mem_nhds (one_mem _))⟩⟩

/-- **`d_c a` on `F^× ⊆ T_x(F)`**: the Haar measure giving the scalars of norm one measure `1`
(Beuzart-Plessis, Astérisque 418, §1.6, p. 30). -/
def txDcA : Measure ↥(d.scalarsIn (d.torusOf x)) := Measure.haarMeasure (d.txUnitScalarsPC x)

instance isHaarMeasure_txDcA : (d.txDcA x).IsHaarMeasure := by unfold txDcA; infer_instance

theorem txDcA_txUnitScalars :
    d.txDcA x (d.txUnitScalars x : Set ↥(d.scalarsIn (d.torusOf x))) = 1 :=
  Measure.haarMeasure_self

theorem isTxDcMeasure_txDcA : d.IsTxDcMeasure x (d.txDcA x) :=
  ⟨inferInstance, d.txUnitScalars x, d.isCompact_txUnitScalars x,
    d.le_txUnitScalars_of_isCompact x, d.txDcA_txUnitScalars x⟩

variable {d x}

/-- **`d_c a` is unique**: the maximal compact subgroup is unique, and two Haar measures giving it
measure `1` are equal. -/
theorem IsTxDcMeasure.unique {μ μ' : Measure ↥(d.scalarsIn (d.torusOf x))}
    (h : d.IsTxDcMeasure x μ) (h' : d.IsTxDcMeasure x μ') : μ = μ' := by
  obtain ⟨hμ, K, hK, hKmax, hK1⟩ := h
  obtain ⟨hμ', K', hK', hKmax', hK1'⟩ := h'
  have eK : K = K' := le_antisymm (hKmax' K hK) (hKmax K' hK')
  subst eK
  have e := Measure.isMulLeftInvariant_eq_smul μ' μ
  rw [ENNReal.smul_def] at e
  have h1 := congrArg (fun ν : Measure ↥(d.scalarsIn (d.torusOf x)) =>
    ν (K : Set ↥(d.scalarsIn (d.torusOf x)))) e
  simp only [smul_apply, hK1, hK1', smul_eq_mul, mul_one] at h1
  rw [e, ← h1, one_smul]

variable (d x)

/-! ## Existence and uniqueness of the quotient measure -/

/-- **The quotient of `dt` by `d_c a` exists** and is a positive finite multiple of
`Measure.haar` on `T_x(F)/F^×`: the quotient formula for the closed normal subgroup `F^×`
(`exists_integral_eq_integral_quotient_smul_haar`) with `μN = d_c a` (`txDcA`).  This is the
existence statement in `txDcScale`. -/
theorem exists_isTxDcQuotient :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ d.IsTxDcQuotient x (c • Measure.haar) := by
  obtain ⟨c, h0, htop, h⟩ := exists_integral_eq_integral_quotient_smul_haar
    (d.scalarsIn (d.torusOf x)) (d.isClosed_scalarsIn_torusOf x) (d.txDcA x)
  exact ⟨c, h0, htop, d.txDcA x, d.isTxDcMeasure_txDcA x, h⟩

/-- **`txQuotMeasure` is the quotient of `dt` by `d_c a`** (Beuzart-Plessis, Astérisque 418,
§1.6, p. 30). -/
theorem isTxDcQuotient_txQuotMeasure : d.IsTxDcQuotient x (d.txQuotMeasure x) :=
  d.txQuotMeasure_spec_of_exists x (d.exists_isTxDcQuotient x)

/-- The constant `txDcScale` makes `txDcScale • Measure.haar` the quotient of `dt` by `d_c a`. -/
theorem txDcScale_spec : d.IsTxDcQuotient x (d.txDcScale x • Measure.haar) :=
  d.isTxDcQuotient_txQuotMeasure x

/-- **Uniqueness of the constant**: if `c • Measure.haar` (`c ≠ ∞`) is the quotient of `dt` by
`d_c a`, then `c = txDcScale`.  (`d_c a` is unique, and a test function `φ ≥ 0` with
`∫ φ dt > 0` pins the constant.) -/
theorem txDcScale_eq {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : d.IsTxDcQuotient x (c • Measure.haar)) :
    d.txDcScale x = c := by
  obtain ⟨μ, hμ, hW⟩ := d.isTxDcQuotient_txQuotMeasure x
  obtain ⟨μ', hμ', hW'⟩ := h
  obtain rfl := IsTxDcMeasure.unique hμ hμ'
  obtain ⟨φ, hφ, hφc, hpos⟩ :=
    exists_integral_pos_of_isOpenPosMeasure (Measure.haar : Measure ↥(d.torusOf x))
  have h1 := hW φ hφ hφc
  have h2 := hW' φ hφ hφc
  rw [txQuotMeasure, integral_smul_measure] at h1
  rw [integral_smul_measure] at h2
  set I := ∫ q, ∫ a, φ (Quotient.out q * (a : ↥(d.torusOf x))) ∂μ
    ∂(Measure.haar : Measure (d.TorusQuot (d.torusOf x)))
  have hI : I ≠ 0 := by
    intro hI; rw [hI, smul_zero] at h1; exact hpos.ne' h1
  have e : (d.txDcScale x).toReal = c.toReal := by
    have := h1.symm.trans h2
    simp only [smul_eq_mul] at this
    exact mul_right_cancel₀ hI this
  exact (ENNReal.toReal_eq_toReal_iff' (d.txDcScale_ne_top x) hc).1 e

/-- **`txQuotMeasure` is the only Haar measure on `T_x(F)/F^×` that is the quotient of `dt` by
`d_c a`** (a Haar measure is a multiple of `Measure.haar`, `txDcScale_eq`); so `txThetaEll` does not
depend on the choice made in `txDcScale`. -/
theorem txQuotMeasure_eq_of_isTxDcQuotient (m : Measure (d.TorusQuot (d.torusOf x)))
    [m.IsHaarMeasure] (h : d.IsTxDcQuotient x m) : d.txQuotMeasure x = m := by
  have e := Measure.isMulLeftInvariant_eq_smul m
    (Measure.haar : Measure (d.TorusQuot (d.torusOf x)))
  set c : ℝ≥0∞ := (Measure.haarScalarFactor m Measure.haar : ℝ≥0∞)
  have e' : m = c • Measure.haar := by rw [e, ENNReal.smul_def]
  rw [e'] at h ⊢
  rw [txQuotMeasure, d.txDcScale_eq x ENNReal.coe_ne_top h]

end Ultrametric

end GGPData

end GSpinGGP
