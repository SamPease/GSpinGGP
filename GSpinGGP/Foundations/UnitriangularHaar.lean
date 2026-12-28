/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FiltrationHaar
import GSpinGGP.Foundations.LocalGroups
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.Topology.Instances.Matrix

/-!
# Haar measure of the upper unitriangular group and the modulus of the diagonal torus

Let `F` be a local field and `U` the group of upper unitriangular matrices in `GL_n(F)`.

* `secondCountableTopology_GL`: `GL_n(F)` is second countable.
* `diagModulus`, `diagLogNorm`: the modulus `δ_B(a) = ∏_{i < j} |a_i| / |a_j|` and the logarithmic
  size `1 + ∑ |log |a_i||` of a diagonal matrix `a`.
* `unitriangularHomeomorph`: the entries above the diagonal identify `U` with a space `F^P`.
* `isHaarMeasure_map_unitriangularHomeomorph_symm`: in these coordinates, additive Haar measure is a
  Haar measure of `U`.  Left translation is `x ↦ x + (terms in entries closer to the diagonal)`, so
  it preserves additive Haar measure (`measurePreserving_of_filtration_of_t2`).
* `haar_diagGLConj_image`: conjugation by `a` multiplies Haar measure of `U` by `δ_B(a)`:
  `μ_U(a S a⁻¹) = δ_B(a) μ_U(S)`.

Unified: `F` is any local field (`p`-adic, `ℝ` or `ℂ`).
-/

noncomputable section

open MeasureTheory TauCeti Matrix Topology

namespace GSpinGGP

/-- `GL_n(F)` is second countable. -/
theorem secondCountableTopology_GL (F ι : Type*) [NontriviallyNormedField F] [LocalField F]
    [Fintype ι] [DecidableEq ι] : SecondCountableTopology (GL ι F) := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology (Matrix ι ι F) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → F))
  have : SecondCountableTopology (Matrix ι ι F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] {n : ℕ}

/-! ## The modulus and the logarithmic size of a diagonal matrix -/

/-- The modulus `δ_B(a) = ∏_{i < j} |a_i| / |a_j|` of the upper triangular Borel subgroup `B` of
`GL_n(F)` at the diagonal matrix `a`: the factor by which conjugation by `a` multiplies the Haar
measure of the unipotent radical (`haar_diagGLConj_image`). -/
def diagModulus (a : Fin n → Fˣ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, absF (a i : F) / absF (a j : F)

/-- The logarithmic size `1 + ∑ |log |a_i||` of the diagonal matrix `a`.  It is comparable to
`σ(a) = sup(1, log ‖a‖)` (Waldspurger, arXiv:0904.0314, §1.1, p. 5): for the norm
`‖g‖ = sup(|g_{ij}|, |(g⁻¹)_{ij}|)` one has `log ‖a‖ = max |log |a_i||`, so
`σ(a) ≤ 1 + ∑ |log |a_i|| ≤ (n + 1) σ(a)`, and another choice of norm changes `σ` by bounded
factors. -/
def diagLogNorm (a : Fin n → Fˣ) : ℝ := 1 + ∑ i, |Real.log (absF (a i : F))|

theorem diagModulus_pos (a : Fin n → Fˣ) : 0 < diagModulus a :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    div_pos (absF_pos (a i).ne_zero) (absF_pos (a j).ne_zero)

theorem one_le_diagLogNorm (a : Fin n → Fˣ) : 1 ≤ diagLogNorm a :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- `δ_{B_{n+1}}(a, 1) = δ_{B_n}(a) |det a|`. -/
theorem diagModulus_snoc_one (a : Fin n → Fˣ) :
    diagModulus (Fin.snoc (α := fun _ => Fˣ) a 1) = diagModulus a * ∏ i, absF (a i : F) := by
  have h (i : Fin n) : Finset.Ioi i.castSucc =
      insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    ext j
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_lt_last]
    | cast j => simp [Fin.le_last]
  have hl : Finset.Ioi (Fin.last n) = ∅ := by
    ext j
    simp [Fin.le_last]
  rw [diagModulus, Fin.prod_univ_castSucc, hl, Finset.prod_empty, mul_one, diagModulus,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h, Finset.prod_insert (by simp), Finset.prod_map]
  simp [absF_one, mul_comm]

theorem diagLogNorm_snoc_one (a : Fin n → Fˣ) :
    diagLogNorm (Fin.snoc (α := fun _ => Fˣ) a 1) = diagLogNorm a := by
  simp [diagLogNorm, Fin.sum_univ_castSucc, absF_one]

/-! ## Haar measure in matrix coordinates -/

/-- The entries above the diagonal, as a homeomorphism from the upper unitriangular group to a
finite-dimensional vector space (Tau Ceti's `upperUnitriangularGroupEquivFun`). -/
def unitriangularHomeomorph (F : Type*) [NontriviallyNormedField F] (n : ℕ) :
    ↥(upperUnitriangularGroup (Fin n) F) ≃ₜ ({p : Fin n × Fin n // p.1 < p.2} → F) where
  toEquiv := upperUnitriangularGroupEquivFun (Fin n) F
  continuous_toFun := continuous_pi fun p =>
    (Units.continuous_val.comp continuous_subtypeVal).matrix_elem p.val.1 p.val.2
  continuous_invFun := by
    have : IsOpenUnits F := inferInstance
    refine Continuous.subtype_mk (IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.continuous_iff.2
      (continuous_matrix fun i j => ?_)) _
    change Continuous fun x =>
      (((upperUnitriangularOfEntries x : ↥(upperUnitriangularGroup (Fin n) F)) :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j
    simp only [coe_upperUnitriangularOfEntries_apply, unitDiagonalMatrixOfEntries_apply]
    split_ifs
    exacts [continuous_const, continuous_apply _, continuous_const]

omit [LocalField F] in
theorem unitriangularHomeomorph_apply (u : ↥(upperUnitriangularGroup (Fin n) F))
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    unitriangularHomeomorph F n u p =
      ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.val.1 p.val.2 :=
  rfl

omit [LocalField F] in
theorem coe_unitriangularHomeomorph_symm_apply (x : {p : Fin n × Fin n // p.1 < p.2} → F)
    (i j : Fin n) :
    (((unitriangularHomeomorph F n).symm x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      if i = j then 1 else if h : i < j then x ⟨(i, j), h⟩ else 0 := by
  change ((upperUnitriangularOfEntries x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = _
  rw [coe_upperUnitriangularOfEntries_apply, unitDiagonalMatrixOfEntries_apply]

/-- `δ_B(a)` as a product over the positions above the diagonal. -/
theorem diagModulus_eq_prod_subtype (a : Fin n → Fˣ) :
    diagModulus a =
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, absF ((a p.val.1 : F) * ((a p.val.2)⁻¹ : Fˣ)) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
    (fun p => absF ((a p.1 : F) * ((a p.2)⁻¹ : Fˣ))), Finset.prod_filter, Fintype.prod_prod_type,
    diagModulus]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [absF_mul, Units.val_inv_eq_inv_val, absF_inv, div_eq_mul_inv]

omit [LocalField F] in
/-- Conjugation of the upper unitriangular group by a diagonal matrix is continuous. -/
theorem continuous_diagGLConj (a : Fin n → Fˣ) :
    Continuous (UpperUnitriangularGroup.diagGLConj (R := F) a) := by
  refine continuous_induced_rng.2 (((continuous_const (y := GeneralLinearGroup.diagonal a)).mul
    continuous_subtypeVal).mul (continuous_const (y := (GeneralLinearGroup.diagonal a)⁻¹))
      |>.congr fun u => ?_)
  exact (UpperUnitriangularGroup.coe_diagGLConj_apply a u).symm

variable [MeasurableSpace F] [BorelSpace F]

/-- **Left translation preserves additive Haar measure in matrix coordinates.** -/
theorem measurePreserving_unitriangular_mul (u : ↥(upperUnitriangularGroup (Fin n) F))
    (μ : Measure ({p : Fin n × Fin n // p.1 < p.2} → F)) [μ.IsAddHaarMeasure] :
    MeasurePreserving
      (fun x => unitriangularHomeomorph F n (u * (unitriangularHomeomorph F n).symm x)) μ μ := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  -- the entries at distance at most `k` from the diagonal vanish
  let Fil : ℕ → Submodule F ({p : Fin n × Fin n // p.1 < p.2} → F) := fun k =>
    { carrier := {x | ∀ p, (p.val.2 : ℕ) ≤ p.val.1 + k → x p = 0}
      add_mem' := fun hx hy p hp => by simp [hx p hp, hy p hp]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c x hx p hp => by simp [hx p hp] }
  have hT : Continuous fun x =>
      unitriangularHomeomorph F n (u * (unitriangularHomeomorph F n).symm x) :=
    (unitriangularHomeomorph F n).continuous.comp
      (continuous_const.mul (unitriangularHomeomorph F n).symm.continuous)
  refine measurePreserving_of_filtration_of_t2 n Fil
    (fun a b hab x hx p hp => hx p (by omega)) ?_ ?_ hT ?_ μ
  · refine eq_top_iff.2 fun x _ p hp => absurd p.property ?_
    exact not_lt.2 (Fin.le_def.2 (by simpa only [add_zero] using hp))
  · refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot F).2 (funext fun p => hx p ?_)
    have := p.val.2.isLt
    omega
  · rintro k x y hy ⟨⟨i, j⟩, hij⟩ hp
    simp only [Pi.sub_apply, unitriangularHomeomorph_apply, Subgroup.coe_mul, Units.val_mul,
      Matrix.mul_apply, ← Finset.sum_sub_distrib, ← mul_sub] at hp ⊢
    -- only the diagonal entry of `u` contributes
    rw [Finset.sum_eq_single i]
    · rw [(UpperUnitriangularGroup.mem_iff.1 u.property).2 i]
      simp [coe_unitriangularHomeomorph_symm_apply, hij.ne, hij]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [(UpperUnitriangularGroup.mem_iff.1 u.property).1 h, zero_mul]
      · simp only [coe_unitriangularHomeomorph_symm_apply]
        split_ifs with h1 h2
        · simp
        · rw [Pi.add_apply, hy ⟨(l, j), h2⟩ (by simp only [Fin.lt_def] at h; simp only; omega)]
          simp
        · simp
    · simp

variable [MeasurableSpace ↥(upperUnitriangularGroup (Fin n) F)]
  [BorelSpace ↥(upperUnitriangularGroup (Fin n) F)]

/-- **Additive Haar measure in matrix coordinates is a Haar measure of the upper unitriangular
group.** -/
theorem isHaarMeasure_map_unitriangularHomeomorph_symm
    (μ : Measure ({p : Fin n × Fin n // p.1 < p.2} → F)) [μ.IsAddHaarMeasure] :
    (μ.map (unitriangularHomeomorph F n).symm).IsHaarMeasure := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set e := (unitriangularHomeomorph F n).symm with he
  refine
    { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map μ e
      toIsMulLeftInvariant := ⟨fun u => ?_⟩
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  have h := measurePreserving_unitriangular_mul u μ
  have hcomp : (fun v => u * v) ∘ e = e ∘ fun x => unitriangularHomeomorph F n (u * e x) := by
    funext x
    simp [he]
  rw [Measure.map_map (measurable_const_mul u) e.continuous.measurable, hcomp,
    ← Measure.map_map e.continuous.measurable h.measurable, h.map_eq]

omit [MeasurableSpace ↥(upperUnitriangularGroup (Fin n) F)]
  [BorelSpace ↥(upperUnitriangularGroup (Fin n) F)] in
/-- Multiplying the coordinates by `d_p ≠ 0` multiplies additive Haar measure by `∏ |d_p|`. -/
private theorem pi_addHaar_image_mul {P : Type*} [Fintype P] (d : P → Fˣ) :
    (Measure.pi fun _ : P => (Measure.addHaar : Measure F)).map (fun x p => (d p : F) * x p) =
      ENNReal.ofReal (∏ p, absF (d p : F))⁻¹ •
        Measure.pi fun _ : P => (Measure.addHaar : Measure F) := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have h1 (p : P) : (Measure.addHaar : Measure F).map (fun x => (d p : F) * x) =
      ENNReal.ofReal (absF (d p : F))⁻¹ • Measure.addHaar := by
    ext s hs
    have := absF_haar (Measure.addHaar : Measure F) (inv_ne_zero (d p).ne_zero) s
    rw [Measure.map_apply (measurable_const_mul _) hs, smul_apply, smul_eq_mul,
      ← absF_inv, ← this, ← Set.preimage_smul₀ (d p).ne_zero]
    rfl
  have (p : P) : SigmaFinite ((Measure.addHaar : Measure F).map (fun x => (d p : F) * x)) :=
    (Homeomorph.mulLeft₀ (d p : F) (d p).ne_zero).toMeasurableEquiv.sigmaFinite_map
  rw [Measure.pi_map_pi fun p => (measurable_const_mul _).aemeasurable]
  refine Measure.pi_eq fun s _ => ?_
  simp only [h1, smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]
  rw [← Finset.prod_inv_distrib,
    ENNReal.ofReal_prod_of_nonneg fun p _ => inv_nonneg.2 (absF_nonneg _)]

/-- **The modulus of the diagonal torus**: conjugation by the diagonal matrix `a` multiplies the
Haar measure of the upper unitriangular group by `δ_B(a)`: `μ_U(a S a⁻¹) = δ_B(a) μ_U(S)`. -/
theorem haar_diagGLConj_image (μU : Measure ↥(upperUnitriangularGroup (Fin n) F))
    [μU.IsHaarMeasure] (a : Fin n → Fˣ) {S : Set ↥(upperUnitriangularGroup (Fin n) F)}
    (hS : MeasurableSet S) :
    μU (UpperUnitriangularGroup.diagGLConj a '' S) = ENNReal.ofReal (diagModulus a) * μU S := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : LocallyCompactSpace ↥(upperUnitriangularGroup (Fin n) F) :=
    (unitriangularHomeomorph F n).isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology ↥(upperUnitriangularGroup (Fin n) F) :=
    (unitriangularHomeomorph F n).secondCountableTopology
  set μ := Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => (Measure.addHaar : Measure F)
  set e := (unitriangularHomeomorph F n).symm with he
  set D := fun (x : {p : Fin n × Fin n // p.1 < p.2} → F) p =>
    (((a p.val.1 * (a p.val.2)⁻¹ : Fˣ)) : F) * x p with hD
  set c := UpperUnitriangularGroup.diagGLConj (R := F) a
  have := isHaarMeasure_map_unitriangularHomeomorph_symm (F := F) (n := n) μ
  have hDm : Measurable D := by fun_prop
  -- in matrix coordinates, conjugation multiplies the `(i, j)` entry by `a_i a_j⁻¹`
  have hcomp : c ∘ e = e ∘ D := by
    funext x
    refine (unitriangularHomeomorph F n).injective (funext fun p => ?_)
    simp only [Function.comp_apply, he, unitriangularHomeomorph_apply,
      c, UpperUnitriangularGroup.coe_diagGLConj_apply_apply, hD, Units.val_mul,
      coe_unitriangularHomeomorph_symm_apply, ite_eq_right p.property.ne, dite_eq_left p.property]
    ring
  have hcm : Measurable c := (continuous_diagGLConj a).measurable
  have hmap : (μ.map e).map c = ENNReal.ofReal (diagModulus a)⁻¹ • μ.map e := by
    rw [Measure.map_map hcm e.continuous.measurable, hcomp,
      ← Measure.map_map e.continuous.measurable hDm, pi_addHaar_image_mul, Measure.map_smul,
      diagModulus_eq_prod_subtype]
    · simp only [Units.val_mul, μ]
    · exact e.continuous.measurable.aemeasurable
  have hS' : MeasurableSet (c '' S) := by
    rw [Set.image_eq_preimage_of_inverse (g := UpperUnitriangularGroup.diagGLConj (R := F) a⁻¹)
      (fun u => by simp [c]) (fun u => by simp [c])]
    exact (continuous_diagGLConj a⁻¹).measurable hS
  have h1 : μ.map e S = ENNReal.ofReal (diagModulus a)⁻¹ * μ.map e (c '' S) := by
    rw [← smul_eq_mul, ← smul_apply, ← hmap, Measure.map_apply hcm hS',
      Set.preimage_image_eq _ c.injective]
  have hδ := diagModulus_pos a
  rw [Measure.isMulLeftInvariant_eq_smul μU (μ.map e), smul_apply, smul_apply, h1,
    mul_smul_comm, ← mul_assoc, ← ENNReal.ofReal_mul hδ.le, mul_inv_cancel₀ hδ.ne',
    ENNReal.ofReal_one, one_mul]

end GSpinGGP
