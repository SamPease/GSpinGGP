/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxMeasure
import GSpinGGP.TraceFormula.TxTraceForm
import GSpinGGP.TraceFormula.CentralizerSymmetry
import GSpinGGP.TraceFormula.ExpCompatT
import GSpinGGP.Foundations.ExpHaarConj
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Conjugation by `N^±(x)` preserves the measure `dt / d_c a` on `T_x(F)/F^×`

Let `x ∈ GSpin(W)(F)`, `T_x = torusOf x` and `N^±(x) = pmNormalizer x` (the `g` with
`g x g⁻¹ = ±x`). Conjugation `c_g(t) = g t g⁻¹` maps `T_x(F)` onto itself
(`conj_mem_torusOf_of_mem_pmNormalizer`) and fixes the scalars `F^×` pointwise.

* `txConj g`, `txConjQuot g`: `c_g` on `T_x(F)` and on `T_x(F)/F^×`, as topological group
  automorphisms; `txConj_scalarsIn`: `c_g` is the identity on the scalars, so `d_c a` is
  preserved trivially;
* `map_txConjQuot_txQuotMeasure`: for `x` semisimple, `c_g` preserves `txQuotMeasure`, the
  quotient of `dt = Measure.haar` by `d_c a` (`d_c a` as in Beuzart-Plessis, Astérisque 418, §1.6,
  p. 30); the statement holds for every Haar measure on `T_x(F)/F^×`
  (`mulEquivHaarChar_txConjQuot`);
* `integral_txConjQuot`: integrals over `T_x(F)/F^×` are unchanged under `t ↦ g t g⁻¹`.

Proof of the measure statement: `T_x(F)/F^×` has the `exp` chart from `𝔰_x = 𝔱_x ∩ so(W)`
(`lieTxTraceless`), and `Ad(g)` preserves `𝔰_x` (`conj_mem_lieTx_of_mem_pmNormalizer`,
`conj_mem_soSub`) and the trace form on it (`cliffTraceBilin_conj`), which is nondegenerate for `x`
semisimple (`restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate`). So `Ad(g)` preserves
additive Haar measure on `𝔰_x` (Tau Ceti `LinearMap.BilinForm.measurePreserving_isometryGroup`), and
`map_eq_of_expA_conj` concludes. No unimodularity of `T_x(F)/F^×` is used.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-! ## Conjugation on `T_x(F)` and on `T_x(F)/F^×` -/

/-- **Conjugation `c_g(t) = g t g⁻¹` by `g ∈ N^±(x)`** as a topological group automorphism of
`T_x(F)`. -/
def txConj (g : ↥(d.pmNormalizer x)) : ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x) where
  toFun t := ⟨g * t * (g : ↥(GSpin d.QW))⁻¹,
    d.conj_mem_torusOf_of_mem_pmNormalizer g.property t.property⟩
  invFun t := ⟨(g : ↥(GSpin d.QW))⁻¹ * t * (g : ↥(GSpin d.QW)),
    d.conj_mem_torusOf_of_mem_pmNormalizer (inv_mem g.property) t.property⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])
  map_mul' s t := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtypeVal).mul continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtypeVal).mul continuous_const

variable {d}

@[simp] theorem coe_txConj (g : ↥(d.pmNormalizer x)) (t : ↥(d.torusOf x)) :
    ((d.txConj g t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = g * t * (g : ↥(GSpin d.QW))⁻¹ := rfl

/-- **`c_g` is the identity on the scalars `F^×`** (they are central), so it preserves `d_c a`. -/
theorem txConj_scalarsIn (g : ↥(d.pmNormalizer x)) {s : ↥(d.torusOf x)}
    (hs : s ∈ d.scalarsIn (d.torusOf x)) : d.txConj g s = s := by
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hs
  apply Subtype.ext
  rw [coe_txConj, ← hc, (scalarGSpin_commute d.QW c (g : ↥(GSpin d.QW))).eq.symm,
    mul_inv_cancel_right]

/-- `c_g` maps `F^×` onto itself (as the identity). -/
theorem map_txConj_scalarsIn (g : ↥(d.pmNormalizer x)) :
    (d.scalarsIn (d.torusOf x)).map (d.txConj g).toMulEquiv.toMonoidHom =
      d.scalarsIn (d.torusOf x) := by
  ext s
  constructor
  · rintro ⟨s', hs', rfl⟩
    change d.txConj g s' ∈ _
    rwa [txConj_scalarsIn g hs']
  · intro hs
    exact ⟨s, hs, txConj_scalarsIn g hs⟩

variable (d) in
/-- **`c_g` on `T_x(F)/F^×`**: the automorphism induced by `txConj g`
(Tau Ceti `ContinuousMulEquiv.quotientCongr`). -/
def txConjQuot (g : ↥(d.pmNormalizer x)) :
    d.TorusQuot (d.torusOf x) ≃ₜ* d.TorusQuot (d.torusOf x) :=
  (d.txConj g).quotientCongr _ _ (map_txConj_scalarsIn g)

@[simp] theorem txConjQuot_mk (g : ↥(d.pmNormalizer x)) (t : ↥(d.torusOf x)) :
    d.txConjQuot g (t : d.TorusQuot (d.torusOf x)) = (d.txConj g t : d.TorusQuot (d.torusOf x)) :=
  ContinuousMulEquiv.quotientCongr_mk _ _ _ _ t

/-- Conjugation by `g ∈ N^±(x)` maps `𝔰_x` into itself. -/
theorem conj_mem_lieTxTraceless (g : ↥(d.pmNormalizer x)) {X : CliffordAlgebra d.QW}
    (hX : X ∈ d.lieTxTraceless x) :
    (((g : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X *
      ((((g : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) ∈ d.lieTxTraceless x :=
  ⟨conj_mem_lieTx_of_mem_pmNormalizer g.property hX.1, conj_mem_soSub _ hX.2⟩

variable (d) in
/-- **`Ad(g)` on `𝔰_x`** for `g ∈ N^±(x)`, as a linear automorphism. -/
def txAdTraceless (g : ↥(d.pmNormalizer x)) :
    ↥(d.lieTxTraceless x) ≃ₗ[F] ↥(d.lieTxTraceless x) where
  toFun X := ⟨_, conj_mem_lieTxTraceless g X.property⟩
  invFun X := ⟨_, conj_mem_lieTxTraceless g⁻¹ X.property⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp)
  left_inv X := Subtype.ext (by simp [mul_assoc])
  right_inv X := Subtype.ext (by simp [mul_assoc])

@[simp] theorem coe_txAdTraceless (g : ↥(d.pmNormalizer x)) (X : ↥(d.lieTxTraceless x)) :
    ((d.txAdTraceless g X : ↥(d.lieTxTraceless x)) : CliffordAlgebra d.QW) =
      (((g : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X *
        ((((g : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) := rfl

/-! ## The `exp` chart of `T_x(F)/F^×` from `𝔰_x` -/

section Ultrametric

variable [IsUltrametricDist F]

/-- `e^X ∈ T_x` for `X ∈ 𝔱_x` with `e^X ∈ GSpin(W)(F)`: `e^X` commutes with `x`, as `X` does, and
fixes `W'_x`, as `X` kills it. -/
theorem mem_torusOf_of_expA_of_mem_lieTx {X : CliffordAlgebra d.QW} (hX : X ∈ d.lieTx x)
    {g : ↥(GSpin d.QW)}
    (hg : ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X) :
    g ∈ d.torusOf x :=
  d.mem_torusOf_of_expA_of_commute hX.1 hX.2.1 hX.2.2 hg

/-- **`Ad(g)` preserves additive Haar measure on `𝔰_x`** for `x` semisimple and `g ∈ N^±(x)`: it
is an isometry of the trace form (`cliffTraceBilin_conj`), which is nondegenerate on `𝔰_x`
(`restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate`), and isometries of a nondegenerate
form preserve Haar measure (Tau Ceti `LinearMap.BilinForm.measurePreserving_isometryGroup`). -/
theorem measurePreserving_txAdTraceless
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (g : ↥(d.pmNormalizer x)) [TopologicalSpace ↥(d.lieTxTraceless x)]
    [IsModuleTopology F ↥(d.lieTxTraceless x)] [MeasurableSpace ↥(d.lieTxTraceless x)]
    [BorelSpace ↥(d.lieTxTraceless x)] (μ : Measure ↥(d.lieTxTraceless x))
    [μ.IsAddHaarMeasure] : MeasurePreserving (d.txAdTraceless g) μ μ := by
  have hB := restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate (d := d) hss
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  exact LinearMap.BilinForm.measurePreserving_isometryGroup _
    ⟨d.txAdTraceless g, fun X Y => cliffTraceBilin_conj d.QW _ X Y⟩ hB.1 μ

/-! ## `c_g` preserves `dt / d_c a` -/

/-- **Conjugation by `g ∈ N^±(x)` preserves the measure `dt / d_c a` on `T_x(F)/F^×`**
(`txQuotMeasure`, the quotient of `dt = Measure.haar` by `d_c a`, with `d_c a` as in
Beuzart-Plessis, Astérisque 418, §1.6, p. 30), for `x` semisimple.  The `exp`
chart of `T_x(F)/F^×` from `𝔰_x` (`exists_expA_chart`) intertwines `c_g` with `Ad(g)`, which
preserves additive Haar measure on `𝔰_x` (`measurePreserving_txAdTraceless`); then
`map_eq_of_expA_conj`. -/
theorem map_txConjQuot_txQuotMeasure
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (g : ↥(d.pmNormalizer x)) :
    (d.txQuotMeasure x).map (d.txConjQuot g) = d.txQuotMeasure x := by
  set T := d.torusOf x with hT
  let 𝔤 : Submodule F (CliffordAlgebra d.QW) := (d.lieTxTraceless x).toSubmodule
  haveI := submodule_isTopologicalAddGroup 𝔤
  haveI := submodule_isModuleTopology 𝔤
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔤
  letI : MeasurableSpace ↥𝔤 := borel _
  haveI : BorelSpace ↥𝔤 := ⟨rfl⟩
  let j : ↥T →* (CliffordAlgebra d.QW)ˣ := (GSpin d.QW).subtype.comp T.subtype
  have hj : Topology.IsEmbedding
      fun t : ↥T => ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    d.isEmbedding_coe_subgroup_gspin T
  have hZ : ∀ t : ↥T, t ∈ d.scalarsIn T ↔
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        Set.range (algebraMap F (CliffordAlgebra d.QW)) :=
    d.mem_scalarsIn_iff T
  have hscal : ∀ c : F, c ≠ 0 → ∃ t : ↥T,
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        algebraMap F (CliffordAlgebra d.QW) c :=
    fun c hc => ⟨⟨scalarGSpin d.QW (Units.mk0 c hc), d.scalar_mem_torusOf x _⟩, rfl⟩
  have h𝔤 : ∀ t : F, algebraMap F (CliffordAlgebra d.QW) t ∈ 𝔤 → t = 0 :=
    fun t ht => eq_zero_of_algebraMap_mem_soSub ht.2
  have hexp : ∀ᶠ X in 𝓝 (0 : CliffordAlgebra d.QW), X ∈ 𝔤 →
      ∃ t : ↥T, ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X := by
    obtain ⟨U₁, hU₁, h₁⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) d.QW
    filter_upwards [hU₁] with X hX hXT
    obtain ⟨g, hg⟩ := h₁ X hX hXT.1.1
    exact ⟨⟨g, mem_torusOf_of_expA_of_mem_lieTx hXT.1 hg⟩, hg⟩
  have hlog : ∀ᶠ W in 𝓝 (0 : CliffordAlgebra d.QW), ∀ t : ↥T,
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F W →
      ∃ c : F, W - algebraMap F (CliffordAlgebra d.QW) c ∈ 𝔤 := by
    filter_upwards [d.eventually_exists_sub_algebraMap_mem_soSub] with W hW t ht
    obtain ⟨c, hS, hc⟩ := hW t ht
    refine ⟨c, ⟨hS.1, (hc _ ?_).eq.symm, fun w hw => ?_⟩, hS⟩
    · exact congrArg (fun g : GSpin d.QW => ((g : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW)) (Subgroup.mem_centralizer_singleton_iff.1 t.property.1).symm
    · have e2 := ι_adV hS.1 w
      rw [(hc _ (commute_ι_of_specP_eq _ (t.property.2 w hw)).symm).eq, sub_self] at e2
      exact CliffordAlgebra.ι_injective d.QW (by rw [e2, map_zero])
  have hφ : ∀ t t' : ↥T, ((j t' : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      (((g : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        (j t : CliffordAlgebra d.QW) *
        ((((g : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) →
      d.txConjQuot g (t : d.TorusQuot T) = t' := by
    intro t t' h
    rw [txConjQuot_mk]
    congr 1
    apply hj.injective
    change _ = ((j t' : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
    rw [h]
    simp [j, mul_assoc]
  exact map_eq_of_expA_conj j hj (d.scalarsIn T) hZ hscal 𝔤 h𝔤 hexp hlog (d.txQuotMeasure x)
    (d.txConjQuot g) _ hφ (d.txAdTraceless g) (fun _ => rfl)
    (fun μ _ => measurePreserving_txAdTraceless hss g μ)

/-- **Integrals over `T_x(F)/F^×` are unchanged under `t ↦ g t g⁻¹`** for `g ∈ N^±(x)` and `x`
semisimple (`map_txConjQuot_txQuotMeasure`); no integrability hypothesis is needed. -/
theorem integral_txConjQuot
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (g : ↥(d.pmNormalizer x)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : d.TorusQuot (d.torusOf x) → E) :
    ∫ q, f (d.txConjQuot g q) ∂(d.txQuotMeasure x) = ∫ q, f q ∂(d.txQuotMeasure x) :=
  MeasurePreserving.integral_comp'
    (f := (d.txConjQuot g).toHomeomorph.toMeasurableEquiv)
    ⟨(d.txConjQuot g).continuous.measurable, map_txConjQuot_txQuotMeasure hss g⟩ f

/-- **The modulus of `c_g` on `T_x(F)/F^×` is `1`** (Mathlib's `mulEquivHaarChar`), for `x`
semisimple and `g ∈ N^±(x)`. -/
theorem mulEquivHaarChar_txConjQuot
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (g : ↥(d.pmNormalizer x)) : mulEquivHaarChar (d.txConjQuot g) = 1 :=
  mulEquivHaarChar_eq_one_of_map_eq _ (map_txConjQuot_txQuotMeasure hss g)

end Ultrametric

end GGPData

end GSpinGGP
