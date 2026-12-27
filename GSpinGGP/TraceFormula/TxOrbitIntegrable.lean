/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SemisimpleOrbitProper
import GSpinGGP.TraceFormula.DiagNbhdProduct
import GSpinGGP.TraceFormula.TxEllRegular
import GSpinGGP.TraceFormula.TxExpChart

/-!
# Convergence of the orbital integrals on `T_x` at elliptic regular points

Let `x ∈ GSpin(W)(F)` and `T_x = torusOf x`.  At `t ∈ txEllRegSet x` the centralizer of `t` in
`T_x(F)` is compact modulo `F^×`, so `θ_f(t) = ∫_{T_x(F)/F^×} f(y⁻¹ t y) dy` (`txThetaEll`) is an
orbital integral (Beuzart-Plessis, Astérisque 418, §1.8, p. 33).  This file proves that it
converges.

* `exists_isCompact_tx_conj_mem`: for `t ∈ T_x(F)` semisimple the orbit map of `t` in `T_x(F)` is
  proper (`exists_isCompact_conj_mem_of_isSS` for the subgroup `T_x(F) ⊆ C(W)^×`).
* `exists_isCompact_torusQuot_conj_mem`: for `t ∈ txEllRegSet x` and `K` compact, the classes
  modulo `F^×` of the `y` with `y⁻¹ t y ∈ K` lie in a compact set.
* `exists_isCompact_of_txNormAbs_eq`: the elements of `F^× K` with a given value of `‖N‖` lie in a
  compact set.
* `integrable_txOrbitFn`: `y ↦ f(y⁻¹ t y)` is integrable on `T_x(F)/F^×` for `f` continuous and
  compactly supported modulo `F^×`, and `t ∈ txEllRegSet x`.

Proved here for non-archimedean `F` (the exponential chart, `‖N‖`); the real counterparts are the
same statements, as recorded on each.
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-! ## The orbit function on `T_x(F)/F^×` -/

/-- `y ↦ f(y⁻¹ t y)` is continuous in `(t, y) ∈ T_x(F) × T_x(F)/F^×` for `f` continuous. -/
theorem continuous_uncurry_txOrbitFn {f : ↥(d.torusOf x) → ℂ} (hf : Continuous f) :
    Continuous fun p : ↥(d.torusOf x) × d.TorusQuot (d.torusOf x) => d.txOrbitFn x f p.1 p.2 := by
  have hq : IsOpenQuotientMap (Prod.map id QuotientGroup.mk :
      ↥(d.torusOf x) × ↥(d.torusOf x) → ↥(d.torusOf x) × d.TorusQuot (d.torusOf x)) :=
    IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
  refine hq.isQuotientMap.continuous_iff.2 ?_
  change Continuous fun p : ↥(d.torusOf x) × ↥(d.torusOf x) => f (p.2⁻¹ * p.1 * p.2)
  exact hf.comp (by fun_prop)

theorem continuous_txOrbitFn {f : ↥(d.torusOf x) → ℂ} (hf : Continuous f) (t : ↥(d.torusOf x)) :
    Continuous (d.txOrbitFn x f t) :=
  (continuous_uncurry_txOrbitFn hf).comp (Continuous.prodMk_right t)

/-! ## Properness of the orbit maps -/

variable [IsUltrametricDist F]

/-- **The orbit map of a semisimple `t ∈ T_x(F)` in `T_x(F)` is proper**: for `K ⊆ T_x(F)` compact,
the `g ∈ T_x(F)` with `g⁻¹ t g ∈ K` lie in `Z_{T_x}(t) K'` for a compact `K'`.

Proved for non-archimedean `F` (the exponential chart); the real counterpart is the same
statement. -/
theorem exists_isCompact_tx_conj_mem {t : ↥(d.torusOf x)}
    (ht : IsSS F (d.txU t : CliffordAlgebra d.QW)) {K : Set ↥(d.torusOf x)} (hK : IsCompact K) :
    ∃ K' : Set ↥(d.torusOf x), IsCompact K' ∧ ∀ g : ↥(d.torusOf x), g⁻¹ * t * g ∈ K →
      ∃ c : ↥(d.torusOf x), Commute c t ∧ ∃ k ∈ K', g = c * k := by
  let e := d.txAmbEquiv x
  let h : ↥(d.torusOf x) ≃ₜ ↥(d.txAmb x) :=
    e.toEquiv.toHomeomorphOfIsInducing isInducing_txAmbEquiv
  have : LocallyCompactSpace ↥(d.txAmb x) := h.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K', hK', hsub⟩ := exists_isCompact_conj_mem_of_isSS (F := F) (H := d.txAmb x)
    (𝔥 := d.lieTx x) d.eventually_expA_mem_txAmb d.eventually_mem_lieTx_of_expA_mem
    (by rintro _ ⟨g, hg, rfl⟩ X hX; exact conj_mem_lieTx ⟨g, hg⟩ hX)
    (x := e t) ht (hK.image h.continuous)
  refine ⟨h.symm '' K', hK'.image h.symm.continuous, fun g hg => ?_⟩
  obtain ⟨c, hc, k, hk, hgk⟩ := hsub (e g) ⟨_, hg, by simp [h, e]⟩
  refine ⟨e.symm c, ?_, e.symm k, ⟨k, hk, rfl⟩, e.injective (by simpa using hgk)⟩
  have := (show Commute c (e t) from Subgroup.mem_centralizer_singleton_iff.1 hc).map e.symm
  simpa using this

/-- For `t` elliptic regular in `T_x(F)` and `K ⊆ T_x(F)` compact, the classes modulo `F^×` of the
`y ∈ T_x(F)` with `y⁻¹ t y ∈ K` lie in a compact subset of `T_x(F)/F^×`.

Proved for non-archimedean `F` (`exists_isCompact_tx_conj_mem`); the real counterpart is the same
statement. -/
theorem exists_isCompact_torusQuot_conj_mem {t : ↥(d.torusOf x)} (ht : t ∈ d.txEllRegSet x)
    {K : Set ↥(d.torusOf x)} (hK : IsCompact K) :
    ∃ L : Set (d.TorusQuot (d.torusOf x)), IsCompact L ∧
      ∀ y : ↥(d.torusOf x), y⁻¹ * t * y ∈ K → QuotientGroup.mk y ∈ L := by
  obtain ⟨K', hK', hsub⟩ := exists_isCompact_tx_conj_mem ht.1.1 hK
  obtain ⟨C, hC, hcent⟩ := exists_isCompact_of_mem_txEllRegSet ht
  refine ⟨QuotientGroup.mk '' (C * K'), (hC.mul hK').image QuotientGroup.continuous_mk,
    fun y hy => ?_⟩
  obtain ⟨c, hc, k, hk, rfl⟩ := hsub y hy
  obtain ⟨k₀, hk₀, a, ha⟩ := hcent c hc
  have hca : c = k₀ * d.txScalar x a := Subtype.ext ha
  refine ⟨k₀ * k, Set.mul_mem_mul hk₀ hk, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨a, ?_⟩)⟩
  rw [hca, mul_assoc k₀, (d.txScalar_commute a k).eq, ← mul_assoc k₀, inv_mul_cancel_left]
  rfl

/-! ## Sets of bounded norm modulo the scalars -/

/-- For `K ⊆ T_x(F)` compact and `r > 0`, the `c ∈ F^×` with `‖N(c k)‖ = r` for some `k ∈ K` lie in
a compact subset of `F^×`: `‖N(c k)‖ = ‖c‖ⁿ ‖N(k)‖`, and `‖N‖` is bounded above and below on `K`.

Proved for non-archimedean `F` (`txNormAbs`); the real counterpart is the same
statement. -/
theorem exists_isCompact_scalars_of_txNormAbs_eq {K : Set ↥(d.torusOf x)} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ A : Set Fˣ, IsCompact A ∧
      ∀ (c : Fˣ), ∀ k ∈ K, txNormAbs (d.txScalar x c * k) = r → c ∈ A := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, fun _ _ h => h.elim⟩
  obtain ⟨a, -, ha⟩ := hK.exists_isMinOn hne (continuous_txNormAbs (d := d)).continuousOn
  obtain ⟨b, -, hb⟩ := hK.exists_isMaxOn hne (continuous_txNormAbs (d := d)).continuousOn
  refine ⟨_, isCompact_units_norm_pow
    (Nat.one_le_iff_ne_zero.mpr (finrank_cliffordAlgebra_ne_zero d.QW))
    (r / txNormAbs a) (txNormAbs b / r), fun c k hk h => ?_⟩
  rw [(d.txScalar_commute c k).eq, txNormAbs_mul_txScalar] at h
  have hc : 0 ≤ ‖(c : F)‖ ^ Module.finrank F (CliffordAlgebra d.QW) := by positivity
  constructor
  · rw [le_div_iff₀ (txNormAbs_pos a), ← h, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha hk) hc
  · rw [div_mul_eq_mul_div, le_div_iff₀ hr, one_mul, ← h]
    exact mul_le_mul_of_nonneg_right (hb hk) hc

/-- For `K ⊆ T_x(F)` compact and `r > 0`, the elements of `F^× K` with `‖N‖ = r` lie in a compact
subset of `T_x(F)`.

Proved for non-archimedean `F` (`txNormAbs`); the real counterpart is the same
statement. -/
theorem exists_isCompact_of_txNormAbs_eq {K : Set ↥(d.torusOf x)} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ K' : Set ↥(d.torusOf x), IsCompact K' ∧
      ∀ t ∈ ((d.txScalar x).range : Set ↥(d.torusOf x)) * K, txNormAbs t = r → t ∈ K' := by
  obtain ⟨A, hA, hAK⟩ := exists_isCompact_scalars_of_txNormAbs_eq hK hr
  refine ⟨d.txScalar x '' A * K,
    (hA.image ((continuous_scalarGSpin d.QW).subtype_mk _)).mul hK, ?_⟩
  rintro _ ⟨_, ⟨c, rfl⟩, k, hk, rfl⟩ h
  exact Set.mul_mem_mul ⟨c, hAK c k hk h, rfl⟩ hk

/-! ## Convergence -/

/-- For `f` compactly supported modulo `F^×` and `t` elliptic regular, `y ↦ f(y⁻¹ t y)` has compact
support on `T_x(F)/F^×`.

Proved for non-archimedean `F` (the two preceding results); the real counterpart is the same
statement. -/
theorem hasCompactSupport_txOrbitFn {f : ↥(d.torusOf x) → ℂ}
    (hfc : d.HasCompactSupportModTxScalars x f) {t : ↥(d.torusOf x)} (ht : t ∈ d.txEllRegSet x) :
    HasCompactSupport (d.txOrbitFn x f t) := by
  obtain ⟨K, hK, hfK⟩ := hfc
  obtain ⟨K', hK', hsub⟩ := exists_isCompact_of_txNormAbs_eq hK (txNormAbs_pos t)
  obtain ⟨L, hL, hLy⟩ := exists_isCompact_torusQuot_conj_mem ht hK'
  refine HasCompactSupport.intro hL fun q hq => ?_
  induction q using QuotientGroup.induction_on with | H y => ?_
  by_contra hne
  refine hq (hLy y (hsub _ (hfK hne) ?_))
  simpa using txNormAbs_conj y⁻¹ t

/-- **The orbital integral `θ_f(t)` on `T_x(F)` converges at elliptic regular `t`**, for `f`
continuous and compactly supported modulo `F^×`: `y ↦ f(y⁻¹ t y)` is continuous with compact support on
`T_x(F)/F^×`.

Proved for non-archimedean `F`; the real counterpart is the same statement, and it extends to
Schwartz functions modulo `F^×`. -/
theorem integrable_txOrbitFn {f : ↥(d.torusOf x) → ℂ} (hf : Continuous f)
    (hfc : d.HasCompactSupportModTxScalars x f) {t : ↥(d.torusOf x)} (ht : t ∈ d.txEllRegSet x) :
    Integrable (d.txOrbitFn x f t) (d.txQuotMeasure x) :=
  (continuous_txOrbitFn hf t).integrable_of_hasCompactSupport (hasCompactSupport_txOrbitFn hfc ht)

end GGPData

end GSpinGGP
