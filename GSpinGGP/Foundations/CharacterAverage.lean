/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Averaging an oscillatory integral over dilations of the phase

Let `ψ` be an additive character of a normed field `F`, `l : X → F` a function on a measure space
and `g : X → ℂ`.  If the dilations `l ↦ (1 + s) l`, `s` in a ball `M` of `F` around `0`, are
realized by measure-preserving transformations of `X` fixing `g`, then in `∫ g ψ(l)` the phase
`ψ(l)` may be replaced by its average `⨍_{s ∈ M} ψ((1 + s) l) ds`
(`setIntegral_mul_average_addChar`).  Over an ultrametric field this average vanishes for `|l|`
large (`average_addChar_one_add_mul_eq_zero`).  This is the regularization of the integral of a
non-degenerate character of a unipotent group (Waldspurger, *Une formule intégrale reliée à la
conjecture locale de Gross-Prasad, 2e partie*, §5.1; Beuzart-Plessis, Astérisque 418,
Prop. 7.1.1).

`map_haar_eq_self_of_image_eq`: an automorphism of a locally compact group mapping some compact
set with nonempty interior onto itself preserves Haar measure.
-/

open MeasureTheory Set Topology
open scoped Pointwise

namespace MeasureTheory

/-- An automorphism of a locally compact group which maps a compact set with nonempty interior
onto itself preserves every Haar measure. -/
theorem map_haar_eq_self_of_image_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (φ : G ≃ₜ* G) {C : Set G}
    (hC : IsCompact C) (hCi : (interior C).Nonempty) (hφ : φ '' C = C) : μ.map φ = μ := by
  have : (μ.map φ).IsHaarMeasure := φ.isHaarMeasure_map μ
  refine Measure.isMulLeftInvariant_eq_of_apply_eq _ _
    (Measure.measure_pos_of_nonempty_interior μ hCi).ne' hC.measure_lt_top.ne ?_
  have h : φ ⁻¹' C = C := by
    conv_lhs => rw [← hφ]
    exact φ.injective.preimage_image C
  have hm := φ.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) C
  change μ.map φ C = μ (φ ⁻¹' C) at hm
  rw [hm, h]

section Average

variable {F : Type*} [NormedField F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
/-- Absolute convergence of the double integral `∫_E ∫_M g(x) ψ((1 + s) l(x))`. -/
private theorem integrable_mul_addChar_prod {ψ : AddChar F Circle} (hψ : Continuous ψ)
    {ν : Measure F} [SFinite ν] {M : Set F} (hMt : ν M ≠ ⊤) {E : Set X} {l : X → F}
    (hl : Measurable l) {g : X → ℂ} (hg : IntegrableOn g E μ) :
    Integrable (fun p : X × F => g p.1 * (ψ ((1 + p.2) * l p.1) : ℂ))
      ((μ.restrict E).prod (ν.restrict M)) := by
  have : IsFiniteMeasure (ν.restrict M) := ⟨by simpa using hMt.lt_top⟩
  have hphase : Measurable fun p : X × F => (ψ ((1 + p.2) * l p.1) : ℂ) :=
    (continuous_subtypeVal.comp hψ).measurable.comp
      ((measurable_const.add measurable_snd).mul (hl.comp measurable_fst))
  exact (hg.comp_fst (ν.restrict M)).mul_bdd (c := 1) hphase.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (Circle.norm_coe _).le)

omit [SFinite μ] in
/-- `g · ⨍_{s ∈ M} ψ((1 + s) l)` is integrable where `g` is. -/
theorem integrableOn_mul_average_addChar {ψ : AddChar F Circle} (hψ : Continuous ψ)
    {ν : Measure F} [SFinite ν] {M : Set F} (hMt : ν M ≠ ⊤) {E : Set X} {l : X → F}
    (hl : Measurable l) {g : X → ℂ} (hg : IntegrableOn g E μ) :
    IntegrableOn (fun x => g x * (⨍ s in M, (ψ ((1 + s) * l x) : ℂ) ∂ν)) E μ := by
  refine (((integrable_mul_addChar_prod hψ hMt hl hg).integral_prod_left).smul
    (ν.real M)⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, setAverage_eq, mul_smul_comm, integral_const_mul]

/-- **Averaging the phase.**  Let `M ⊆ F` have finite nonzero measure, and suppose that for each
`s ∈ M` there is a measure-preserving transformation `T` of `X` that preserves `E` and `g` and
satisfies `l ∘ T = (1 + s) l`.  Then in `∫_E g ψ(l)` the phase can be replaced by its average
`⨍_{s ∈ M} ψ((1 + s) l)`. -/
theorem setIntegral_mul_average_addChar {ψ : AddChar F Circle} (hψ : Continuous ψ)
    {ν : Measure F} [SFinite ν] {M : Set F} (hM : MeasurableSet M) (hM0 : ν M ≠ 0) (hMt : ν M ≠ ⊤)
    {E : Set X} {l : X → F} (hl : Measurable l) {g : X → ℂ} (hg : IntegrableOn g E μ)
    (hT : ∀ s ∈ M, ∃ T : X ≃ᵐ X, MeasurePreserving T μ μ ∧ T ⁻¹' E = E ∧ (∀ x, g (T x) = g x) ∧
      ∀ x, l (T x) = (1 + s) * l x) :
    ∫ x in E, g x * (⨍ s in M, (ψ ((1 + s) * l x) : ℂ) ∂ν) ∂μ =
      ∫ x in E, g x * (ψ (l x) : ℂ) ∂μ := by
  -- the integral with phase `(1 + s) l` does not depend on `s ∈ M`
  have hs : ∀ s ∈ M, ∫ x in E, g x * (ψ ((1 + s) * l x) : ℂ) ∂μ =
      ∫ x in E, g x * (ψ (l x) : ℂ) ∂μ := by
    intro s hs
    obtain ⟨T, hTμ, hTE, hTg, hTl⟩ := hT s hs
    rw [← hTμ.setIntegral_preimage_emb T.measurableEmbedding (fun x => g x * (ψ (l x) : ℂ)) E, hTE]
    simp only [hTg, hTl]
  have hswap := integral_integral_swap (f := fun x s => g x * (ψ ((1 + s) * l x) : ℂ))
    (integrable_mul_addChar_prod hψ hMt hl hg)
  rw [setIntegral_congr_fun hM hs, setIntegral_const] at hswap
  have hr : ν.real M ≠ 0 := (ENNReal.toReal_pos hM0 hMt).ne'
  simp only [setAverage_eq, mul_smul_comm, ← integral_const_mul]
  rw [integral_smul, hswap, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- For a nontrivial `ψ`, the average of `s ↦ ψ((1 + s) x)` over the ball `|s| ≤ ρ` of an
ultrametric field vanishes for `|x|` large. -/
theorem average_addChar_one_add_mul_eq_zero {F : Type*} [NormedField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle} (hψ : ψ ≠ 1) (ν : Measure F)
    [ν.IsAddRightInvariant] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : F, c < ‖x‖ →
      ⨍ s in Metric.closedBall (0 : F) ρ, (ψ ((1 + s) * x) : ℂ) ∂ν = 0 := by
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
  refine ⟨‖t‖ / ρ, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := (by positivity : 0 ≤ ‖t‖ / ρ).trans_lt hx
  have h0 := (ψ.compAddMonoidHom (AddMonoidHom.mulRight x)).setIntegral_vadd_addSubgroup_eq_zero ν
    (IsUltrametricDist.closedBall_openAddSubgroup F hρ).toAddSubgroup 0 (v := t / x)
    (by
      change t / x ∈ Metric.closedBall (0 : F) ρ
      rw [mem_closedBall_zero_iff, norm_div, div_le_iff₀ hx0]
      rw [div_lt_iff₀ hρ] at hx
      linarith)
    (by
      change ψ (t / x * x) ≠ 1
      rwa [div_mul_cancel₀ _ (norm_pos_iff.1 hx0)])
  rw [zero_vadd] at h0
  change ∫ s in Metric.closedBall (0 : F) ρ, (ψ (s * x) : ℂ) ∂ν = 0 at h0
  simp only [setAverage_eq, add_mul, one_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [integral_const_mul, h0, mul_zero, smul_zero]

end Average

end MeasureTheory
