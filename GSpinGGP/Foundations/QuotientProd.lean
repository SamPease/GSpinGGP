/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilMeasureSES
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# A quotient of a product by a product subgroup

If `f : A × B → C` is a homomorphism of topological groups that is an open quotient map with kernel
`N × M`, it induces an isomorphism of topological groups `A/N × B/M ≃ C`
(`prodQuotientEquivOfKer`); similarly for three factors (`prodProdQuotientEquivOfKer`).

For an isomorphism `e : P × Q ≃ C`, integrals over `C` against the image of a product measure
`μ ⊗ ν` are iterated integrals (`integral_map_prod`).  Any Haar measure on `C` is a multiple of the
image of a product of Haar measures, and the formula holds for it with that multiple, a Haar scalar
factor, in front (`integral_eq_haarScalarFactor_smul_of_prod`).
-/

open MeasureTheory Topology

noncomputable section

namespace GSpinGGP

variable {A B C : Type*} [Group A] [Group B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {N : Subgroup A} {M : Subgroup B} [N.Normal] [M.Normal]

/-- The isomorphism of topological groups `A/N × B/M ≃ C` induced by a homomorphism
`f : A × B → C` that is an open quotient map with kernel `N × M`. -/
def prodQuotientEquivOfKer [ContinuousMul A] [ContinuousMul B] (f : A × B →* C)
    (hf : IsOpenQuotientMap f) (hker : f.ker = N.prod M) : (A ⧸ N) × (B ⧸ M) ≃ₜ* C :=
  let e : (A ⧸ N) × (B ⧸ M) ≃* C := (QuotientGroup.prodMulEquiv N M).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf.surjective))
  have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk (s := N)) (QuotientGroup.mk (s := M))) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  have he : e ∘ Prod.map QuotientGroup.mk QuotientGroup.mk = f := rfl
  { e with
    continuous_toFun := hq.continuous_comp_iff.1 (he ▸ hf.continuous)
    continuous_invFun :=
      e.toEquiv.continuous_symm_iff.2 (hq.isOpenMap_iff.2 (he ▸ hf.isOpenMap)) }

@[simp] theorem prodQuotientEquivOfKer_mk [ContinuousMul A] [ContinuousMul B] (f : A × B →* C)
    (hf : IsOpenQuotientMap f) (hker : f.ker = N.prod M) (a : A) (b : B) :
    prodQuotientEquivOfKer f hf hker (QuotientGroup.mk a, QuotientGroup.mk b) = f (a, b) := rfl

/-- `prodQuotientEquivOfKer` for three factors: the isomorphism of topological groups
`A/N × (B/M × B'/M') ≃ C` induced by a homomorphism `f : A × (B × B') → C` that is an open quotient
map with kernel `N × (M × M')`. -/
def prodProdQuotientEquivOfKer {B' : Type*} [Group B'] [TopologicalSpace B'] {M' : Subgroup B'}
    [M'.Normal] [ContinuousMul A] [ContinuousMul B] [ContinuousMul B'] (f : A × (B × B') →* C)
    (hf : IsOpenQuotientMap f) (hker : f.ker = N.prod (M.prod M')) :
    (A ⧸ N) × ((B ⧸ M) × (B' ⧸ M')) ≃ₜ* C :=
  ((ContinuousMulEquiv.refl (A ⧸ N)).prodCongr
    (prodQuotientEquivOfKer (QuotientGroup.mk' (M.prod M')) QuotientGroup.isOpenQuotientMap_mk
      (QuotientGroup.ker_mk' _))).trans (prodQuotientEquivOfKer f hf hker)

@[simp] theorem prodProdQuotientEquivOfKer_mk {B' : Type*} [Group B'] [TopologicalSpace B']
    {M' : Subgroup B'} [M'.Normal] [ContinuousMul A] [ContinuousMul B] [ContinuousMul B']
    (f : A × (B × B') →* C) (hf : IsOpenQuotientMap f) (hker : f.ker = N.prod (M.prod M'))
    (a : A) (b : B) (b' : B') :
    prodProdQuotientEquivOfKer f hf hker
      (QuotientGroup.mk a, (QuotientGroup.mk b, QuotientGroup.mk b')) = f (a, (b, b')) := rfl

/-- **Integration against the image of a product measure** under a homeomorphism `e : P × Q ≃ C`:
for `φ` integrable, almost every `p ↦ φ(e(p, q))` is integrable, its integral is an integrable
function of `q`, and `∫ φ d(e_*(μ ⊗ ν)) = ∫_q ∫_p φ(e(p, q)) dμ dν`. -/
theorem integral_map_prod {P Q C : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (e : P × Q ≃ₜ C) (μ : Measure P) [SFinite μ] (ν : Measure Q) [SFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : C → E} (hφ : Integrable φ ((μ.prod ν).map e)) :
    (∀ᵐ q ∂ν, Integrable (fun p => φ (e (p, q))) μ) ∧
      Integrable (fun q => ∫ p, φ (e (p, q)) ∂μ) ν ∧
      ∫ x, φ x ∂((μ.prod ν).map e) = ∫ q, ∫ p, φ (e (p, q)) ∂μ ∂ν := by
  let e' := e.toMeasurableEquiv
  have hi : Integrable (fun p => φ (e p)) (μ.prod ν) := (integrable_map_equiv e' φ).1 hφ
  exact ⟨hi.prod_left_ae, hi.integral_prod_right,
    (integral_map_equiv e' φ).trans (integral_prod_symm _ hi)⟩

/-- **Integration through a product decomposition**: for an isomorphism of topological groups
`e : P × Q ≃ C`, Haar measures `μ`, `ν`, `ρ` on `P`, `Q`, `C`, and `φ` integrable on `C`, almost
every `p ↦ φ(e(p, q))` is integrable, its integral is an integrable function of `q`, and
`∫ φ dρ = c ∫_q ∫_p φ(e(p, q)) dμ dν`, where `c` is the Haar scalar factor of `ρ` with respect to
the image of `μ ⊗ ν`. -/
theorem integral_eq_haarScalarFactor_smul_of_prod {P Q : Type*} [Group P] [Group Q]
    [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [SecondCountableTopology Q]
    [MeasurableSpace Q] [BorelSpace Q]
    [IsTopologicalGroup C] [MeasurableSpace C] [BorelSpace C] (e : P × Q ≃ₜ* C)
    (μ : Measure P) [μ.IsHaarMeasure] (ν : Measure Q) [ν.IsHaarMeasure]
    (ρ : Measure C) [ρ.IsHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : C → E} (hφ : Integrable φ ρ) :
    (∀ᵐ q ∂ν, Integrable (fun p => φ (e (p, q))) μ) ∧
      Integrable (fun q => ∫ p, φ (e (p, q)) ∂μ) ν ∧
      ∫ x, φ x ∂ρ = (Measure.haarScalarFactor ρ ((μ.prod ν).map e) : ℝ) •
        ∫ q, ∫ p, φ (e (p, q)) ∂μ ∂ν := by
  have : LocallyCompactSpace C := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology C := e.symm.toHomeomorph.secondCountableTopology
  set c := Measure.haarScalarFactor ρ ((μ.prod ν).map e)
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure ρ ((μ.prod ν).map e)
  have hρ : ρ = (c : ENNReal) • (μ.prod ν).map e := Measure.isMulLeftInvariant_eq_smul _ _
  rw [hρ, integrable_smul_measure (by simpa using hc.ne') ENNReal.coe_ne_top] at hφ
  obtain ⟨h1, h2, h3⟩ := integral_map_prod e.toHomeomorph μ ν hφ
  refine ⟨h1, h2, ?_⟩
  rw [hρ, integral_smul_measure]
  exact congrArg ((c : ℝ) • ·) h3

end GSpinGGP
