/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# A quotient of a product by a product subgroup

If `f : A × B → C` is a homomorphism of topological groups that is an open quotient map with kernel
`N × M`, it induces an isomorphism of topological groups `A/N × B/M ≃ C`
(`prodQuotientEquivOfKer`). For groups with Haar measures, any left invariant measure on `C` finite
on compact sets is then a multiple of the image of the product measure
(`exists_eq_smul_map_prod`), which gives iterated integrals over `C`.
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

/-- **Haar measure through a product decomposition**: for an isomorphism of topological groups
`e : P × Q ≃ C`, with Haar measures `μ`, `ν` on `P`, `Q`, a Haar measure `ρ` on `C` is a positive
multiple of the image of `μ ⊗ ν`. -/
theorem exists_eq_smul_map_prod {P Q : Type*} [Group P] [Group Q]
    [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [SecondCountableTopology Q]
    [MeasurableSpace Q] [BorelSpace Q]
    [IsTopologicalGroup C] [MeasurableSpace C] [BorelSpace C] (e : P × Q ≃ₜ* C)
    (μ : Measure P) [μ.IsHaarMeasure] (ν : Measure Q) [ν.IsHaarMeasure]
    (ρ : Measure C) [ρ.IsHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ ρ = c • (μ.prod ν).map e := by
  have : LocallyCompactSpace C := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology C := e.symm.toHomeomorph.secondCountableTopology
  exact ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure ρ ((μ.prod ν).map e),
    Measure.isMulLeftInvariant_eq_smul _ _⟩

/-- **Integration through a product decomposition** `e : P × Q ≃ C`: there is `c > 0` such that for
every integrable `φ` on `C`, almost every `p ↦ φ(e(p, q))` is integrable, its integral is an
integrable function of `q`, and `∫ φ = c ∫_q ∫_p φ(e(p, q))`. -/
theorem exists_integral_eq_of_prod {P Q : Type*} [Group P] [Group Q]
    [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [SecondCountableTopology Q]
    [MeasurableSpace Q] [BorelSpace Q]
    [IsTopologicalGroup C] [MeasurableSpace C] [BorelSpace C] (e : P × Q ≃ₜ* C)
    (μ : Measure P) [μ.IsHaarMeasure] (ν : Measure Q) [ν.IsHaarMeasure]
    (ρ : Measure C) [ρ.IsHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : C → E, Integrable φ ρ →
      (∀ᵐ q ∂ν, Integrable (fun p => φ (e (p, q))) μ) ∧
      Integrable (fun q => ∫ p, φ (e (p, q)) ∂μ) ν ∧
      ∫ x, φ x ∂ρ = c • ∫ q, ∫ p, φ (e (p, q)) ∂μ ∂ν := by
  obtain ⟨c, hc, hρ⟩ := exists_eq_smul_map_prod e μ ν ρ
  refine ⟨c, hc, fun φ hφ => ?_⟩
  let e' := e.toHomeomorph.toMeasurableEquiv
  have hρ' : ρ = (c : ENNReal) • (μ.prod ν).map e' := hρ
  have hi : Integrable (fun p => φ (e p)) (μ.prod ν) := by
    rw [hρ', integrable_smul_measure (by simpa using hc.ne') ENNReal.coe_ne_top] at hφ
    exact (integrable_map_equiv e' φ).1 hφ
  refine ⟨hi.prod_left_ae, hi.integral_prod_right, ?_⟩
  rw [hρ', integral_smul_measure, integral_map_equiv]
  exact congrArg _ (integral_prod_symm _ hi)

end GSpinGGP
