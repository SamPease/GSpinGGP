/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Haar measure in semidirect coordinates

Let `φ : Q → G` and `ψ : N → G` be continuous homomorphisms of locally compact groups such that
`(q, n) ↦ φ(q) ψ(n)` is a homeomorphism `Q × N ≃ G` and `φ(Q)` normalizes `ψ(N)`.  Then the image
of `dq dn` is a Haar measure of `G` (`isHaarMeasure_map_prod_of_normalizes`; Bourbaki,
*Intégration* VII §2 no. 9, Prop. 14, with left Haar measures and the normal factor on the right,
so that no modulus occurs).  In particular integrals over `G` are iterated integrals over `Q` and
`N` (`exists_lintegral_eq_lintegral_prod`).

Both results are for general locally compact groups.
-/

noncomputable section

open MeasureTheory Measure
open scoped ENNReal

namespace GSpinGGP

variable {Q N G : Type*} [Group Q] [Group N] [Group G]
  [TopologicalSpace Q] [TopologicalSpace N] [TopologicalSpace G]
  [IsTopologicalGroup Q] [IsTopologicalGroup N] [IsTopologicalGroup G]
  [LocallyCompactSpace Q] [LocallyCompactSpace N]
  [SecondCountableTopology Q] [SecondCountableTopology N]
  [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace G] [BorelSpace G]

/-- **Haar measure in semidirect coordinates**: if `(q, n) ↦ φ(q) ψ(n)` is a homeomorphism
`e : Q × N ≃ₜ G` and `φ(Q)` normalizes `ψ(N)`, the image of `dq dn` under `e` is a Haar measure. -/
theorem isHaarMeasure_map_prod_of_normalizes (φ : Q →* G) (ψ : N →* G) (hφ : Continuous φ)
    (e : Q × N ≃ₜ G) (he : ∀ q n, e (q, n) = φ q * ψ n)
    (hnorm : ∀ q n, ∃ n', ψ n * φ q = φ q * ψ n') :
    (((haar : Measure Q).prod (haar : Measure N)).map e).IsHaarMeasure := by
  set μ := ((haar : Measure Q).prod (haar : Measure N)).map e with hμ
  have hinv : ∀ (g : G) (T : Q × N → Q × N),
      MeasurePreserving T ((haar : Measure Q).prod haar) ((haar : Measure Q).prod haar) →
      (∀ x, g * e x = e (T x)) → μ.map (g * ·) = μ := by
    intro g T hT h
    rw [hμ, map_map (measurable_const_mul g) e.measurable, show (g * ·) ∘ e = e ∘ T from funext h,
      ← map_map e.measurable hT.measurable, hT.map_eq]
  have hleft : ∀ q₀ : Q, μ.map (φ q₀ * ·) = μ := fun q₀ =>
    hinv _ (Prod.map (q₀ * ·) id) ((measurePreserving_mul_left _ q₀).prod (.id _))
      fun ⟨q, n⟩ => by simp [he, mul_assoc]
  have hright : ∀ n₀ : N, μ.map (ψ n₀ * ·) = μ := by
    intro n₀
    -- `c q` is the element of `N` with `ψ n₀ φ q = φ q ψ (c q)`
    let c : Q → N := fun q => (e.symm (ψ n₀ * φ q)).2
    have hc : ∀ q, ψ n₀ * φ q = φ q * ψ (c q) := fun q => by
      obtain ⟨n', hn'⟩ := hnorm q n₀
      have : c q = n' := by
        change (e.symm (ψ n₀ * φ q)).2 = n'
        rw [hn', ← he, e.symm_apply_apply]
      rw [this, hn']
    have hcc : Continuous c :=
      continuous_snd.comp (e.symm.continuous.comp (continuous_const.mul hφ))
    refine hinv _ (fun x => (x.1, c x.1 * x.2)) ?_ fun ⟨q, n⟩ => ?_
    · exact (MeasurePreserving.id _).skew_product (g := fun q n => c q * n)
        ((hcc.comp continuous_fst).mul continuous_snd).measurable
        (.of_forall fun q => (measurePreserving_mul_left _ (c q)).map_eq)
    · rw [he, he, ← mul_assoc, hc, map_mul, mul_assoc]
  have : μ.IsMulLeftInvariant := ⟨fun g => by
    obtain ⟨⟨q, n⟩, rfl⟩ := e.surjective g
    rw [he, show (φ q * ψ n * ·) = (φ q * ·) ∘ (ψ n * ·) from funext fun x => mul_assoc _ _ _,
      ← map_map (measurable_const_mul _) (measurable_const_mul _), hright, hleft]⟩
  exact
    { toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map _ e
      toIsMulLeftInvariant := this
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }

/-- **Integration in semidirect coordinates**: `∫_G f dg = c ∫_Q ∫_N f(φ(q) ψ(n)) dn dq` with one
`c ∈ (0, ∞)` for all measurable `f ≥ 0`. -/
theorem exists_lintegral_eq_lintegral_prod [LocallyCompactSpace G] [SecondCountableTopology G]
    (φ : Q →* G) (ψ : N →* G) (hφ : Continuous φ)
    (e : Q × N ≃ₜ G) (he : ∀ q n, e (q, n) = φ q * ψ n)
    (hnorm : ∀ q n, ∃ n', ψ n * φ q = φ q * ψ n') :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂(haar : Measure G) = c * ∫⁻ q, ∫⁻ n, f (φ q * ψ n) ∂haar ∂haar := by
  have hH := isHaarMeasure_map_prod_of_normalizes φ ψ hφ e he hnorm
  set μ := ((haar : Measure Q).prod (haar : Measure N)).map e with hμ
  refine ⟨haarScalarFactor (haar : Measure G) μ, ?_, ENNReal.coe_ne_top, fun f hf => ?_⟩
  · exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure (haar : Measure G) μ).ne'
  · have key : ∫⁻ g, f g ∂μ = ∫⁻ q, ∫⁻ n, f (φ q * ψ n) ∂haar ∂haar := by
      rw [hμ, lintegral_map hf e.measurable,
        lintegral_prod (fun x => f (e x)) (hf.comp e.measurable).aemeasurable]
      simp_rw [he]
    conv_lhs => rw [isMulLeftInvariant_eq_smul (haar : Measure G) μ]
    rw [lintegral_smul_measure, key]
    rfl

end GSpinGGP
