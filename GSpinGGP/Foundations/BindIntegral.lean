/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Bochner integration for a disintegrated measure

If a measure `ν` on `Γ` is `m.bind (q ↦ (T q)_* μ)` for maps `T q : S → Γ`, the integral of an
integrable function against `ν` is the iterated integral (`integral_of_eq_bind_map`).  It is applied
to Weil's formula and to integration in stages over coset spaces.
-/

open MeasureTheory ProbabilityTheory

namespace GSpinGGP

/-- **Bochner integration against `m.bind (q ↦ (T q)_* μ)`**: for `f` integrable, `s ↦ f(T q s)` is
integrable for almost every `q`, its integral is an integrable function of `q`, and
`∫ f dν = ∫ ∫ f(T q s) dμ(s) dm(q)`. -/
theorem integral_of_eq_bind_map {X S Γ E : Type*} [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure Γ} {μ : Measure S}
    {m : Measure X} {T : X → S → Γ} (hT : ∀ q, Measurable (T q))
    (hκ : Measurable fun q => μ.map (T q)) (hν : ν = m.bind fun q => μ.map (T q))
    {f : Γ → E} (hf : Integrable f ν) :
    (∀ᵐ q ∂m, Integrable (fun s => f (T q s)) μ) ∧ Integrable (fun q => ∫ s, f (T q s) ∂μ) m ∧
      ∫ g, f g ∂ν = ∫ q, ∫ s, f (T q s) ∂μ ∂m := by
  let κ : Kernel X Γ := ⟨_, hκ⟩
  replace hν : ν = κ ∘ₘ m := hν
  rw [hν, Measure.comp_eq_comp_const_apply] at hf ⊢
  have hae : ∀ᵐ q ∂m, Integrable f (κ q) := by simpa using hf.ae_of_comp
  have hfib : (fun q => ∫ x, f x ∂κ q) =ᵐ[m] fun q => ∫ s, f (T q s) ∂μ :=
    hae.mono fun q hq => integral_map (hT q).aemeasurable hq.1
  refine ⟨hae.mono fun q hq => hq.comp_measurable (hT q), ?_, ?_⟩
  · have := hf.integral_comp
    rw [Kernel.const_apply] at this
    exact this.congr hfib
  · rw [Kernel.integral_comp hf, Kernel.const_apply]
    exact integral_congr_ae hfib

end GSpinGGP
