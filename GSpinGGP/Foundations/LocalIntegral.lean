/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations
import GSpinGGP.Foundations.TestFnProd

/-!
# Locally integrable functions: local vanishing and tensor products

* `eqOn_zero_of_integral_mul_eq_zero`: on a totally disconnected, locally compact, σ-compact
  space, a locally integrable function `θ` that is continuous on an open set `U` and integrates to
  `0` against every test function supported in `U` vanishes on `U`. This is the local form of
  `eqOn_of_integral_mul_eq`, which asks for the identity against all test functions.
* `LocallyIntegrable.mul_prod`: `(x, y) ↦ f(x) g(y)` is locally integrable for the product measure
  if `f` and `g` are locally integrable.
-/

open MeasureTheory

namespace GSpinGGP

/-- **A function integrating to `0` against the test functions supported in an open set `U`
vanishes on `U`** where it is continuous: for `x ∈ U` take a compact open `K` with `x ∈ K ⊆ U`
(`exists_isClopen_isCompact_subset`); `1_K θ` integrates to `0` against every test function
(`1_K f` is one, supported in `U`), so it vanishes on `K` (`eqOn_of_integral_mul_eq`). -/
theorem eqOn_zero_of_integral_mul_eq_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [SigmaCompactSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular]
    [μ.IsOpenPosMeasure] {θ : X → ℂ} (hθ : LocallyIntegrable θ μ) {U : Set X} (hU : IsOpen U)
    (hc : ContinuousOn θ U)
    (h : ∀ f : X → ℂ, IsLocallyConstant f → HasCompactSupport f → (∀ x, f x ≠ 0 → x ∈ U) →
      ∫ g, θ g * f g ∂μ = 0) :
    Set.EqOn θ 0 U := by
  intro x hx
  obtain ⟨K, hKc, hKk, hxK, hKU⟩ := exists_isClopen_isCompact_subset hU hx
  have hK : ∀ f : X → ℂ, IsLocallyConstant f → HasCompactSupport f →
      ∫ g, K.indicator θ g * f g ∂μ = ∫ g, (0 : X → ℂ) g * f g ∂μ := by
    intro f hf hcs
    have e : (fun g => K.indicator θ g * f g) = fun g => θ g * K.indicator f g := by
      funext g
      by_cases hg : g ∈ K <;> simp [hg]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    rw [e]
    refine h _ (LocallyConstant.indicator ⟨f, hf⟩ hKc).isLocallyConstant
      (hcs.mono fun g hg => ?_) fun g hg => hKU ?_
    · by_cases hgK : g ∈ K
      · simpa [hgK] using hg
      · simp [hgK] at hg
    · by_contra hgK
      exact hg (by simp [hgK])
  have hθK : ContinuousOn (K.indicator θ) K :=
    (hc.mono hKU).congr fun g hg => by simp [hg]
  have := eqOn_of_integral_mul_eq (hθ.indicator hKc.isClosed.measurableSet)
    (locallyIntegrable_zero) hK hKc.isOpen hθK continuousOn_const hxK
  simpa [hxK] using this

/-- **Tensor products of locally integrable functions are locally integrable**: near `(x, y)`
take neighbourhoods `U ∋ x`, `V ∋ y` on which `f`, `g` are integrable; on `U × V` the product
measure is `μ|_U × ν|_V` (`Measure.prod_restrict`) and `Integrable.mul_prod` applies. -/
theorem _root_.MeasureTheory.LocallyIntegrable.mul_prod {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [NormedRing L] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {f : X → L} {g : Y → L} (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g ν) :
    LocallyIntegrable (fun p : X × Y => f p.1 * g p.2) (μ.prod ν) := by
  rintro ⟨x, y⟩
  obtain ⟨U, hU, hfU⟩ := hf x
  obtain ⟨V, hV, hgV⟩ := hg y
  refine ⟨U ×ˢ V, prod_mem_nhds hU hV, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact hfU.mul_prod hgV

end GSpinGGP
