/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.PlancherelChi
import GSpinGGP.Sanity.XiIntegral
import GSpinGGP.TraceFormula.SpectralPlancherel

/-!
# Checks of the spectral expansion of the `ξ`-integral

* **The formula is not `0 = 0`**: for every GGP datum, `χ`, `ψ` and decomposition there is `f` with
  both sides nonzero (`exists_spectralIntegral_ne_zero`); so for every `d`, `χ`, `ψ` some
  representation `π` in a slice has `𝓛_π(π(f)) ≠ 0` (`exists_LpiOp_opOfChi_ne_zero`).
* **The normalization**: the right side is the same for two decompositions, also for two different
  measures on `A_G(F)\G(F)` (`spectralIntegral_eq_of_chiPlancherel`): the density `μ_i` and the
  operators `π(f)` change by inverse factors.
* **The translates**: for all `x`, `y` there is `f` with both sides nonzero
  (`exists_spectralIntegral_translate_ne_zero`), and `f` with `K(f, x) ≠ 0`, with its spectral
  expansion (`exists_kernelK_eq_spectralIntegral_ne_zero`); at `x = y = 1` the right side is the one
  for `f` (`spectralIntegral_translate_one`).
* **Absolute convergence is a condition**: a function that is not integrable on one slice, or not
  summable over the orbits, is rejected (`not_spectralIntegrable_of_slice`,
  `not_spectralIntegrable_of_sum`).
* **Instance**: `gl2Data`, `χ = 1`, the measure `measGmodAG` and every `x`
  (`gl2_spectralIntegral_ne_zero`).

Not covered: a value of `spectralIntegral` computed without the formula; the necessity of
`f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`; and a decomposition for which infinitely many orbits occur in the sum for
some other `Φ`.
-/

open MeasureTheory GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData

noncomputable section

namespace GSpinGGP.SpectralPlancherelCheck

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {χ : CentralCharOn d} {m : Measure d.GmodAG} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)

/-- **Both sides of the formula are nonzero** for some `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`. -/
theorem exists_spectralIntegral_ne_zero (A : ChiPlancherel χ m) :
    ∃ f ∈ d.HCSchwartzChi χ IW, d.xiIntegral χ ψ IW f ≠ 0 ∧
      A.spectralIntegral (fun π => d.LpiOp χ ψ IW π (opOfChi m π f)) ≠ 0 := by
  obtain ⟨-, -, -, f, hf, -, -, hne⟩ := exists_subgroup_hcSchwartzChi_integral_ne_zero ψ χ IW
  have h : d.xiIntegral χ ψ IW f ≠ 0 := by
    rwa [d.xiIntegral_eq_integral_of_exists (d.existsUnique_isXiExtension χ ψ IW).exists hf]
  exact ⟨f, hf, h, (A.xiIntegral_eq_spectralIntegral ψ hf).2 ▸ h⟩

/-- **Some tempered `π` with central character `χ` has `𝓛_π(π(f)) ≠ 0`**, at a point of a slice. -/
theorem exists_LpiOp_opOfChi_ne_zero (A : ChiPlancherel χ m) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ i, ∃ ν ∈ (A.orbit i).L.chiSlice,
      d.LpiOp χ ψ IW ((A.orbit i).rep ν) (opOfChi m ((A.orbit i).rep ν) f) ≠ 0 := by
  obtain ⟨f, hf, -, hne⟩ := exists_spectralIntegral_ne_zero ψ IW A
  refine ⟨f, hf, ?_⟩
  by_contra! h
  exact hne (ChiPlancherel.spectralIntegral_eq_sum ∅ fun i _ ν hν => h i ν hν)

/-- **The right side does not depend on the decomposition**, nor on the measure on
`A_G(F)\G(F)` used for `π(f)` and for the Plancherel density. -/
theorem spectralIntegral_eq_of_chiPlancherel {m' : Measure d.GmodAG} (A : ChiPlancherel χ m)
    (A' : ChiPlancherel χ m') {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    A.spectralIntegral (fun π => d.LpiOp χ ψ IW π (opOfChi m π f)) =
      A'.spectralIntegral fun π => d.LpiOp χ ψ IW π (opOfChi m' π f) :=
  (A.xiIntegral_eq_spectralIntegral ψ hf).2.symm.trans (A'.xiIntegral_eq_spectralIntegral ψ hf).2

/-- **The formula for the translates is not `0 = 0`**, for given `x`, `y` and some `f`. -/
theorem exists_spectralIntegral_translate_ne_zero [m.IsMulLeftInvariant] [m.IsMulRightInvariant]
    (A : ChiPlancherel χ m) (x y : ↥d.G) :
    ∃ f ∈ d.HCSchwartzChi χ IW, d.xiIntegral χ ψ IW (fun g => f (x⁻¹ * g * y)) ≠ 0 ∧
      A.spectralIntegral
        (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹)) ≠ 0 := by
  obtain ⟨f, hf, hne, -⟩ := exists_spectralIntegral_ne_zero ψ IW A
  have hf' : (fun g => f (x * g * y⁻¹)) ∈ d.HCSchwartzChi χ IW := by
    simpa only [inv_inv] using translate_mem_HCSchwartzChi hf x⁻¹ y⁻¹
  have h : d.xiIntegral χ ψ IW (fun g => f (x * (x⁻¹ * g * y) * y⁻¹)) ≠ 0 := by
    simpa only [mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one] using hne
  exact ⟨_, hf', h, (A.xiIntegral_translate_eq_spectralIntegral ψ hf' x y).2 ▸ h⟩

/-- **The spectral expansion of `K(f, x)` is not `0 = 0`**, for given `x` and some `f`. -/
theorem exists_kernelK_eq_spectralIntegral_ne_zero [m.IsMulLeftInvariant] [m.IsMulRightInvariant]
    (A : ChiPlancherel χ m) (x : ↥d.G) :
    ∃ f ∈ d.HCSchwartzChi χ IW, kernelK d ψ f x ≠ 0 ∧
      A.SpectralIntegrable
        (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ x⁻¹)) ∧
      kernelK d ψ f x =
        A.spectralIntegral fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ x⁻¹) := by
  obtain ⟨f, hf, -, h⟩ := exists_spectralIntegral_translate_ne_zero ψ IW A x x
  have h1 := A.kernelK_eq_spectralIntegral ψ hf x
  exact ⟨f, hf, h1 ▸ h, (A.xiIntegral_translate_eq_spectralIntegral ψ hf x x).1, h1⟩

/-- `SpectralIntegrable` fails if the integral over one slice does not converge absolutely. -/
theorem not_spectralIntegrable_of_slice (A : ChiPlancherel χ m) {Φ : UnitaryRep ↥d.G → ℂ} (i : A.ι)
    (h : ¬ (A.orbit i).L.SliceIntegrable fun ν => (A.μ i ν : ℂ) * Φ ((A.orbit i).rep ν)) :
    ¬ A.SpectralIntegrable Φ :=
  fun h' => h (h'.1 i)

/-- `SpectralIntegrable` fails if the integrals of `|μ_i Φ|` over infinitely many slices are at
least `ε > 0`: the convergence of each integral is not enough. -/
theorem not_spectralIntegrable_of_sum (A : ChiPlancherel χ m) {Φ : UnitaryRep ↥d.G → ℂ}
    {ε : ℝ} (hε : 0 < ε) (h : {i | ε ≤ (A.orbit i).L.sliceIntegral
      fun ν => ‖(A.μ i ν : ℂ) * Φ ((A.orbit i).rep ν)‖}.Infinite) :
    ¬ A.SpectralIntegrable Φ := fun h' => h <| by
  have h1 := h'.2.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)
  exact (Filter.eventually_cofinite.1 h1).subset fun i hi => not_lt.2 hi

/-- At `x = y = 1` the formula for the translates is the formula for `f`. -/
theorem spectralIntegral_translate_one (A : ChiPlancherel χ m) (f : ↥d.G → ℂ) :
    A.spectralIntegral (fun π => d.LpiOp χ ψ IW π (π.ρ 1 ∘L opOfChi m π f ∘L π.ρ 1⁻¹)) =
      A.spectralIntegral fun π => d.LpiOp χ ψ IW π (opOfChi m π f) := by
  simp only [inv_one, map_one]
  rfl

/-- For the measure `measGmodAG` the decomposition exists, and for every `x` there is `f` as in
`exists_kernelK_eq_spectralIntegral_ne_zero`. -/
theorem exists_chiPlancherel_kernelK_ne_zero (χ : CentralCharOn d) :
    ∃ A : ChiPlancherel χ d.measGmodAG, ∀ x, ∃ f ∈ d.HCSchwartzChi χ IW, kernelK d ψ f x ≠ 0 ∧
      A.SpectralIntegrable
        (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi d.measGmodAG π f ∘L π.ρ x⁻¹)) ∧
      kernelK d ψ f x = A.spectralIntegral
        fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi d.measGmodAG π f ∘L π.ρ x⁻¹) := by
  obtain ⟨A⟩ := PlancherelChiCheck.nonempty_chiPlancherel_measGmodAG χ
  exact ⟨A, exists_kernelK_eq_spectralIntegral_ne_zero ψ IW A⟩

/-- **At `gl2Data`, `χ = 1`, the measure `measGmodAG`**: the decomposition exists, and for every `x`
and some `f`, `K(f, x)` is nonzero and is equal to the absolutely convergent integral over the
tempered representations. -/
theorem gl2_spectralIntegral_ne_zero (IW : (gl2Data (F := F)).IwasawaDatum) :
    ∃ A : ChiPlancherel (CentralCharOn.one (gl2Data (F := F))) (gl2Data (F := F)).measGmodAG,
      ∀ x, ∃ f ∈ (gl2Data (F := F)).HCSchwartzChi (CentralCharOn.one _) IW,
        kernelK (gl2Data (F := F)) ψ f x ≠ 0 ∧
        A.SpectralIntegrable (fun π => (gl2Data (F := F)).LpiOp (CentralCharOn.one _) ψ IW π
          (π.ρ x ∘L opOfChi (gl2Data (F := F)).measGmodAG π f ∘L π.ρ x⁻¹)) ∧
        kernelK (gl2Data (F := F)) ψ f x =
          A.spectralIntegral fun π => (gl2Data (F := F)).LpiOp (CentralCharOn.one _) ψ IW π
            (π.ρ x ∘L opOfChi (gl2Data (F := F)).measGmodAG π f ∘L π.ρ x⁻¹) := by
  exact exists_chiPlancherel_kernelK_ne_zero ψ IW _

end GSpinGGP.SpectralPlancherelCheck
