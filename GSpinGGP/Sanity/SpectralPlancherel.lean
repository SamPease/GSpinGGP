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
  (`exists_spectralIntegral_translate_ne_zero`); at `x = y = 1` the right side is the one for `f`
  (`spectralIntegral_translate_one`).
* **Instance**: `gl2Data`, `χ = 1` and the measure `measGmodAG` (`gl2_spectralIntegral_ne_zero`).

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
    ∃ f ∈ d.HCSchwartzChi χ IW, A.spectralIntegral
      (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹)) ≠ 0 := by
  obtain ⟨f, hf, hne, -⟩ := exists_spectralIntegral_ne_zero ψ IW A
  have hf' : (fun g => f (x * g * y⁻¹)) ∈ d.HCSchwartzChi χ IW := by
    simpa only [inv_inv] using translate_mem_HCSchwartzChi hf x⁻¹ y⁻¹
  refine ⟨_, hf', ?_⟩
  rw [← (A.xiIntegral_translate_eq_spectralIntegral ψ hf' x y).2]
  simpa only [mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one] using hne

/-- At `x = y = 1` the formula for the translates is the formula for `f`. -/
theorem spectralIntegral_translate_one (A : ChiPlancherel χ m) (f : ↥d.G → ℂ) :
    A.spectralIntegral (fun π => d.LpiOp χ ψ IW π (π.ρ 1 ∘L opOfChi m π f ∘L π.ρ 1⁻¹)) =
      A.spectralIntegral fun π => d.LpiOp χ ψ IW π (opOfChi m π f) := by
  simp only [inv_one, map_one]
  rfl

/-- **At `gl2Data`, `χ = 1`, the measure `measGmodAG`**: the decomposition exists, and `K(f, 1)`
and the integral over the tempered representations are equal and nonzero for some `f`. -/
theorem gl2_spectralIntegral_ne_zero (IW : (gl2Data (F := F)).IwasawaDatum) :
    ∃ A : ChiPlancherel (CentralCharOn.one (gl2Data (F := F))) (gl2Data (F := F)).measGmodAG,
      ∃ f ∈ (gl2Data (F := F)).HCSchwartzChi (CentralCharOn.one _) IW,
        kernelK (gl2Data (F := F)) ψ f 1 ≠ 0 ∧
        kernelK (gl2Data (F := F)) ψ f 1 = A.spectralIntegral fun π =>
          (gl2Data (F := F)).LpiOp (CentralCharOn.one _) ψ IW π
            (opOfChi (gl2Data (F := F)).measGmodAG π f) := by
  obtain ⟨A⟩ := PlancherelChiCheck.nonempty_chiPlancherel_measGmodAG
    (CentralCharOn.one (gl2Data (F := F)))
  obtain ⟨f, hf, h, -⟩ := exists_spectralIntegral_ne_zero ψ IW A
  have h1 := (A.xiIntegral_eq_spectralIntegral ψ hf).2
  rw [xiIntegral_eq_kernelK ψ hf] at h h1
  exact ⟨A, f, hf, h, h1⟩

end GSpinGGP.SpectralPlancherelCheck
