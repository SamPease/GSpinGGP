/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.ExplicitIntertwining
import GSpinGGP.Sanity.ParIndStagesAudit
import GSpinGGP.TraceFormula.MirabolicComparison

/-!
# Checks of the definitions in `TraceFormula/MirabolicComparison.lean`

* `toyD_lpiNeZero`: `𝓛_1 ≠ 0` for the datum `toyD`, where `H = A_{G,H}`.
* `agActsBy_one`: on `gl2Data`, `A_G(F)` acts through the trivial representation by the trivial
  character.

The hypotheses of `GGPData.MirabolicComparison.lpiNeZero_iff` are checked in
`GSpinGGP/Sanity/MirabolicComparison.lean`.
-/

noncomputable section

open Matrix Topology GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

open GGPData

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`𝓛_1 ≠ 0` for `toyD`.** -/
theorem toyD_lpiNeZero (ψ : NontrivialAddChar F) (IW : (toyD (F := F)).IwasawaDatum) :
    (toyD (F := F)).LpiNeZero (CentralCharOn.one _) ψ IW (trivialRep ↥(toyD (F := F)).G) := by
  have h (a : (trivialRep ↥(toyD (F := F)).G).H) :
      a ∈ localSmoothVectors F (trivialRep ↥(toyD (F := F)).G) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u a⟩
  refine ⟨(1 : ℂ), h _, (1 : ℂ), h _, ?_⟩
  rw [toyD_Lpi_trivialRep, map_one, mul_one]
  exact one_ne_zero

/-- **`A_G(F)` acts through `σ = 1` by `χ = 1`** on `gl2Data`. -/
theorem agActsBy_one : (gl2TrivialParIndData (F := F)).AGActsBy (CentralCharOn.one _) := fun _ =>
  (ContinuousLinearMap.ext fun v => (one_smul ℂ v).symm)

end PAdic

end GSpinGGP.Sanity
