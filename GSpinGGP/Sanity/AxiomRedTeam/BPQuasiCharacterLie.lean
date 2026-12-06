/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.LieAudit
import GSpinGGP.Literature.BPQuasiCharacter

/-!
# Check of `bp_sqrt_weylDiscLie_mul_locallyBounded` (BP Prop 4.1.1(ii), Lie-algebra half)

* **V at `toyD`, every function** (`toyD_lie_locallyBounded`): `𝔤⁰ = 0` there and `D^G ≡ 1`
  (`toyD_weylDiscLie`), so the conclusion holds for every `θ`, with `C = ‖θ(0)‖`. Proved without
  the axiom.
* **Non-vacuity**: the hypothesis holds for `θ = 0` on every datum
  (`isLieQuasiCharacter_zero`), and for the constant `θ = 1` on `toyD`
  (`toyD_isLieQuasiCharacter_one`, which uses `ĵ(0, ·) = 1` on `𝔤⁰_0 = 0`).
* **The restriction to `𝔤⁰_reg(F)` is needed** (junk values): `IsLieQuasiCharacter` only
  constrains `θ` at regular points (invariance) and at points `X + Y` with `Y` regular in `𝔤⁰_X`
  and small (the expansions), which are regular; so changing `θ` on the non-regular set keeps it a
  quasi-character, and an unrestricted bound would be false as soon as the non-regular set is not
  discrete (e.g. near `0` when `𝔤⁰` is not abelian). On `toyD`, `𝔤⁰_reg = 𝔤⁰ = {0}`, so this is not
  exercised there.

Not covered: `𝔤⁰ ≠ 0`, nonzero nilpotent orbits (where `D^G` actually vanishes in the limit).
-/

open Topology GSpinGGP GSpinGGP.Sanity

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- **The conclusion of `bp_sqrt_weylDiscLie_mul_locallyBounded` at `toyD`, for every function**,
proved without the axiom. -/
theorem toyD_lie_locallyBounded (θ : ↥(𝕋).lieZero → ℂ) (Y : ↥(𝕋).lieZero) :
    ∃ U ∈ 𝓝 Y, ∃ C : ℝ, ∀ Z ∈ U, (Z : (𝕋).ambient) ∈ regularSetLie (𝕋).lieZero →
      Real.sqrt (weylDiscLie (𝕋).lieZero (Z : (𝕋).ambient)) * ‖θ Z‖ ≤ C :=
  ⟨Set.univ, Filter.univ_mem, ‖θ Y‖, fun Z _ _ => by
    rw [toyD_weylDiscLie, Real.sqrt_one, one_mul, Subsingleton.elim Z Y]⟩

/-- `θ = 0` is a quasi-character on `𝔤⁰`, for every datum (expansion with all coefficients `0`). -/
theorem isLieQuasiCharacter_zero (d : GGPData F) (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ (0 : ↥d.lieZero → ℂ) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => ⟨0, by simp, Set.univ, Filter.univ_mem,
    fun _ _ _ _ _ _ => by simp⟩⟩

/-- The axiom's instance for `θ = 0` (hypothesis satisfiable on every datum). -/
example (d : GGPData F) (ψ : NontrivialAddChar F) (Y : ↥d.lieZero) :
    ∃ U ∈ 𝓝 Y, ∃ C : ℝ, ∀ Z ∈ U, (Z : d.ambient) ∈ regularSetLie d.lieZero →
      Real.sqrt (weylDiscLie d.lieZero (Z : d.ambient)) * ‖(0 : ↥d.lieZero → ℂ) Z‖ ≤ C :=
  bp_sqrt_weylDiscLie_mul_locallyBounded d ψ (isLieQuasiCharacter_zero d ψ) Y

/-- On `toyD`, the constant function `1` is a quasi-character on `𝔤⁰ = 0` (the only nilpotent
orbit of `𝔤⁰_0 = 0` is `0`, and `ĵ(0, ·) = 1`). -/
theorem toyD_isLieQuasiCharacter_one (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter (𝕋).G (𝕋).lieZero (𝕋).bilin ψ (fun _ => (1 : ℂ)) := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun X _ => ?_⟩
  have hL : lieCentralizer (𝕋).lieZero (X : (𝕋).ambient) ≤ (𝕋).lie :=
    fun Y hY => (𝕋).lieZero_le_lie hY.1
  have : Subsingleton (NilOrbit (lieGrpCentralizer (𝕋).G (X : (𝕋).ambient))
      (lieCentralizer (𝕋).lieZero (X : (𝕋).ambient))) :=
    ⟨fun a b => (toyD_nilOrbit_eq_zero _ _ hL a).trans (toyD_nilOrbit_eq_zero _ _ hL b).symm⟩
  have hX0 : (X : (𝕋).ambient) = 0 := toyD_lie0_eq_zero X.property
  have hsd : ∃ μ, IsSelfDual μ
      (restrictForm (lieCentralizer (𝕋).lieZero (X : (𝕋).ambient)) (𝕋).bilin) ψ := by
    rw [hX0]; exact ⟨_, isSelfDual_dirac_zero _ ψ⟩
  refine ⟨fun _ => 1, Set.toFinite _, Set.univ, Filter.univ_mem, fun Y _ hY _ Z _ => ?_⟩
  rw [finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
    jHat_zeroOrbit_eq_one _ _ _ ψ hsd (toyD_isRegularSS _ hL) hY, mul_one]

/-- The axiom's instance at `toyD` for `θ = 1`. -/
example (ψ : NontrivialAddChar F) (Y : ↥(𝕋).lieZero) :
    ∃ U ∈ 𝓝 Y, ∃ C : ℝ, ∀ Z ∈ U, (Z : (𝕋).ambient) ∈ regularSetLie (𝕋).lieZero →
      Real.sqrt (weylDiscLie (𝕋).lieZero (Z : (𝕋).ambient)) * ‖(fun _ => (1 : ℂ)) Z‖ ≤ C :=
  bp_sqrt_weylDiscLie_mul_locallyBounded (𝕋) ψ (toyD_isLieQuasiCharacter_one ψ) Y

end GSpinGGP.AxiomRedTeam
