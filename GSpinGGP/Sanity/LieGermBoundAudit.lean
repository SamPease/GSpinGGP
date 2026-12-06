/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.LieAudit
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterLie
import GSpinGGP.TraceFormula.LieGermBound

/-!
# Non-vacuity of the Lie-algebra form of Thesis (12.1.16)

The hypotheses of `tendsto_rpow_mul_torusIntegralLie`, `tendsto_rpow_mul_mGeomLieS` and
`exists_bound_gammaIntegrandLie` (quasi-character on `𝔤⁰(F)`, support compact modulo conjugation,
no hyperbolic-plane factor) are satisfied by a nonzero function:

* at `toyD` (`W = 0`, `dim 𝔱⁰ = 0`), by `θ = 1` (`AxiomRedTeam.toyD_isLieQuasiCharacter_one`,
  `toyD_hasCompactSupportModConjLie`), whose integrand is `1` at `0 ∈ 𝔱⁰_♮`
  (`toyD_gammaIntegrandLie_one`), so the bound is not about the zero function;
* they are preserved by `θ ↦ θ_{t²}` (`isLieQuasiCharacter_lieScale`,
  `HasCompactSupportModConjLie.lieScale`), so the theorems apply to the scaled functions used in
  the Lie-algebra step of Thesis Prop 12.1.1.

The nonzero example is at `toyD` only, where `𝔤⁰ = 0`; no nonzero example on a datum with
`𝔤⁰ ≠ 0` is constructed here.
-/

noncomputable section

open Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F)

local notation "𝕋" => (toyD (F := F))

/-- Every function on `𝔤⁰ = 0` has support compact modulo conjugation (`C = {0}`). -/
theorem toyD_hasCompactSupportModConjLie (θ : ↥(𝕋).lieZero → ℂ) :
    (𝕋).HasCompactSupportModConjLie θ :=
  ⟨{0}, isCompact_singleton, fun X _ _ => ⟨1, 0, rfl, Subtype.ext (by
    rw [GGPData.coe_adLie0, toyD_lie0_eq_zero X.property]; simp)⟩⟩

/-- The integrand of `θ = 1` at `0 ∈ 𝔱⁰_♮` is `1`. -/
theorem toyD_gammaIntegrandLie_one (T : Subgroup (GSpin (𝕋).QW)) (s : ℝ) :
    (𝕋).gammaIntegrandLie ψ (fun _ => (1 : ℂ)) T s 0 = 1 := by
  unfold GGPData.gammaIntegrandLie
  rw [ite_eq_left (by simpa using toyD_isGammaEltLie_zero T), toyD_weylDiscLie, toyD_deltaLie,
    toyD_germLie0 ψ _ (by simpa using toyD_diagLie_zero)]
  simp

/-- `exists_bound_gammaIntegrandLie` at `toyD`, `θ = 1`. -/
example : ∃ C : ℝ, ∀ X : ↥((𝕋).lieTorus ((𝕋).torusOf 1)),
    ‖(𝕋).gammaIntegrandLie ψ (fun _ => (1 : ℂ)) ((𝕋).torusOf 1) (1 / 2) X‖ ≤ C :=
  (𝕋).exists_bound_gammaIntegrandLie ψ toyD_not_isHypPlane_QW toyD_not_isHypPlane_QV
    (AxiomRedTeam.toyD_isLieQuasiCharacter_one ψ) (toyD_hasCompactSupportModConjLie _)
    (toyD_isGammaElt 1)

/-- `tendsto_rpow_mul_torusIntegralLie` at `toyD`, `θ = 1`. -/
example {e : ℝ} (he : ((𝕋).m : ℝ) < e) :
    Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) *
      (𝕋).torusIntegralLie ψ (fun _ => (1 : ℂ)) ((𝕋).torusOf 1) s) (𝓝[>] 0) (𝓝 0) :=
  (𝕋).tendsto_rpow_mul_torusIntegralLie ψ toyD_not_isHypPlane_QW toyD_not_isHypPlane_QV he
    (toyD_isGammaElt 1) (AxiomRedTeam.toyD_isLieQuasiCharacter_one ψ)
    (toyD_hasCompactSupportModConjLie _)

/-- `tendsto_rpow_mul_mGeomLieS` at `toyD`, `θ = 1`. -/
example {e : ℝ} (he : ((𝕋).m : ℝ) < e) :
    Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) * (𝕋).mGeomLieS ψ (fun _ => (1 : ℂ)) s)
      (𝓝[>] 0) (𝓝 0) :=
  (𝕋).tendsto_rpow_mul_mGeomLieS ψ toyD_not_isHypPlane_QW toyD_not_isHypPlane_QV he
    (AxiomRedTeam.toyD_isLieQuasiCharacter_one ψ) (toyD_hasCompactSupportModConjLie _)

/-- The hypotheses survive `θ ↦ θ_{t²}`: `tendsto_rpow_mul_mGeomLieS` for the scaled functions. -/
example (d : GGPData F) (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ : ↥d.lieZero → ℂ} (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ)
    (hsupp : d.HasCompactSupportModConjLie θ) {t : F} (ht : t ≠ 0) {e : ℝ} (he : (d.m : ℝ) < e) :
    Tendsto (fun s : ℝ => ((s ^ e : ℝ) : ℂ) * d.mGeomLieS ψ (lieScale (t ^ 2) θ) s)
      (𝓝[>] 0) (𝓝 0) :=
  d.tendsto_rpow_mul_mGeomLieS ψ hW hV he (d.isLieQuasiCharacter_lieScale ψ hθ (pow_ne_zero 2 ht))
    (GGPData.HasCompactSupportModConjLie.lieScale d hsupp (pow_ne_zero 2 ht))

end Sanity

end GSpinGGP
