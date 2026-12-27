/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ExplicitIntertwining
import GSpinGGP.Sanity.XiIntegral
import GSpinGGP.Sanity.AxiomRedTeam.WholeSystem

/-!
# Sanity checks for the explicit tempered intertwining `𝓛_π`

* `toyD_Lpi_trivialRep`: for the datum `toyD` (`H = A_{G,H}`) and `π = 1`,
  `𝓛_1(a, b) = a conj(b)`. So `𝓛_π` is not identically zero, and it is linear in the first variable
  and conjugate-linear in the second. The value `0` which `xiIntegral` takes outside `𝒞^w` is not
  involved: the coefficient is in `𝒞^w`.
* `toyD_LpiForm_ne_zero`: the forms `𝓛_π(·, e')` are not all zero, so the equivariance they satisfy
  is not a statement about `0` only.
* `Lpi_eq_zero_of_rho_eq`: for every datum, if `e` is fixed by some `h ∈ H(F)` with `ξ(h) ≠ 1`, then
  `𝓛_π(e, ·) = 0`. So the equivariance `Lpi_rho_rho` depends on `ξ` (on `toyD`, `ξ = 1`).
-/

open MeasureTheory GSpinGGP.AxiomRedTeam
open scoped ComplexConjugate

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- Every vector of the trivial representation is smooth. -/
private theorem mem_localSmoothVectors_trivialRep (d : GGPData F) (a : (trivialRep ↥d.G).H) :
    a ∈ localSmoothVectors F (trivialRep ↥d.G) := by
  rw [localSmoothVectors_of_isUltrametricDist]
  exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u a⟩

/-- **`𝓛_1(a, b) = a conj(b)` on the toy datum**: `H(F)/A_{G,H}(F)` is a point of mass `1` and
`ξ = 1`. -/
theorem toyD_Lpi_trivialRep (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) (a b : ℂ) :
    (𝕋).Lpi (CentralCharOn.one (𝕋)) ψ IW (trivialRep ↥(𝕋).G) a b = a * conj b := by
  have hf := (𝕋).matCoeff_mem_weakSchwartzChi IW toyD_trivialRep_isTempCC.isTemperedChi
    (mem_localSmoothVectors_trivialRep (𝕋) a) (mem_localSmoothVectors_trivialRep (𝕋) b)
  refine (xiIntegral_eq_integral_of_r_eq_zero ψ _ IW rfl hf).trans ?_
  rw [integral_of_subsingleton _ _ 1,
    haar_real_univ_of_subsingleton, one_smul]
  exact congrArg (fun v : ℂ => a * conj v) (trivialRep_ρ_apply _ _ b)

/-- The forms `𝓛_π(·, e') ∈ Hom_H(π^∞, ξ)` are not all zero. -/
theorem toyD_LpiForm_ne_zero (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    (𝕋).LpiForm ψ IW toyD_trivialRep_isTempCC.isTemperedChi ≠ 0 := by
  intro h
  let v : ↥(localSmoothVectors F (trivialRep ↥(𝕋).G)) :=
    ⟨(1 : ℂ), mem_localSmoothVectors_trivialRep (𝕋) _⟩
  have h1 := LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun h v)) v
  rw [LpiForm_apply, toyD_Lpi_trivialRep ψ IW 1 1, map_one, mul_one] at h1
  exact one_ne_zero h1

/-- If `π(h)e = e` for some `h ∈ H(F)` with `ξ(h) ≠ 1`, then `𝓛_π(e, e') = 0` for all `e'`. -/
theorem Lpi_eq_zero_of_rho_eq {d : GGPData F} {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) {e e' : π.H}
    (he : e ∈ localSmoothVectors F π) (he' : e' ∈ localSmoothVectors F π) {h : ↥d.H}
    (hh : π.ρ h e = e) (hξ : d.xi ψ.toAddChar h ≠ 1) : d.Lpi χ ψ IW π e e' = 0 := by
  have key := d.Lpi_rho_rho ψ IW hπ he he' h 1
  rw [hh, xi_one, map_one, mul_one, OneMemClass.coe_one, map_one] at key
  exact by_contra fun h0 => hξ ((mul_eq_right₀ h0).1 key.symm)

end GSpinGGP.Sanity
