/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieGeomLimit
import GSpinGGP.TraceFormula.LuoTorusHyps

/-!
# The limit `s → 0⁺` of Luo's `m^Lie_{geom,s}` is Waldspurger's `I(θ_W, θ_V)`

* `LuoDatum.gammaIntegrand_eq_zero_of_not_cond4`: on a torus of Luo's `𝒯` whose elements violate
  Waldspurger's condition (4) (2010 §7.3, p. 1213), Luo's integrand vanishes.
-/

noncomputable section

open Module MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## Tori of Luo's `𝒯` outside Waldspurger's `𝒯` -/

section Vanish

variable (ψ : NontrivialAddChar F)

/-- **Luo's integrand vanishes on a torus violating condition (4)**: if `T = H''_{X₀}` and no
`X` with `H''_X = T` satisfies W1 §7.3 condition (4), then at every `X ∈ 𝔱_♮(F)`,
`X = (Y, Y ⊕ 0)` with `ker Y = ker X₀`; condition (4) depends only on `ker Y`, so it fails at `Y`
and `c_θ(X) = 0` (`cTheta_eq_zero_of_not_cond4`). -/
theorem gammaIntegrand_eq_zero_of_not_cond4 (θ : ↥L.lie → ℂ) (T : L.GammaTorus)
    (h4 : ∀ X : L.EndW, L.IsGammaElt (L.asW X) → L.torusOf (L.asW X) = T.1 → ¬ L.Cond4 X)
    (s : ℝ) (X : L.Amb) : L.gammaIntegrand ψ θ T.1 s X = 0 := by
  obtain ⟨_, X₀, hX₀, rfl⟩ := T
  unfold gammaIntegrand
  split_ifs with hN
  swap
  · rfl
  set Y : L.EndW := L.ofW (L.fstA X)
  have hXY : X = L.pair (L.asW Y) (L.extLie (L.asW Y)) := Prod.ext rfl hN.1.1
  have hT : L.torusOf X₀ = (L.torusH (L.ofW X₀)).map L.diagU := rfl
  have hNW : L.IsNatW (L.torusH (L.ofW X₀)) Y := by
    rw [← L.isNat_diagLie_iff, ← hT, ← hXY]
    exact hN
  have hY0 : L.ofW X₀ ∈ L.soW := hX₀.1
  have hcomm0 := (L.commute_torusOf_iff (L.ofW X₀)).mp hX₀.2.2.1
  have hss : IsSS F Y := L.isSS_of_mem_lieTorusW_torusH hY0 hX₀.2.1 hcomm0 hNW.1
  have hker : LinearMap.ker (L.asW Y) = LinearMap.ker (L.asW (L.ofW X₀)) :=
    hNW.2.1.trans (L.fixedW_torusH hY0)
  have h4Y : ¬ L.Cond4 Y := by
    have h := h4 (L.ofW X₀) hX₀ rfl
    unfold Cond4 V2sub at h ⊢
    rwa [hker]
  rw [hXY, L.cTheta_eq_zero_of_not_cond4 ψ θ hNW.1.1 hss
    (L.commute_torusH_of_isSS_of_isNatW hss hNW) h4Y, mul_zero, zero_mul]

end Vanish

end LuoDatum

end GSpinGGP
