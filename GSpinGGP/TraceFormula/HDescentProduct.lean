/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescentUnimod
import GSpinGGP.Foundations.QuotientProd

/-!
# `H̄_x̄(F)` as a product, and integrals over it

For `x ∈ GSpin(W)(F)` semisimple, `(h', t) ↦ [ι(h') · diag(t)]` is an open surjective homomorphism
`H'_x(F) × T_x(F) → H̄_x̄(F)` (`isSES_hxbProd`) with kernel `A_{G'_x,H'_x}(F) × F^×`
(`ker_hxbProd`).  Hence

  `H'_x(F)/A_{G'_x,H'_x}(F) × T_x(F)/F^× ≃ H̄_x̄(F)`

as topological groups (`hxbEquiv`), and the image of a product of Haar measures is a Haar measure
on `H̄_x̄(F)` (`isHaarMeasure_map_hxbEquiv`). For this measure, integrals over `H̄_x̄(F)` are
iterated integrals over `T_x(F)/F^×` and `H'_x(F)/A_{G'_x,H'_x}(F)` (`integral_HxbSub_map_prod`);
for an arbitrary Haar measure the same holds up to the Haar scalar factor
(`integral_HxbSub_eq_haarScalarFactor_smul`). This is how the integral over `H_x(F)` is separated
in the proof of the semisimple descent of `J` (Beuzart-Plessis, Astérisque 418, Prop 11.6.1, pp.
251–252, with `H_x = H'_x × T_x` from (11.1.1); Thesis Prop 12.3.1).

The statements are the same for `F = ℝ` and `F = ℂ`.  They are given for ultrametric `F` because
`H̄_x̄(F)`, `hxbProd` and its properties are (`HDescentQuot.lean`, `HDescentUnimod.lean`, stated
with `[PAdicField F]`).
-/

open MeasureTheory Topology

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}
  (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
  (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

/-! Instances on `H'_x(F)/A_{G'_x,H'_x}(F)`: those of `HmodAGH` for a general datum, which instance
search does not find at `restrictFix`.  They are local, so as not to affect instance search in other
files; a file that integrates over this group activates them with
`attribute [local instance 1100]`. -/

local instance (priority := 1100) normal_AGHinH_restrictFix :
    (d.restrictFix x hxn).AGHinH.Normal := AGHinH_normal _

local instance (priority := 1100) locallyCompactSpace_HmodAGH_restrictFix :
    LocallyCompactSpace (d.restrictFix x hxn).HmodAGH :=
  (fun e : GGPData F => (inferInstance : LocallyCompactSpace e.HmodAGH)) _

local instance (priority := 1100) secondCountableTopology_HmodAGH_restrictFix :
    SecondCountableTopology (d.restrictFix x hxn).HmodAGH :=
  (fun e : GGPData F => (inferInstance : SecondCountableTopology e.HmodAGH)) _

local instance (priority := 1100) measurableSpace_HmodAGH_restrictFix :
    MeasurableSpace (d.restrictFix x hxn).HmodAGH := measurableSpace_HmodAGH _

local instance (priority := 1100) borelSpace_HmodAGH_restrictFix :
    BorelSpace (d.restrictFix x hxn).HmodAGH := ⟨rfl⟩

-- `hxbProd` is stated with `[PAdicField F]`; unifying its datum with the one here is a deep
-- comparison of the instances `Invertible (2 : F)`
set_option maxRecDepth 2000 in
/-- **`H'_x(F)/A_{G'_x,H'_x}(F) × T_x(F)/F^× ≃ H̄_x̄(F)`**, `([h'], [t]) ↦ [ι(h') · diag(t)]`, an
isomorphism of topological groups for semisimple `x`. -/
def hxbEquiv : (d.restrictFix x hxn).HmodAGH × d.TorusQuot (d.torusOf x) ≃ₜ* ↥(d.HxbSub x) :=
  prodQuotientEquivOfKer (d.hxbProd hxn)
    ⟨surjective_hxbProd hxn hss, continuous_hxbProd hxn, isOpenMap_hxbProd hxn hss⟩
    (ker_hxbProd hxn)

set_option maxRecDepth 2000 in
@[simp] theorem hxbEquiv_mk (h' : ↥(d.restrictFix x hxn).H) (t : ↥(d.torusOf x)) :
    d.hxbEquiv hxn hss (QuotientGroup.mk h', QuotientGroup.mk t) = d.hxbProd hxn (h', t) := rfl

variable (μ' : Measure (d.restrictFix x hxn).HmodAGH) [μ'.IsHaarMeasure]
  (μT : Measure (d.TorusQuot (d.torusOf x))) [μT.IsHaarMeasure]

/-- The image under `hxbEquiv` of a product of Haar measures is a Haar measure on `H̄_x̄(F)`. -/
local instance isHaarMeasure_map_hxbEquiv :
    ((μ'.prod μT).map (d.hxbEquiv hxn hss)).IsHaarMeasure :=
  have := Measure.prod.instIsHaarMeasure μ' μT
  (d.hxbEquiv hxn hss).isHaarMeasure_map _

/-- **Integration over `H̄_x̄(F)` along `T_x(F)/F^×` and `H'_x(F)/A_{G'_x,H'_x}(F)`**, for the image
under `hxbEquiv` of the product of Haar measures on the two factors: for `φ` integrable on
`H̄_x̄(F)`, almost every `h' ↦ φ(h' t)` is integrable, its integral is an integrable function of
`t`, and `∫ φ = ∫_t ∫_{h'} φ(h' t)`. -/
theorem integral_HxbSub_map_prod {φ : ↥(d.HxbSub x) → ℂ}
    (hφ : Integrable φ ((μ'.prod μT).map (d.hxbEquiv hxn hss))) :
    (∀ᵐ t ∂μT, Integrable (fun h' => φ (d.hxbEquiv hxn hss (h', t))) μ') ∧
      Integrable (fun t => ∫ h', φ (d.hxbEquiv hxn hss (h', t)) ∂μ') μT ∧
      ∫ h, φ h ∂((μ'.prod μT).map (d.hxbEquiv hxn hss)) =
        ∫ t, ∫ h', φ (d.hxbEquiv hxn hss (h', t)) ∂μ' ∂μT := by
  have : SigmaCompactSpace (d.restrictFix x hxn).HmodAGH :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μ' := Measure.IsHaarMeasure.sigmaFinite μ'
  exact integral_map_prod (d.hxbEquiv hxn hss).toHomeomorph μ' μT hφ

/-- **Integration over `H̄_x̄(F)`** as in `integral_HxbSub_map_prod`, for an arbitrary Haar measure
`ρ` on `H̄_x̄(F)`: `∫ φ dρ = c ∫_t ∫_{h'} φ(h' t)`, where `c` is the Haar scalar factor of `ρ` with
respect to the image of the product measure. -/
theorem integral_HxbSub_eq_haarScalarFactor_smul (ρ : Measure ↥(d.HxbSub x)) [ρ.IsHaarMeasure]
    {φ : ↥(d.HxbSub x) → ℂ} (hφ : Integrable φ ρ) :
    (∀ᵐ t ∂μT, Integrable (fun h' => φ (d.hxbEquiv hxn hss (h', t))) μ') ∧
      Integrable (fun t => ∫ h', φ (d.hxbEquiv hxn hss (h', t)) ∂μ') μT ∧
      ∫ h, φ h ∂ρ = (Measure.haarScalarFactor ρ ((μ'.prod μT).map (d.hxbEquiv hxn hss)) : ℝ) •
        ∫ t, ∫ h', φ (d.hxbEquiv hxn hss (h', t)) ∂μ' ∂μT :=
  integral_eq_haarScalarFactor_smul_of_prod _ μ' μT ρ hφ

end GGPData

end GSpinGGP
