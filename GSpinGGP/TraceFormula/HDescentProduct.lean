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

as topological groups (`hxbEquiv`), and a Haar measure on `H̄_x̄(F)` is a positive multiple of the
image of a product of Haar measures (`exists_haar_HxbSub_eq_smul_map`).  Integrals over `H̄_x̄(F)`
become iterated integrals over `T_x(F)/F^×` and `H'_x(F)/A_{G'_x,H'_x}(F)`
(`exists_integral_HxbSub_eq`), which is how the integral over `H_x(F)` is separated in the proof of
the semisimple descent of `J` (Beuzart-Plessis, Astérisque 418, Prop 11.6.1, pp. 251–252, with
`H_x = H'_x × T_x` from (11.1.1); Thesis Prop 12.3.1).
-/

open MeasureTheory Topology

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}
  (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
  (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

/-! Instances on `H'_x(F)/A_{G'_x,H'_x}(F)`: those of `HmodAGH` for a general datum, which instance
search does not find at `restrictFix`. -/

instance normal_AGHinH_restrictFix : (d.restrictFix x hxn).AGHinH.Normal := AGHinH_normal _

instance locallyCompactSpace_HmodAGH_restrictFix :
    LocallyCompactSpace (d.restrictFix x hxn).HmodAGH :=
  (fun e : GGPData F => (inferInstance : LocallyCompactSpace e.HmodAGH)) _

instance secondCountableTopology_HmodAGH_restrictFix :
    SecondCountableTopology (d.restrictFix x hxn).HmodAGH :=
  (fun e : GGPData F => (inferInstance : SecondCountableTopology e.HmodAGH)) _

instance (priority := 1100) measurableSpace_HmodAGH_restrictFix :
    MeasurableSpace (d.restrictFix x hxn).HmodAGH := measurableSpace_HmodAGH _

instance borelSpace_HmodAGH_restrictFix : BorelSpace (d.restrictFix x hxn).HmodAGH := ⟨rfl⟩

/-- **`H'_x(F)/A_{G'_x,H'_x}(F) × T_x(F)/F^× ≃ H̄_x̄(F)`**, `([h'], [t]) ↦ [ι(h') · diag(t)]`, an
isomorphism of topological groups for semisimple `x`. -/
def hxbEquiv : (d.restrictFix x hxn).HmodAGH × d.TorusQuot (d.torusOf x) ≃ₜ* ↥(d.HxbSub x) :=
  prodQuotientEquivOfKer (d.hxbProd hxn)
    ⟨surjective_hxbProd hxn hss, continuous_hxbProd hxn, isOpenMap_hxbProd hxn hss⟩
    (ker_hxbProd hxn)

@[simp] theorem hxbEquiv_mk (h' : ↥(d.restrictFix x hxn).H) (t : ↥(d.torusOf x)) :
    d.hxbEquiv hxn hss (QuotientGroup.mk h', QuotientGroup.mk t) = d.hxbProd hxn (h', t) := rfl

variable (μ' : Measure (d.restrictFix x hxn).HmodAGH) [μ'.IsHaarMeasure]
  (μT : Measure (d.TorusQuot (d.torusOf x))) [μT.IsHaarMeasure]
  (ρ : Measure ↥(d.HxbSub x)) [ρ.IsHaarMeasure]

/-- **Haar measure on `H̄_x̄(F)`**: a positive multiple of the image under `hxbEquiv` of the product
of given Haar measures on `H'_x(F)/A_{G'_x,H'_x}(F)` and `T_x(F)/F^×`. -/
theorem exists_haar_HxbSub_eq_smul_map :
    ∃ c : NNReal, 0 < c ∧ ρ = c • (μ'.prod μT).map (d.hxbEquiv hxn hss) :=
  exists_eq_smul_map_prod _ μ' μT ρ

/-- **Integration over `H̄_x̄(F)` along `T_x(F)/F^×` and `H'_x(F)/A_{G'_x,H'_x}(F)`**: there is
`c > 0` such that for every integrable `φ` on `H̄_x̄(F)`, almost every `h' ↦ φ(h' t)` is integrable,
its integral is an integrable function of `t`, and `∫ φ = c ∫_t ∫_{h'} φ(h' t)`. -/
theorem exists_integral_HxbSub_eq :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : ↥(d.HxbSub x) → ℂ, Integrable φ ρ →
      (∀ᵐ t ∂μT, Integrable (fun h' => φ (d.hxbEquiv hxn hss (h', t))) μ') ∧
      Integrable (fun t => ∫ h', φ (d.hxbEquiv hxn hss (h', t)) ∂μ') μT ∧
      ∫ h, φ h ∂ρ = c • ∫ t, ∫ h', φ (d.hxbEquiv hxn hss (h', t)) ∂μ' ∂μT :=
  exists_integral_eq_of_prod _ μ' μT ρ

end GGPData

end GSpinGGP
