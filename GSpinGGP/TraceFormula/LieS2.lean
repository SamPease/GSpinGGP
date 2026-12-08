/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentLimit
import GSpinGGP.TraceFormula.JHatVanishProof
import GSpinGGP.TraceFormula.LieJHatQC

/-!
# Step (S2) of Thesis Prop 12.1.1(i)

With `JHatQC` (`GGPData.jHatQC`, from BP Prop 4.1.1(i)) and `JHatVanish` (`GGPData.jHatVanish`,
from BP (3.4.6)) proved, the end step `GGPData.end_step_of_jHat` and step (S2)
`GGPData.S2_of_end` hold with no hypothesis:

* `GGPData.end_step`: the end step of the induction on `𝔤⁰` (Thesis Prop 12.1.1(i),
  (12.1.18)–(12.1.19); BP Astérisque 418, Prop 11.2.1, pp. 244–246);
* `GGPData.S2`: step (S2) of `tendsto_mGeomS_of_mem_QC_of_S1_S2`;
* `tendsto_mGeomS_of_mem_QC_of_descentMGeomSplit`: Thesis Prop 12.1.1(i), (12.1.4), from the
  finite-span hypothesis `DescentMGeomSplit` alone.
-/

noncomputable section

open Filter Topology

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F)

namespace GGPData

/-- **The end step of Thesis Prop 12.1.1(i)** ((12.1.18)–(12.1.19); BP Astérisque 418,
Prop 11.2.1, pp. 244–246): `end_step_of_jHat` with `JHatQC` and `JHatVanish` discharged
(`jHatQC`, `jHatVanish`). -/
theorem end_step :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      (∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
          d.germLie0 ψ θ' 0 O = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  end_step_of_jHat ψ (fun d _ _ => d.jHatQC ψ) (fun d _ _ => d.jHatVanish ψ)

/-- **Step (S2) of Thesis Prop 12.1.1(i)** (BP Astérisque 418, Prop 11.2.1, §11.2 pp. 244–246),
with no hypothesis: `S2_of_end` with the end step `end_step`. -/
theorem S2 :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  S2_of_end ψ (end_step ψ)

end GGPData

/-- **Thesis Prop 12.1.1(i), (12.1.4)**, from the finite-span hypothesis `DescentMGeomSplit`
alone (step (S1) is `S1_of_descentMGeomSplit`, step (S2) is `GGPData.S2`). -/
theorem tendsto_mGeomS_of_mem_QC_of_descentMGeomSplit
    (hsplit : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      specP d.QW x ≠ 1 →
      ¬ IsHypPlane (d.restrictFix x hx).QW → ¬ IsHypPlane (d.restrictFix x hx).QV →
      ∀ χ : CentralCharOn d, d.DescentMGeomSplit ψ hx χ)
    (d : GGPData F) {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_mem_QC_of_descentMGeomSplit_S2 ψ hsplit (GGPData.S2 ψ) d hθ

end GSpinGGP
