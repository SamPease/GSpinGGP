/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndSmooth
import GSpinGGP.GGP.ParIndStages

/-!
# Smooth parabolic induction inside a Levi quotient

Let `Q` be a parabolic subgroup of `G = GSpin(W) × GSpin(V)` with Levi quotient `M_Q = Q/U_Q`, and
`D` a parabolic induction datum whose flags refine those of `Q`, so that `P ⊆ Q`.  Then `P/U_Q` is a
parabolic subgroup of `M_Q`, with Levi quotient `P/U_P`, and `M_Q` has the Iwasawa decomposition
`GGPData.leviIwasawaDecomp`.

* `GGPData.ParIndData.smoothIndLevi`: `I_{P/U_Q}^{M_Q}(σ^∞)`, the normalized smooth induction
  (`IwasawaDecomp.smoothInd`) of the representation `σ^∞` of `P/U_P`, inflated to `P/U_Q`.
* `GGPData.ParIndData.smoothInd_eq`: for `G` itself, `ParIndData.smoothInd` is the same
  construction.

The unitary induction from `P/U_Q` to `M_Q` and induction in stages are in `GGP/ParIndStages.lean`.

**Three cases.**  The definition is used for `F` non-archimedean, where smooth induced functions are
those with an open stabilizer.  Over `ℝ` and `ℂ` the counterpart consists of `C^∞` functions.
-/

noncomputable section

namespace GSpinGGP.GGPData.ParIndData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}

/-- For `G`: `ParIndData.smoothInd` is the smooth induction of the Iwasawa decomposition. -/
theorem smoothInd_eq [IsUltrametricDist F] (D : d.ParIndData) :
    D.smoothInd = D.toIwasawaDecomp.smoothInd
      ((smoothRep D.σ).comp (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P))) :=
  rfl

/-- **Smooth induction inside a Levi quotient.**  For flags of `D` that refine `(QW, QV)`, so that
`P ⊆ Q`, this is `I_{P/U_Q}^{M_Q}(σ^∞)`, a representation of `M_Q = Q/U_Q`. -/
def smoothIndLevi [IsUltrametricDist F] (D : d.ParIndData) {QW : IsotropicFlag d.QW}
    {QV : IsotropicFlag d.QV} (hW : D.FW.Refines QW) (hV : D.FV.Refines QV) :=
  (d.leviIwasawaDecomp D hW hV).smoothInd ((smoothRep D.σ).comp (d.parabolicInLeviProj hW hV))

end GSpinGGP.GGPData.ParIndData
