/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LpiNonvanishing

/-!
# Sanity checks for `m(i_Q^G σ) = m(σ̃)` over every local field

`mult_parInd_eq_mult_leviFactor` (Thesis Cor. 9.5.1(i)) is stated for every local field of
characteristic zero (`p`-adic, `ℝ` or `ℂ`): proved for `F` `p`-adic
(`mult_parInd_eq_mult_leviFactor_padic`, tested non-degenerately on `gl2Data` in
`Sanity/LpiNonvanishing.lean`) and open for `F = ℝ, ℂ`
(`mult_parInd_eq_mult_leviFactor_archimedean`, SORRY). Here it is read off in the two cases:

1. for `F` `p`-adic, as an equality of dimensions of spaces of all equivariant linear forms on the
   vectors with open stabilizer;
2. for `F = ℝ, ℂ`, as an equality of dimensions of spaces of continuous equivariant linear forms on
   the vectors with smooth orbit map, for the real Lie group structures of `G(F)` and `G̃(F)`,
   both from `mult_parInd_eq_mult_leviFactor` and directly from
   `mult_parInd_eq_mult_leviFactor_archimedean`.
-/

namespace GSpinGGP.Sanity

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-- The statement for `F` `p`-adic is a case of the general one. -/
example {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    mult ψ d (d.parInd D) = mult ψ d' σ' :=
  mult_parInd_eq_mult_leviFactor ψ d hD hσ' hf

/-- For `F` `p`-adic, with all equivariant forms on the vectors with open stabilizer. -/
example {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    multiplicity (d.parInd D) d.H (d.xi ψ.toAddChar) =
      multiplicity σ' d'.H (d'.xi ψ.toAddChar) := by
  rw [← mult_eq_multiplicity, ← mult_eq_multiplicity]
  exact mult_parInd_eq_mult_leviFactor ψ d hD hσ' hf

end PAdic

/-- For `F = ℝ, ℂ`, with continuous equivariant forms on the vectors with smooth orbit map. -/
example {F : Type} [NontriviallyNormedField F] [LocalField F] (h : ¬ IsUltrametricDist F)
    (φ : RealEmbedding F) (ψ : NontrivialAddChar F) (d : GGPData F)
    {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    LieRep.multiplicity (φ.realLieStructure d.G d.isClosed_G) (d.parInd D) d.H
        (d.xi ψ.toAddChar) =
      LieRep.multiplicity (φ.realLieStructure d'.G d'.isClosed_G) σ' d'.H
        (d'.xi ψ.toAddChar) := by
  rw [← mult_of_not_isUltrametricDist h ψ d _ φ, ← mult_of_not_isUltrametricDist h ψ d' _ φ]
  exact mult_parInd_eq_mult_leviFactor ψ d hD hσ' hf

/-- The archimedean statement `mult_parInd_eq_mult_leviFactor_archimedean` directly, read off with
continuous equivariant forms on the vectors with smooth orbit map. -/
example {F : Type} [NontriviallyNormedField F] [LocalField F] (h : ¬ IsUltrametricDist F)
    (φ : RealEmbedding F) (ψ : NontrivialAddChar F) (d : GGPData F)
    {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    LieRep.multiplicity (φ.realLieStructure d.G d.isClosed_G) (d.parInd D) d.H
        (d.xi ψ.toAddChar) =
      LieRep.multiplicity (φ.realLieStructure d'.G d'.isClosed_G) σ' d'.H
        (d'.xi ψ.toAddChar) := by
  rw [← mult_of_not_isUltrametricDist h ψ d _ φ, ← mult_of_not_isUltrametricDist h ψ d' _ φ]
  exact mult_parInd_eq_mult_leviFactor_archimedean ψ d h hD hσ' hf

end GSpinGGP.Sanity
