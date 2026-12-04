/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndFiniteLength
import GSpinGGP.GGP.ParIndSmooth
import GSpinGGP.Literature.ParabolicInductionFiniteLength

/-!
# `hc_vMult_eq_mult_parInd`: from finite length of the smooth induction `i_P^G(σ^∞)`

`hc_vMult_eq_mult_parInd_of_isAdmissible_smoothInd`: the conclusion of
`hc_vMult_eq_mult_parInd` from admissibility of `σ` and finite length of the normalized smooth
induction `i_P^G(σ^∞)` (`ParIndData.smoothInd`).

`hc_vMult_eq_mult_parInd_of_smoothInd_isFiniteLength`: the same for a tempered induction datum,
with admissibility of `σ` supplied by `GGPData.IsTempIndData.isAdmissible_σ`.

`hc_vMult_eq_mult_parInd`: the statement itself. Finite length of `i_P^G(σ^∞)` is
`casselman_isFiniteLength_smoothInd`, a literature axiom (W. Casselman, *Introduction to the theory of admissible
representations of p-adic reductive groups*, 1995 notes, Corollary of the Corollary 6.3.8, p. 60;
D. Renard, *Représentations des groupes réductifs p-adiques*, VI.6.2), applied to `σ^∞`, which is
irreducible (`GGPData.IsTempIndData.isIrreducible_smoothRep_σ`, proved from the general
`isIrreducible_smoothRep`) and admissible (`cartier_admissible_leviQuot`).
-/

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`hc_vMult_eq_mult_parInd` from admissibility of `σ` and finite length of `i_P^G(σ^∞)`.**
Finite length of the smooth vectors of the unitary induction follows from that of the smooth
induction (`GGPData.isFiniteLength_smoothRep_parInd_of_smoothInd`). -/
theorem hc_vMult_eq_mult_parInd_of_isAdmissible_smoothInd (ψ : NontrivialAddChar F)
    (d : GGPData F) (η : CentralCharOn d) (D : d.ParIndData) (hσ : IsAdmissible D.σ)
    (h : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) D.smoothInd.asModule)
    (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d (d.parInd D)) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d (d.parInd D)).toNat : ℂ) :=
  hc_vMult_eq_mult_parInd_of_isAdmissible_isFiniteLength ψ d η D hσ
    (d.isFiniteLength_smoothRep_parInd_of_smoothInd D hσ h) P hP

/-- **`hc_vMult_eq_mult_parInd` from finite length of `i_P^G(σ^∞)`** alone, for a tempered
induction datum: `σ` is admissible by `GGPData.IsTempIndData.isAdmissible_σ`. -/
theorem hc_vMult_eq_mult_parInd_of_smoothInd_isFiniteLength (ψ : NontrivialAddChar F)
    (d : GGPData F) (η : CentralCharOn d) (D : d.ParIndData) (hD : d.IsTempIndData η D)
    (h : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) D.smoothInd.asModule)
    (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d (d.parInd D)) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d (d.parInd D)).toNat : ℂ) :=
  hc_vMult_eq_mult_parInd_of_isAdmissible_smoothInd ψ d η D hD.isAdmissible_σ h P hP

/-- **The multiplicity of an induced representation is that of its class in `R_temp`**
(Harish-Chandra; BP §2.2, §2.7).  For `P` proper and `σ` tempered with central character `η`,
`i_P^G(σ)` is a finite orthogonal sum `⊕ n_c π_c` of irreducible representations.  If a virtual
representation `Π ∈ R_temp(G, η)` has the character of `i_P^G(σ)` on `G_reg(F)`, then
`Π = Σ n_c [π_c]` (linear independence of the characters of inequivalent irreducible admissible
representations, together with the local integrability of characters, which makes equality on
`G_reg(F)` an equality of distributions), and `m(Π) = Σ n_c m(π_c) = m(i_P^G(σ))` (additivity of
`Hom_H(·^∞, ξ)` over finite direct sums; each `m(π_c) ≤ 1` by `emoryTakeda_mult_le_one`, so
`m(i_P^G(σ))` is finite).  `vMult` takes `ℕ∞.toNat` constituent by constituent while the
right-hand side takes it of the total; these agree because every `m(π_c)` is finite.

Proof: `hc_vMult_eq_mult_parInd_of_smoothInd_isFiniteLength`, with finite length of
`i_P^G(σ^∞)` from the literature axiom `casselman_isFiniteLength_smoothInd` (Casselman 1995,
Corollary of the Corollary 6.3.8, p. 60; Renard VI.6.2), whose hypotheses hold: `σ^∞` is
irreducible (`GGPData.IsTempIndData.isIrreducible_smoothRep_σ`) and admissible (Cartier's
Corollary 2.3 for the Levi quotient, `cartier_admissible_leviQuot`).  The finite decomposition
into irreducibles is `exists_decomp_of_admissible_finLength`, the linear independence of
characters is the theorem `charLinIndep`, and the reduction is `vMult_eq_toNat_mult_of_decomp`.
The temperedness of `σ` is used only through its irreducibility. -/
theorem hc_vMult_eq_mult_parInd (ψ : NontrivialAddChar F) (d : GGPData F) (η : CentralCharOn d)
    (D : d.ParIndData) (hD : d.IsTempIndData η D) (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d (d.parInd D)) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d (d.parInd D)).toNat : ℂ) :=
  hc_vMult_eq_mult_parInd_of_smoothInd_isFiniteLength ψ d η D hD
    (casselman_isFiniteLength_smoothInd D hD.isIrreducible_smoothRep_σ
      (cartier_admissible_leviQuot d D.FW D.FV D.σ hD.tempered.1)) P hP

end GSpinGGP
