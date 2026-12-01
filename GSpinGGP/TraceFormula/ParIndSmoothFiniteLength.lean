/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndFiniteLength
import GSpinGGP.GGP.ParIndSmooth

/-!
# `hc_vMult_eq_mult_parInd` from finite length of the smooth induction `i_P^G(σ^∞)`

`hc_vMult_eq_mult_parInd_of_isAdmissible_smoothInd`: the conclusion of
`hc_vMult_eq_mult_parInd` from admissibility of `σ` and finite length of the normalized smooth
induction `i_P^G(σ^∞)` (`ParIndData.smoothInd`), the representation for which finite length is
printed (W. Casselman, *Introduction to the theory of admissible representations of p-adic
reductive groups*, 1995 notes, Corollary of the Corollary 6.3.8, p. 60: "If σ is any admissible
representation of M of finite length, then `i_P^G σ` has finite length"). Neither hypothesis is
assumed here.  To apply the printed statement one still needs that `σ^∞` is admissible of finite
length (for irreducible `σ`: admissibility), and that the flag stabilizer and its quotient used
here are a parabolic subgroup `P = MN` and its Levi quotient `M` in the sense of the source.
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

end GSpinGGP
