/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.InducedDecomposition
import GSpinGGP.TraceFormula.Spectral
import GSpinGGP.GGP.ParIndAdmissible
import GSpinGGP.Foundations.FiniteLengthFixed

/-!
# `hc_vMult_eq_mult_parInd` and `exists_leviFactor` from admissibility of `σ` and finite length

* `hc_vMult_eq_mult_parInd_of_isAdmissible_isFiniteLength`: the conclusion of
  `hc_vMult_eq_mult_parInd` from two hypotheses: `σ` is admissible on the Levi quotient `M`, and the
  smooth representation on the smooth vectors of `i_P^G(σ)` has finite length
  (`IsFiniteLength k[G] _`). Admissibility of `i_P^G(σ)` is `GGPData.isAdmissible_parInd`; the
  compact open subgroup seeing every subrepresentation is
  `UnitaryRep.exists_fixed_of_isFiniteLength`; linear independence of characters is `charLinIndep`.
* `exists_leviFactor_of_isAdmissible`: `exists_leviFactor` from the same admissibility hypothesis
  on `σ`.
* `GGPData.IsTempIndData.isAdmissible_σ`: for a tempered induction datum, `σ` is admissible
  (Cartier's Corollary 2.3 for the Levi quotient, the literature axiom
  `cartier_admissible_leviQuot`).

Both hypotheses come from the literature (admissibility of irreducible unitary representations of
`M`: P. Cartier, *Representations of p-adic groups: a survey*, PSPUM 33 Part 1 (1979), Cor. 2.3,
p. 133; finite length of parabolic induction: W. Casselman, *Introduction to the theory of
admissible representations of p-adic reductive groups*, 1995 notes, Corollary of the
Corollary 6.3.8, p. 60,
for the smooth induction `i_P^G(σ^∞)`, which is identified with the smooth vectors of `i_P^G(σ)`
in `ParIndData.smoothIndEquivParInd`; see `hc_vMult_eq_mult_parInd_of_isAdmissible_smoothInd`).
The first is the axiom `cartier_admissible_leviQuot` (for irreducible `σ`); the second is not
assumed here.
-/

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`σ` is admissible for a tempered induction datum** (`σ^K` finite-dimensional for every
compact open `K`): `σ` is irreducible, so `σ^∞` is admissible by Cartier's Corollary 2.3 for the
Levi quotient (`cartier_admissible_leviQuot`), and `isAdmissible_iff_isAdmissible_smoothRep`. -/
theorem GGPData.IsTempIndData.isAdmissible_σ {d : GGPData F} {η : CentralCharOn d}
    {D : d.ParIndData} (hD : d.IsTempIndData η D) : IsAdmissible D.σ :=
  (isAdmissible_iff_isAdmissible_smoothRep D.σ).2
    (cartier_admissible_leviQuot d D.FW D.FV D.σ hD.tempered.1)

/-- **`hc_vMult_eq_mult_parInd` from admissibility of `σ` and finite length of `i_P^G(σ)^∞`.**
For a tempered induction datum `hσ` holds by `GGPData.IsTempIndData.isAdmissible_σ` (the
literature axiom `cartier_admissible_leviQuot`); finite length is printed for the smooth induction
`i_P^G(σ^∞)` (identified with the smooth vectors of `i_P^G(σ)` in
`ParIndData.smoothIndEquivParInd`) and remains a hypothesis.  The hypothesis that `D` is a
tempered induction datum is not needed. -/
theorem hc_vMult_eq_mult_parInd_of_isAdmissible_isFiniteLength (ψ : NontrivialAddChar F)
    (d : GGPData F) (η : CentralCharOn d) (D : d.ParIndData) (hσ : IsAdmissible D.σ)
    (hfin : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) (smoothRep (d.parInd D)).asModule)
    (P : VirtualTemp d η)
    (hP : Set.EqOn (vChar d P) (charG d (d.parInd D)) (regularSet d.G d.lie)) :
    vMult ψ d P = ((mult ψ d (d.parInd D)).toNat : ℂ) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  exact hc_vMult_eq_mult_parInd_of_admissible_finLength ψ d η D (charLinIndep d)
    (d.isAdmissible_parInd D hσ)
    ((d.parInd D).exists_fixed_of_isFiniteLength (exists_compactOpenSubgroup_subset (G₀ := ↥d.G))
      hfin) P hP

/-- **`exists_leviFactor` from admissibility of `σ`** (in the sense of unitary representations:
`σ^K` finite-dimensional for every compact open `K`, equivalent to admissibility of `σ^∞` by
`isAdmissible_iff_isAdmissible_smoothRep`). -/
theorem exists_leviFactor_of_isAdmissible (d : GGPData F) {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot D.FW D.FV}
    (hι : d.IsLeviEmbedding D.FW D.FV d' ι) (hσ : IsAdmissible D.σ) :
    ∃ σ' : UnitaryRep ↥d'.G, IsTempered σ' ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] D.σ.H, ∀ g v, T (σ'.ρ g v) = D.σ.ρ (ι g) (T v) :=
  exists_leviFactor_of_admissible d hD hι ((isAdmissible_iff_isAdmissible_smoothRep D.σ).1 hσ)

end GSpinGGP
