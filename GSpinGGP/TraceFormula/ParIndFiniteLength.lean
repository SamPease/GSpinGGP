/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.InducedDecomposition
import GSpinGGP.Literature.SmoothRepresentationsLevi
import GSpinGGP.Foundations.DenseSmoothVectors
import GSpinGGP.GGP.ParIndAdmissible
import GSpinGGP.Foundations.FiniteLengthFixed

/-!
# `hc_vMult_eq_mult_parInd` from admissibility of `σ` and finite length

* `hc_vMult_eq_mult_parInd_of_isAdmissible_isFiniteLength`: the conclusion of
  `hc_vMult_eq_mult_parInd` from two hypotheses: `σ` is admissible on the Levi quotient `M`, and the
  smooth representation on the smooth vectors of `i_P^G(σ)` has finite length
  (`IsFiniteLength k[G] _`). Admissibility of `i_P^G(σ)` is `GGPData.isAdmissible_parInd`; the
  compact open subgroup seeing every subrepresentation is
  `UnitaryRep.exists_fixed_of_isFiniteLength`; linear independence of characters is `charLinIndep`.
* `GGPData.IsTempIndData.isAdmissible_σ`: for a tempered induction datum, `σ` is admissible
  (Cartier's Corollary 2.3 for the Levi quotient, the literature axiom
  `cartier_admissible_leviQuot`).
* `GGPData.smoothRep_isIrreducible_isAdmissible_leviQuot`: for an irreducible unitary `π` of the
  Levi quotient, `π^∞` is irreducible and admissible; `GGPData.IsTempIndData.isIrreducible_smoothRep_σ`.

Both hypotheses come from the literature (admissibility of irreducible unitary representations of
`M`: P. Cartier, *Representations of p-adic groups: a survey*, PSPUM 33 Part 1 (1979), Cor. 2.3,
p. 133; finite length of parabolic induction: W. Casselman, *Introduction to the theory of
admissible representations of p-adic reductive groups*, 1995 notes, Corollary of the
Corollary 6.3.8, p. 60, for the smooth induction `i_P^G(σ^∞)`, which is identified with the smooth
vectors of `i_P^G(σ)` in `ParIndData.smoothIndEquivParInd`). They are the axioms
`cartier_admissible_leviQuot` and `casselman_isFiniteLength_smoothInd`; the latter is applied in
`TraceFormula/ParIndSmoothFiniteLength.lean`, which proves `hc_vMult_eq_mult_parInd`.
`exists_leviFactor_of_isAdmissible` is in `TraceFormula/Spectral.lean`.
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

/-- **`π^∞` is irreducible and admissible** for every irreducible unitary representation `π` of
the Levi quotient `M = P/U`. Admissibility is Cartier's Corollary 2.3 for `M`
(`cartier_admissible_leviQuot`). Irreducibility is the general `isIrreducible_smoothRep` (a group
with small compact open subgroups, `π` irreducible unitary, `π^∞ ≠ 0`, `π^K` finite-dimensional):
van Dantzig for `M` is `GGPData.exists_compactOpenSubgroup_subset_leviQuot`, `π^∞ ≠ 0` because
`π^∞` is dense (`UnitaryRep.dense_smoothVectors`) and `π ≠ 0`, and `π^K` is finite-dimensional by
admissibility (`isAdmissible_iff_isAdmissible_smoothRep`). -/
theorem GGPData.smoothRep_isIrreducible_isAdmissible_leviQuot (d : GGPData F)
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} {π : UnitaryRep (d.LeviQuot FW FV)}
    (hπ : π.IsIrreducible) : (smoothRep π).IsIrreducible ∧ (smoothRep π).IsAdmissible := by
  have hadm := cartier_admissible_leviQuot d FW FV π hπ
  have hvd := d.exists_compactOpenSubgroup_subset_leviQuot FW FV
  have hdense : Dense (smoothVectors π : Set π.H) := π.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := hvd N hN
    exact ⟨K, hKo, hKN⟩
  have := hπ.1
  exact ⟨isIrreducible_smoothRep hvd hπ (smoothVectors_ne_bot_of_dense hdense)
    ((isAdmissible_iff_isAdmissible_smoothRep π).2 hadm), hadm⟩

/-- **`σ^∞` is irreducible for a tempered induction datum** (`σ` is irreducible, being tempered;
`GGPData.smoothRep_isIrreducible_isAdmissible_leviQuot`). -/
theorem GGPData.IsTempIndData.isIrreducible_smoothRep_σ {d : GGPData F} {η : CentralCharOn d}
    {D : d.ParIndData} (hD : d.IsTempIndData η D) : (smoothRep D.σ).IsIrreducible :=
  (d.smoothRep_isIrreducible_isAdmissible_leviQuot hD.tempered.1).1

/-- **`hc_vMult_eq_mult_parInd` from admissibility of `σ` and finite length of `i_P^G(σ)^∞`.**
For a tempered induction datum `hσ` holds by `GGPData.IsTempIndData.isAdmissible_σ` (the
literature axiom `cartier_admissible_leviQuot`); finite length is printed for the smooth induction
`i_P^G(σ^∞)` (identified with the smooth vectors of `i_P^G(σ)` in
`ParIndData.smoothIndEquivParInd`) and is supplied in `hc_vMult_eq_mult_parInd`.  The hypothesis that `D` is a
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

end GSpinGGP
