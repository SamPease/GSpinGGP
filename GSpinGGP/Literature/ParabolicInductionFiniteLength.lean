/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndSmooth
import GSpinGGP.Foundations.FiniteLengthFixed

/-!
# Cited result: parabolic induction preserves finite length (Casselman; Renard)

* `casselman_isFiniteLength_smoothInd` — W. Casselman, *Introduction to the theory of admissible
  representations of p-adic reductive groups* (notes, 1995), Corollary of the Corollary 6.3.8,
  p. 60; D. Renard, *Représentations des groupes réductifs p-adiques*, VI.6.2, Lemme: for a
  parabolic subgroup `P = MN` and an irreducible admissible smooth representation `σ` of `M`, the
  normalized smooth induction `i_P^G σ` has finite length. Specialized to the flag stabilizer
  `P` of `G = GSpin(W) × GSpin(V)`, its Levi quotient `M = P/U`, and `σ = π^∞` for a unitary
  representation `π` of `M` (`ParIndData.smoothInd`).

Separate file because `ParIndData.smoothInd` (`GGP/ParIndSmooth.lean`) is defined after
`Literature/SmoothRepresentationsLevi.lean`.
-/

noncomputable section

namespace GSpinGGP

/-- **Parabolic induction of an irreducible admissible representation has finite length**
(W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, unpublished notes, header "DRAFT 1 May 1995", distributed on the author's web page at
UBC; p. 60): "Corollary of the Corollary 6.3.8. Let `P` be any parabolic subgroup of `G`. If `σ`
is any admissible representation of `M` of finite length, then `i_P^G σ` has finite length."
The proof printed there is a reference only ("See 2.4.4 and 2.4.5": exactness of induction and
induction in stages, p. 28), on top of Corollary 6.3.7 (p. 59, proved: finite length for `σ`
irreducible absolutely cuspidal) and Jacquet's Theorem 5.1.2 (p. 46). Second printed source, with
a proof: D. Renard, *Représentations des groupes réductifs p-adiques* (draft of the book, title
page dated 31 July 2008), VI.6.2, Lemme (p. 262 of the draft): "Soit `P = MN` un sous-groupe
parabolique de `G` et soit `(τ, E)` une représentation irréductible de `M`. Alors `i_P^G(τ, E)`
de `G` est de longueur finie."

**The source's setting.** Casselman, p. 2: "Let `k` be a non-archimedean locally compact field
and `G` the group of `k`-rational points of a reductive algebraic group defined over `k`"; §3,
p. 32: "From now on, `k` will be a fixed locally compact non-archimedean field, `G` the group of
`k`-rational points of a connected reductive group `G` defined over `k`. Also, all of our vector
spaces will be complex."; §1.3, p. 10: for a parabolic `P`, `N_P` is its unipotent radical and
`M_P` "a reductive subgroup of `P` with `P = N_P M_P` a Levi decomposition". Admissible (§2.1,
p. 18): "smooth and … `V^K` has finite dimension for every open subgroup `K`"; irreducible: "no
proper `G`-stable subspaces". Induction (§2.4, p. 26): `Ind_H^G σ` is the space of `f : G → U`
with "(i) `f(hg) = σ(h) f(g)` for all `h ∈ H`, `g ∈ G`, and (ii) for some compact open subgroup
`K` of `G`, `R_k f = f` for all `k ∈ K`", `G` acting by right translation `R`; §3.1, p. 32: `σ`
on `M` is viewed on `P` via `P/N ≅ M`, `δ_P(mn) = |det Ad_𝔫(m)|`, and "`i_P^G σ` [is] what I
defined as `Ind_P^G(σ δ_P^{1/2})` in §2.4 … This is known as normalized induction." "Finite
length" is used in the usual sense (a finite composition series by `G`-stable subspaces; proof of
Cor. 6.3.7, p. 60: "`I` has a Jordan–Hölder composition series"). Renard: `G` is the group of
`F`-points of a connected reductive group over a `p`-adic field `F` (V.2.1 and the opening of
ch. VI), representations are smooth. A `p`-adic field (`PAdicField F`) is such a field.

**Steps from the printed statement to this one.**

1. *`P` and `M`.* `D.P = whittB D.FW D.FV` is `P(F)` for a parabolic `F`-subgroup `P` of the
   connected reductive group `GSpin(W) × GSpin(V)`, `whittU` is the group of `F`-points of its
   unipotent radical, and `d.LeviQuot D.FW D.FV = P/U` is, as a topological group, the group of
   `F`-points of a Levi subgroup `M` (`P/N ≅ M` is how Casselman views `σ` on `P`). These are
   the identifications written out in steps 1–3 of `cartier_admissible_leviQuot`; as there, they
   are not formalized (there are no algebraic groups in the repository).
2. *`ParIndData.smoothInd` is Casselman's `i_P^G(σ^∞)`.* `ParIndData.normTwist (smoothRep D.σ)`
   is `p ↦ δ_P(p)^{1/2} σ^∞(pU)`, i.e. `σ^∞ δ_P^{1/2}` inflated from `M` to `P`. Mathlib's
   coinduction `Representation.coind` along `P → G` is the space of `f : G → σ^∞` with
   `f(pg) = (σ^∞ δ_P^{1/2})(p) f(g)` (Casselman's (i)), with `G` acting by right translation.
   Its smooth vectors (`Representation.smoothVectors`: open stabilizer under right translation)
   are Casselman's (ii), since in the totally disconnected `G(F)` every open subgroup contains a
   compact open one (`exists_compactOpenSubgroup_subset`). The modulus character is the
   `IwasawaPair.delta` of the unitary induction, `|det Ad(p)|_𝔲|` (Casselman's `δ_P`; see
   `ParIndData.preInner_rightTrans`). The conclusion does not depend on this convention: for
   `δ_P^{−1/2}` in place of `δ_P^{1/2}` the representation induced is that of `σ^∞ δ_P^{−1}`,
   again irreducible admissible on `M`, so the printed statement applies equally.
3. *Notions.* `Representation.IsAdmissible` is smooth with `V^K` finite-dimensional for every
   compact open `K`; this is Casselman's (for open `K`, `V^K ⊆ V^{K'}` for a compact open
   `K' ≤ K`, van Dantzig, `GGPData.exists_compactOpenSubgroup_subset_leviQuot`).
   `Representation.IsIrreducible` is `IsSimpleOrder (Subrepresentation _)`: nonzero, no
   `G`-stable subspace other than `0` and the whole space — Casselman's. An irreducible
   representation has finite length (the series `0 ⊂ σ^∞`; in Lean
   `Representation.IsIrreducible.isFiniteLength`), so the hypotheses here imply Casselman's ("admissible of
   finite length") and are Renard's. `IsFiniteLength ℂ[G] ρ.asModule` is finite length of the
   representation: `G`-stable subspaces of `ρ` are the `ℂ[G]`-submodules of `ρ.asModule`
   (`Subrepresentation.subrepresentationSubmoduleOrderIso`), and Mathlib's `IsFiniteLength` is
   the existence of a finite composition series (`isFiniteLength_iff_exists_compositionSeries`).

The statement is weaker than the print: only irreducible `σ`, and only `σ = π^∞` for a unitary
representation `π` of `M`. -/
axiom casselman_isFiniteLength_smoothInd {F : Type} [NontriviallyNormedField F] [PAdicField F]
    {d : GGPData F} (D : d.ParIndData) (hirr : (smoothRep D.σ).IsIrreducible)
    (hadm : (smoothRep D.σ).IsAdmissible) :
    IsFiniteLength (MonoidAlgebra ℂ ↥d.G) D.smoothInd.asModule

end GSpinGGP
