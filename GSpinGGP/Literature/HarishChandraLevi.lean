/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLie
import GSpinGGP.Literature.HarishChandra

/-!
# Cited harmonic analysis on a Levi subgroup: Harish-Chandra's character theorems

The Levi subgroup `M = M_{F_W} × M_{F_V}` of a flag Levi datum `L` of `G = GSpin(W) × GSpin(V)`,
as a subgroup `L.Mamb` of the units of `C(W) × C(V)` with Lie algebra `L.lie`
(`GGP/LeviLie.lean`), is the group of `F`-points of a connected reductive group.  Harish-Chandra's
regularity theorem and local character expansion are printed for every such group; they are stated
here for `M`, in the same form as `hc_character_exists_admissible` and
`hc_character_isQuasiCharacter_admissible` (`Literature/HarishChandra.lean`) for `G`.

* `hc_character_exists_admissible_levi` — for `ρ` irreducible admissible smooth on `M(F)`, `θ_ρ` is
  a function, continuous on the regular set of `M`;
* `hc_character_isQuasiCharacter_admissible_levi` — `θ_ρ` is a quasi-character of `M(F)`.

They are used in the proof of Thesis Lemma 7.3.1 and Prop 7.4.1(i) (the character `θ_σ` of the
inducing representation `σ` of `M(F)`, BP (3.4.3)), where `σ` is a representation of the Levi
quotient `P/U` transported to `M` along `IsLevi.leviQuotContinuousMulEquiv`.

**Identifications common to both axioms** (background: the structure of reductive groups and their
`F`-points).
1. *`M(F)`.* `L.Mamb` is the image of `L.M = flagLeviG …` under `G(F) ↪ (C(W) × C(V))ˣ`; `L.M` is a
   Levi subgroup of the flag stabilizer `P = whittB L.FW L.FV` (`FlagLeviDatum.isLevi`) and is
   isomorphic, as a topological group, to `P/U` (`IsLevi.leviQuotContinuousMulEquiv`).  `P` is the
   group of `F`-points of a parabolic subgroup of the connected reductive group
   `GSpin(W) × GSpin(V)` and `L.M` that of a Levi subgroup of it, a connected reductive group (the
   same identification as in steps 1–3 of `cartier_admissible_leviQuot`; not formalized, since
   there are no algebraic groups in the repository).  The topology is the subspace topology, for
   which `L.Mamb` is closed (`FlagLeviDatum.isClosed_Mamb`), hence locally compact.
2. *`Lie(M)`.* `L.lie` is the weight-zero part of `𝔤 = gspin(W) × gspin(V)` for the two gradings of
   the datum (`FlagLeviDatum.lie`), i.e. the centralizer in `𝔤` of the grading cocharacter, which
   is the Lie algebra of its centralizer `M`.
3. *The regular set.* Harish-Chandra's `M' = {x : D_M(x) ≠ 0}` is the set of regular semisimple
   elements of `M(F)`: for a connected reductive group in characteristic `0`, `D_M(x) ≠ 0` iff the
   centralizer `𝔪_x` of `x` is a Cartan subalgebra, iff `x` is semisimple with `𝔪_x` abelian, which
   is `regularSet L.Mamb L.lie`.  (For `G` this is proved, `hcDisc_ne_zero_iff_mem_regularSet`.)
   Only the inclusion `regularSet L.Mamb L.lie ⊆ M'` is used (a semisimple `x` with `𝔪_x` abelian
   has `𝔪_x` a Cartan subalgebra, so `D_M(x) ≠ 0`); this identification is not proved for `M` in
   Lean.
4. *Normalization of `ĵ`.* `ĵ(O, ·)` on `𝔪_x = lieCentralizer L.lie x` is normalized by the
   restriction of `d.bilin` (the trace form of `C(W) × C(V)`) and by `ψ`, as for `G`
   (Waldspurger, Compositio 146 (2010), §1.2: a nondegenerate symmetric `G(F)`-invariant form on
   `𝔤(F)`, the self-dual measure, and on a reductive subgroup "le même procédé").  Harish-Chandra's
   Part I is stated for an arbitrary form: "Fix a symmetric, nondegenerate, G-invariant bilinear
   form B on g" (1999, Introduction, p. 2).  `d.bilin` restricted to `𝔪_x` is symmetric, invariant
   under conjugation by `M_x(F)`, and nondegenerate under `hnd`, so his results apply with
   `B = d.bilin|𝔪_x` and the self-dual measure, with no change of normalization.

**The nondegeneracy hypothesis of `hc_character_isQuasiCharacter_admissible_levi`.**  The source's
normalization uses a *nondegenerate* invariant form.  `jHat` is defined from the self-dual measure of
the restricted form, which is `0` for a degenerate form; then `IsJHat` holds for every continuous
function and `jHat` is an arbitrary choice.  So the axiom assumes, at every semisimple `x ∈ M(F)`,
that `d.bilin` is nondegenerate on `𝔪_x`.  This is true (the restriction of the trace form to the
weight-zero part of a grading is nondegenerate, and the argument of
`restrictForm_lieCentralizer_nondegenerate` passes to centralizers of semisimple elements), and is
proved for `G` in that theorem; it is a hypothesis here, which makes the statement weaker than the
printed one, not stronger.
-/

open MeasureTheory Topology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Harish-Chandra's regularity theorem on a Levi subgroup.** For an irreducible admissible
smooth representation `ρ` of `M(F)`, the distribution `f ↦ tr ρ(f)` is given by a locally integrable
function, continuous on the regular set of `M(F)`.

Source: Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, Univ.
Lecture Series 16, AMS 1999, Thm 16.3 (p. 75; Theorem 1 of the introduction, proved in §21): "Let
`Θ_π` denote the character of an admissible and irreducible representation of `G`. Then `Θ_π` is a
locally summable function on `G` which is locally constant on `G'`", for `G` the group of
`F`-points of a connected reductive group, `char F = 0`.  Also BP, Astérisque 418, Prop 4.1.1(i).
Specialized to the Levi subgroup `M(F) = L.Mamb` (identifications 1 and 3 of the module docstring);
only continuity on `M'` is stated, which is weaker than local constancy.  `Θ_ρ(f) = tr ρ(f)` is
`Representation.traceOf`, "given by the function `θ`" is `Representation.IsCharacterOf` (Haar
measure of `M(F)`). -/
axiom hc_character_exists_admissible_levi (d : GGPData F) (L : d.FlagLeviDatum)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ ↥L.Mamb V)
    (hirr : ρ.IsIrreducible) (hadm : ρ.IsAdmissible) :
    ∃ θ : ↥L.Mamb → ℂ, ρ.IsCharacterOf θ ∧ ContinuousOn θ (regularSet L.Mamb L.lie)

/-- **Harish-Chandra's local character expansion on a Levi subgroup.** For an irreducible
admissible smooth representation `ρ` of `M(F)`, `θ_ρ` is a quasi-character of `M(F)`: conjugation
invariant on the regular set, and at every semisimple `x ∈ M(F)` there are finitely many
coefficients `c_{θ_ρ,O}(x)`, `O ∈ Nil(𝔪_x)`, with `θ_ρ(x e^X) = ∑_O c_{θ_ρ,O}(x) ĵ(O, X)` for
`X ∈ 𝔪_x(F)` regular and close to `0`.

Sources: Harish-Chandra 1999 (op. cit.), Thm 16.2 (pp. 74–75; Theorems 5 and 20): for a
`G`-invariant distribution `Θ` on an open `G`-invariant set that is `G`-admissible at the
semisimple `γ` (the conditions of Thm 16.1), with `M`, `𝔪` the centralizers of `γ` in `G`, `𝔤`,
"there exist unique complex numbers `c_ξ` such that `Θ(γ exp Y) = Σ_ξ c_ξ ν̂_ξ(Y)` for `Y`
sufficiently close to zero in `𝔪`. Here `ξ` runs over all nilpotent `M`-orbits in `𝔪`, `ν_ξ` is
the `M`-invariant measure on `𝔪` corresponding to `ξ`, and `ν̂_ξ` is the Fourier transform of `ν_ξ`
on `𝔪`."  It applies to `Θ_ρ`: the character of an irreducible admissible representation is
admissible at every point (§15, p. 74: "it is easy to verify that `Θ_π` is `(G, K₀)`-admissible
at every point"); the Introduction states Thm 16.2 for characters directly (p. 3).  BP, Astérisque 418, Prop 4.1.1(i), p. 74: "for every
irreducible admissible representation `π` of `G(F)`, the character `θ_π` is a quasi-character on
`G(F)`"; both for any connected reductive group over a `p`-adic field of characteristic `0`.
Specialized to `M(F) = L.Mamb` with Lie algebra `L.lie` (identifications 1–4 of the module
docstring).  The orbits are those of `grpCentralizer L.Mamb x = Z_M(x)(F)`; Harish-Chandra's are
those of the centralizer itself (his footnote p. 75 allows disconnected centralizers).
`θ_ρ = ρ.characterOn (regularSet …)` is the representative continuous on the regular set
(`hc_character_exists_admissible_levi`; if there were none, `characterOn` would be `0`, a
quasi-character).  The hypothesis `hnd` is the nondegeneracy of the normalizing form discussed in
the module docstring. -/
axiom hc_character_isQuasiCharacter_admissible_levi (d : GGPData F) (L : d.FlagLeviDatum)
    (ψ : NontrivialAddChar F) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ ↥L.Mamb V) (hirr : ρ.IsIrreducible) (hadm : ρ.IsAdmissible)
    (hnd : ∀ x : ↥L.Mamb, IsSS F ((x : d.ambientˣ) : d.ambient) →
      (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate) :
    IsQuasiCharacter L.Mamb L.lie d.bilin ψ (ρ.characterOn (regularSet L.Mamb L.lie))

end GSpinGGP
