/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.GLParabolic
import GSpinGGP.HarmonicAnalysis.UnitaryInd

/-!
# Cited result: tempered parabolic induction on `GL_k(F)` is irreducible (Waldspurger)

`waldspurger2010_isIrreducible_unitaryInd_gl` (an axiom): on `GL_k(F)`, `F` `p`-adic, the
representation parabolically induced from an irreducible tempered representation is irreducible.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

namespace GSpinGGP

/-- **Parabolic induction of an irreducible tempered representation of `GL_k` is irreducible.**

J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2ème
partie : extension aux représentations tempérées*, arXiv:0904.0314, §5.3, proof of (ii), p. 75: "La
représentation `μ_λ` est une représentation tempérée et irréductible de `GL_k(F)`. On sait en effet
que, dans les groupes linéaires, l'induite d'une représentation tempérée irréductible est
irréductible."  The same statement: R. Beuzart-Plessis, Astérisque 418 (2020), p. 172, for a
parabolic subgroup `Q_X = L_X U_X` of `GL_E(X)`, `L_X = GL_E(X_1) × ⋯ × GL_E(X_c)`, and tempered
`σ_{i,X}`: "Note that if all the `σ_{i,X}`, `1 ≤ i ≤ c`, are irreducible so is
`σ_{1,X} × ⋯ × σ_{c,X}`."

**Both sources state this without proof and without reference.**  For square-integrable inducing
representations it follows from A. V. Zelevinsky, *Induced representations of reductive `p`-adic
groups II*, Ann. Sci. ÉNS 13 (1980), Thm. 9.7(a), p. 199 (proved in §§9.8–9.9, pp. 199–201: the
product of the representations attached to segments `Δ_1, …, Δ_r` is irreducible if and only if no
two of the segments are linked) together with Thm. 9.3, p. 198 (these representations are the
quasi-square-integrable ones; **note that Zelevinsky omits the proof of the needed converse
direction**—"The converse is due to Bernstein and is based on a refinement of results of
Casselman. The proof is omitted.").  If they are unitary, the segments are centred at unitary
representations, and no two are linked.  The general tempered case reduces to the
square-integrable one by induction in stages and J.-L. Waldspurger, J. Inst. Math. Jussieu 2
(2003), Prop. III.4.1(i), p. 269 (every irreducible tempered representation of a `GL` block is a
subquotient of an induction from square-integrable representations, which is already irreducible).

How the statement here is read off:
1. *The field.* `F` is any `p`-adic field in the first source.  In the second, `GL_E(X)` is over a
  quadratic extension `E` of a field `F` which is `p`-adic or real.
2. *The parabolic subgroup.* `blockTriangularGroup F b`, `b` monotone, is the standard parabolic
  subgroup whose blocks are the fibres of `b` (empty fibres are allowed and change nothing).  Its
  unipotent radical is `unitriangularSubgroup b F`, and `leviSubgroup b F` is its standard Levi
  subgroup, the product of the `GL` of the blocks.
3. *The representation.* `σ` is a unitary representation of `P` trivial on the unipotent radical
  (`hU`), and irreducible and tempered on the Levi subgroup (`hσ`).  `IsTempered` is
  irreducibility and weak containment in the regular representation.  The smooth vectors then form
  an irreducible admissible representation (P. Cartier, PSPUM 33.1 (1979), §2.7, Thm. 2.8, p. 132,
  and Cor. 2.3, p. 133), and its coefficients satisfy the bound by `Ξ` with which the sources define
  "tempered" (M. Cowling, U. Haagerup & R. Howe, *Almost `L²` matrix coefficients*, J. reine
  angew. Math. 387 (1988), Thm. 2, pp. 99–100, proof pp. 103–107;
  `IwasawaDecomp.exists_norm_coeff_le_of_mem_smoothVectors`).  Only this direction
  is needed.
4. *Induction, and irreducibility.* `unitaryInd J σ` is "the unitary parabolic induction" `i_P^G(σ)`
  of Beuzart-Plessis, §2.3, pp. 44–45: the completion of the space of continuous functions `e` with
  `e(mug) = δ_P(m)^{1/2} σ(m) e(g)`.  His representations are unitary, on Hilbert spaces (§2.2), so
  the sentence quoted from p. 172 is the statement here, for his fields.  In the first source,
  which has every `p`-adic field, representations are smooth.  The two forms agree: a closed
  invariant subspace of an admissible unitary representation is the closure of its smooth vectors.
5. *The compact subgroup.* `J.K` is any compact subgroup with `GL_k(F) = P J.K`; the invariant inner
  product depends on it only by a constant.

Real counterpart: over `ℂ` it is the same sentence of Beuzart-Plessis, with `F = ℝ` and `E = ℂ`, for
the unitary induction of `GL_k(ℂ)`.  Over `ℝ` the statement is also true, but neither source
contains it; a reference for `GL_k(ℝ)` is still to be found. -/
axiom waldspurger2010_isIrreducible_unitaryInd_gl {F : Type} [NontriviallyNormedField F]
    [PAdicField F] {k s : ℕ} {b : Fin k → Fin s} (hb : Monotone b)
    (J : IwasawaDecomp (GL (Fin k) F)) (hJ : J.P = blockTriangularGroup F b)
    [MeasurableSpace (GL (Fin k) F)] [BorelSpace (GL (Fin k) F)]
    [SecondCountableTopology (GL (Fin k) F)] [(haar : Measure (GL (Fin k) F)).IsMulRightInvariant]
    (σ : UnitaryRep ↥J.P)
    (hU : ∀ p : ↥J.P, (p : GL (Fin k) F) ∈ unitriangularSubgroup b F → σ.ρ p = 1)
    (hσ : IsTempered (σ.comap
      (Subgroup.inclusion (leviSubgroup_le_blockTriangularGroup.trans hJ.ge))
      (continuous_inclusion (leviSubgroup_le_blockTriangularGroup.trans hJ.ge)))) :
    (unitaryInd J σ).IsIrreducible

end GSpinGGP
