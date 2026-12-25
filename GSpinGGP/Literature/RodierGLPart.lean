/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.Literature.HarishChandra

/-!
# Germs at `1` for tempered representations of the `GL`-part of a Levi subgroup (cited)

* `rodier_germ_one_glPart`: for an irreducible tempered unitary representation `ρ` of the
  `GL`-part `C = L.glPart` of a Levi subgroup `M(F) = L.Mamb`, every local expansion of its
  character `θ` at `1` has regular nilpotent germ coefficient `1` (Rodier; Mœglin–Waldspurger;
  Varma; Zelevinsky; Beuzart-Plessis Prop. 4.8.1(i) and proof of Prop. 11.5.1(i)).
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- **The germ at `1` of a tempered character of the general linear part is `1`** (Rodier;
Mœglin–Waldspurger; Varma; Zelevinsky).  Let `C = L.glPart` be the general linear part of the Levi
subgroup `M(F)`, `ρ` an irreducible tempered unitary representation of `C`, and `θ` its character,
continuous on `C_reg`.  In every local expansion of `θ` at `1`, the coefficient of any regular
nilpotent orbit of `𝔠 = L.glLie` is `1`.

Sources (printed statements):
* R. Beuzart-Plessis, *A local trace formula for the Gan-Gross-Prasad conjecture for unitary
  groups: the archimedean case*, Astérisque 418 (2020), Prop. 4.8.1(i), p. 103, for `G` connected
  reductive: "Let `π ∈ Temp(G)`. Then, for all `O ∈ Nil_reg(g)`, we have `c_{π,O}(1) = 1` if `π`
  has a Whittaker model of type `O`, `0` otherwise."  For split groups this is F. Rodier, *Modèle
  de Whittaker et caractères de représentations*, LNM 466 (1975), 151–171 (Thm. p. 161, Remarque 2
  pp. 162–163, and §VI p. 169 for `GL_n` without restriction on the local field); in general (with
  residue characteristic `≠ 2`) C. Mœglin & J.-L. Waldspurger, *Modèles de Whittaker dégénérés
  pour des groupes `p`-adiques*, Math. Z. 196 (1987), 427–452, Thm. I.16 and Cor. I.17, p. 440.
* Beuzart-Plessis, op. cit., proof of Prop. 11.5.1(i), p. 249, for a product of general linear
  groups: "It only remains to see that `c_{σ^{GL}}(1) = 1`. But this follows from Proposition
  4.8.1(i), since every tempered representation of a general linear group admits a Whittaker model
  (cf. [64] Theorem 9.7)."
* Reference [64] is A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups II. On
  irreducible representations of `GL(n)`*, Ann. Sci. ÉNS (4) 13 (1980), 165–210:
  Thm. 9.3 (p. 198, credited to I. N. Bernstein): the irreducible quasi-square-integrable
  representations are the `⟨Δ⟩^t`, `Δ` a segment (the converse is stated there with "The proof is
  omitted"); Thm. 9.7(a) (p. 199): for `a = {Δ_1, …, Δ_r}`, `⟨Δ_1⟩^t × ⋯ × ⟨Δ_r⟩^t` is
  non-degenerate, and irreducible iff no two of the `Δ_i` are linked.
* J.-L. Waldspurger, *La formule de Plancherel pour les groupes `p`-adiques (d'après
  Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Prop. III.4.1(i), p. 269: every
  irreducible admissible tempered representation is a subquotient of a representation parabolically
  induced from an irreducible square-integrable representation of a Levi subgroup.
* S. Varma, *On a result of Moeglin and Waldspurger in residual characteristic 2*, Math. Z. 277
  (2014), 1027–1048, Thm. 1, p. 1041 (removing the residue-characteristic `≠ 2` hypothesis of
  Mœglin–Waldspurger for every smooth finite-length representation); Remark 4, pp. 1039–1040 (effect
  of scaling the invariant form on the nilpotent orbits).

Hypothesis and conclusion map:
* `hnd : (restrictForm L.glLie d.bilin).Nondegenerate` is the standing nondegeneracy hypothesis on
  the normalizing invariant form `B` on `𝔠` (Harish-Chandra 1999, p. 2; Beuzart-Plessis §1.6,
  p. 30); for a degenerate form `jHat` would be an arbitrary choice.  It holds whenever there is a
  Levi map (`FlagLeviDatum.IsLeviMap.restrictForm_glLie_nondegenerate`, with nondegeneracy on
  `L.glLieZero` from `isIdealSum_levi`).
* `hρ : IsTempered ρ` corresponds to "`π ∈ Temp(G)`" (Beuzart-Plessis, Prop. 4.8.1(i), p. 103;
  proof of Prop. 11.5.1(i), p. 249).
* `hθ : IsCharacterOf ρ θ` and `hcont : ContinuousOn θ (regularSet L.glPart L.glLie)` supply the
  character function `θ_ρ` (existence of `θ` is not asserted by this axiom).
* `hc : HasGermExpansion L.glPart L.glLie d.bilin ψ θ 1 c` supplies a local expansion at `1`
  (existence of an expansion is not asserted by this axiom).
* `hO : O ∈ NilReg _ _` and conclusion `c O = 1` correspond to "`for all O ∈ Nil_reg(g), c_{π,O}(1)
  = 1`" (Beuzart-Plessis, Prop. 4.8.1(i), p. 103; p. 249).

Steps from the sources to this statement (identifications):
1. *The group.*  `C = L.glPart` is `∏_i GL(Z_i/Z_{i-1}) × F^× × F^×`, where the `Z_i` are the
   steps of the two isotropic flags (M. Asgari, *Local L-functions for split spinor groups*, Canad.
   J. Math. 54 (2002), 673–693, §2), the group of `F`-points of a split connected reductive group
   with Lie algebra `𝔠 = L.glLie`.
2. *Tempered implies generic.*  By Waldspurger 2003, Prop. III.4.1(i), p. 269, an irreducible
   tempered `ρ` is a subquotient of a representation induced from a square-integrable one.  On each
   `GL(Z_i/Z_{i-1})` factor, by Zelevinsky Thm. 9.3, p. 198, the inducing representation is
   `⟨Δ_1⟩^t ⊗ ⋯ ⊗ ⟨Δ_r⟩^t` with each `Δ_j` centred at a unitary supercuspidal representation; two
   such segments are never linked, so by Zelevinsky Thm. 9.7(a), p. 199, the induced
   representation is irreducible and non-degenerate.  A character of the central torus `F^× × F^×`
   does not affect Whittaker models.
3. *One regular nilpotent orbit.*  In `𝔤𝔩_n(F)` the regular nilpotent matrices form a single
   `GL_n(F)`-orbit (and `0` is the sole nilpotent element of the centre `F × F`), so `𝔠` has a
   unique regular nilpotent orbit, there is a unique Whittaker datum, and "of type `O`" holds
   automatically.
4. *Every expansion.*  The regular nilpotent coefficients of a local expansion are unique
   (Harish-Chandra 1999, Cor. 5.10, p. 36; Beuzart-Plessis §4.5, p. 96), so the conclusion holds
   for every expansion `c` of `θ` at `1`.
5. *Normalization and scale invariance.*  The value `1` depends on the Kirillov orbit-measure and
   self-dual Fourier-transform normalizations of `LocalGroups.IsOrbitMeasure` (as for
   `rodier_germ_one`).  Rescaling the invariant form `b` by `λ ∈ F^×` replaces `O` by `λ⁻¹ O`
   (Varma, Remark 4, pp. 1039–1040), and the unique regular nilpotent orbit of `𝔠` is stable under
   scaling, so the powers of `2` by which `d.bilin` differs from the matrix trace form on `𝔤𝔩` are
   harmless.

Not literally printed in the sources:
* The converse half of Zelevinsky Thm. 9.3 (p. 198, Bernstein) is printed without proof ("The
  proof is omitted"); Beuzart-Plessis p. 249 cites Thm. 9.7 directly for tempered representations
  of `GL_n` being generic.
* The algebraic-group identification `L.glPart ≅ ∏_i GL(Z_i/Z_{i-1}) × F^× × F^×` (Asgari §2),
  the equivalence of our weak-containment `IsTempered` with matrix-coefficient temperedness, and
  the Kirillov/self-dual normalization matching `LocalGroups.IsOrbitMeasure` are checked in the
  docstring rather than formalized.

**The hypothesis `hρ : IsTempered ρ`.**  Used through step 2; it cannot be weakened to
`ρ.IsIrreducible` (on `GL_n(F)` for `n ≥ 2`, the trivial representation is irreducible unitary and
has regular nilpotent germ `0`). -/
axiom rodier_germ_one_glPart {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (ψ : NontrivialAddChar F) (L : d.FlagLeviDatum)
    (hnd : (restrictForm L.glLie d.bilin).Nondegenerate)
    (ρ : UnitaryRep ↥L.glPart) (hρ : IsTempered ρ)
    (θ : ↥L.glPart → ℂ) (hθ : IsCharacterOf ρ θ)
    (hcont : ContinuousOn θ (regularSet L.glPart L.glLie))
    (c : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ)
    (hc : HasGermExpansion L.glPart L.glLie d.bilin ψ θ 1 c)
    (O : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)))
    (hO : O ∈ NilReg _ _) : c O = 1

end GSpinGGP
