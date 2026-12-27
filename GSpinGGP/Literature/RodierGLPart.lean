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
  character `θ` at `1` has regular nilpotent germ coefficient `1` (Mœglin–Waldspurger; Varma;
  Rodier; Zelevinsky; Beuzart-Plessis Prop. 4.8.1(i) and proof of Prop. 11.5.1(i)).  Used in the
  proof of Thesis Prop. 7.4.1(i).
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
  has a Whittaker model of type `O`, `0` otherwise."  For every smooth irreducible (in particular
  every irreducible tempered) representation of a connected reductive `p`-adic group, this is
  C. Mœglin & J.-L. Waldspurger, *Modèles de Whittaker dégénérés pour des groupes `p`-adiques*,
  Math. Z. 196 (1987), 427–452, Thm. I.16 and Cor. I.17, p. 440 (assuming residue characteristic
  `≠ 2`, p. 427), together with S. Varma, *On a result of Moeglin and Waldspurger in residual
  characteristic 2*, Math. Z. 277 (2014), 1027–1048, Thm. 1, p. 1041 (removing the
  residue-characteristic restriction).  For split groups this extends F. Rodier, *Modèle de
  Whittaker et caractères de représentations*, LNM 466 (1975), 151–171, where the Théorème on
  p. 161 (under `char K = 0` and `p > 2μ + 1`) gives a limit formula for `dim Hom`, Remarque 2
  (pp. 162–163) states the germ equality for supercuspidal representations using an unpublished
  result, and §VI (p. 169) lifts the restriction on `K` for `GL_n` for Lemme 4 and the results
  deduced from it.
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

Hypothesis and conclusion map:
* `hnd : (restrictForm L.glLie d.bilin).Nondegenerate` is the standing nondegeneracy hypothesis on
  the normalizing invariant form `B` on `𝔠` (Harish-Chandra 1999, p. 2; Beuzart-Plessis §1.6,
  p. 29; Mœglin–Waldspurger, p. 427; Varma §2, p. 1031); for a degenerate form `jHat` would be an
  arbitrary choice.  It holds whenever there is a Levi map
  (`FlagLeviDatum.IsLeviMap.restrictForm_glLie_nondegenerate`, with nondegeneracy on `L.glLieZero`
  from `isIdealSum_levi`).
* `hρ : IsTempered ρ` corresponds to "`π ∈ Temp(G)`" (Beuzart-Plessis, Prop. 4.8.1(i), p. 103;
  proof of Prop. 11.5.1(i), p. 249).
* `hθ : IsCharacterOf ρ θ` and `hcont : ContinuousOn θ (regularSet L.glPart L.glLie)` supply the
  character function `θ_ρ` (existence of `θ` is not asserted by this axiom).
* `hc : HasGermExpansion L.glPart L.glLie d.bilin ψ θ 1 c` supplies a local expansion at `1`
  (existence of an expansion is not asserted by this axiom).
* `hO : O ∈ NilReg _ _` and conclusion `c O = 1` correspond to "`for all O ∈ Nil_reg(g), c_{π,O}(1)
  = 1`" (Beuzart-Plessis, Prop. 4.8.1(i), p. 103; p. 249).

Steps from the sources to this statement (identifications):
1. *The group.*  On each factor (`W` and `V`), an element of `C = L.glPart` acts trivially on the
   weight-zero subspace `W̃` (resp. `Ṽ`), so up to a scalar it comes from `GSpin` of the orthogonal
   complement `W̃^⊥` (resp. `Ṽ^⊥`), which is a sum of `r` hyperbolic planes, hence split of
   dimension `2r`; there it lies in the Levi subgroup stabilizing the isotropic flag of `Z_W`
   (resp. `Z_V`).  For `r = 0` this gives `F^×`; for `r = 1` (`GSpin` of a hyperbolic plane) it is
   the split torus `GL_1(F) × F^×`; for `r ≥ 2`, our `GSpin` of the split `2r`-dimensional space
   (defined inside the even Clifford algebra) is the quotient `(GL_1 × Spin_{2r})/{(1,1),(-1,c)}`
   of Asgari's Def. 2.3 (p. 678), and our subgroup is its Levi subgroup with `m_0 = 0`, isomorphic
   to `∏_i GL(Z_i/Z_{i-1}) × GSpin_0(F)` with `GSpin_0 = GL_1` (M. Asgari, *Local L-functions for
   split spinor groups*, Canad. J. Math. 54 (2002), 673–693, Def. 2.3 p. 678 and Thm. 2.7 p. 679).
   Thus `C` is `∏_i GL(Z_i/Z_{i-1}) × F^× × F^×`, the group of `F`-points of a split connected
   reductive group with Lie algebra `𝔠 = L.glLie`.
2. *Tempered implies generic.*  Under the product decomposition of step 1, `ρ^∞` decomposes as an
   external tensor product of irreducible admissible representations of the `GL(Z_i/Z_{i-1})`
   factors and a unitary character of `F^× × F^×` (`flath_tensor_decomposition`), each factor
   tempered (`IsTempered` implies the `Ξ`-bound on matrix coefficients of Beuzart-Plessis §2.2,
   p. 43, (2.2.3), by `IwasawaDecomp.exists_norm_coeff_le`
   (`HarmonicAnalysis/TemperedCoefficient.lean`), cf. M. Cowling, U. Haagerup & R. Howe, *Almost
   `L²` matrix coefficients*, J. reine angew. Math. 387 (1988), 97–110, Thm. 2, pp. 99–100).  The
   bound passes to each factor: `Ξ^C` is the product of the functions `Ξ` of the factors (and is
   `1` on the central torus), and a coefficient of an external tensor product is the product of
   coefficients, so fixing vectors with nonzero coefficient at `1` in the other factors and
   restricting to one factor gives the bound for that factor.  This is stronger than the condition
   `|f(g)| ≤ c Ξ(g)(1 + σ(g))^r` in the definition of Waldspurger 2003, §III.2, p. 265, so each
   factor is tempered in the sense of Waldspurger 2003.  On each `GL` factor, by Waldspurger 2003,
   Prop. III.4.1(i), p. 269, an irreducible admissible tempered representation is a subquotient of
   a representation parabolically induced from an irreducible square-integrable representation `ω`
   of a Levi subgroup.  By Zelevinsky Thm. 9.3, p. 198, `ω` is `⟨Δ_1⟩^t ⊗ ⋯ ⊗ ⟨Δ_r⟩^t`; since `ω`
   is square-integrable, each `⟨Δ_j⟩^t` has unitary central character, so
   `Δ_j = [ν^{-(k_j-1)/2} ρ_j, ν^{(k_j-1)/2} ρ_j]` with `ρ_j` unitary supercuspidal.  If `Δ_i` and
   `Δ_j` were linked, their union would be a segment containing neither as the whole, forcing
   `ρ_j ≅ ν^s ρ_i` with `s ≠ 0` real, impossible for two unitary representations.  Hence no two
   `Δ_j` are linked, so by Zelevinsky Thm. 9.7(a), p. 199, the induced representation is
   irreducible and non-degenerate, and equals the given factor.  A character of the central torus
   `F^× × F^×` does not affect Whittaker models.
3. *One regular nilpotent orbit.*  In `𝔤𝔩_n(F)` the regular nilpotent matrices form a single
   `GL_n(F)`-orbit (and `0` is the sole nilpotent element of the centre `F × F`), so `𝔠` has a
   unique regular nilpotent orbit, there is a unique Whittaker datum, and "of type `O`" holds
   automatically.
4. *Every expansion.*  The function `θ` and the character function `θ_ρ` of the source represent
   the same distribution, so they agree almost everywhere; both are continuous on the open set
   `C_reg(F)`, so they agree at every point of it.  For `X` regular near `0`, `expA F X` lies in
   `C_reg(F)`, so `hc` is a local expansion of `θ_ρ` at `1`.  For small `X ∈ 𝔠`, `expA F X ∈ C`
   (`FlagLeviDatum.eventually_expA_mem_glPart`, `TraceFormula/LeviProductGerm.lean`), so a local
   expansion `hc` constrains `θ` on a nonempty open neighbourhood of `0` in `𝔠`.  By linear
   independence of the `ĵ(O, ·)` on `V ∩ 𝔠_reg` for any open neighbourhood `V` of `0` in `𝔠` with
   the nondegenerate invariant form `d.bilin|_𝔠` (Harish-Chandra 1999, Cor. 5.10, p. 36;
   Beuzart-Plessis §4.5, p. 96), the regular nilpotent coefficients are uniquely determined, so the
   conclusion holds for every expansion `c` of `θ` at `1`.
5. *Normalization.*  The value `1` depends on the self-dual measure and the Kirillov orbit
   measures being taken for the same form and `ψ`; this is
   `LocalGroups.IsOrbitMeasure` / `LocalGroups.IsJHat` for `B = d.bilin|_𝔠` (as for
   `rodier_germ_one`).  The printed results hold for an arbitrary `G(F)`-invariant nondegenerate
   symmetric bilinear form (Beuzart-Plessis §1.6, p. 29: "Fix a `G(F)`-invariant nondegenerate
   bilinear form `B` on `g(F)`"; Mœglin–Waldspurger, p. 427; Varma §2, p. 1031), and `d.bilin|_𝔠`
   is one by `hnd`.  Thus no comparison with the matrix trace form is needed.  The bijection
   between regular orbits and Whittaker data depends on `B`, but `𝔠` has only one regular
   nilpotent orbit (step 3).

Not literally printed in the sources:
* The converse half of Zelevinsky Thm. 9.3 (p. 198, Bernstein) is printed without proof ("The
  proof is omitted"); Beuzart-Plessis p. 249 cites Thm. 9.7 directly for tempered representations
  of `GL_n` being generic.
* The algebraic-group identification `L.glPart ≅ ∏_i GL(Z_i/Z_{i-1}) × F^× × F^×` and the
  Kirillov/self-dual normalization matching `LocalGroups.IsOrbitMeasure` are checked in the
  docstring rather than formalized.

Used in the proof of Thesis Prop. 7.4.1(i).  **The hypothesis `hρ : IsTempered ρ`.**  Used through
step 2; it cannot be weakened to `ρ.IsIrreducible` (on `GL_n(F)` for `n ≥ 2`, the trivial
representation is irreducible unitary and has regular nilpotent germ `0`). -/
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
