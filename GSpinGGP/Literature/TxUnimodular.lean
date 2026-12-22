/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxHarmonic

/-!
# Unimodularity of the centralizer `T_x(F)` (cited: Renard)

For a `p`-adic field `F`, a GGP datum `d : GGPData F`, and a semisimple element
`x ∈ GSpin(W)(F)`, the subgroup `T_x = d.torusOf x` (`GGP/Triple.lean`,
`TraceFormula/TxHarmonic.lean`) is the group of `F`-points of the connected reductive algebraic
group `Z_{GSpin(W''_x)}(x)`, hence unimodular by Renard, *Représentations des groupes réductifs
p-adiques*, V.5.4, Proposition.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Unimodularity of `T_x(F)` for semisimple `x`** (derived axiom: a printed statement for an
arbitrary connected reductive `p`-adic group, whose algebraic-group hypotheses are checked for
`T_x` in this docstring).

**Printed source.**  D. Renard, *Représentations des groupes réductifs p-adiques*, draft dated
31 juillet 2008 (published as *Cours Spécialisés* 17, SMF 2010), **V.5.4, Proposition**, draft
p. 185 (proof pp. 185–186; also stated in V.2.1, draft p. 158):

> "V.5.4. Calculs de fonctions modulaires. — On a fixé une mesure de Haar à gauche `μ_G` sur `G`.
> Proposition. — Le groupe `G` est unimodulaire."

Standing hypotheses of Chapter V:
* **V.1, draft p. 156**: `F` is a `p`-adic field ("une extension finie de `ℚ_p`"), matching
  `[PAdicField F]` (classically, a `PAdicField` is a finite extension of some `ℚ_p`, and its norm
  defines the same topology; no condition on the residue characteristic).
* **V.2.1, draft pp. 157–158**: `𝔾` is a connected reductive linear algebraic group defined over
  `F` ("Soit `𝔾` un groupe algébrique linéaire connexe défini sur `𝔽` et notons `G` le groupe de
  ses points sur `𝔽`... Si `R_u(𝔾)` est trivial, le groupe `𝔾` est dit réductif"), embedded
  algebraically over `F` in `GL_N`, with `G = 𝔾(F)` carrying the induced topology from `GL_N(F)`
  ("Cette topologie ne dépend pas du choix du plongement dans un `GL_N(𝔽)`. De plus, si `𝔾` est
  réductif, `G` est unimodulaire").
* **V.3, draft p. 165** (standing hypothesis of V.3–V.5): "Soit `𝔾` un groupe algébrique
  connexe, réductif, défini sur `F` et posons `G = 𝔾(F)`".
* **II.3.7, draft p. 70**: "Un groupe `G` tel que `δ_G` est identiquement égal à `1` est dit
  unimodulaire", where `r(g) · μ_G = δ_G(g) μ_G` and (Proposition (ii)) `δ_G⁻¹ μ_G` is
  right-invariant; thus unimodularity is `(Measure.haar : Measure G).IsMulRightInvariant`.

**Identification steps.**
1. **`T_x = Z_{GSpin(W''_x)}(x)` as an `F`-algebraic group.**  Since `x` is semisimple (`hss`),
   `W'_x = ker(P(x) − 1)` is nondegenerate (`isNondeg_fixedSub_of_isSS`), so
   `W = W'_x ⊕^⊥ W''_x` with `W''_x = (W'_x)^⊥` nondegenerate over `F`.  `GSpin(W''_x)` is a
   connected reductive algebraic group over `F`, embedded as a closed `F`-subgroup of `GSpin(W)`
   (Emory–Takeda, *Contragredients and a multiplicity one theorem for general spin groups*,
   arXiv:2104.04814v4, p. 2 (reductive), §2.2 p. 7 (connected), Prop. 2.9 p. 10 (inclusion);
   Thesis §5.1.2).  On `F`-points,
   `{g ∈ GSpin(W)(F) | P(g)|_{W'_x} = id} = GSpin(W''_x)(F)`: every element of `GSpin(W''_x)`
   is an even product of vectors in `W''_x` (Emory–Takeda, Lemma 2.4 p. 8) and commutes with
   `W'_x = (W''_x)^⊥` (Lemma 2.1 p. 7); conversely, if `g ∈ GSpin(W)` fixes `W'_x` pointwise, then
   `P(g)` preserves `W''_x` with determinant `1` there, so by surjectivity of
   `P : GSpin(W''_x) → SO(W''_x)` (Emory–Takeda, §2.2 p. 8; proved here as
   `gspin_specP_surjective_SO`) some `g'' ∈ GSpin(W''_x)` has `P(g'') = P(g)` on `W`, whence
   `g = c g'' ∈ GSpin(W''_x)` with `c ∈ ker P = GL_1 ⊆ GSpin(W''_x)` (`ker_specP`).  In particular
   `x ∈ GSpin(W''_x)(F)`, and `x` is semisimple in `GSpin(W''_x)` because left multiplication by
   `x` on `C(W)` is semisimple (`hss`) and stabilizes `C(W''_x)`.  Thus `T_x := Z_{GSpin(W''_x)}(x)`
   is a closed `F`-subgroup of `GSpin(W''_x)` (smooth in characteristic `0` by Cartier's theorem:
   Milne, *Algebraic Groups* iAG v2.00 notes, Thm. 3.38 p. 62) whose group of `F`-points is
   `↥(d.torusOf x) = {g ∈ GSpin(W)(F) | g x = x g ∧ P(g)|_{W'_x} = id}`.
2. **`T_x` is connected and reductive.**  Over `F̄`, the identity component `T_x°` of the
   centralizer of a semisimple element in a connected reductive group is reductive
   (Malle–Testerman, *Linear Algebraic Groups and Finite Groups of Lie Type*, CUP 2011, Thm. 14.2
   p. 112; Humphreys, *Conjugacy Classes in Semisimple Algebraic Groups*, AMS 1995, §2.2 p. 26).
   `dim W''_x` is even: `P(x)` has determinant `1` and no eigenvalue `1` on `W''_x`, its
   eigenvalues `λ ≠ ±1` pair with `λ⁻¹`, so `−1` has even multiplicity (`dim W''_x ≠ 1` is also
   `finrank_movedSub_ne_one`).  If `dim W''_x = 0`, `GSpin(W''_x) = GL_1`; if `dim W''_x = 2`, it
   is a torus (Emory–Takeda, §2.4 p. 9); the derived group is trivial in both cases.  If
   `dim W''_x ≥ 4`, then over `F̄` `GSpin(W''_x) = GL_1 · Spin(W''_x)` with `GL_1` central and
   `Spin(W''_x)` semisimple, so the derived group is `Spin(W''_x)`, which is simply connected
   (Malle–Testerman, Ex. 9.16(4) p. 72: "The orthogonal groups of simply connected type are the
   so-called spin-groups `Spin_n`"; Table 9.2 p. 72 for type `D_n`, `n ≥ 3`; for `dim W''_x = 4`
   this is the classical `Spin_4 ≅ SL_2 × SL_2`, simply connected of type `A_1A_1`, p. 119).
   By Steinberg's connectedness
   theorem (Malle–Testerman, Thm. 14.16(a) p. 117 — stated there without proof, citing Carter
   Thm. 3.5.6; Humphreys, §2.11 p. 33, proved there for simply connected semisimple groups, and
   passing from `Spin` to `GSpin = GL_1 · Spin` is immediate since `GL_1` is central; the concrete
   centralizer description `Z_{GSpin(W''_x)}(x)(K) = P⁻¹(Z_{SO(W''_x)}(P x)°)(K)` is also proved
   over every field of characteristic `0`, including `F̄`, in `steinberg_centralizer_connected`),
   `T_x` is connected.  Hence `T_x` is a connected reductive algebraic group defined over `F`
   (Milne, §3.29 p. 61; Renard, V.2.1 p. 157).
3. **Topology and Haar measure.**  `↥(d.torusOf x)` carries the subspace topology from
   `(CliffordAlgebra d.QW)ˣ` (units of the finite-dimensional `F`-algebra `C(W)`).  Left
   multiplication `g ↦ L_g` embeds `C(W)^×`, and hence `T_x`, as a closed `F`-subgroup of
   `GL(C(W))` inducing the same topology; by Renard V.2.1 (draft p. 158) this agrees with the
   topology from any faithful `F`-embedding into `GL_N`.  `Measure.haar` is a left Haar measure on
   `↥(d.torusOf x)`, so Renard V.5.4 gives
   `(Measure.haar : Measure ↥(d.torusOf x)).IsMulRightInvariant`.

The statement is no stronger than Renard V.5.4: it retains `[PAdicField F]` and semisimplicity
`hss` of `x`.  Unimodularity of the quotient `T_x(F)/F^×` (`d.TorusQuot (d.torusOf x)`) is proved
from this axiom in `TraceFormula/HDescentUnimod.lean`
(`isMulRightInvariant_haar_torusQuot_torusOf`). -/
axiom renard_isMulRightInvariant_haar_torusOf (d : GGPData F) (x : ↥(GSpin d.QW))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (Measure.haar : Measure ↥(d.torusOf x)).IsMulRightInvariant

end GSpinGGP
