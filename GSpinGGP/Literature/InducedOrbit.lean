/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLie
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.Foundations.InducedOrbit

/-!
# Induction of regular nilpotent orbits from a Levi subgroup (cited)

* `waldspurger_regular_isInducedFrom` — for a semisimple `y ∈ M(F)` of a flag Levi datum and a
  regular nilpotent orbit `O ∈ Nil_reg(𝔤_y)`, there exists a regular nilpotent orbit
  `O₁ ∈ Nil_reg(𝔪_y)` inducing `O` (`IsInducedFrom 𝔲_y O O₁`), and the `𝔪_y`-parts of any two
  elements of `O ∩ (𝔪_y + 𝔲_y)` are `M_y(F)`-conjugate.

Source: J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad,
2e partie : extension aux représentations tempérées*, arXiv:0904.0314, §2.3, p. 17 (inside the
proof of Lemme (ii), pp. 15–17). Used in the proof of Thesis Lemma 7.3.1.
-/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Existence and uniqueness of the regular nilpotent orbit of a Levi inducing a given regular
nilpotent orbit** (Waldspurger, arXiv:0904.0314, §2.3, p. 17, inside the proof of Lemme (ii),
pp. 15–17).

Setting of the source (§1.1, pp. 4–5; §2.3, pp. 14–17): `F` is a non-archimedean local field of
characteristic `0` (no restriction on residue characteristic), `G` is a connected reductive group
over `F`, `M` is an `F`-Levi subgroup of `G`, and `P = M U ∈ 𝒫(M)` is an `F`-parabolic subgroup
with unipotent radical `U` and Lie algebra `𝔭 = 𝔪 ⊕ 𝔲`.  For `𝒪^M ∈ Nil(𝔪)` and `𝒪 ∈ Nil(𝔤)`,
Waldspurger writes `[𝒪 : 𝒪^M] = 1` ("`𝒪` est incluse dans l'orbite induite de `𝒪^M`", pp. 14–15)
iff `𝒪 ∩ (𝒪^M + 𝔲(F))` contains a nonempty open subset of `𝒪^M + 𝔲(F)`.  On p. 17 he states:
"On peut supposer `M` et `G` quasi-déployés, sinon il n'y a pas d'orbites nilpotentes régulières
et la question est vide. Toute orbite nilpotente régulière `𝒪` de `𝔤(F)` apparaît dans l'orbite
induite d'une unique orbite nilpotente régulière `𝒪^M` de `𝔪(F)`. En effet, fixons `P ∈ 𝒫(M)` et
un sous-groupe de Borel `B` de `G` tel que `B ⊂ P`. Soient `Y, Y' ∈ 𝔪(F)`, `N, N' ∈ 𝔲(F)`,
supposons que `Y + N` et `Y' + N'` appartiennent à `𝒪`. [...] En écrivant `g = m u`, avec
`m ∈ M(F)` et `u ∈ U(F)`, on a alors `Y' = m Y m⁻¹`, c'est-à-dire que `Y` et `Y'` sont dans la
même orbite."

The uniqueness half (the second conjunct, giving uniqueness of `𝒪^M` as well as `M(F)`-conjugacy
of the `𝔪`-parts of any two elements of `𝒪 ∩ (𝔪(F) + 𝔲(F))`) is proved on p. 17.  The existence
half (the first conjunct) is **printed without proof in Waldspurger**: the "En effet" argument
quoted above proves uniqueness only.  It is used here as a printed ingredient stated without
proof, in the generality of §1.1 (any `F` of characteristic `0`, including residue
characteristic `2`, any connected reductive `G`).  What follows is its standard justification,
not a proof printed in the source; `F̄` is an algebraic closure of `F`.
(a) Rational Borel reduction.  Let `X ∈ 𝒪`.  Over `F̄`, a regular nilpotent element lies in
exactly one Borel subalgebra (Jantzen, *Nilpotent Orbits in Representation Theory*, 2004, §6.8,
Corollary, p. 69, from §6.7, Prop. (a) and eq. (1), p. 68; `G` connected reductive over an
algebraically closed field).  So the Borel subgroup `B_X` with `X ∈ Lie(B_X)` is stable under
`Gal(F̄/F)`, hence defined over `F` since `F` is perfect, and `G` is quasi-split.  The
`F`-parabolic `P` contains a minimal `F`-parabolic subgroup, which is then an `F`-Borel `B ⊂ P`,
and minimal `F`-parabolic subgroups are `G(F)`-conjugate (Borel–Tits, *Groupes réductifs*, Publ.
Math. IHÉS 27 (1965), Thm. 4.13(b), p. 90), so `g B_X g⁻¹ = B` for some `g ∈ G(F)`.  As the
nilpotent elements of a Borel subalgebra are those of its nilradical (Jantzen, §6.2, p. 63),
`X' := Ad(g) X ∈ 𝒪 ∩ 𝔲_B(F)`; decompose it along
`𝔲_B = (𝔲_B ∩ 𝔪) ⊕ 𝔲` as `X' = Y + N`.  For a maximal torus of `B ∩ M`, the simple roots of `M`
for `B ∩ M` are simple roots of `G` for `B` with root spaces in `𝔪`, so the simple-root criterion
(Jantzen, §6.7, eq. (1), p. 68), applied to `X'` in `G` and then to `Y` in `M`, shows that `Y` is
regular nilpotent in `𝔪(F)`.  Put `𝒪^M := Ad(M(F)) Y ∈ Nil_reg(𝔪)`.
(b) Zariski openness over `F̄`.  Let `𝒪̄^M := Ad(M(F̄)) Y` and `𝒪̄ := Ad(G(F̄)) X'`.  Every element
of `𝒪̄^M + 𝔲(F̄)` is nilpotent (it lies in `Ad(m)(𝔲_B ∩ 𝔪 + 𝔲)` for some `m ∈ M(F̄)`, since `M`
normalizes `𝔲`), and the regular nilpotent orbit `𝒪̄` is Zariski-open in the nilpotent cone of
`𝔤(F̄)` (Jantzen, §6.3, p. 64).  So `𝒪̄ ∩ (𝒪̄^M + 𝔲(F̄)) = Ω ∩ (𝒪̄^M + 𝔲(F̄))` for a Zariski-open
`Ω ⊂ 𝔤(F̄)`, and since a Zariski-open subset of `𝔤(F̄)` meets `𝔤(F)` in a `p`-adic open set,
`𝒪̄ ∩ (𝒪^M + 𝔲(F))` is open in `𝒪^M + 𝔲(F)`; it contains `X'`.  (For induced orbits in general:
Collingwood–McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, 1993, Thm. 7.1.1, p. 105,
Prop. 7.1.4, p. 108, Cor. 7.1.7, p. 110, over `ℂ` for semisimple Lie algebras, taken there
(p. 105) from Lusztig–Spaltenstein, *Induced unipotent classes*, J. London Math. Soc. (2) 19
(1979); Mœglin–Waldspurger, Math. Z. 196 (1987), p. 443, use the induced orbit over `F̄`, citing
Spaltenstein, *Classes unipotentes et sous-groupes de Borel*, LNM 946.)
(c) `p`-adic openness of `𝒪` in `𝒪̄(F) := 𝒪̄ ∩ 𝔤(F)`.  In characteristic `0` the truncated
exponential (a finite sum on nilpotent elements of the faithful representation) is a
`G`-equivariant isomorphism from the nilpotent variety of `𝔤` onto the unipotent variety of `G`,
defined over `F`; it maps `𝒪̄(F)` homeomorphically onto `O(γ)(F)`, `γ := exp X'`, and `G(F)`-orbits
onto `G(F)`-orbits.  Each `G(F)`-orbit in `O(γ)(F)` is open in `O(γ)(F)` (Kottwitz, *Harmonic
analysis on reductive p-adic groups and Lie algebras*, Clay Math. Proc. 4 (2005), §3.2, p. 406,
for any connected reductive `G` over a `p`-adic field, from the theory of `p`-adic manifolds in
Serre, *Lie Algebras and Lie Groups*; the same submersion argument applies directly to the orbit
map of `X'`).  So `𝒪` is open in `𝒪̄(F)`, and with (b), `𝒪 ∩ (𝒪^M + 𝔲(F))` is a nonempty open
subset of `𝒪^M + 𝔲(F)`, i.e. `[𝒪 : 𝒪^M] = 1`.  (The same openness statement for a general
induced orbit is asserted, without proof, inside the proof of Prop. II.1.3 of Mœglin–Waldspurger,
Math. Z. 196 (1987), p. 443, under the standing assumption there of residue characteristic
`≠ 2` (p. 427), in a section on split groups.)

Identifications from the printed statement to Lean (applied to the pair `(G_y, M_y)` for semisimple
`y ∈ L.Mamb`):
1. `G_y = Z_G(y)` is connected reductive, so `grpCentralizer d.G y = G_y(F)` and
   `lieCentralizer d.lie y = 𝔤_y(F)`.  `G = GSpin(W) × GSpin(V)` is connected reductive with simply
   connected derived subgroup `Spin(W) × Spin(V)` (trivial in dimension `≤ 2`), so `Z_G(y)` is
   connected (Steinberg's theorem: Malle–Testerman, *Linear Algebraic Groups and Finite Groups of
   Lie Type*, 2011, Thm. 14.16(a), p. 117, over an algebraically closed field; the concrete
   description is proved without literature axioms in `steinberg_centralizer_connected'`,
   `GGP/Centralizers.lean`).  `IsSS` is semisimplicity in the faithful linear representation
   `G ⊆ (C(W) × C(V))ˣ`, which is algebraic semisimplicity (Jordan decomposition; Borel, *Linear
   Algebraic Groups*).
2. `M_y = Z_M(y)` is a connected reductive `F`-Levi subgroup of `G_y`, so
   `grpCentralizer L.Mamb y = M_y(F)` and `lieCentralizer L.lie y = 𝔪_y(F)`.  The flag splitting of
   `L` defines a split torus `S ⊂ A_M ⊂ G` (trivial if both flags are empty, `1`-dimensional
   otherwise) with `L.Mamb = Z_G(S)(F)` and `L.lie = Lie(Z_G(S))(F)`.  Since `y ∈ L.Mamb`,
   `S ⊂ Z_G(y) = G_y`, hence `Z_M(y) = Z_{G_y}(S)` is connected reductive and a Levi subgroup of
   `G_y` (over `F̄`: Malle–Testerman, Cor. 8.13(a), p. 57, and Prop. 12.10, p. 100, over an
   algebraically closed field; cf. Waldspurger, p. 16: `Z_M(x') ∩ G_{x'} = M_{x'}`).  It is an
   `F`-Levi subgroup because `S` is `F`-split and `M_y` is the Levi factor of `P_y` in step 3.
3. `P_y = P ∩ G_y` is an `F`-parabolic subgroup of `G_y` with Levi `M_y` and unipotent radical
   `U_y = U ∩ G_y` whose Lie algebra is `lieCentralizer (d.unipLie L.FW L.FV) y`.  Both `P` and
   `P_y` are the parabolic subgroups associated to the same cocharacter into `S ⊂ G_y`, so
   `Lie(U_y) = Lie(U)^{Ad y} = lieCentralizer (d.unipLie L.FW L.FV) y`.
4. `NilReg` is the set of geometrically regular nilpotent orbits: `IsNilpotent` in the faithful
   representation `d.ambient` is algebraic nilpotency, and over the infinite characteristic-`0`
   field `F` the minimum `lieRank` of `dim 𝔤_X` is attained on regular semisimple `F`-points and
   equals the absolute rank.  Thus `NilReg` is empty iff `G_y` is not quasi-split (which holds iff
   `M_y` is not quasi-split), matching "la question est vide".
5. `IsInducedFrom` (`Foundations/InducedOrbit.lean`) is verbatim Waldspurger's condition
   `[𝒪 : 𝒪^M] = 1` for the subspace topology induced from `d.ambient`, which carries the finite-
   dimensional `F`-vector space module topology (`IsModuleTopology F d.ambient`). -/
axiom waldspurger_regular_isInducedFrom (d : GGPData F) (L : d.FlagLeviDatum)
    (y : d.ambientˣ) (hy : y ∈ L.Mamb) (hss : IsSS F (y : d.ambient))
    (O : NilOrbit (grpCentralizer d.G y) (lieCentralizer d.lie (y : d.ambient)))
    (hO : O ∈ NilReg _ _) :
    (∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁)) ∧
    (∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
      ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      Y + N ∈ Subtype.val '' nilOrbitSet O → Y' + N' ∈ Subtype.val '' nilOrbitSet O →
      ∃ m ∈ grpCentralizer L.Mamb y, (m : d.ambient) * Y * ((m⁻¹ : d.ambientˣ) : d.ambient) = Y')

end GSpinGGP
