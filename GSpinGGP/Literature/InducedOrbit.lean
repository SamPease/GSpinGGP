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
half (the first conjunct) is stated without proof in Waldspurger; its proof combines:
(a) Lusztig–Spaltenstein induction over `F̄` (Collingwood–McGovern, *Nilpotent Orbits in Semisimple
Lie Algebras*, 1993, Thm. 7.1.1, Prop. 7.1.4(i)–(ii), Cor. 7.1.7, pp. 105–110): there is a unique
geometric orbit `ind̃_M^G(𝒪̄^M)` meeting `𝒪̄^M + 𝔲(F̄)` in a dense Zariski-open `P(F̄)`-orbit, and
`codim_𝔤 ind̃_M^G(𝒪̄^M) = codim_𝔪 𝒪̄^M`, so the regular orbit of `𝔪` induces the regular orbit of
`𝔤`;
(b) rational Borel reduction (Jantzen, *Nilpotent Orbits in Representation Theory*, 2004, §6.7,
Prop. (a) and eq. (1), p. 68): a regular nilpotent `X ∈ 𝔤(F)` lies in a unique Borel subalgebra
`𝔟_X`, which is therefore defined over `F` and `G(F)`-conjugate into an `F`-Borel `B ⊂ P`, giving
`g X g⁻¹ = Y + N ∈ (𝔲_B ∩ 𝔪)(F) ⊕ 𝔲(F)` with `Y` regular nilpotent in `𝔪(F)`; and
(c) `p`-adic openness (Mœglin–Waldspurger, *Modèles de Whittaker dégénérés pour des groupes
p-adiques*, Math. Z. 196 (1987), §II.1.3, p. 443; Kottwitz, Clay Math. Proc. 4 (2005), §3.2,
p. 406): in characteristic `0`, any `G(F)`-orbit in `ind̃_M^G(𝒪̄^M)` meeting `𝒪^M + 𝔲(F)` meets it
in a nonempty `p`-adic open subset.

Identifications from the printed statement to Lean (applied to the pair `(G_y, M_y)` for semisimple
`y ∈ L.Mamb`):
1. `G_y = Z_G(y)` is connected reductive, so `grpCentralizer d.G y = G_y(F)` and
   `lieCentralizer d.lie y = 𝔤_y(F)`.  `G = GSpin(W) × GSpin(V)` is connected reductive with simply
   connected derived subgroup `Spin(W) × Spin(V)` (trivial in dimension `≤ 2`), so `Z_G(y)` is
   connected (Steinberg, Mem. AMS 80 (1968), Thm. 8.1; concrete description proved without
   literature axioms in `steinberg_centralizer_connected'`, `GGP/Centralizers.lean`).  `IsSS` is
   semisimplicity in the faithful linear representation `G ⊆ (C(W) × C(V))ˣ` (Borel, *Linear
   Algebraic Groups*, I.4.4).
2. `M_y = Z_M(y)` is a connected reductive `F`-Levi subgroup of `G_y`, so
   `grpCentralizer L.Mamb y = M_y(F)` and `lieCentralizer L.lie y = 𝔪_y(F)`.  The flag splitting of
   `L` defines a `1`-dimensional split torus `S ⊂ A_M ⊂ G` with `L.Mamb = Z_G(S)(F)` and
   `L.lie = Lie(Z_G(S))(F)`.  Since `y ∈ L.Mamb`, `S ⊂ Z_G(y) = G_y`, hence `Z_M(y) = Z_{G_y}(S)`
   is connected reductive (Borel, Cor. 13.17; cf. Waldspurger, p. 16:
   `Z_M(x') ∩ G_{x'} = M_{x'}`).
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
