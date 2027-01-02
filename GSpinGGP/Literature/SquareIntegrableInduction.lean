/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.GGP.ParIndLevi

/-!
# Cited results: tempered representations and induction from square-integrable ones (Waldspurger)

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, specialized to
`G = GSpin(W) × GSpin(V)` and, for the first statement, to its Levi quotients:

* `waldspurger2003_prop_III_4_1_i` — Prop. III.4.1(i), p. 269, with its proof, for the Levi
  quotient `M_Q = Q/U_Q` of a parabolic subgroup `Q` of `G`: an irreducible tempered representation
  of `M_Q` embeds in some `I_{P/U_Q}^{M_Q}(ω)`, `P ⊆ Q`, `ω` irreducible square-integrable on a Levi
  subgroup of `P`.  For `Q = G` this is the statement for `G`
  (`GGPData.exists_injective_smoothInd_of_isTempered`).
* `waldspurger2003_prop_III_4_1_ii` — Prop. III.4.1(ii), p. 269, with a statement of
  Harish-Chandra quoted by Beuzart-Plessis: two representations `I_P^G(ω)`, `I_{P'}^G(ω')` of this
  kind with a common irreducible constituent are isomorphic.
* `waldspurger2003_prop_IV_2_2_i` — Prop. IV.2.2(i), p. 284: `I_P^G(ω)` is irreducible when `ω` is
  irreducible, square-integrable and `G`-regular.

## The source's setting, and the common identifications

P. 238 (§I.1): "On note `F` un corps local non archimédien de corps résiduel fini `𝔽_q`"; "Soit
`G` un groupe linéaire algébrique réductif et connexe" (over `F`; `G` also denotes its group of
`F`-points).  A `PAdicField F` is such a field.  Parabolic subgroups are semi-standard: they contain
a fixed maximal split torus `A_0`; every parabolic subgroup is conjugate to one of these.  `A_M` is
the largest split torus in the centre of `M` (p. 239).  `I_P^G V` (p. 243) is the space of the
functions `f : G → V` right invariant under an open subgroup with
`f(mug) = δ_P(m)^{1/2} π(m) f(g)`, with `G` acting by right translation.

The axioms use the following identifications.

(a) *`P`, `M`, `A_M`.*  The parabolic subgroups of the connected reductive group
  `GSpin(W) × GSpin(V)` are the stabilizers `whittB F_W F_V` of pairs of isotropic flags, and the
  Levi subgroups of `P` are the `L.M` for the splittings `L` of the flags (`FlagLeviDatum`).  When a
  weight-`0` space is a hyperbolic plane the flag can be refined by one of its two isotropic lines
  without changing `P` and `M`, so every pair `(P, M)` comes from a `ReducedLeviDatum`; for such a
  datum `L.AMF` is `A_M(F)`.  `d.IsLevi D.FW D.FV L.M` says that `L.M` is a complement of the
  unipotent radical of `D.P`; the representation of `L.M` corresponding to `D.σ`, a representation
  of `P/U`, is `D.leviRep hL`.
(b) *`D.smoothInd` is `I_P^G(σ^∞)`*: functions with values in the smooth vectors `σ^∞` that satisfy
  the displayed equation and are right invariant under an open subgroup; `δ_P(p) = |det Ad(p)|_𝔲|`
  (steps 1 and 2 of the docstring of `casselman_isFiniteLength_smoothInd`).  It does not depend on
  the compact subgroup `D.K`.
(c) *Square-integrable representations.*  P. 263 (§III.1): "Soit `(π, V)` une représentation
  admissible de `G` admettant un caractère central unitaire. On dit que `π` est de carré intégrable
  si tous les coefficients de `π` sont de carré intégrable sur `A_G \ G`."  For `ω` a unitary
  representation of `M(F)` with `L.IsSquareIntegrable ω`, the representation on `ω^∞` is
  irreducible and admissible (P. Cartier's corollary of Bernstein's theorem, the axioms
  `cartier_smoothVectors_dense_admissible` and `cartier_admissible_leviQuot`), its central
  character is unitary, and its coefficients are the `m ↦ ⟨ω(m) v, w⟩`, `v, w ∈ ω^∞`, since the
  smooth dual of an admissible unitary representation is its complex conjugate.  So `ω^∞` is
  square-integrable in Waldspurger's sense.  Conversely, let `(ω, E)` be irreducible and
  square-integrable in Waldspurger's sense.  By Lemme III.1.3, p. 264 ("Toute représentation
  admissible de carré intégrable de `G` est unitaire et semi-simple") `E` carries an invariant
  scalar product.  Its completion is an irreducible unitary representation with smooth vectors `E`,
  and all its coefficients are square-integrable modulo `A_M(F)`: by Schur's orthogonality
  relations (§III.1 (3), p. 265, stated there without proof with reference to Casselman's notes,
  Prop. 5.2.4, where it is proved) the `L²` norm of `⟨ω(·) v, w⟩` is `d(ω)^{-1/2} ‖v‖ ‖w‖`, so
  the map `(v, w) ↦ ⟨ω(·) v, w⟩` from `E × E` to `L²` is continuous and extends to the completion
  (Beuzart-Plessis, Astérisque 418, §2.2, p. 44, states the relations for all vectors of the Hilbert
  space).

**Three cases.**  The axioms are non-archimedean, as their source is, and have real counterparts,
in terms of `(𝔤, K)`-modules and with the `ν ∈ i𝔞*` kept apart from the square-integrable
representation of `⁰M`:

* `waldspurger2003_prop_III_4_1_i`: N. R. Wallach, *Real reductive groups I*, Prop. 5.2.5,
  p. 142 (an irreducible tempered `(𝔤, K)`-module is a summand of some `I_{P,σ,iν}`;
  "square-integrable" is there "rapidly decreasing").  It is printed (§5.1.1, p. 138) for real
  reductive groups with `G⁰ = ⁰(G⁰)`, so without split centre.  For `M_Q(ℝ)`, and for `G(ℝ)`, apply
  it to `⁰M_Q`, where `M_Q(ℝ) = ⁰M_Q × A`, and let `A` act by the unitary central character.
* `waldspurger2003_prop_III_4_1_ii`: A. W. Knapp, *Representation theory of semisimple groups*,
  Thm 14.90 ("Langlands Disjointness Theorem"), p. 613: two characters induced from discrete series
  "that have an irreducible constituent in common" are equal, with conjugate data.  The results
  around it (Thms 14.88 and 14.91) are for linear connected reductive groups with compact centre.
  This does not include `GSpin(W) × GSpin(V)`, whose centre is not compact, so the real case needs a
  version for such groups.  The sentence of Beuzart-Plessis used in this axiom is printed for `F`
  p-adic and `F = ℝ` alike.
* `waldspurger2003_prop_IV_2_2_i`: *Real reductive groups II*, Cor. 12.5.4, p. 161, for `ν` off the
  root hyperplanes, and Thm 13.6.1, p. 249, for the general case (a spanning set of the commutant of
  `I_{P,σ,iν}` indexed by the stabilizer of `(σ, iν)` in `W(A)`).
-/

noncomputable section

namespace GSpinGGP

/-- **Irreducible tempered representations embed in representations induced from
square-integrable ones** (Waldspurger 2003, Prop. III.4.1(i), p. 269, and its proof), for the Levi
quotient `M_Q = Q/U_Q` of a parabolic subgroup `Q` of `GSpin(W) × GSpin(V)`.

"Proposition III.4.1. Soit `π` une représentation admissible irréductible et tempérée de `G`.
Alors: (i) il existe un sous-groupe parabolique semi-standard `P = MU` de `G` et une représentation
admissible irréductible de carré intégrable `ω` de `M` tels que `π` soit sous-quotient de
`I_P^G ω`; […]"

Here `G` is any connected reductive group over `F` (p. 238: "Soit `G` un groupe linéaire algébrique
réductif et connexe"), and the proposition is applied to the group `M_Q`.

**Steps.**

1. *The group.*  `M_Q(F) = d.LeviQuot QW QV` is, with its topology, the group of `F`-points of a
   connected reductive group over `F`, a Levi subgroup of `Q`: steps 1–3 of the docstring of
   `cartier_admissible_leviQuot` (P. Cartier, *Representations of p-adic groups: a survey*,
   p. 127).
2. *From subquotient to subrepresentation (and proof dependencies).*  The statement says
   "sous-quotient"; the proof, p. 269, gives more: "Par réciprocité de Frobenius
   `Hom_G(V, I_P^G E) ≠ {0}`. D'où (i)."  (`V` and `E` are the spaces of `π` and `ω`.)  A nonzero
   `G`-map from the irreducible `V` is injective.  The proof of (ii), p. 269, says the same from
   the statement of (i): "Remarquons que l'induite d'une représentation de carré intégrable est
   unitaire donc semi-simple. Un sous-quotient est donc aussi sous-module et quotient."  The proof
   on p. 269 invokes Lemme III.3.2 (proved p. 268), which in turn rests on Prop. III.1.1 (p. 263,
   stated without proof in Waldspurger 2003 with reference to Casselman's notes, Thm. 4.4.6, where
   it is proved); the Bruhat–Tits remark on `M ∩ K` (p. 240) and induction in stages (p. 243) used
   below are likewise recalled without proof in Waldspurger 2003.
3. *Temperedness.*  P. 265 (§III.2): an admissible `π` is tempered if its coefficients lie in
   `𝒜^w(G)`, that is, `|f(g)| ≤ c Ξ(g) (1 + σ(g))^r` for some `c`, `r`.  In Lean `IsTempered π`
   says that the unitary representation `π` is irreducible and weakly contained in the left regular
   representation; the bound, with `r = 0`, is then the theorem
   `IwasawaDecomp.exists_norm_coeff_le_of_mem_smoothVectors`.  That theorem is for any Iwasawa
   decomposition; for `M_Q` it is applied with the minimal parabolic subgroup `P_0/U_Q`, `P_0 ⊆ Q`
   minimal in `G`, and the image of `K ∩ Q` (p. 240: "le groupe `M ∩ K` vérifie relativement à `M`
   les mêmes propriétés que `K` relativement à `G`").  The representation on `π^∞` is irreducible
   and admissible (Cartier's corollary for `M_Q`, `cartier_admissible_leviQuot`).
4. *Parabolic subgroups of `M_Q`.*  They are the `P/U_Q` for the parabolic subgroups `P ⊆ Q` of
   `G`, and a Levi subgroup `M` of `P` is carried isomorphically to one of `P/U_Q` by `Q → M_Q`.
   Waldspurger uses this on p. 243 ("Si `P' = M'U'` est un sous-groupe parabolique semi-standard
   tel que `P ⊂ P'`, on a un isomorphisme `I_P^G V ≃ I_{P'}^G(I_{P∩M'}^{M'} V)`") and on p. 267
   ("Soit `P^M = M'U^M` un sous-groupe parabolique semi-standard de `M` […] Posons
   `P' = P^M U`").  Cartier, p. 127: "There exists then a parabolic subgroup `P₁` of `M` such that
   `P′ = P₁·N` and `(P₁, A′)` is a parabolic pair in `M`."  `A_M`, the largest split torus in the
   centre of `M` (p. 239), depends only on `M`, so that `ω` is square-integrable in the sense of (c)
   of the module docstring exactly when `L.IsSquareIntegrable (D.leviRep hL)`, for a reduced datum
   `L` with `L.M = M`.
5. *Flags of `P` that refine those of `Q`.*  Let `F_Q` be one of the two flags of `Q`, and `F_P` a
   flag of `P` in the same quadratic space, with largest member `X`.  If `X` is the preimage of an
   isotropic line of a hyperbolic plane `Y^⊥/Y`, where `Y` is the preceding member (or `0`), omit
   `X`; by (a) of the module docstring this changes neither the stabilizer nor its unipotent
   radical.  The members of `F_Q` are isotropic subspaces stable under `P`, as `P ⊆ Q`.  The
   isotropic subspaces stable under `P` are the members of `F_P` and, when `X^⊥/X` is a hyperbolic
   plane (`X` the largest member that is left, or `0`), the preimages of its two isotropic
   lines.  Indeed, let `S` be such a subspace and `Z` the largest member contained in it.  If `Z` is
   not the last member and `Z'` is the next one, the vectors of `Z^⊥/Z` fixed by the unipotent
   radical of `P` are those of `Z'/Z`, on which `P` acts irreducibly through `GL(Z'/Z)`, so
   `S ⊇ Z'`, a contradiction.  If `Z` is the last member, `S/Z` is an isotropic subspace of
   `Z^⊥/Z` stable under `SO(Z^⊥/Z)`, so it is `0` or an isotropic line of a hyperbolic plane.  The
   flag `F_Q` contains at most one of these two, because their sum is not isotropic.  So the members
   of `F_P` and `F_Q` together form a flag, with the same stabilizer and unipotent radical as `F_P`,
   by (a) again.  Hence `D` can be chosen with `D.FW.Refines QW` and `D.FV.Refines QV`.  The flags
   of `L` need not be those of `D`; only `d.IsLevi D.FW D.FV L.M` is asserted.
6. *The inducing data.*  `D.σ` is the completion of `ω`, carried to `P/U_P`, as in (c) of the
   module docstring, and `D.K` is a compact subgroup with `G = P K` (p. 240).
7. *Smooth induction.*  `D.smoothIndLevi hW hV` is `I_{P/U_Q}^{M_Q}(ω^∞)` of p. 243: the functions
   on `M_Q` with values in `ω^∞`, right invariant under an open subgroup, with
   `f(pg) = δ(p)^{1/2} ω(p) f(g)` for `p ∈ P/U_Q`; `δ` is the modular character of `P/U_Q`, with
   the convention of (b) of the module docstring, and `ω` is trivial on the unipotent radical
   `U_P/U_Q`.

The cases `P = Q`, `ω = π`, and `Q = G` are included. -/
axiom waldspurger2003_prop_III_4_1_i {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (QW : IsotropicFlag d.QW) (QV : IsotropicFlag d.QV)
    (π : UnitaryRep (d.LeviQuot QW QV)) (hπ : IsTempered π) :
    ∃ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
      (hW : D.FW.Refines QW) (hV : D.FV.Refines QV),
      L.IsSquareIntegrable (D.leviRep hL) ∧
        ∃ f : (smoothRep π).IntertwiningMap (D.smoothIndLevi hW hV), Function.Injective f

/-- **Representations induced from square-integrable ones with a common irreducible constituent are
isomorphic** (Waldspurger 2003, Prop. III.4.1(ii), p. 269, and Harish-Chandra, in Beuzart-Plessis,
Astérisque 418, §2.6, p. 51).

*Waldspurger*, p. 269: "Proposition III.4.1. Soit `π` une représentation admissible irréductible et
tempérée de `G`. Alors: (i) il existe un sous-groupe parabolique semi-standard `P = MU` de `G` et
une représentation admissible irréductible de carré intégrable `ω` de `M` tels que `π` soit
sous-quotient de `I_P^G ω`; (ii) si `(P = MU, ω)`, `(P' = M'U', ω')` sont deux couples vérifiant les
conditions de (i), il existe `s ∈ W^G` tel que `s·M = M'` et `sω ≃ ω'`."

*Beuzart-Plessis*, p. 51 (stated without proof), for a connected reductive group `G` over `F`:
"Let us define `𝒳_temp(G)` to be the set of isomorphism classes of tempered representations of
`G(F)` which are of the form `i_M^G(σ)` where `M` is a Levi subgroup of `G` and `σ ∈ Π₂(M)` is a
square-integrable representation. According to Harish-Chandra two such representations `i_M^G(σ)`
and `i_{M'}^G(σ')` are isomorphic if and only if the pairs `(M, σ)` and `(M', σ')` are conjugate
under `G(F)`."  Here `i_M^G(σ)` is the class of `i_P^G(σ)`, p. 45: "The isomorphism class of
`i_P^G(σ)` only depends on `M` and `σ` and not on `P`."

**Steps.**

1. *The inducing data and square-integrability*: (a), (b) and (c) of the module docstring, for
   `(L, D)` and `(L', D')`.
2. *`π` is tempered*, so that Prop. III.4.1 applies to it.  P. 265: "toute représentation de carré
   intégrable est tempérée"; Lemme III.2.3, p. 266: if `(π, V)` is an admissible tempered
   representation of `M`, "la représentation `(I_P^G π, I_P^G V)` de `G` est tempérée".  The
   coefficients of a subrepresentation are coefficients of `I_P^G V`: this representation is
   admissible (p. 243: "C'est une représentation admissible de `G`"), and a linear form on the
   subrepresentation fixed by a compact open `K` extends to one on `I_P^G V` fixed by `K`, through
   the projection onto the vectors fixed by `K`.  So the hypothesis is only that the unitary
   representation `π` is irreducible; then `π^∞` is irreducible and admissible (Cartier, as in (c)).
3. *Conjugacy.*  Waldspurger's `P` and `P'` are semi-standard: they contain one fixed maximal split
   torus `A_0`, and `M`, `M'` are their Levi subgroups containing `A_0` (p. 238).  The pairs here
   are arbitrary.  Each Levi subgroup contains a maximal split torus of `G`, and these are conjugate
   under `G(F)`; so there are `g, g' ∈ G(F)` such that `(gPg⁻¹, gMg⁻¹)` and `(g'P'g'⁻¹, g'M'g'⁻¹)`
   are semi-standard.  This changes neither the hypothesis nor the conclusion: `e ↦ e(g⁻¹ ·)` is an
   isomorphism from the representation induced from `(P, ω)` to the one induced from
   `(gPg⁻¹, gωg⁻¹)`, printed in Beuzart-Plessis, (2.4.6), p. 49 ("`A_P(g)` is the isomorphism
   `i_P^G(σ) ≃ i_{gPg⁻¹}^G(gσg⁻¹)` given by `(A_P(g)e)(γ) = e(g⁻¹γ)`"; for `d.parInd` it is the
   theorem `parInd_conj`), and the same formula is an isomorphism of the smooth inductions.
   So assume that both pairs are semi-standard.  `f` and `f'` make `π^∞` a subquotient of
   `I_P^G(ω^∞)` and of `I_{P'}^G(ω'^∞)`, so (ii) gives `s ∈ W^G = N_G(A_0)/M_0` with `s·M = M'` and
   `sω ≃ ω'`.  A representative of `s` in `G(F)` conjugates `(M, ω)` to `(M', ω')`; for irreducible
   unitary representations, equivalence of the smooth vectors is unitary equivalence (Schur's
   lemma).
4. *Isomorphism*: the "if" part of the sentence of Beuzart-Plessis.  It also follows from two other
   statements printed there: if `g` conjugates `(M, σ)` to `(M', σ')`, then
   `i_P^G(σ) ≃ i_{gPg⁻¹}^G(σ')` by (2.4.6), and `gPg⁻¹` and `P'` have the same Levi subgroup `M'`,
   so that `i_{gPg⁻¹}^G(σ') ≃ i_{P'}^G(σ')` by the sentence of p. 45.
5. *`d.parInd D` is his `i_P^G(σ)`*, p. 45: the completion of the space of continuous
   `e : G(F) → σ` with `e(mug) = δ_P(m)^{1/2} σ(m) e(g)` for the scalar product
   `∫_{P(F)\G(F)} (e(g), e'(g)) dg`.  In Lean the integral is over `D.K`; since `G = P K`, both are
   the `G(F)`-invariant positive linear form on the continuous functions with `f(pg) = δ_P(p) f(g)`,
   unique up to a scalar, so `D.K` and the choice of measures only rescale the norm (for `D.K` see
   also the theorem `parInd_isEquivalent_of_K`).  Isomorphic unitary representations are unitarily
   equivalent (polar decomposition).

The statement for a nonzero bounded intertwining operator `d.parInd D → d.parInd D'` is a theorem,
`GGPData.isEquivalent_parInd_of_intertwining` (`GGP/InducedIntertwining.lean`). -/
axiom waldspurger2003_prop_III_4_1_ii {F : Type} [NontriviallyNormedField F] [PAdicField F]
    {d : GGPData F} {π : UnitaryRep ↥d.G} (hπ : π.IsIrreducible)
    {L L' : d.ReducedLeviDatum} {D D' : d.ParIndData}
    {hL : d.IsLevi D.FW D.FV L.M} {hL' : d.IsLevi D'.FW D'.FV L'.M}
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) (hsq' : L'.IsSquareIntegrable (D'.leviRep hL'))
    (f : (smoothRep π).IntertwiningMap D.smoothInd) (hf : Function.Injective f)
    (f' : (smoothRep π).IntertwiningMap D'.smoothInd) (hf' : Function.Injective f') :
    (d.parInd D).IsEquivalent (d.parInd D')

/-- **Induction from a `G`-regular square-integrable representation is irreducible** (Waldspurger
2003, Prop. IV.2.2(i), p. 284).

"Proposition IV.2.2. Supposons `π` irréductible, de carré intégrable et `G`-régulière. Alors:
(i) `I_P^G π` est irréductible; […]"  Here `(π, V)` is an admissible representation of a Levi
subgroup `M` of `P`.

`G`-regular, p. 276 (§III.7): "Soient `P = MU` un sous-groupe parabolique semi-standard de `G` et
`ω ∈ E_2(M)`. Posons `W(G|M) = {s ∈ W^G ; s·M = M}/W^M`. Pour `s ∈ W(G|M)`, la classe `sω` est bien
définie. On dit que `ω` est `G`-régulière si `ω ≄ sω` pour tout `s ∈ W(G|M) − {1}`."

**Steps.**

1. *The inducing data and square-integrability*: (a), (b) and (c) of the module docstring.
2. *`G`-regularity.*  `W^G = N_G(A_0)/M_0`, and `n ↦ Ad(n)` induces `W(G|M) ≅ N_{G(F)}(M)/M(F)`: if
   `n` normalizes `M`, then `n A_0 n⁻¹` is a maximal split torus of `M`, hence `m n` normalizes
   `A_0` for some `m ∈ M(F)`.  Here `N_{G(F)}(M)` is the normalizer of the algebraic group `M`; it
   is also the normalizer of the group of points `M(F)`, since `M(F)` is Zariski-dense in the
   connected reductive group `M` (`F` is infinite, of characteristic `0`).  So `IsGRegular L.M ω`,
   which quantifies over `n ∈ N_{G(F)}(M(F)) ∖ M(F)`, is Waldspurger's condition; for irreducible
   unitary representations, equivalence of the smooth vectors is unitary equivalence (Schur's
   lemma).

`Representation.IsIrreducible` is: nonzero, with no invariant subspaces other than `0` and the whole
space.  For `P = G` the condition of `G`-regularity is empty (`isGRegular_of_normalizer_le`), and
the statement is the irreducibility of `σ^∞`. -/
axiom waldspurger2003_prop_IV_2_2_i {F : Type} [NontriviallyNormedField F] [PAdicField F]
    {d : GGPData F} (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) (hreg : IsGRegular L.M (D.leviRep hL)) :
    D.smoothInd.IsIrreducible

end GSpinGGP
