/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.GGP.ParIndSmooth

/-!
# Cited results: tempered representations and induction from square-integrable ones (Waldspurger)

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, specialized to
`G = GSpin(W) × GSpin(V)`:

* `waldspurger2003_prop_III_4_1_i` — Prop. III.4.1(i), p. 269, with its proof: an irreducible
  tempered representation embeds in some `I_P^G(ω)`, `ω` irreducible square-integrable on a Levi
  subgroup of `P`.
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

The two axioms use the following identifications.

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
  relations (§III.1 (3), p. 265) the `L²` norm of `⟨ω(·) v, w⟩` is `d(ω)^{-1/2} ‖v‖ ‖w‖`, so the map
  `(v, w) ↦ ⟨ω(·) v, w⟩` from `E × E` to `L²` is continuous and extends to the completion
  (Beuzart-Plessis, Astérisque 418, §2.2, p. 44, states the relations for all vectors of the Hilbert
  space).

**Three cases.**  Both axioms are non-archimedean, as their source is, and have real counterparts,
in terms of `(𝔤, K)`-modules and with the `ν ∈ i𝔞*` kept apart from the square-integrable
representation of `⁰M`.  For the first: N. R. Wallach, *Real reductive groups I*, Prop. 5.2.5,
p. 142 (an irreducible tempered `(𝔤, K)`-module is a summand of some `I_{P,σ,iν}`;
"square-integrable" is there "rapidly decreasing").  For the second: *Real reductive groups II*,
Cor. 12.5.4, p. 161, for `ν` off the root hyperplanes, and Thm 13.6.1, p. 249, for the general case
(a spanning set of the commutant of `I_{P,σ,iν}` indexed by the stabilizer of `(σ, iν)` in `W(A)`).
-/

noncomputable section

namespace GSpinGGP

/-- **Irreducible tempered representations embed in representations induced from
square-integrable ones** (Waldspurger 2003, Prop. III.4.1(i), p. 269, and its proof).

"Proposition III.4.1. Soit `π` une représentation admissible irréductible et tempérée de `G`.
Alors: (i) il existe un sous-groupe parabolique semi-standard `P = MU` de `G` et une représentation
admissible irréductible de carré intégrable `ω` de `M` tels que `π` soit sous-quotient de
`I_P^G ω`; […]"

**Steps.**

1. *From subquotient to subrepresentation.*  The statement says "sous-quotient"; the proof gives
   more: "Par réciprocité de Frobenius `Hom_G(V, I_P^G E) ≠ {0}`. D'où (i)."  (`V` and `E` are the
   spaces of `π` and `ω`.)  A nonzero `G`-map from the irreducible `V` is injective.  The proof of
   (ii) says the same from the statement of (i): "Remarquons que l'induite d'une représentation de
   carré intégrable est unitaire donc semi-simple. Un sous-quotient est donc aussi sous-module et
   quotient."
2. *Temperedness.*  P. 265 (§III.2): an admissible `π` is tempered if its coefficients lie in
   `𝒜^w(G)`, that is, `|f(g)| ≤ c Ξ(g) (1 + σ(g))^r` for some `c`, `r`.  In Lean `IsTempered π` says
   that the unitary representation `π` is irreducible and weakly contained in the left regular
   representation; the bound, with `r = 0`, is then the theorem
   `IwasawaDecomp.exists_norm_coeff_le_of_mem_smoothVectors`.  The representation on `π^∞` is
   irreducible and admissible (Cartier, as in (c) of the module docstring).
3. *The inducing data*: (a), (b) and (c) of the module docstring.  The pair `(P, ω)` gives `L`, and
   `D` with the flags of `L`, a compact `D.K` with `G = P K` (the Iwasawa decomposition, p. 240),
   and `D.σ` the completion of `ω`, carried to `P/U`.

The case `P = G`, `ω = π` is included. -/
axiom waldspurger2003_prop_III_4_1_i {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (π : UnitaryRep ↥d.G) (hπ : IsTempered π) :
    ∃ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M),
      L.IsSquareIntegrable (D.leviRep hL) ∧
        ∃ f : (smoothRep π).IntertwiningMap D.smoothInd, Function.Injective f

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
