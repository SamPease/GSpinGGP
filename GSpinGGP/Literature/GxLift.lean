/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaBP
import GSpinGGP.TraceFormula.ThetaFGlobal
import GSpinGGP.TraceFormula.StronglyCuspidal

/-!
# Lifts of strongly cuspidal functions from `G_x` to `G` (cited: Beuzart-Plessis, Prop. 5.7.1)

Beuzart-Plessis's Prop. 5.7.1, printed for an arbitrary connected reductive group, specialized to
`G = GSpin(W) × GSpin(V)` at the elliptic semisimple point `diag x`, with his `θ^{G_x}_φ` written
through the Levi data of `G` (`TraceFormula/GxThetaBP.lean`).

Sources.
* **BP**: R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for
  unitary groups: the archimedean case*, Astérisque 418 (2020), printed page numbers.  Setting,
  §1.1, p. 11: `F` is `p`-adic or `ℝ`, and "We fix, until the end of Chapter 5, a connected
  reductive group `G` over `F`."
* **W1**: J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de
  Gross–Prasad*, Compos. Math. 146 (2010) 1180–1290, printed page numbers.
* **BT II**: F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60
  (1984), page numbers of the article.
* **Tits**: J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33, Part 1
  (1979), 29–69.
* **BT65**: A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), 55–150.
* **Milne**: J. S. Milne, *Algebraic Groups* (course notes, v2.00, 2015).
-/

noncomputable section

open MeasureTheory Pointwise

namespace GSpinGGP

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Beuzart-Plessis Prop. 5.7.1 at `diag x`: lifting a strongly cuspidal function on `G_x` to
`G`** (derived axiom: a printed statement whose hypotheses and objects are identified with ours in
this docstring).

**Printed statement.**  BP §5.7, p. 121, Proposition 5.7.1: "Let `x ∈ G(F)_ell` be elliptic and
let `Ω_x ⊆ G_x(F)` be a `G`-good open neighborhood of `x` which is relatively compact modulo
conjugation.  Set `Ω = Ω_x^G`.  Then, there exists a linear map `S_scusp(Ω_x) → S_scusp(Ω)`,
`f ↦ f̃` such that (i) For all `f ∈ S_scusp(Ω_x)`, we have
`(θ_{f̃})_{x,Ω_x} = Σ_{z ∈ Z_G(x)(F)/G_x(F)} ᶻθ_f`.  (ii) There exists a function
`α ∈ C_c^∞(Z_G(x)(F)\G(F))` satisfying `∫_{Z_G(x)(F)\G(F)} α(g) dg = 1` and such that for all
`f ∈ S_scusp(Ω_x)` and all `g ∈ G(F)`, there exists `z ∈ Z_G(x)(F)` such that
`(ᶻᵍf̃)_{x,Ω_x} = α(g) f`."  The proof is printed there (pp. 122–125).

**Printed definitions used** (BP unless stated).
* p. 63: "an open subset `Ω_x ⊆ G_x(F)` is `G`-good if and only if the following conditions are
  satisfied • `Ω_x` is completely `Z_G(x)(F)`-invariant; • for all `y ∈ Ω_x`, we have
  `η_x^G(y) ≠ 0`; • for all `g ∈ G(F)`, the intersection `g⁻¹ Ω_x g ∩ Ω_x` is nonempty if and only
  if `g ∈ Z_G(x)(F)`", with (3.2.4) `η_x^G(y) = |det(1 − Ad(y))|_{𝔤/𝔤_x}|`, and "For every function
  `f` on `Ω`, we will denote by `f_{x,Ω_x}` the function on `Ω_x` defined by
  `f_{x,Ω_x}(y) = η_x^G(y)^{1/2} f(y)`."
* p. 31: "Closed invariant subsets are automatically completely `H(F)`-invariant."  P. 32: an
  invariant subset `L` is "compact modulo conjugation if it is closed and if there exists a
  compact subset `K` … such that `L = K^G`".
* p. 23: "If `F` is `p`-adic, we have … `S(G(F)) = C_c^∞(G(F))`."  §3.1, p. 57: `S(Ω)` is "the
  space of all functions `f ∈ S(G(F))` such that `Supp(f)^G ⊆ Ω`".  §5.1, p. 108: "We will say
  that a function `f ∈ C(G(F))` … is strongly cuspidal if `f^P = 0` … for every proper parabolic
  subgroup `P` of `G`", and "`S_scusp(Ω) = S(Ω) ∩ S_scusp(G(F))`".
* §5.2, p. 109: "For all `x ∈ G_reg(F)`, let us denote by `M(x)` the centralizer of `A_{G_x}` in
  `G`. … we set `θ_f(x) = (−1)^{a_G − a_{M(x)}} ν(G_x)⁻¹ D^G(x)^{−1/2} J^G_{M(x)}(x, f)`";
  Lemma 5.2.1 (ii): "The weighted orbital integral `J^G_M(x, f)` … doesn't depend on the choice of
  `K`" ("This is proved in [59] when `F` is `p`-adic", [59] = W1; W1 §5.2, p. 1195: "Soient `M`
  un Lévi de `G` et `K` un sous-groupe compact spécial de `G(F)` en bonne position relativement à
  `M`. … (i) L'intégrale orbitale pondérée `J_M(x, f)` ne dépend pas de `K`.").
* §1.10, p. 36: "Choose a maximal compact subgroup `K` of `G(F)` that is special in the `p`-adic
  case.  … For every `g ∈ G(F)`, the family `(H_P(g))_{P ∈ 𝒫(M)}` is a positive
  `(G, M)`-orthogonal set … the number `v_M(g)` … is just the volume in `𝒜_M^G` of the convex
  hull of the `H_P(g)`, `P ∈ 𝒫(M)`", and
  `J_M(x, f) = D^G(x)^{1/2} ∫_{G_x(F)\G(F)} f(g⁻¹ x g) v_M(g) dg`.  §1.1, p. 12: "We then extend
  the homomorphism `H_M` to a map `H_P : G(F) → 𝒜_M` by setting `H_P(g) = H_M(m_P(g))`.  This
  extension depends of course on the maximal compact `K` but its restriction to `P(F)` doesn't".
  W1 §1.1, p. 1185: "on dit que `K` est en bonne position relativement à `M` s'il existe un
  sous-tore déployé maximal `A ⊂ M` de sorte que `K` fixe un point spécial de l'appartement
  associé à `A` dans l'immeuble de `G`."
* §1.6, p. 30: `meas(𝒜_M/𝒜̃_{M,F}) = 1`; `d_c a` gives the maximal compact subgroup of `A_T(F)`
  measure `1`, "`d_c t` is the unique Haar measure on `T(F)` such that the quotient measure
  `d_c t/d_c a` gives `T(F)/A_T(F)` the measure 1", "`d_c t = ν(T) dt`".  W1 §1.2, p. 1186: "On
  munit `A_M^G` de la mesure pour laquelle le quotient `𝒜_M^G/proj_M^G(H_M(A_M(F)))` est de
  volume 1."
* Proof of 5.7.1, p. 124: "Let `y ∈ Ω_{x,reg}`.  Set `M(y) = Z_G(A_{G_y})` and
  `M(y)_x = Z_{G_x}(A_{G_y})`", and (5.7.9):
  `J_{M(y)}(y, f̃) = D^G(y)^{1/2} ∫_{G_y(F)\G(F)} f̃(g⁻¹ y g) v_{M(y)}(g) dg`
  `= ∫_{Z_G(x)(F)\G(F)} Σ_{z ∈ G_x(F)\Z_G(x)(F)} D^{G_x}(y)^{1/2}`
  `∫_{G_y(F)\G_x(F)} (ᵍf̃)_{x,Ω_x}(z⁻¹ g_x⁻¹ y g_x z) v_{M(y)}(g_x z g) dg_x dg`, followed by
  "Let `g ∈ G(F)`.  By (ii), up to translating `g` by an element of `Z_G(x)(F)`, we have
  `(ᵍf̃)_{x,Ω_x} = α(g) f`."  P. 125: the weights "depend on the choice of two maximal compact
  subgroup `K` and `K_x` of `G(F)` and `G_x(F)` which are special in the `p`-adic case".
* W1 §3.2, p. 1193: "Soit `M` un Lévi de `G` contenant `x`.  On a l'égalité `M_x = M ∩ G_x` et ce
  groupe est un Lévi de `G_x` : c'est le commutant de `A_M ⊂ G_x`.  On a `A_M ⊂ A_{M_x}`.  Pour
  `P = MU ∈ 𝒫(M)`, on a les égalités `P_x = P ∩ G_x`, `U_x = U ∩ G_x`, `P_x = M_x U_x` et `P_x`
  appartient à `𝒫(M_x) = 𝒫^{G_x}(M_x)`.  Inversement, soit `R` un Lévi de `G_x`.  Notons `R̄` le
  commutant de `A_R` dans `G`.  C'est un Lévi de `G`.  On a : (1) `x ∈ R̄(F)`, `R̄_x = R` et
  `A_{R̄} = A_R`."  W1 Lemme 6.2, p. 1205: "`x` est elliptique,
  c'est-à-dire que `A_{G_x} = A_G`".

**Convention for `ᵍf`.**  Here `ᵍf(y) = f(g⁻¹ y g)`.  BP §1.1, p. 13, writes "`ᵍf` the function
`f ∘ Ad(g)`"; the proof of 5.7.1 (p. 124, (5.7.9)) passes from `f̃(g⁻¹ y g)` to
`(ᵍf̃)_{x,Ω_x}(z⁻¹ g_x⁻¹ y g_x z)` (with `f̃(g⁻¹ y g)` read at `g_x z g`) and then uses (ii) at
  `g`, which is the reading
`ᵍf(y) = f(g⁻¹ y g)`; it is the one for which (ii) is compatible with
`α ∈ C_c^∞(Z_G(x)(F)\G(F))`, and it is the one stated in (ii) below:
`ᶻᵍf̃(y) = f̃((z g)⁻¹ y (z g))`.

**Identification steps.**
1. **Group and point.**  `G = GSpin(W) × GSpin(V)` is connected reductive.  `diag x` is semisimple
   (`hxss`) and, being in the closure of the elliptic regular set (`hell`), elliptic
   (`isEllipticSS_diag_of_mem_closure`), so `A_{G_x} = A_G` (W1 Lemme 6.2).
   `Z_G(diag x) = Subgroup.centralizer {d.diag x}` is connected (Steinberg; the derived group
   `Spin(W) × Spin(V)` is simply connected), so it is BP's `G_x`, the sum in (i) has the single
   term `z = 1`, and `Z_G(x)(F)\G(F) = G_x(F)\G(F)`.
2. **Domain.**  `IsGoodDomain` (`hgood`) says that `Ω_x` is open, closed and invariant in
   `G_x(F)`, that `η_x^G ≠ 0` on `Ω_x`, and that `g Ω_x g⁻¹ ∩ Ω_x ≠ ∅` only for `g ∈ Z_G(x)(F)`;
   closed and invariant gives completely invariant (BP p. 31), and with `hxΩ` (`Ω_x ≠ ∅`) these
   are BP's three conditions (p. 63) for a `G`-good open neighbourhood of `x`.  `hrc` gives a
   compact `K ⊆ G(F)` with `Ω_x ⊆ {g k g⁻¹ : g ∈ G_x(F), k ∈ K}`; for `y = g k g⁻¹ ∈ Ω_x`,
   `k = g⁻¹ y g ∈ K ∩ G_x(F)`, which is compact in `G_x(F)` (`G_x(F)` is closed in `G(F)`), so
   `Ω_x` is compact modulo conjugation in `G_x(F)` (BP p. 32), hence relatively compact modulo
   conjugation.
3. **`S_scusp(Ω_x)`.**  `S(Ω_x) = {φ ∈ C_c^∞(G_x(F)) : Supp(φ)^{G_x} ⊆ Ω_x}` (BP pp. 23, 57):
   `hφlc` gives local constancy on `G_x(F)`, `hφc` compact support in `G_x(F)` (closed in
   `G(F)`), and `hφΩ` with `hgood.isClosed` (also directly: the support of a locally constant
   function is closed) gives `Supp(φ|_{G_x}) ⊆ Ω_x`, hence `Supp(φ|_{G_x})^{G_x} ⊆ Ω_x` by
   `hgood.conj_mem`.  Strong cuspidality (BP p. 108) is `IsGxStronglyCuspidal`, which tests all
   pairs of isotropic flags with `diag x ∈ whittB FW FV` and `G_x ⊄ whittB FW FV`, through
   `∫_{(whittU FW FV ∩ G_x)(F)} φ(p u) du = 0` for `p ∈ (whittB FW FV ∩ G_x)(F)`.  Every proper
   parabolic subgroup `Q` of `G_x` is reached, so the hypothesis is not weaker than BP's.  `G_x` is
   connected reductive.  Let `S` be a maximal `F`-split torus of the radical `R(Q)`.
   (a) There is a total order on `X^*(S)` with positive roots `Φ^+ ⊂ Φ(S, G_x)` such that
   `Q = (G_x)_{Φ^+}` (BT65 Thm 4.15(b), p. 91: "il existe un ordre dans `Φ(S, G)` tel que
   `P = G_{Φ^+}`"); its unipotent radical is `U_{Φ^+}` (BT65 Thm 3.13(b), pp. 78–79); the weights
   of `S` on `Q` are `Φ^+ ∪ {0}` and on `R_u(Q)` are `Φ^+` (BT65 §3.8(ii),(iv), pp. 76–77).
   (b) The elements of `Φ^+` are `> 0` for an order on `X^*(S)` compatible with addition (BT65
   §3.1, p. 71), so no non-trivial combination of them with coefficients `≥ 0` is `0`; by the
   theorem of the alternative for finitely many vectors of `X^*(S) ⊗ ℚ`, there is a linear form
   positive on `Φ^+`, and a multiple of it is an `F`-cocharacter `λ` of `S` (`S` is `F`-split,
   `X_*(S) = Hom(X^*(S), ℤ)`) with `⟨α, λ⟩ > 0` for all `α ∈ Φ^+`.  As `Φ(S, G_x) = Φ^+ ∪ −Φ^+`,
   the weights `α` of `S` with `⟨α, λ⟩ > 0` (resp. `= 0`) are exactly `Φ^+` (resp. `0`).
   (c) `P_{G_x}(λ)`, `U_{G_x}(λ)` are smooth connected `F`-subgroups, normalized by
   `S ⊆ Z_{G_x}(λ)`, with Lie algebras `𝔤_x^0(λ) ⊕ 𝔤_x^+(λ)` and `𝔤_x^+(λ)` (Milne Thm 21.13(a)–(c),
   (e), p. 362), so the weights of `S` on them lie in `Φ^+ ∪ {0}` and `Φ^+` (BT65 §3.2, p. 72).
   `Φ^+` is convex, so `P_{G_x}(λ) ⊆ (G_x)_{Φ^+} = Q` and `U_{G_x}(λ) ⊆ U_{Φ^+} = R_u(Q)` (BT65
   Prop 3.12, p. 78).  Both sides of each inclusion have the Lie algebra spanned by the weight
   spaces of `Φ^+ ∪ {0}` (resp. `Φ^+`), and `Q`, `R_u(Q)` are connected (BT65 §4.3, p. 86; Thm
   3.13, p. 79), so `P_{G_x}(λ) = Q` and `U_{G_x}(λ) = R_u(Q)` (Milne Prop 12.13, p. 187).
   (d) `P_G(λ) ∩ G_x = P_{G_x}(λ)` and `U_G(λ) ∩ G_x = U_{G_x}(λ)` (Milne, proof of Thm
   21.13, p. 363: "`P_G(λ) = P_H(λ) ∩ G`, `U_G(λ) = U_H(λ) ∩ G` … because this is true for the
   functors they define", for `G ⊆ H = GL_V`, applied to `G_x ⊆ GL_V` and to `G ⊆ GL_V`);
   `diag x ∈ Z_G(λ)(F) ⊆ P_G(λ)(F)`; `G_x(F) ⊄ P_G(λ)(F)`: by Milne Thm 21.13(d), p. 362 ("The
   multiplication map `U(−λ) × P(λ) → G` is an open immersion"), applied to `G_x`, `Q` proper
   forces `U_{G_x}(−λ) ≠ 1` (an open subgroup of the connected `G_x` is `G_x`), so
   `U_{G_x}(−λ)(F) ≠ 1` (Milne Prop 15.31, p. 258: `exp` is an isomorphism of schemes from
   `Lie(U)` onto a unipotent `U` in characteristic `0`), and applied to `G`,
   `U_G(−λ) ∩ P_G(λ) = 1`; and the isotropic flags of the positive-weight spaces of `λ` on `W`
   and `V` give `P_G(λ)(F) = whittB FW FV`, `U_G(λ)(F) = whittU FW FV`, in every dimension.
   (Conversely, for `diag x ∈ P(F)`, `P ∩ G_x` is a parabolic subgroup of `G_x` with unipotent
   radical `U ∩ G_x`, W1 §3.2, p. 1193, and BP p. 124.)  The `Integrable` clause holds for every
   `φ` in `C_c^∞(G_x(F))`, `U ∩ G_x` being closed.
4. **`θ` of `G`.**  For `ft ∈ C_c^∞(G(F))` strongly cuspidal, `thetaF d ft` is BP's `θ_{f̃}`
   (p. 109) computed with `dg = Measure.haar` (`thetaF`, `thetaF_eq_thetaFBP`,
   `waldspurger2010_lemme_5_3`); `IsStronglyCuspidal d ft` is BP's strong cuspidality for
   `ft ∈ C_c^∞(G(F))` (`isStronglyCuspidal_iff_inline`).  `descentJac d.lie (diag x) y` is
   `η_x^G(y)` (`descentJac`), so `√(descentJac) · thetaF d ft` is `(θ_{f̃})_{x,Ω_x}`.
5. **`θ^{G_x}_φ = thetaGxBP L Kx μ φ`** at `y ∈ Ω_x ∩ G_reg(F)` with `L.IsMx y` (`L.M = M(y)`):
   * `G_y ⊆ G_x` (`hgood.commute_of_conj_mem`; also since `G_y` is abelian and contains
     `diag x`), and `y` is regular in `G_x`.
   * `M(y)_x = Z_{G_x}(A_{G_y}) = M(y) ∩ G_x`, `A_{M(y)_x} = A_{M(y)}`, `diag x ∈ M(y)(F)`, and for
     every `P = M(y) U ∈ 𝒫^G(M(y))`, `P_x = P ∩ G_x = M(y)_x U_x ∈ 𝒫^{G_x}(M(y)_x)` with
     `U_x = U ∩ G_x` (W1 §3.2, p. 1193, applied to `R = M(y)_x`, whose `R̄ = Z_G(A_R)` is `M(y)`).
   * `A_{G_x} = A_G` (step 1) and `A_{M(y)_x} = A_{M(y)}`, so restriction identifies
     `X^*(M(y)) ⊗ ℚ ≅ X^*(M(y)_x) ⊗ ℚ`, `H_{M(y)}|_{M(y)_x(F)} = H_{M(y)_x}`, and
     `𝒜^{G_x}_{M(y)_x} = 𝒜^G_{M(y)} = L.aMG` with the same lattice `L.latticeMG` (W1 §1.2,
     p. 1186; BP §1.6, p. 30, `X_*(A_G)` being saturated in `X_*(A_M)`; the norm scale between
     `‖·‖` and `absF` cancels between `hParGx` and `L.latticeMG`) and the same sign
     `(−1)^{a_{G_x} − a_{M(y)_x}} = (−1)^{dim a_M^G}`.
   * The map `P ↦ P ∩ G_x` from `𝒫^G(M(y))` to `𝒫^{G_x}(M(y)_x)` is surjective (every chamber of
     `A_{M(y)_x} = A_{M(y)}` for `G_x` contains a chamber for `G`), and it can be many-to-one.
     Repetitions do not change the weight: for `g ∈ G_x(F)` and `diag x ∈ L.M`, `g = p k` with
     `k ∈ K_x ⊆ G_x(F)` forces `p ∈ P ∩ G_x = M(y)_x U_{P ∩ G_x}`, so `hParGx Kx P g` depends only
     on `P ∩ G_x`, and `vMGx` is the volume of the hull of the *set* of these points (BP §1.9,
     p. 36: "the volume in `𝒜_M^G` of the convex hull of the set `{Y_P, P ∈ 𝒫(M)}`").
   * `d_c t` on `G_y` is intrinsic to the torus `G_y` (BP §1.6, p. 30), hence `L.dcMeasure y`; it
     absorbs `ν(G_y)⁻¹`; and `D^{G_x}(y)^{±1/2}` cancel between `θ^{G_x}_φ` and `J^{G_x}`.
6. **`K_x`.**  BP takes `K_x` special maximal compact in `G_x(F)` (§1.10, p. 36; §5.7, p. 125)
   and refers the `p`-adic proof of `K`-independence (Lemma 5.2.1(ii), p. 109) to W1 (§5.2,
   Lemme (i), p. 1195), which takes `K_x` special maximal compact in good position relative to
   `M(y)_x` (W1 §1.1, p. 1185).  `IsSpecialVia` admits `K_x ⊆ fixEmbed(K')` with `K'` special
   (`GoodK.IsSpecial`) for a flag Levi datum `L'` of `G'_x` with `fixEmbed(L'.M) ⊆ M(y)`, and
   `GxIwasawaK` asks `G_x(F) = (P ∩ G_x)(F) K_x` for all `P ∈ 𝒫^G(M(y))`.  Printed ingredients:
   * BT II 4.2.15, pp. 93–94: "L'immeuble de `G` est invariant par épimorphisme central : soit
     `G'` un autre groupe algébrique défini sur `K` et soit `j : G → G'` un homomorphisme surjectif
     de noyau central", with an isomorphism of the buildings compatible with the actions of
     `G(K)` and `G'(K)`; BT II 5.1.20, Remarques 1), p. 154 (after the theorem of p. 153):
     "le théorème précédent reste vrai même si l'on supprime cette hypothèse : il suffit de
     considérer le morphisme canonique de `G` dans le groupe adjoint `ad G` (cf. 4.2.14 et 15).
     Il en est de même des résultats ci-dessous concernant l'immeuble ℐ (5.1.21 à 28), qui est le
     même pour `G` et `ad G`"; BT II 5.1.28–5.1.29, p. 157 (the building of `G(K^♮)` as the
     Galois-fixed points, and the enlarged building `ℐ¹` with stabilizer
     `G(K^♮)¹ = G¹ ∩ G(K^♮)`); BT II 4.2.16, pp. 94–95: the enlarged building `ℐ¹ = ℐ × V¹`, `G¹`,
     and "Si `X` est le stabilisateur (resp. fixateur) d'une partie `M` … de `ℐ`, … alors `X¹`
     est le stabilisateur de `M × {0}`".
   * Tits §1.9, p. 35: "`x ∈ A` is special if and only if `I_x` consists of one special vertex out
     of each connected component of `Δ`.  In particular, special points always exist."  §1.12,
     p. 38: "those data are the same for `G` and for the adjoint group of `G°`", and for a product
     "the Dynkin diagram … and the index of `G` are the disjoint unions of the Dynkin diagrams and
     the indices of its simple factors".  §2.1, p. 44: "If `S₁` is the maximal split torus of the
     center of `G°` and if `G₁, …, G_m` are the almost simple factors of `G°`, the building `ℬ` is
     canonically isomorphic with the direct product of the buildings `ℬ(S₁, K)` (which is an
     affine space) and `ℬ(G_i, K)`".  §2.4, pp. 45–46: "The criterion in terms of `I_x` for a
     point `x` to be special (last paragraph of §1.9) remains of course valid."  §3.1, p. 50:
     "The stabilizers `G(K)^x` of special (resp. hyperspecial) points `x ∈ ℬ` are called special
     (resp. hyperspecial) subgroups of `G(K)`"; §3.2, p. 51: "special subgroups are maximal
     bounded subgroups".
   * W1 §7.1–7.2, pp. 1211–1212 (stated without proof there): `K'` special in good position
     relative to `L'.M`, as in `GoodK.IsSpecial`.
   Steps (structure of reductive groups and their `F`-points):
   1. `π = centProd : G'_x × T_x × T_x → G_x` is a central epimorphism (`range_centProd`; kernel a
      central split torus of dimension `2`), so BT II 4.2.15, 5.1.20 Rem. 1, 5.1.28 and Tits §1.12,
      §2.1 give a `π`-equivariant isomorphism of reduced buildings
      `ℬ_red(G'_x) × ℬ_red(T_x) × ℬ_red(T_x) ≅ ℬ_red(G_x)` carrying apartments to apartments and
      special points to special points (Tits §1.9, §2.4).
   2. Write `π⁻¹(M(y)_x) = M'_x × M₁ × M₂`.  From `fixEmbed(L'.M) ⊆ M(y)`, `L'.M ⊆ M'_x`, so `K'`
      fixes a special point `z'` in the apartment of a maximal split torus `S' ⊆ L'.M ⊆ M'_x`
      (W1 §7.1–7.2, `GoodK.IsSpecial`).  Choose maximal split tori `S₁ ⊆ M₁`, `S₂ ⊆ M₂` of `T_x` and
      special points `z_i` in their apartments (Tits §1.9; `T_x` is a connected reductive group,
      not in general a torus).  Then `S = π(S' × S₁ × S₂) ⊆ M(y)_x` is a maximal split torus of
      `G_x`, and the image `z̄` of `(z', z₁, z₂)` is a special point of its apartment.
   3. `K_x^{sp} := G_x(F)¹ ∩ Stab_{G_x(F)}(z̄)` (BT II 4.2.16, 5.1.29; Tits §3.1–3.2) is a special
      maximal compact subgroup of `G_x(F)` in good position relative to `M(y)_x` (W1 §1.1).
   4. Every `k ∈ K_x ⊆ π(K' × {1} × {1})` fixes `(z', z₁, z₂)` and lies in `G_x(F)¹` (`K_x` is
      compact), so `K_x ⊆ K_x^{sp}`.  (Equality can fail, e.g. for a ramified anisotropic `T_x`.)
   5. By `Kx.mul_eq`, every `g ∈ G_x(F)` is `g = q k` with `q ∈ Q(F)`, `k ∈ K_x ⊆ K_x^{sp}`, for
      `Q = P ∩ G_x`; this is also a `Q(F) K_x^{sp}`-decomposition, so `H_Q` computed with `K_x` is
      `H_Q` computed with `K_x^{sp}` on `G_x(F)` (BP §1.1, p. 12; `hParGx_mul`).  Hence `vMGx` for
      `K_x` is BP's `v^{G_x}_{M(y)_x}` for `K_x^{sp}`, and `thetaGxBP` is BP's `θ^{G_x}_φ`, which
      does not depend on `K_x^{sp}` (BP Lemma 5.2.1(ii), p. 109; W1 §5.2 Lemme (i), p. 1195; `φ`
      is strongly cuspidal by step 3).
7. **Measures.**  `G` and `G_x` are connected reductive hence unimodular, so `[μ.IsHaarMeasure]`
   gives `μ.IsMulRightInvariant` (and `Measure.haar` on `G(F)` is bi-invariant).  BP fixes `dg`
   on `G(F)` and `dg_x` on `G_x(F)` through the exponential map (§1.6, p. 30);
   `Measure.haar = a · dg` and `μ = b · dg_x` for some `0 < a, b < ∞`.  From BP's `f̃_BP`, `α_BP`
   take `ft := (b/a) f̃_BP` and `α := (b/a) α_BP`.  Then (i) holds: `thetaF` is linear in `dg` and
   `thetaGxBP` in `μ` (`thetaGxBP_smul_measure`), and both sides are `b` times BP's; (ii) holds;
   and the Weil measure `m` on `G_x(F)\G(F)` for `Measure.haar` and `μ` exists and is unique
   (`weil_quotient`) and equals `(a/b)` times `dg / dg_x`, so `∫ α dm = 1`.  Strong cuspidality
   and supports are unchanged by the scalars.
8. **Conclusions.**  `ft ∈ testFunctions ↥d.G` and `IsStronglyCuspidal d ft` is
   `f̃ ∈ S_scusp(G(F))`; `f̃ ∈ S(Ω)` gives `Supp(f̃) ⊆ Ω = Ω_x^G` (third conjunct).  In (i),
   `y ∈ Ω_x` regular in `G` lies in `Ω_{x,reg}`.  `α ∈ C_c^∞(G_x(F)\G(F))` is read as a locally
   constant function on `G(F)`, left `G_x(F)`-invariant, with support in `G_x(F) C` for a compact
   `C`; `∫ α = 1` for the quotient measure, i.e. for every Weil measure `m` of `Measure.haar` and
   `μ` (it exists and is unique, `weil_quotient`).  In (ii) the equality is on `Ω_x`, where
   `(ᶻᵍf̃)_{x,Ω_x} = √(descentJac) · ᶻᵍf̃`.

The statement is weaker than the print: it is stated for each `φ` separately (no linear map);
`hW`, `hV` are extra hypotheses; (i) is asserted only at `y` regular in `G`, for every presentation
`L` of `M(y)` and every `K_x` with `IsSpecialVia`, and says nothing at `y` where no such `K_x`
exists (there `M(y)_x` contains no special compact subgroup coming from `G'_x` with the Iwasawa
decomposition, e.g. when a coordinate of `y` in `T_x` is not elliptic); and the conclusion on `α`
holds for every Weil measure.  The value of `thetaGxBP` at the points `centProd (g', s₁, s₂)`,
compared with `gxThetaRead` (`TraceFormula/GxThetaRead.lean`), is proved, for a suitable `(L, K_x)`
and `μ = gxFactorMeasure`, in `thetaGxBP_eq_gxThetaRead` (`TraceFormula/GxThetaLinkEq.lean`); it is
not part of this axiom. -/
axiom bp_prop_5_7_1_diag (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    {φ : ↥d.G → ℂ} (hφΩ : ∀ g, φ g ≠ 0 → g ∈ Ωx) (hφc : HasCompactSupport φ)
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφsc : d.IsGxStronglyCuspidal x φ)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure] :
    ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
      (∀ g, ft g ≠ 0 → ∃ h y, y ∈ Ωx ∧ g = h * y * h⁻¹) ∧
      (∀ y ∈ Ωx, y ∈ regularSet d.G d.lie →
        ∀ (L : d.ReducedLeviDatum) (Kx : d.GxIwasawaK x L.M), L.IsMx y → Kx.IsSpecialVia hx →
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
            thetaF d ft y = L.thetaGxBP Kx μ φ y) ∧
      ∃ α : ↥d.G → ℂ, IsLocallyConstant α ∧
        (∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g) ∧
        (∃ C : Set ↥d.G, IsCompact C ∧
          Function.support α ⊆ (Subgroup.centralizer {d.diag x} : Set ↥d.G) * C) ∧
        (∀ m : Measure (CosetSpace (Subgroup.centralizer {d.diag x}).subtype),
          IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar μ m →
            ∫ q, α (CosetSpace.out _ q) ∂m = 1) ∧
        ∀ g : ↥d.G, ∃ z ∈ Subgroup.centralizer {d.diag x}, ∀ y ∈ Ωx,
          (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
              ft ((z * g)⁻¹ * y * (z * g)) = α g * φ y

end GSpinGGP
