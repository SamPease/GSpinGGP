/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1Lie

/-!
# Waldspurger 2010, §6.1, §7.9 and Théorème 7.9: `θ_f` and the integral formula on the Lie algebra

Three literature axioms, all derived (composites with Beuzart-Plessis Thm 5.5.2 and the Weyl
integration formula, which pin down Waldspurger's `θ_f` through the orbital pairing):
* `waldspurger2010_lemme_6_1_exists_thetaF`: for a very cuspidal `f` on `so(V)(F)`, a function
  with the properties `IsThetaFW1` exists (Waldspurger's `θ_f`, W1 §6.1);
* `waldspurger2010_thm_7_9`: Waldspurger's Lie-algebra integral formula for the pair
  `(SO(V), SO(W))`, with his truncated integrals `I_N(θ, f)`;
* `waldspurger2010_7_9_locallyIntegrable`: the integrand of `I(θ, f)` is locally integrable on
  each `𝔱(F)` (W1 §7.9, by analogy with W1 Prop 7.3).
The objects are those of `TraceFormula/W1Lie.lean`, defined on the quadratic spaces of a
`LuoDatum`.
-/

open MeasureTheory Topology Filter

noncomputable section

namespace GSpinGGP

open LuoDatum

/-- **Waldspurger's `θ_f` on `so(V)(F)` for a very cuspidal `f`** (derived axiom: W1 §6.1 with
Beuzart-Plessis Thm 5.5.2(i),(ii), Prop 4.1.1(ii), (1.7.1) and the Weyl integration formula;
listed in `scripts/derived-axioms.txt`).  For `G = SO(V)` (`V` nondegenerate, not a hyperbolic
plane), any Haar measure `μG` on `G(F)` and every very cuspidal `f ∈ C_c^∞(𝔤(F))`, there is `τ`
with `IsThetaFW1 ψ μG f τ`: a quasi-character on `𝔤(F)`, locally integrable, continuous on
`𝔤_reg(F)`, with `∫_{𝔤(F)} τ f' dX = ∫_{G(F)} ∫_{𝔤(F)} f(g⁻¹Xg) f'(X) dX dg` for every test
function `f'`.  The witness is `c · θ_f`, `θ_f` the function below, `μG = c · dg`.

Sources (printed page numbers).
* **W1**: J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de
  Gross–Prasad*, Compositio Math. 146 (2010) 1180–1290.
* **BP**: R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for
  unitary groups: the archimedean case*, Astérisque 418 (2020).

**The function.**  For `f ∈ C_c^∞(𝔤(F))` very cuspidal and `X ∈ 𝔤_reg(F)`,
`θ_f(X) = (−1)^{a_{M(X)} − a_G} ν(G_X)⁻¹ D^G(X)^{−1/2} J_{M(X)}(X, f)`, `M(X)` the centralizer of
`A_{G_X}` (W1 §6.1, p. 1205; BP §5.2, p. 109, the same formula with the sign written
`(−1)^{a_G − a_{M(X)}}`, BP following W1: "this construction is also due to Waldspurger [59]",
p. 107).  Weighted orbital integrals are not formalized, so `θ_f` is the existential witness.

**Setting (hypotheses checked).**
* W1 §1.1 (p. 1184): `F` non-archimedean of characteristic `0`; "Un groupe réductif connexe `G`
  est fixé pour toutes les sections 2 à 6" (§2.1, p. 1186).  BP §1.1 (p. 11): `F` `p`-adic (a
  finite extension of `ℚ_p`) or `ℝ`; "We fix, until the end of Chapter 5, a connected reductive
  group `G` over `F`."  Here `F` is `PAdicField` and `G = SO(V)` (`L.SOV`, its group of
  `F`-points) with Lie algebra `so(V)` (`L.soV`), connected reductive since `V` is nondegenerate
  (`hV`) and `2` is invertible: a specialization of the sources' `G`, not an adaptation.
* `A_G = 1`: for `dim V ≥ 3`, `SO(V)` is semisimple; for `dim V = 2` and `V` not a hyperbolic
  plane (`hV2`), `SO(V)` is the anisotropic torus of norm-one elements of a quadratic extension;
  for `dim V = 1`, `SO(V) = 1`.  So BP's `A_G(F)\G(F)` is `G(F)`, with no measure on `A_G(F)` to
  fix.  `hV2` is needed for this: for `V` a hyperbolic plane, `G ≅ G_m` is split, `A_G = G`, and
  BP's integral over `A_G(F)\G(F)` (a point) is not the integral over `G(F)` in `IsThetaFW1`.
* The form: W1 §1.2 (p. 1185) and BP §1.6 (pp. 29–30) fix a symmetric nondegenerate
  `G(F)`-invariant bilinear form on `𝔤(F)` and any nontrivial continuous `ψ`; ours is
  `⟨X, Y⟩ = ½ trace(XY)` (`L.bV`, W1 §7.1, p. 1211), invariant and symmetric, and nondegenerate on
  `so(V)` for `V` nondegenerate (rank-one skew maps `u ∧ w` separate, the argument of
  `restrictForm_lie_traceForm_nondegenerate`).  `dX` is the self-dual Haar measure for
  `ψ ∘ ⟨·,·⟩` (`selfDualHaar`), the measure of W1 §1.2 and BP §1.6.
* Very cuspidal: W1 §6.1 (1), p. 1204: `f ∈ C_c^∞(𝔤(F))` with `∫_{𝔲(F)} f(X + N) dN = 0` for every
  proper parabolic `P = MU` and `X ∈ 𝔪(F)`; BP §5.1 (pp. 107–108): `φ ∈ S(𝔤(F))` is strongly
  cuspidal if `φ_P = 0` for every proper parabolic `P`, `φ_P(X) = ∫_{𝔲(F)} φ(X + N) dN`; and for
  `p`-adic `F`, "`S(g(F)) = C_c^∞(g(F))`" (BP §1.4, p. 23).  So W1's very cuspidal functions are
  BP's `S_scusp(𝔤(F))`, and `IsVeryCuspidal` is this condition (stated over the stabilizers of
  isotropic flags, which are the parabolic subgroups of `SO(V)`, with `X ∈ 𝔭(F)`; see its
  docstring and the identification (I1) of `Literature/BPThetaF.lean`).  The test functions `f'`
  (`IsTestFn`: locally constant, compactly supported) are `C_c^∞(𝔤(F)) = S(𝔤(F))`.

**Ingredients, clause by clause** (all for BP's/W1's `θ_f`, with BP's measures `dX`, `dg`).
1. *Quasi-character* (`IsLieQuasiCharacter L.SOV L.soV L.bV ψ`).  W1 §6.1 Lemme (ii), p. 1205,
   proved there: "La fonction `θ_f` est un quasi-caractère"; W1's definition, §4.2, p. 1194:
   `θ(X + Y) = Σ_{O ∈ Nil(𝔤_X)} c_{θ,O}(X) ĵ(O, Y)` "presque partout pour `Y ∈ ω`", `ω` a
   `G_X`-domain of `𝔤_X(F)` containing `0`.  BP Prop 5.6.1(i), p. 117: "For all
   `f ∈ S_scusp(g(F))`, the function `θ_f` is a Schwartz quasi-character" (for `p`-adic `F` "all of
   these is contained in [59]", p. 118), with BP's definition, §4.1, pp. 73–74: "a
   `G(F)`-invariant smooth function `θ : ω_reg → ℂ`" with the expansion "for all `Y ∈ ω_{X,reg}`".
   Matching with `IsLieQuasiCharacter`, step by step:
   - invariance on `𝔤_reg(F)`: BP's definition, and BP §5.2, p. 109 ("the function `θ_f` is
     invariant");
   - the expansion holds pointwise for `Y ∈ ω` regular in `𝔤_X`: BP's definition is pointwise
     (written at `Y ∈ ω_X ∋ X` where W1 writes `θ(X + Y)`, `Y ∈ ω`);
   - indexing: `NilOrbit (lieGrpCentralizer L.SOV X) …` are the `Z_G(X)(F)`-orbits; `Z_G(X)` is
     connected (over `F̄` it is `∏ GL(V_λ) × SO(V₀)`, as in the docstring of `germLie_unique_SO`),
     so these are the sources' `G_X(F)`-orbits `Nil(𝔤_X)`, finitely many (characteristic `0`);
   - `jHat` is the sources' `ĵ(O, ·)` for `(G_X, 𝔤_X)` and the restricted form, nondegenerate on
     `𝔤_X` (`restrictForm_lieCentralizer_nondegenerate_of_isSS`), up to a positive scalar per orbit
     (normalization of the orbit measure), absorbed into `c_{θ,O}(X)`.  **Identification step with
     an uncounted existence**, as in `waldspurger2010_cor_5_9` and `luo_lie_geomExpansion_SO`:
     `jHat` and `orbitMeasure` are defined by choice (`0` if none exists), and this step
     presupposes that W1's autodual orbit measure satisfies `IsOrbitMeasure` and that `ĵ(O, ·)`
     satisfies `IsJHat`; not proved here.
2. *Continuity on `𝔤_reg(F)`*.  BP's definition (§4.1, p. 73): a quasi-character is a smooth
   (for `p`-adic `F`: locally constant) function on `ω_reg`; W1 §6.1, p. 1205: `θ_f` "a des
   propriétés similaires à celles énoncées au lemme 5.3", which include "localement constante
   sur `G_reg(F)`" (W1 §5.3 Lemme, p. 1197).  Locally constant implies continuous.
   **Stated without proof in its source**: W1's "propriétés similaires à celles énoncées au
   lemme 5.3" is asserted without proof (continuity is also part of BP's definition, and local
   integrability, 3, is covered by BP Prop 4.1.1(ii) and (1.7.1)).
3. *Local integrability* (for `dX`).  BP Prop 4.1.1(ii), p. 74: "For all `θ ∈ QC(G(F))`
   (resp. `θ ∈ QC(g(F))`) the function `(D^G)^{1/2} θ` is locally bounded"; BP (1.7.1), p. 32:
   "The function … `X ↦ D^G(X)^{−1/2}` is locally integrable on `g(F)`".  So
   `θ_f = D^{−1/2} · (D^{1/2} θ_f)` is locally integrable (bounded times locally integrable on each
   compact set).  `θ_f` is defined on `𝔤_reg(F)`, whose complement is null; the witness is
   extended by `0` there.  (W1 §5.3 Lemme, p. 1197, "localement intégrable", transferred to
   `𝔤` by the sentence of §6.1 quoted in 2.)
4. *The pairing*.  BP §5.5, pp. 115–116: `K^A_{f,f'}(x, x) = ∫_{g(F)} f(x⁻¹Xx) f'(X) dX` for
   `x ∈ A_G(F)\G(F)`.  Thm 5.5.2, p. 117, (i): `x ↦ K^A_{f,f'}(x, x)` "is integrable as soon as
   `f` is strongly cuspidal", and `J^A(f, f')` is its integral over `A_G(F)\G(F)`; (ii): "We have
   the "geometric" expansion" `J^A(f, f') = ∫_{Γ(g)} D^G(X)^{1/2} θ_f(X) J_G(X, f') dX` for
   `f ∈ S_scusp(g(F))`, `f' ∈ S(g(F))`, "absolutely convergent".  **Stated without proof in its
   source**: "The proof of these two theorems will appear elsewhere [18]" (p. 116).
   Weyl integration formula, BP §1.7, p. 32: `∫_{g(F)} f(X) dX = ∫_{Γ(g)} D^G(X)^{1/2} J_G(X, f) dX`
   "for all `f ∈ S(g(F))`", with `J_G(X, f) = D^G(X)^{1/2} ∫_{G_X(F)\G(F)} f(g⁻¹Xg) dg` (§1.8,
   p. 33) and the measure on `Γ(g)` of §1.7, p. 32.  **Stated without proof in its source**: BP
   §1.7 recalls the Weyl formula without proof, and deduces (1.7.1) from it in one sentence.
   Steps: (a) `A_G = 1` (above), so `J^A(f, f') = ∫_{G(F)} ∫_{𝔤(F)} f(g⁻¹Xg) f'(X) dX dg`, which
   is the right side of `IsThetaFW1` for `μG = dg`.  The inner integrand is integrable because
   `f'` is a test function and `f` is bounded; only the outer integral needs 5.5.2(i).
   (b) `θ_f` is invariant, so `J_G(X, θ_f f') = θ_f(X) J_G(X, f')` for regular `X`.
   (c) **The one step that is neither an identification nor a hypothesis check**: the Weyl
   formula, printed for `f ∈ S(𝔤(F))`, is applied to `θ_f f'`, which is integrable by 3 but not in
   `S(𝔤(F))`; both sides of the formula are positive Radon measures agreeing on `C_c^∞(𝔤(F))`,
   hence equal, and the formula holds for every integrable function.  A standard extension, not
   stated as a lemma in either source; used in print for this function by W1, §6.1, proof of
   (2), p. 1205: "`J(φ̂, f)` coïncide avec le membre de droite de (2) exprimé à l'aide de la
   formule de Weyl", the right side of (2) being `∫_{𝔤(F)} φ̂(X) θ_f(X) dX`.  BP p. 32 also
   derives (1.7.1) from the Weyl formula, i.e. applies it to a nonnegative function outside
   `S(𝔤(F))`.  For `F = ℝ`, BP p. 118 (proof of Prop 5.6.1(i)): "By Theorem 5.5.2(ii) and (iii)
   and the Weyl integration formula, we have `∫ θ̂_f(X) f'(X) dX = ∫ θ_{f̂}(X) f'(X) dX`".
   (d) Hence
   `∫_{𝔤(F)} θ_f f' dX = ∫_{Γ(g)} D^G(X)^{1/2} θ_f(X) J_G(X, f') dX = J^A(f, f')`.
   (W1 §6.1 (2), p. 1205, proves the same identity `J(φ̂, f) = ∫ φ̂ θ_f` with `J` the geometric
   side of the local trace formula on `𝔤` (W1 §2.4, p. 1189), not the kernel integral; the
   identification of the two is what BP Thm 5.5.2(ii) supplies.)

**Normalizations (identification steps).**  BP fixes `dX` self-dual (§1.6) and `dg` by
`exp` (Jacobian `1` at `0`, §1.6), and the measures on `G_X(F)` and `Γ(𝔤)` from them; all occur
inside BP's own statements and are used only there.  The statement here reads two of them:
* `dX`: `selfDualHaar L.soV L.bV ψ` is BP's `dX` for `B = L.bV`.
* `dg`: `μG` is any Haar measure (`hμG`), `μG = c · dg` with `0 < c < ∞`.  `θ_f` has degree `1`
  in `dg` (`ν(G_X)⁻¹ dg/dt = dg/d_c t`, `d_c t` canonical, W1 §1.2, p. 1186; BP §1.6, p. 30), and
  the right side of the pairing has degree `1` in `μG`; the witness for `μG` is `c · θ_f`, and
  clauses 1–3 are invariant under multiplication by `c > 0`.

The statement asserts only existence, and drops the further printed properties (support compact
modulo conjugation, W1 §5.3 via §6.1; `θ̂_f = θ_{f̂}`, W1 §6.1 Lemme (i)), so it is no stronger than
the print. -/
axiom waldspurger2010_lemme_6_1_exists_thetaF {F : Type} [NontriviallyNormedField F]
    [PAdicField F] (L : LuoDatum F) (hV : IsNondeg L.QV) (hV2 : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F) (μG : Measure ↥L.SOV) (hμG : μG.IsHaarMeasure)
    (f : ↥L.soV → ℂ) (hf : L.IsVeryCuspidal f) :
    ∃ τ : ↥L.soV → ℂ, L.IsThetaFW1 ψ μG f τ

/-- **Waldspurger 2010, Théorème 7.9: `lim_{N→∞} I_N(θ, f) = I(θ, f)`** (composite axiom: W1
Thm 7.9, with `θ_f` pinned down through Beuzart-Plessis Thm 5.5.2(ii) and the Weyl integration
formula; the steps are written out under "Composite" below).

Source: J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad*,
Compositio Math. 146 (2010) 1180–1290, §7.9, pp. 1219–1220 (printed page numbers throughout;
statement on p. 1220): "Pour tout quasi-caractère `θ` sur `h(F)` et toute fonction très cuspidale
`f ∈ C_c^∞(g(F))`, on a l'égalité `lim_{N→∞} I_N(θ, f) = I(θ, f)`."  Proved in §12.3, p. 1279 (via
Lemme 12.1, p. 1277, and the induction of §12.1–§12.3, pp. 1277–1279; §11.5, pp. 1271–1274, treats
`d` odd with `d_W ≤ 2` and `d_W ≥ 4` separately).  The absolute convergence of `I(θ, f)` is
asserted in §7.9, p. 1219 ("Une analogue de la proposition 7.3 entraîne l'absolue convergence de
cette expression"; Proposition 7.3 is on p. 1214).

**Setting (W1 §1.1, pp. 1184–1185; §7.1–§7.2, pp. 1211–1213, verbatim).**  `F` is a non-archimedean
local field of characteristic `0` (`PAdicField`; W1 §1.1, p. 1184, makes no assumption on the
residue characteristic).
`V` is a nondegenerate quadratic space of dimension `d`, `V = W ⊕ D ⊕ Z` orthogonal with `D` a
line and `Z` hyperbolic of dimension `2r` (`LuoDatum`: `D = F z₀`, `(z_i)_{1 ≤ |i| ≤ r}` a
maximal hyperbolic system of `Z`, W1's `v_i`), `G = SO(V)`, `H = SO(W)` acting trivially on
`D ⊕ Z`, `U` and `ξ` as in §7.2 (p. 1212) with arbitrary `ξ_i ∈ F^×`, `K` the stabilizer of a
special lattice `R = R₀ ⊕ R_Z` and `κ_N` as in §7.2 (p. 1212), the form `⟨X, Y⟩ = ½ trace(XY)`
(§7.1, p. 1211) and `ψ` (§1.2, p. 1185).
Every dimension `d_W = dim W ≥ 0` is allowed (in particular `W` a hyperbolic plane).

**Objects (W1 §7.3, pp. 1213–1214; §7.9, p. 1219).**  `I_N(θ, f) = ∫_{U(F)H(F)\G(F)} I(θ, f, g) κ_N(g) dg` with
`I(θ, f, g) = ∫_{𝔥(F)} θ(Y) ∫_{𝔲(F)} f(g⁻¹(Y + N)g) ξ(N) dN dY` (`W1Input.IN`), and
`I(θ, f) = Σ_{T ∈ 𝒯} |W(H, T)|⁻¹ ν(T) ∫_{𝔱(F)} c_θ(Y) c_f(Y) D^H(Y) Δ(Y)^r dY` (`W1Input.Igeom`),
with `c_f = c_{θ_f}` (§7.9, p. 1219), `θ_f` the quasi-character of §6.1 (p. 1205).

**Composite (derived axiom; listed in `scripts/derived-axioms.txt`).**  W1's `θ_f` is defined on
`𝔤_reg(F)` by weighted orbital integrals,
`θ_f(X) = (−1)^{a_{M(X)} − a_G} ν(G_X)^{-1} D^G(X)^{-1/2} J_{M(X)}(X, f)` (§6.1, p. 1205), which
are not formalized.  The axiom is stated for every `τ` with `IsThetaFW1` (a locally integrable
quasi-character, continuous on `𝔤_reg(F)`, with `∫ τ f' dX = ∫_{G(F)} ∫_{𝔤(F)} f(g⁻¹Xg) f'(X) dX dg`
for every test function `f'`).  From W1 Thm 7.9 for W1's `θ_f` to this statement:
1. **W1 Thm 7.9** (quoted above) for `θ`, `f` and W1's measures.
2. **Beuzart-Plessis, Astérisque 418 (2020), Thm 5.5.2(ii)** (p. 117),
   for the connected reductive group `G = SO(V)` (here `A_G = 1`, as `V` is not a hyperbolic
   plane): "`J^A(f, f') = ∫_{Γ(𝔤)} D^G(X)^{1/2} θ_f(X) J_G(X, f') dX`", absolutely convergent, with
   `J^A(f, f') = ∫_{G(F)} ∫_{𝔤(F)} f(g⁻¹Xg) f'(X) dX dg`.  **Announced without proof in its
   source** ("The proof of these two theorems will appear elsewhere", BP p. 116).  BP's `θ_f`
   (§5.2, p. 109) is given by the same formula as W1's (BP follows W1).
3. **Weyl integration formula** on `𝔤` (BP §1.7, p. 32): `θ_f` is conjugation-invariant, so
   `J_G(X, θ_f f') = θ_f(X) J_G(X, f')` and 2 becomes `∫ θ_f f' dX = J^A(f, f')`: W1's `θ_f` has
   the property `IsThetaFW1`.
4. **`τ = θ_f` on `𝔤_reg(F)`**: two locally integrable functions with the same integrals against
   all test functions agree almost everywhere; both are continuous on the open set `𝔤_reg(F)`,
   which has full measure, so they agree there.
5. **Equal germs**: `c_f(Y) = c_{θ_f, O}(Y)` depends only on the values on regular elements near
   `Y`, by the uniqueness of the regular coefficients of local expansions on `(SO(V), so(V))`
   (W1 §4.1–4.2, p. 1194; Harish-Chandra 1999 Cor 5.10), so `I(θ, τ) = I(θ, θ_f)`.
6. **Rescaling `μG`**: W1 fixes all measures (§1.2, pp. 1185–1186); replacing `μG` by `c μG` multiplies both
   sides by `c` (on the left through the quotient measure, on the right through `τ`), so the
   statement for an arbitrary Haar measure is equivalent to W1's.
Steps 4–6 are identifications.  Once `θ_f` is defined in this project, the axiom splits into W1
Thm 7.9 for `θ_f` (verbatim) and BP Thm 5.5.2(ii) (verbatim, flagged), and this statement becomes
a theorem.

**How the statement is encoded.**
* `θ_f`, `ĵ` and the germs use `germLie`/`jHat` of this project for `(SO(V), so(V))` and
  `(SO(W), so(W))` with W1's form.  The orbit recipes for `c_θ`, `c_f` are W1 §7.3 (pp. 1213–1214)
  at `Y ∈ 𝔱_♮(F)` (Lie version, §7.9, p. 1219); `O_{±ν₀}` are `IsInOrbitNu … (±nu0)` (W1's
  `ν₀ = ½ Q(z₀)`, and `IsInOrbitNu` measures the anisotropic line by `Q`, so the factor `½` cancels).
* `𝒯` (§7.3, p. 1213, conditions (1)–(4)): parameterized by `Y ∈ 𝔥(F)` semisimple with `T_Y`
  commutative with compact `F`-points (`A_T = 1`) and condition (4) (`IsW1Elt`), as for Luo's
  `GammaTorus`.
* Measures: `μG` is an arbitrary Haar measure on `G(F)` (step 6).  The measures on `𝔥(F)` and
  `𝔲(F)` are deduced through `exp` from those on `H(F)` and `U(F)` (§1.2, p. 1186), and `U(F)H(F)`
  carries `du dh`; only their ratios enter.  `ν(T) dY` is deduced through `exp` from
  `d_c t = ν(T) dt`, of total mass `1` on `T(F)` when `A_T = 1` (§1.2, p. 1186).
* `I_N` integrates over representatives of `U(F)H(F)\G(F)`; `I(θ, f, ·)` and `κ_N` are left
  `U(F)H(F)`-invariant (W1 §7.2, p. 1212, for `κ_N`).
* `IsNondeg L.QV`: W1's `V` is nondegenerate; `W` is (`LuoDatum.nondeg`).
* `¬ IsHypPlane L.QV`: the case `V = V₀` a hyperbolic plane (`d = 2`, `r = 0`, `d_W = 1`) is
  excluded, because W1's printed statement fails there (our computation, not stated in W1):
  `G = SO(V) ≅ G_m` is a split torus, `H = U = 1`, every `f` is very cuspidal,
  `I(θ, f, g) = θ(0) f(0)` for all `g`, and `I_N(θ, f)` is `θ(0) f(0)` times the volume of
  `{κ_N = 1}`, which grows linearly in `N`; so the limit is not finite unless `θ(0) f(0) = 0`.
  The statement is only used with `dim V ≥ 3`.

**Hypotheses checked.**  `F` `p`-adic of characteristic `0`: `PAdicField`.  `2r + 1 ≤ d`: by
construction.  `θ` a quasi-character on `𝔥(F)` (`IsLieQuasiCharacter` for `(SO(W), so(W))`, W1
§4.2, p. 1194, sense: local expansions in the `ĵ(O, ·)` at every semisimple point).  `f` very
cuspidal in `C_c^∞(𝔤(F))` (`IsVeryCuspidal`, W1 §6.1 (1), p. 1204). -/
axiom waldspurger2010_thm_7_9 {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (L : LuoDatum F) (hV : IsNondeg L.QV) (hV2 : ¬ IsHypPlane L.QV) (ψ : NontrivialAddChar F)
    (I : L.W1Input ψ)
    (θ : ↥L.soW → ℂ) (hθ : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θ)
    (f : ↥L.soV → ℂ) (hf : L.IsVeryCuspidal f)
    (τ : ↥L.soV → ℂ) (hτ : L.IsThetaFW1 ψ I.μG f τ) :
    Tendsto (I.IN θ f) atTop (𝓝 (I.Igeom θ τ))

/-- **Waldspurger 2010, §7.9: the integrand of `I(θ, f)` is locally integrable on `𝔱(F)`**
(derived axiom: W1 §7.9 with Prop 7.3, `θ_f` pinned down through Beuzart-Plessis Thm 5.5.2(ii) and
the Weyl integration formula, as for `waldspurger2010_thm_7_9`; listed in
`scripts/derived-axioms.txt`).  For `H = SO(W) ⊂ G = SO(V)` (`V` nondegenerate, not a hyperbolic
plane), a quasi-character `θ` on `𝔥(F)`, a very cuspidal `f ∈ C_c^∞(𝔤(F))`, any `τ` with
`IsThetaFW1` for `f` and a Haar measure `μG` on `G(F)`, and every torus `T ∈ 𝒯`, the function
`Y ↦ c_θ(Y) c_f(Y) D^H(Y) Δ(Y)^r` (`0` off `𝔱_♮(F)`) is locally integrable on `𝔱(F)` for any
Haar measure.

Sources (printed page numbers).
* **W1**: J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de
  Gross–Prasad*, Compositio Math. 146 (2010) 1180–1290.
* **BP**: R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for
  unitary groups: the archimedean case*, Astérisque 418 (2020).

**The printed statements.**
* W1 §7.9, p. 1219 (the Lie algebra): "Soient `θ` un quasi-caractère sur `𝔥(F)` et
  `f ∈ C_c^∞(𝔤(F))`. Les définitions posées pour les groupes dans les paragraphes précédents se
  descendent aux algèbres de Lie. […] Supposons `f` très cuspidale. On définit les fonctions `c_θ`
  et `c_f = c_{θ_f}` sur `𝔱_♮(F)`. On pose `I(θ, f) = Σ_{T ∈ 𝒯} |W(H, T)|⁻¹ ν(T) ∫_{𝔱(F)} c_θ(Y)
  c_f(Y) D^H(Y) Δ(Y)^r dY`. Une analogue de la proposition 7.3 entraîne l'absolue convergence de
  cette expression."
* W1 §7.3, Proposition, p. 1214 (the group), for "`θ`, respectivement `τ`, un quasi-caractère de
  `H(F)`, respectivement `G(F)`" (p. 1213): "(i) Les fonctions `c_θ` et `c_τ` sont localement
  constantes sur `T_♮(F)`. (ii) La fonction `t ↦ c_θ(t) c_τ(t) D^H(t) Δ(t)^r` est localement
  intégrable sur `T(F)`."  Proved in §§7.4–7.7, pp. 1214–1218.
* W1 §7.8, p. 1218 (the group): "D'après la proposition 7.3, cette expression est absolument
  convergente."
* **Stated without proof in its source**: §7.9 asserts the convergence on the Lie algebra by
  analogy with Prop 7.3, whose proof (§§7.4–7.7) is written for the group; §7.9 writes no proof of
  the Lie-algebra version.
* Only local integrability is asserted here.  Absolute convergence of the integral over `𝔱(F)`
  gives integrability, hence local integrability, of the integrand.  (On the group, `T(F)` is
  compact, `A_T = 1`, so local integrability and integrability coincide; `𝔱(F)` is not compact,
  and integrability on it also uses that `c_f` vanishes off a compact set, from "à support
  compact modulo conjugaison", W1 §5.3 Lemme, p. 1197, transferred to `𝔤` by "Elle a des
  propriétés similaires à celles énoncées au lemme 5.3", §6.1, p. 1205.  That step is not used.)

**Composite: from W1's `θ_f` to every `τ` with `IsThetaFW1`.**  W1's `θ_f` is defined on
`𝔤_reg(F)` by weighted orbital integrals,
`θ_f(X) = (−1)^{a_{M(X)} − a_G} ν(G_X)⁻¹ D^G(X)^{−1/2} J_{M(X)}(X, f)` (§6.1, p. 1205), which are
not formalized.  The steps, as for `waldspurger2010_thm_7_9`:
1. W1 §7.9 (above) for `θ`, `f`, W1's `θ_f` and W1's measures.
2. BP Thm 5.5.2(ii), p. 117, for `G = SO(V)`: "`J^A(f, f') = ∫_{Γ(𝔤)} D^G(X)^{1/2} θ_f(X)
   J_G(X, f') dX`" for `f ∈ S_scusp(𝔤(F))`, `f' ∈ S(𝔤(F))`, "the integral above being absolutely
   convergent", with `J^A(f, f') = ∫_{A_G(F)\G(F)} ∫_{𝔤(F)} f(x⁻¹Xx) f'(X) dX dx` (Thm 5.5.2(i)
   and BP §5.5, pp. 115–117).  **Announced without proof in its source**: "The proof of these two
   theorems will appear elsewhere" (p. 116).  Here `A_G = 1`, because `V` is not a hyperbolic
   plane (`hV2`): `SO(V)` is semisimple for `dim V ≥ 3`, an anisotropic torus for an anisotropic
   plane, trivial for a line.  BP's `θ_f` (§5.2, p. 109) is W1's (BP follows W1, p. 107).
3. Weyl integration formula on `𝔤` (BP §1.7, p. 32, printed for `f ∈ S(𝔤(F))`; **recalled without
   proof**), applied to `θ_f f'`: `θ_f` is invariant, so `J_G(X, θ_f f') = θ_f(X) J_G(X, f')`, and
   2 becomes `∫ θ_f f' dX = J^A(f, f')`.  Together with the quasi-character, local integrability
   and continuity-on-`𝔤_reg` properties of `θ_f` (W1 §6.1, p. 1205, via §5.3 Lemme, p. 1197; BP
   Prop 4.1.1(ii), p. 74, and (1.7.1), p. 32, as in `waldspurger2010_lemme_6_1_exists_thetaF`,
   clauses 1–3), W1's `θ_f` has `IsThetaFW1` for `μG = dg`.  (Extending the formula from
   `S(𝔤(F))` to the integrable function `θ_f f'` is the step written out in
   `waldspurger2010_lemme_6_1_exists_thetaF`, clause 4(c); W1 §6.1, proof of (2), p. 1205, uses
   it for this function.)
4. `τ = c · θ_f` on `𝔤_reg(F)` when `μG = c · dg`: both are locally integrable with the same
   integrals against all test functions, hence equal almost everywhere, and both are continuous
   on the open set `𝔤_reg(F)`, of full measure; so they agree there.
5. The germs `c_f(Y) = c_{τ, O}(Y ⊕ 0)` read `τ` only at regular elements near `Y ⊕ 0` (the
   expansion is evaluated at `X + Y'` with `Y'` small and regular in `𝔤_X`, which is regular in
   `𝔤`), and the regular coefficients are unique (W1 §4.1–4.2, p. 1194; Harish-Chandra 1999
   Cor 5.10), so `c_f` computed from `τ` is `c` times `c_f` computed from `θ_f`.
6. Local integrability is unchanged by the factor `c > 0` and by the choice of Haar measure `μT`
   on `𝔱(F)` (W1's measure is `ν(T) dY`, deduced through `exp` from `d_c t`, §1.2, p. 1186).
Steps 4–6 are identifications.

**Identifications of the objects** (as for `waldspurger2010_thm_7_9`).
* `F`: W1 §1.1, p. 1184: "un corps local non archimédien de caractéristique nulle", no condition
  on the residue characteristic (`PAdicField`); the case `p = 2` was not checked separately
  against W1's arguments, as for `waldspurger2010_thm_7_9`.
* `L : LuoDatum F` is W1's `V = W ⊕ D ⊕ Z` of §7.2 (p. 1212), `H = SO(W)`, `G = SO(V)`, with the
  form `⟨X, Y⟩ = ½ trace(XY)` (§7.1, p. 1211).  `hV` repeats `LuoDatum.isNondeg_QV`.
* `θ` with `IsLieQuasiCharacter L.SOW L.soW L.bW ψ`: W1 §4.2, p. 1194, with `jHat`/`orbitMeasure`
  as in `waldspurger2010_lemme_6_1_exists_thetaF` (defined by choice, `0` if none exists; on
  centralizers when neither `W` nor `V` is a hyperbolic plane, existence follows from
  `hc_exists_isOrbitMeasure_isJHat`, `LuoDatum.exists_isOrbitMeasure_isJHat_lie`).  `f` with
  `IsVeryCuspidal`: W1 §6.1 (1), p. 1204.
* `T : L.W1Torus` is a torus of the set W1 writes as underlined `𝒯` (§7.3, p. 1213, all tori
  with conditions (1)–(4)), parameterized as in `waldspurger2010_thm_7_9`; the printed sum runs
  over a set `𝒯` of representatives of its `H(F)`-classes (§7.8–7.9, pp. 1218–1219), and every
  such torus lies in some set of representatives, so the printed sum covers every `T`.
  `lieTorusW T.1` is `𝔱(F)`.
* `geomIntegrand ψ θ τ T.1` is the printed integrand on `𝔱_♮(F)` and `0` elsewhere: `IsNatW`
  is W1's `𝔱_♮` (for skew `Y` with distinct eigenvalues on the even-dimensional `W'`, `0` is not an
  eigenvalue on `W'`, so `ker Y = W''`); `cThetaW`, `cFW` follow the orbit recipes of §7.3
  (pp. 1213–1214) at `Y ∈ 𝔱_♮(F)` (§7.9); `weylDiscLie` is `D^H`; `deltaW` is `Δ`.
* Measurability, part of `LocallyIntegrable`, is the Lie analogue of Prop 7.3 (i) (`c_θ`, `c_f`
  locally constant on `𝔱_♮(F)`).  The pieces chosen in the definitions are pinned where they
  matter: when `𝔱 ≠ 0`, `V` is not a hyperbolic plane (`hV2`, and otherwise `dim W = 1` gives
  `𝔥 = 0`) and `W` is not a hyperbolic plane (`eq_zero_of_isW1Elt`, `torusH_zero`,
  `subsingleton_lieTorusW` in `TraceFormula/LieHypW.lean`), so the regular germs are unique
  (`germLie_unique_SOW_of_not_isHypPlane`, `germLie_unique_SOV_of_not_isHypPlane`, from
  `germLie_unique_SO`, `hc_exists_isOrbitMeasure_isJHat` and `exists_isSelfDual`), and the orbits
  `orbitH`, `orbitG` exist (W1 §7.3, pp. 1213–1214, from condition (4), `Cond4`; argued there,
  not formalized) and are unique since `T_Y` is commutative (`orbitH_unique`, `orbitG_unique` in
  `TraceFormula/SOLieCThetaTensor.lean`); when `𝔱 = 0`, the domain is a point and the statement
  is trivial.

**`hV2 : ¬ IsHypPlane L.QV`** is a restriction (W1 §7.9 has none), so it weakens the statement.  It
is needed in step 2 (`A_G = 1`); for `V` a hyperbolic plane, `dim W = 1`, so `𝔥 = 0` and `𝔱 = 0`,
and nothing is lost. -/
axiom waldspurger2010_7_9_locallyIntegrable {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (L : LuoDatum F) (hV : IsNondeg L.QV) (hV2 : ¬ IsHypPlane L.QV) (ψ : NontrivialAddChar F)
    (θ : ↥L.soW → ℂ) (hθ : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θ)
    (f : ↥L.soV → ℂ) (hf : L.IsVeryCuspidal f)
    (μG : Measure ↥L.SOV) (hμG : μG.IsHaarMeasure)
    (τ : ↥L.soV → ℂ) (hτ : L.IsThetaFW1 ψ μG f τ)
    (T : L.W1Torus) (μT : Measure ↥(L.lieTorusW T.1)) [μT.IsAddHaarMeasure] :
    LocallyIntegrable (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ θ τ T.1 (Y : L.EndW)) μT

end GSpinGGP
