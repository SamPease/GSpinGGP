/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxEllTorus
import GSpinGGP.TraceFormula.TxTraceForm
import GSpinGGP.TraceFormula.DescentClassMatch
import GSpinGGP.TraceFormula.LieAlgebra

/-!
# Harmonic analysis on the centralizer `T_x` (cited: Beuzart-Plessis, Waldspurger 2010)

Three results printed for an arbitrary connected reductive group, specialized to the group
`T_x = torusOf x` (`TraceFormula/TxHarmonic.lean`) for semisimple `x ∈ GSpin(W)(F)` admitting an
elliptic regular element (`hell : (d.txEllRegSet x).Nonempty`).

Sources.
* **BP**: R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for
  unitary groups: the archimedean case*, Astérisque 418 (2020), printed page numbers.  Setting,
  §1.1, p. 11: "we fix a field `F` which is either `p`-adic (i.e., a finite extension of `ℚ_p`)
  or `ℝ` the field of real numbers"; "We fix, until the end of Chapter 5, a connected reductive
  group `G` over `F`."
* **W1**: J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de
  Gross–Prasad*, Compos. Math. 146 (2010) 1180–1290, printed page numbers.  Setting, §1.1,
  p. 1184: "Soit `F` un corps local non archimédien de caractéristique nulle" (no condition on the
  residue characteristic); "Soit `G` un groupe algébrique réductif connexe."
* **Arthur**: J. Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991), §1, p. 11 (the
  Haar measure on `A_M(F)`).

## Identification steps shared by the three axioms

* **(T1) The group.**  For semisimple `x` (`hss`), `T_x` is the group of `F`-points of a connected
  reductive group: `T_x = P⁻¹(Z_{SO(W''_x)}(x̄)) ⊆ GSpin(W''_x)`, connected by Steinberg's theorem
  since the derived group of `GSpin(W''_x)` is simply connected (module docstring of
  `TraceFormula/TxHarmonic.lean`).  So `G = T_x` is a specialization of BP's and W1's `G`, not an
  adaptation.  `x` lies in `T_x` and is central there (`T_x` commutes with `x`).
* **(T2) `A_{T_x} = G_m`.**  `hell` gives `t ∈ txEllRegSet x`, whose centralizer in `T_x(F)` is
  compact modulo the scalars `F^×`; it contains `A_{T_x}(F)`, so `A_{T_x}(F)/F^×` is compact.
  `A_{T_x}(F)/F^× = (A_{T_x}/G_m)(F)` (Hilbert 90 for the split torus `G_m`), and a split torus
  with compact group of `F`-points is trivial.  So `A_{T_x}(F) = F^×` (`scalarsIn (torusOf x)`),
  `A_{T_x}(F)\T_x(F) = T_x(F)/F^×` (`TorusQuot (torusOf x)`), and `txEllRegSet x` is BP's
  `T_x(F)_ell ∩ T_{x,reg}(F)` (docstring of `txEllRegSet`; BP §1.1, p. 13: "a maximal torus `T`
  of `G` is said to be elliptic if `A_T = A_G`").
* **(T3) Functions.**  `testFunctions ↥(d.torusOf x)` is `C_c^∞(T_x(F))`, which is BP's
  `S(T_x(F))` for `p`-adic `F` (§1.4, p. 23) and lies in the Harish-Chandra Schwartz space
  `𝒞(T_x(F))` (§1.5, p. 25: for `p`-adic `F`, `𝒞(G(F))` is the union over compact open `K'` of
  the bi-`K'`-invariant functions with `p_d(f) < ∞` for all `d`, which a function in `C_c^∞`
  is).  `d.IsTxStronglyCuspidal x f` is BP's strong cuspidality (§5.1, pp. 107–108: "`f^P = 0`
  for every proper parabolic subgroup `P` of `G`", `f^P(m) = δ_P(m)^{1/2} ∫_{U(F)} f(mu) du`)
  and W1's "très cuspidale" (§5.1, p. 1195: "pour tout sous-groupe parabolique propre `P = MU` de
  `G` et pour tout `x ∈ M(F)`, on a l'égalité `∫_{U(F)} f(xu) du = 0`"), over the proper
  parabolic subgroups of `T_x`, which are the `txParabolic x Fl` with unipotent radical
  `txUnip x Fl` (both directions in the module docstring of `TraceFormula/TxHarmonic.lean`).
* **(T4) Measures.**  BP (§1.6, p. 30) and W1 (§1.2, p. 1186) fix `dg` on `G(F)` through the
  exponential map; `Measure.haar` on `T_x(F)` is `λ · dg` for some `0 < λ < ∞`.  The scalars carry
  `d_c a`, the Haar measure giving their maximal compact subgroup measure `1` (BP §1.6, p. 30: "If
  `F` is `p`-adic, it is the unique Haar measure such that the maximal compact subgroup of
  `A_T(F)` is of measure 1"; W1 §1.2, p. 1186: "Si `T` est déployé, le sous-groupe compact maximal
  de `T(F)` est de volume 1 pour `d_c t`"); this is `txDcA`, and `IsTxDcMeasure` pins it
  (`IsTxDcMeasure.unique`).  `txQuotMeasure` is the quotient `Measure.haar / d_c a` on
  `T_x(F)/F^×` (`isTxDcQuotient_txQuotMeasure`; the fallback value of `txDcScale` is not taken).
  On an elliptic maximal torus `S` of `T_x` (`A_S = A_{T_x} = G_m`), BP's `d_c s` is the measure
  for which `d_c s / d_c a` gives `S(F)/F^×` mass `1` (§1.6, p. 30), i.e. `probHaar` on
  `S(F)/F^×` times `d_c a`.
* **(T5) `θ_f` at elliptic regular points.**  For `t ∈ txEllRegSet x` and `f` strongly cuspidal,
  `txThetaEll x f t` is BP's (§5.2, p. 109) and W1's (§5.3, p. 1196) `θ_f(t)` computed with
  `dg = Measure.haar`, i.e. `λ` times theirs: `M(t) = T_x`, the sign is `1`, the weight is `1`,
  and `ν((T_x)_t)⁻¹ D(t)^{-1/2} J_{T_x}(t, f) = ∫_{(T_x)_t(F)\T_x(F)} f(g⁻¹ t g) dg / d_c t`
  (BP §1.8, p. 33: `J_G(x, f) = D^G(x)^{1/2} ∫_{G_x(F)\G(F)} f(g⁻¹xg) dg`), which is the integral
  over `T_x(F)/F^×` for `Measure.haar / d_c a` because `(T_x)_t(F)/F^×` has
  `d_c t / d_c a`-mass `1` (docstring of `txThetaEll`).
-/

noncomputable section

open MeasureTheory Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

open GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **BP Thm 5.5.1(ii), integrability of `K^A_{f,f'}(x, x)`, at `G = T_x`** (derived axiom:
a printed statement whose hypotheses are checked for our object in this docstring; **stated
without proof in the source**).

**Printed source.**  BP §5.5, pp. 115–116, for a connected reductive group `G` over `F` (§1.1,
p. 11).  P. 115: "Let us set `K^A_{f,f'}(g₁, g₂) = ∫_{G(F)} f(g₁⁻¹ g g₂) f'(g) dg` for all
`f, f' ∈ 𝒞(G(F))` and all `g₁, g₂ ∈ G(F)`."  P. 116, Theorem 5.5.1: "(ii) For all `d ⩾ 0`, there
exists a continuous semi-norm `ν_d` on `𝒞(G(F))` such that
`|K^A_{f,f'}(x, x)| ⩽ ν_d(f) ν_d(f') Ξ^G(x)² σ_{A_G\G}(x)^{-d}` for all `f ∈ 𝒞_scusp(G(F))`, all
`f' ∈ 𝒞(G(F))` and all `x ∈ A_G(F)\G(F)`."  And after (iii): "By the point (ii), the function
`x ∈ A_G(F)\G(F) ↦ K^A_{f,f'}(x, x)` is integrable as soon as `f` is strongly cuspidal."

**Stated without proof in the source**: "The proof of these two theorems will appear elsewhere
[18]" (p. 116), [18] being R. Beuzart-Plessis, "A slight variation of Arthur local trace
formula", in preparation (bibliography of BP).  The same status as
`LitTF.bp_integrable_kernel_scusp`, which is this statement at `G = GSpin(W) × GSpin(V)`.

**Identification steps.**
1. (T1) `G = T_x` (`hss`); (T2) `A_{T_x}(F)\T_x(F) = T_x(F)/F^×` (`hell`), and
   `K^A_{f,f'}(q, q) = ∫_{T_x(F)} f(q⁻¹ g q) f'(g) dg` does not depend on the representative of
   `q` (the scalars are central), so it is the function of the statement, read through
   `Quotient.out`.
2. (T3) `f, f' ∈ C_c^∞(T_x(F)) ⊆ 𝒞(T_x(F))`, and `f` is strongly cuspidal.
3. (T4) Integrability does not depend on the Haar measures: `Measure.haar = λ · dg` on `T_x(F)`
   multiplies the function by `λ`, and `txQuotMeasure` is a positive finite multiple of BP's
   quotient measure on `A_{T_x}(F)\T_x(F)` whatever Haar measure is put on `A_{T_x}(F)`.

The statement is weaker than the print: `f, f'` are restricted from `𝒞` to `C_c^∞`, and only the
integrability is kept, not the bound. -/
axiom bp_thm_5_5_1_ii_tx (d : GGPData F) (x : ↥(GSpin d.QW))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty)
    (f f' : ↥(d.torusOf x) → ℂ) (hf : f ∈ testFunctions ↥(d.torusOf x))
    (hf' : f' ∈ testFunctions ↥(d.torusOf x)) (hsc : d.IsTxStronglyCuspidal x f) :
    Integrable (fun q : d.TorusQuot (d.torusOf x) =>
        ∫ g : ↥(d.torusOf x), f ((Quotient.out q)⁻¹ * g * Quotient.out q) * f' g ∂Measure.haar)
      (d.txQuotMeasure x)

/-- **BP Thm 5.5.1(iv), the geometric expansion of `J^A(f₁, f₂)`, at `G = T_x`, for `f₁, f₂`
both strongly cuspidal** (derived axiom; **stated without proof in the source**; the measure on
`A_{T_x}(F) = F^×` is **Arthur's `d_c a`**, flagged below).

**Printed sources.**
* BP §5.5, p. 116, for a connected reductive group `G` over `F` (§1.1, p. 11): "We set
  `J^A(f, f') = ∫_{A_G(F)\G(F)} K^A_{f,f'}(x, x) dx` for all `f ∈ 𝒞_scusp(G(F))` and all
  `f' ∈ 𝒞(G(F))`", with `K^A_{f,f'}(g₁, g₂) = ∫_{G(F)} f(g₁⁻¹ g g₂) f'(g) dg` (p. 115);
  Theorem 5.5.1: "(iv) We have the geometric expansion
  `J^A(f, f') = ∫_{Γ(G)} D^G(x)^{1/2} θ_f(x) J_G(x, f') dx` for all `f ∈ 𝒞_scusp(G(F))` and all
  `f' ∈ 𝒞(G(F))`, the integral above being absolutely convergent."  **Stated without proof in
  the source**: "The proof of these two theorems will appear elsewhere [18]" (p. 116), [18]
  being R. Beuzart-Plessis, "A slight variation of Arthur local trace formula", in preparation.
* BP §5.2, Lemma 5.2.1, p. 109, for `f ∈ 𝒞_scusp(G(F))` and `x ∈ M(F) ∩ G_reg(F)`: "(iii) If
  `x ∉ M(F)_ell`, we have `J^G_M(x, f) = 0`" ("This is proved in [59] when `F` is `p`-adic",
  [59] = W1, §5.2 Lemme (iii), p. 1196: "Si `A_{G_x} ≠ A_M`, alors `J_M(x, f) = 0`").  Used at
  `M = G`, where `J^G_G(x, f) = J_G(x, f)` (weight `1`).
* BP §5.2, p. 109: `θ_f(x) = (−1)^{a_G − a_{M(x)}} ν(G_x)⁻¹ D^G(x)^{−1/2} J^G_{M(x)}(x, f)`; §1.8,
  p. 33: `J_G(x, f) = D^G(x)^{1/2} ∫_{G_x(F)\G(F)} f(g⁻¹xg) dg`; §1.6, p. 30: `d_c a`, and "`d_c t`
  is the unique Haar measure on `T(F)` such that the quotient measure `d_c t/d_c a` gives
  `T(F)/A_T(F)` the measure 1", "`d_c t = ν(T) dt`"; §1.7, p. 32:
  `∫_{Γ(G)} φ(x) dx = Σ_{T ∈ 𝒯(G)} |W(G,T)|⁻¹ ∫_{T(F)} φ(t) dt`.
* **Flagged: the measure on `A_G(F)`.**  BP's general rule (§1.6, p. 30) would give `A_G(F)` the
  measure lifted by the exponential map.  We use `d_c a`: Arthur, §1, p. 11: "Unless otherwise
  stated, the Haar measure on a compact group will be normalized to have total volume 1. ... In
  general, the kernel of `H_M` in `A_M(F)` is compact, and therefore has a canonical Haar
  measure.  Since the group `H_M(A_M(F))` is either discrete or equal to `𝔞_M`, it also has an
  assigned Haar measure.  The two measures determine a unique Haar measure on `A_M(F)`."  For
  `p`-adic `F` this gives the maximal compact subgroup measure `1`.  It is the only Haar measure
  on `A_G(F)` for which (iv) can hold (the left side scales with it, the right side does not), as
  for `bp_thm_5_5_1_iv`.

**The statement.**  For `f₁, f₂ ∈ C_c^∞(T_x(F))` strongly cuspidal, with
`Φ = txExt (txEllIntegrand f₁ f₂)` (`t ↦ D^{T_x}(t) θ_{f₁}(t) θ_{f₂}(t)` on `T_x(F)`) and, for a
class `c` of elliptic maximal tori with representative `S = Quot.out c`,
`I(c) = ∫_{S(F)/F^×} ∫_{F^×} Φ(q a) d_c a d(probHaar)(q)`: the inner integral converges for every
`q`; `q ↦ ∫ ‖Φ(q a)‖ d_c a` is integrable; `Σ_c |W(T_x, S)|⁻¹ ‖I(c)‖` converges; and
`∫_{T_x(F)/F^×} K^A_{f₁,f₂}(q, q) d(txQuotMeasure) = Σ'_c |W(T_x, S)|⁻¹ I(c)`.

**Identification steps.**
1. (T1)–(T3): `G = T_x`, `A_{T_x}(F) = F^×`, `f₁ ∈ 𝒞_scusp(T_x(F))`, `f₂ ∈ 𝒞(T_x(F))`.
   The left side is `J^A(f₁, f₂)` for `dg = Measure.haar` and the quotient measure
   `Measure.haar / d_c a` on `A_{T_x}(F)\T_x(F)` (T4), the kernel read through `Quotient.out`
   (the scalars are central).
2. **Only elliptic tori.**  For a maximal torus `T` of `T_x` that is not elliptic, a regular
   `t ∈ T(F)` has `A_{(T_x)_t} = A_T ≠ A_{T_x}`, so `t ∉ T_x(F)_ell` and `J_{T_x}(t, f₂) = 0` by
   Lemma 5.2.1(iii) (`f₂` strongly cuspidal); the singular part of `T(F)` is null.  So only the
   elliptic maximal tori contribute.  For semisimple `x` the derived group of `T_x` is simply
   connected (over `F̄`, `Spin(W''_{-1}) × ∏ SL`, the factors acting on orthogonal
   subspaces of `W''_x`), so centralizers of semisimple elements of `T_x` are connected
   (Steinberg); an elliptic maximal torus `S` is the centralizer of any regular `t ∈ S(F)`
   (such `t` exist, `S_reg(F)` being dense), and `t` is then in `txEllRegSet x`.  So the elliptic
   maximal tori are the `TxEllTorus x`, their `T_x(F)`-conjugacy classes are `TxEllTorusClass x`
   (BP's `𝒯(G)` restricted to the elliptic classes), and `|W(T_x, S)| = txWeylCardOf x S`
   (`N_{T_x}(S)(F)/S(F)`, `S` being its own centralizer in `T_x`).  For `S = TxEllTorus`,
   `S(F)/F^×` is compact (`t ∈ txEllRegSet`), so `probHaar` on it is the probability Haar
   measure, not its fallback value.
3. **The integrand on `S(F)`.**  At `s ∈ S_reg(F)`: by (T5), `θ_{f_i}(s)` computed with
   `Measure.haar` is `txThetaEll x f_i s`, and `J_{T_x}(s, f₂) = D(s)^{1/2} ν(S) txThetaEll x f₂ s`
   (BP §1.8 with `dg / ds = ν(S) dg / d_c s`).  So
   `D(s)^{1/2} θ_{f₁}(s) J_{T_x}(s, f₂) ds = D(s) txThetaEll f₁ s · txThetaEll f₂ s · d_c s`
   with `D = weylDisc` for `𝔱_x`, i.e. `Φ(s) d_c s`; and `d_c s = probHaar(S(F)/F^×) ⊗ d_c a`
   (T4).  The singular part of `S(F)` is null, so the values of `Φ` there do not matter.
4. **Constants.**  With `Measure.haar = λ · dg`: the left side is `λ²` times BP's `J^A` (kernel
   and quotient measure), and `Φ` is `λ²` times BP's integrand (two factors `θ_f`, (T5)); `d_c a`,
   `d_c s` and `probHaar` are canonical.  So the equality is equivalent to BP's, with constant `1`.
5. **"Absolutely convergent".**  BP's absolute convergence is
   `∫_{S(F)} |Φ| d_c s < ∞` for each class and the convergence of the weighted sum; by Tonelli
   for `d_c s = probHaar ⊗ d_c a` it gives the second conjunct and the inner integrability for
   almost every `q`, and `TxEllTorusClass x` is finite.  The first conjunct, inner integrability
   for **every** `q`, is beyond the "almost every" of Tonelli and follows from the definitions:
   for fixed `q`, `a ↦ Φ(q a)` is locally constant (each `f_i` is right invariant under a compact
   open subgroup of `T_x(F)`, which contains a compact open subgroup of the central `F^×`; and
   `weylDisc` is constant on `F^×`-cosets) and has compact support in `F^×` (the spinor norm
   `N(y⁻¹ q a y) = a² N(q)` must lie in the compact set `N(supp f_i)`), so it is integrable.
   The summability conjunct is weaker than BP's absolute convergence of the sum.
6. **Binders.**  The Borel σ-algebra on `S(F)/F^×` is put by `letI` (the same as the instance on
   `T_x(F)/F^×`); `d_c a` is `txDcA x` (T4).

The statement is weaker than the print: `f₂` is also assumed strongly cuspidal, `f₁, f₂` are in
`C_c^∞`, and only the elliptic part of `Γ(T_x)` is written (the rest vanishes by Lemma
5.2.1(iii)). -/
axiom bp_thm_5_5_1_iv_tx_ell (d : GGPData F) (x : ↥(GSpin d.QW))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty)
    (f₁ f₂ : ↥(d.torusOf x) → ℂ) (h₁ : f₁ ∈ testFunctions ↥(d.torusOf x))
    (h₂ : f₂ ∈ testFunctions ↥(d.torusOf x))
    (hc₁ : d.IsTxStronglyCuspidal x f₁) (hc₂ : d.IsTxStronglyCuspidal x f₂) :
    letI : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
    haveI : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
    let Φ : ↥(GSpin d.QW) → ℂ := d.txExt x (d.txEllIntegrand x f₁ f₂)
    let I : d.TxEllTorusClass x → ℂ := fun c =>
      ∫ q : d.TorusQuot (Quot.out c).val,
        ∫ a : ↥(d.scalarsIn (d.torusOf x)),
          Φ (((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) *
            ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW))) ∂(d.txDcA x)
        ∂(probHaar (d.TorusQuot (Quot.out c).val))
    (∀ c : d.TxEllTorusClass x, ∀ q : d.TorusQuot (Quot.out c).val,
        Integrable (fun a : ↥(d.scalarsIn (d.torusOf x)) =>
          Φ (((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) *
            ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW)))) (d.txDcA x)) ∧
    (∀ c : d.TxEllTorusClass x, Integrable (fun q : d.TorusQuot (Quot.out c).val =>
        ∫ a : ↥(d.scalarsIn (d.torusOf x)),
          ‖Φ (((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) *
            ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW)))‖ ∂(d.txDcA x))
        (probHaar (d.TorusQuot (Quot.out c).val))) ∧
    Summable (fun c : d.TxEllTorusClass x =>
      ((d.txWeylCardOf x (Quot.out c).val : ℝ))⁻¹ * ‖I c‖) ∧
    ∫ q : d.TorusQuot (d.torusOf x),
        ∫ g : ↥(d.torusOf x), f₁ ((Quotient.out q)⁻¹ * g * Quotient.out q) * f₂ g ∂Measure.haar
      ∂(d.txQuotMeasure x) =
      ∑' c : d.TxEllTorusClass x, ((d.txWeylCardOf x (Quot.out c).val : ℂ))⁻¹ * I c

/-- **Lift of Lie quasi-characters on `𝔱_x` to strongly cuspidal functions on `T_x`, near the
central point `x`** (derived axiom, from Waldspurger 2010; **the existence of good neighbourhoods,
W1 §3.1, is stated without proof in the source**).

**Printed sources** (W1, for a connected reductive group `G` over `F`, §1.1, p. 1184; a
nondegenerate symmetric `G(F)`-invariant bilinear form on `𝔤(F)` and a character `ψ` fixed,
§1.2, p. 1185).
* §3.1, p. 1192, for `x ∈ G_ss(F)`: "On dira qu'un sous-ensemble `ω ⊂ 𝔤_x(F)` est un bon
  voisinage de `0` s'il vérifie les conditions (1) à (7) ci-dessous.  (1) L'ensemble `ω` est un
  `G_x`-domaine compact modulo conjugaison, invariant par `Z_G(x)(F)` et contenant `0`.  (2)
  L'exponentielle est définie sur `ω` ; c'est un homéomorphisme équivariant pour la conjugaison
  par `Z_G(x)(F)` de `ω` sur un `G_x`-domaine `exp(ω)` de `G_x(F)`. ..."  "De bons voisinages de
  `0` existent, aussi petits que l'on veut en ce sens que, si `ω_0` est un voisinage de `0` dans
  `𝔤_x(F)`, il existe un bon voisinage `ω` de `0` tel que `ω ⊂ ω_0^{G_x}`."  **Stated without
  proof.**  Same page: "La condition (4) entraîne que, pour `X ∈ ω`,
  `Z_G(x exp(X))(F) ⊂ Z_G(x)(F)` et `G_{x exp(X)} = (G_x)_X ⊂ G_x`."  A `G`-domaine is an open,
  closed, conjugation-invariant subset (§1.2, p. 1186).
* §4.2, p. 1194: `θ` on `𝔤(F)` is a quasi-character if for every `X ∈ 𝔤_ss(F)` there are a
  `G_X`-domaine `ω` in `𝔤_X(F)` containing `0` and coefficients with
  `θ(X + Y) = Σ_{O ∈ Nil(𝔤_X)} c_{θ,O}(X) ĵ(O, Y)` "presque partout pour `Y ∈ ω`".
* Prop. 6.4, p. 1209 (proved there): "Soit `θ` un quasi-caractère de `𝔤(F)` à support compact
  modulo conjugaison.  Alors il existe une fonction `f ∈ C_c^∞(𝔤(F))` très cuspidale telle que
  `θ = θ_f`."
* §5.1, p. 1195: "Si `Ω` est un `G`-domaine dans `G(F)` et si `f` est très cuspidale, alors
  `f 1_Ω` est très cuspidale"; §6.1, p. 1205, for `𝔤(F)` (**asserted without written proof** by
  analogy with the group case): "Les propriétés énoncées dans les §§ 5.1 et 5.2 restent vraies",
  and `θ_f` on `𝔤_reg(F)` "a des propriétés similaires à celles énoncées au lemme 5.3" (§5.3
  Lemme, p. 1197: "localement constante sur `G_reg(F)`").
* Lemme 6.2, p. 1205 (proved there): "Soient `x ∈ G_ss(F)`, `ω` un bon voisinage de `0` dans
  `𝔤_x(F)` et `ϕ ∈ C_c^∞(𝔤_x(F))`.  On suppose `ϕ` très cuspidale et à support dans `ω`.  On
  suppose que `θ_ϕ` est invariant par `Z_G(x)(F)` et que `x` est elliptique, c'est-à-dire que
  `A_{G_x} = A_G`.  Alors il existe `f ∈ C_c^∞(G(F))` telle que `f` soit très cuspidale et
  `θ_{f,x,ω} = θ_ϕ`."
* §5.6, p. 1199: `θ_{f,x,ω}(X) = θ_f(x exp(X))` for `X ∈ ω` (`0` otherwise), on `𝔤_{x,reg}(F)`,
  "localement constantes sur `𝔤_{x,reg}(F)`" (Lemme).

**Modelling step (`exp = expA`), not in the source.**  As in `Literature/Waldspurger.lean`:
W1's exponential (§1.2, p. 1186: "On sait que l'on peut définir une application exponentielle")
is not defined there; we identify it near `0` with the exponential series `expA F` of `C(W)`,
through which `T_x ⊆ C(W)^×` is a faithful linear representation (near `0` the exponential of a
linear algebraic group is the exponential series of a faithful representation; Bourbaki, *Lie
groups and Lie algebras*, Ch. III), say on a neighbourhood `U` of `0`.  W1 §3.1 is applied to the
neighbourhood `ω₀ ∩ U ∩ 𝔱_x` of `0` in `𝔱_x(F)`; every `Y ∈ ω` is `T_x(F)`-conjugate into it, and
both exponentials are equivariant (`expA_units_conj`), so they agree on `ω`.

**Identification steps.**
1. (T1), (T2): `G = T_x`.  `x` is central in `T_x`, so `(T_x)_x = Z_{T_x}(x) = T_x`, `𝔤_x = 𝔱_x`
   (`lieTx x`), `A_{(T_x)_x} = A_{T_x}` (`x` is elliptic in W1's sense), and invariance under
   `Z_{T_x}(x)(F) = T_x(F)` is conjugation invariance.
2. The form: `cliffTraceBilin d.QW` is symmetric (`cliffTraceBilin_symm`), invariant under
   conjugation by every unit of `C(W)`, in particular by `T_x(F)` (`cliffTraceBilin_conj`), and
   nondegenerate on `𝔱_x` (`restrictForm_cliffTraceBilin_lieTx_nondegenerate`).
3. **The witness `ω`.**  A good neighbourhood `ω ⊂ (ω₀ ∩ U ∩ 𝔱_x)^{T_x}` (W1 §3.1).  By (1) it
   is open in `𝔱_x(F)` and contains `0` (first conjunct), it is invariant under `T_x(F)` (second
   conjunct), and it lies in `𝔱_x` with every element `T_x(F)`-conjugate into `ω₀` (third
   conjunct; `Y = g⁻¹ Y' g` with `Y' ∈ ω₀`, `g ∈ T_x(F)`).
4. **`b` is a quasi-character in W1's sense, with support compact modulo conjugation.**  Fix any
   `ψ : NontrivialAddChar F` (which exists for every `p`-adic `F`).
   `IsLieQuasiCharacter (txAmb x) (lieTx x) (cliffTraceBilin d.QW) ψ b` gives invariance of `b` on
   `𝔱_{x,reg}(F)` and, at each semisimple `X ∈ 𝔱_x(F)`, the expansion pointwise at the `Y` regular
   in `𝔱_{x,X}` in a neighbourhood of `0`.  Shrinking that neighbourhood so that `Y` regular in
   `𝔱_{x,X}` implies `X + Y ∈ 𝔱_{x,reg}(F)`, both sides are invariant under `(T_x)_X(F)` (`b` on
   `𝔱_{x,reg}(F)`, and `ĵ(O, ·)`), so the expansion holds on its `(T_x)_X(F)`-saturation, which
   contains a `(T_x)_X`-domaine containing `0` (W1 §3.1 at `1` for `(T_x)_X`); the regular set is
   conull.  Here `Z_{T_x}(X) = (T_x)_X` is connected (BP §1.1, p. 13; W1 §6.4, p. 1209) and
   `cliffTraceBilin d.QW` stays nondegenerate on `𝔱_{x,X}`
   (the centralizer of a semisimple element, as for `𝔱_x` itself), so `NilOrbit` is `Nil(𝔱_{x,X})`.  Because
   `IsLieQuasiCharacter` is a hypothesis, each `jHat` is either W1's `ĵ(O, ·)` (up to a positive
   scalar absorbed into `c_O`) or the fallback `0` (giving `c_O = 0`), so no existence of
   `orbitMeasure`/`jHat` on nonzero orbits is assumed; at `O = {0}`, `δ_0` and `1` witness them
   directly.  Thus `b` satisfies W1 §4.2 for the fixed form and `ψ`, and vanishes off `ω`, which is
   closed and compact modulo conjugation (W1 §3.1 (1)).
5. **Lift.**  Prop. 6.4 gives `ϕ₀ ∈ C_c^∞(𝔱_x(F))` very cuspidal with `θ_{ϕ₀} = b`.  Both are
   locally constant on the open set `𝔱_{x,reg}(F)` (for `b`, at regular `X`, `Nil(𝔱_{x,X}) = {0}`
   and `ĵ({0}, ·) ≡ 1`, W1 p. 1209: "La fonction `ĵ({0}, .)` est constante de valeur 1", making `b`
   constant near `X` on `𝔱_{x,X}`, and `T_x(F)`-conjugation invariance upgrades this to an open
   neighbourhood of `X` in `𝔱_{x,reg}(F)` since conjugation `T_x(F) × 𝔱_{x,X} → 𝔱_x(F)` is a
   submersion at `(1, X)`; for `θ_{ϕ₀}`, §6.1 with §5.3 Lemme), so the a.e. equality holds at
   every regular point.  `ϕ = ϕ₀ 1_ω` is very cuspidal (§5.1 via §6.1; `ω` is a `T_x`-domaine),
   supported in `ω`, and `θ_ϕ = 1_ω θ_{ϕ₀} = b` on `𝔱_{x,reg}(F)` (orbital integrals of `ϕ₀ 1_ω`
   at `Y` are `1_ω(Y)` times those of `ϕ₀`).  Lemme 6.2 at the central point `x` gives `f₀`
   very cuspidal in `C_c^∞(T_x(F))` with `θ_{f₀}(x exp Y) = b(Y)` for `Y ∈ ω ∩ 𝔱_{x,reg}(F)`.
6. **Reading the value.**  Let `Y ∈ ω` and `t = x exp Y ∈ txEllRegSet x`.  By §3.1 (consequence of
   (4)), `(T_x)_t = ((T_x)_x)_Y = (T_x)_Y`, so `Y` is regular in `𝔱_x`.  By (T5),
   `txThetaEll x f₀ t = λ θ_{f₀}(t)` with `Measure.haar = λ · dg`, `0 < λ < ∞`.  The function
   `f = λ⁻¹ f₀` is in `C_c^∞(T_x(F))`, strongly cuspidal (T3), and `txThetaEll x f t = b(Y)`.

The statement is weaker than the print: `ω` is existential and only clauses (1) and the
inclusion in `ω₀^{T_x}` are stated, values are asserted only at elliptic regular points, and `b`
is assumed a quasi-character for every `ψ`. -/
axiom waldspurger2010_lift_tx_ell (d : GGPData F) (x : ↥(GSpin d.QW))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty)
    {ω₀ : Set (CliffordAlgebra d.QW)} (hω₀ : ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW)) :
    ∃ ω : Set (CliffordAlgebra d.QW),
      (Subtype.val ⁻¹' ω : Set ↥(d.lieTx x)) ∈ 𝓝 (0 : ↥(d.lieTx x)) ∧
      (∀ t : ↥(d.torusOf x), ∀ Y ∈ ω,
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((t : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω) ∧
      (∀ Y ∈ ω, Y ∈ d.lieTx x ∧ ∃ t : ↥(d.torusOf x),
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
          ((((t : ↥(GSpin d.QW))⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) ∈ ω₀) ∧
      ∀ b : ↥(d.lieTx x) → ℂ,
        (∀ ψ : NontrivialAddChar F,
          IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ b) →
        (∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∉ ω → b Y = 0) →
        ∃ f ∈ testFunctions ↥(d.torusOf x), d.IsTxStronglyCuspidal x f ∧
          ∀ (Y : ↥(d.lieTx x)) (t : ↥(d.torusOf x)), (Y : CliffordAlgebra d.QW) ∈ ω →
            (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
              ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
                expA F (Y : CliffordAlgebra d.QW) →
            t ∈ d.txEllRegSet x → d.txThetaEll x f t = b Y

end GSpinGGP
