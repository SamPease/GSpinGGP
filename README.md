# GSpinGGP

A Lean 4 + Mathlib formalization, **in progress**, of the local Gan–Gross–Prasad conjecture for
general spin groups over a local field of characteristic zero (p-adic, ℝ or ℂ), following the PhD
dissertation

> Samantha Pease, *The Local Gan-Gross-Prasad Conjecture for General Spin Groups*,
> Rutgers University–Newark, 2026. [doi:10.7282/t3-qb3s-s249](https://doi.org/10.7282/t3-qb3s-s249)

cited in the source as "Thesis". The proof adapts Beuzart-Plessis's local trace formula for
unitary groups (Astérisque 418) and Waldspurger's and Luo's work on special orthogonal groups.

**This is a work in progress.** The main theorem is stated for every local field of characteristic
zero. Its proof is assembled for non-archimedean fields, where it still depends on unproved steps
(`sorry`) and on results from the literature that are assumed as axioms; for `F = ℝ, ℂ` it is, at
present, a single unproved step.
See [Status](#status), and the **[blueprint](https://sampease.github.io/GSpinGGP/)**, whose
[dependency graph](https://sampease.github.io/GSpinGGP/blueprint/dep_graph_document.html) shows
every step of the proof coloured by formalization status.

## The main theorem

Let `F` be a local field of characteristic zero: in Lean, a nontrivially normed field that is
complete, locally compact and of characteristic zero (`LocalField`). The archimedean ones are
proved here to be `ℝ` and `ℂ`; that the others are the finite extensions of some `ℚ_p` is
classical and not proved here. The dissertation treats `F` p-adic or `ℝ`. Let `W ⊂ V` be quadratic spaces over `F` with
`V = W ⊕ Z`, `Z` split of odd dimension, and let `(G, H, ξ)` be the associated GGP triple,
`G = GSpin(W) × GSpin(V)`, with `G` quasi-split.
For a tempered irreducible representation `π` of `G(F)` write `m(π) = dim Hom_H(π^∞, ξ)`, the
`H(F)`-equivariant linear forms on the smooth vectors (continuous ones if `F = ℝ, ℂ`).
Given tempered packets `Π_α` on the pure inner forms `G_α` that are stable, transfer to one another
with the Kottwitz sign, and are generic for every Whittaker datum (Thesis §6.3), exactly one
member `π` of `⊔_α Π_α` has `m(π) = 1`, and all others have `m(π) = 0` (Thesis Thm. 6.4.1).

In Lean (`GSpinGGP/Main.lean`):

```lean
variable {F : Type} [NontriviallyNormedField F] [LocalField F] (ψ : NontrivialAddChar F)

theorem local_ggp (d : GGPData F) (hqs : d.IsQuasiSplit) (IF : InnerFormSystem d)
    (P : TemperedPacketFamily d IF) :
    (∃! p : Σ α : IF.Idx, P.ι α, mult ψ (IF.data p.1) (P.rep p.1 p.2) = 1) ∧
    ∀ p : Σ α, P.ι α, mult ψ (IF.data p.1) (P.rep p.1 p.2) = 1 ∨
      mult ψ (IF.data p.1) (P.rep p.1 p.2) = 0
```

The Langlands parameter is not modelled: the theorem is stated for every family of packets
satisfying the stability, transfer and genericity hypotheses, which is all the proof uses.

`local_ggp` is proved by cases on the field. For `F` non-archimedean it is
`local_ggp_of_isUltrametricDist`, whose proof is assembled, with the `sorry`s and axioms listed
under [Status](#status). For `F = ℝ, ℂ` it is `local_ggp_of_not_isUltrametricDist`, which is, at
present, a single unproved step (`sorry`).

## Status

As of December 2026:

- **Unproved steps.** The project builds with 13 declarations containing `sorry`. The main theorem `local_ggp`
  depends on 6 of them. A `sorry` is a step this project still owes.
- **Assumed results.** Results from the literature are assumed as `axiom`s in `GSpinGGP/Literature/`, each
  with a docstring citing its source. They are where the formalization stops, and are not meant to be
  proved here. There are 60; `local_ggp` uses 46 of the 60. All of them enter through its non-archimedean
  case. They are described under [Literature axioms](#literature-axioms).
- **Definitions are never axiomatized.** `GSpinGGP/Sanity/` checks key definitions on small cases (a
  few of these checks are hand computations recorded as `sorry` statements).

To see exactly what the main theorem rests on:

```lean
import GSpinGGP
#print axioms GSpinGGP.local_ggp
```

### The 6 unproved steps under the main theorem

- One is the whole case `F = ℝ, ℂ`, `local_ggp_of_not_isUltrametricDist`.
- The other 5 are on the path of the non-archimedean case. They are of two kinds, plus some smaller
  lemmas:
  - the analytic core of the local trace formula (Thesis Ch. 8–12, e.g. the bound on the kernel of
    the distribution `J` and its spectral expansion);
  - published results that the dissertation adapts to general spin groups (see
    [the rule for axioms](#the-rule-for-axioms)).

  One of them, `m(i_Q^G σ) = m(σ̃)` for a parabolically induced representation (Thesis
  Cor. 9.5.1(i), `mult_parInd_eq_mult_leviFactor`), is stated for every local field of
  characteristic zero; its `p`-adic case is proved (`mult_parInd_eq_mult_leviFactor_padic`,
  `TraceFormula/LpiNonvanishing.lean`).

### Proved here from Tau Ceti and Mathlib

Several classical results that were once assumed are now proved, mostly from the
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) library, which this project depends on:

- Classical facts about quadratic forms: Witt cancellation and decomposition, Cartan–Dieudonné, the
  classification over `p`-adic fields.
- Hilbert's Theorem 90 for `GL_m` (`GGP/Hilbert90.lean`), from Mathlib's linear independence of
  characters, and from it Hilbert 90 for the units of a central simple algebra
  (`GGP/Hilbert90Units.lean`).
- Schur's lemma for irreducible unitary representations (Dixmier 13.1.4: the commutant is the
  scalars; `Foundations/UnitarySchur.lean`), from Tau Ceti's Schur lemma for topologically irreducible
  unitary representations.
- The existence of self-dual Haar measures on finite-dimensional `p`-adic vector spaces
  (`exists_isSelfDual`, `Foundations/SelfDualExists.lean`), from Tau Ceti's Fourier inversion for the
  self-dual measure of a pairing.
- Weil's quotient-measure formula for unimodular groups (existence and uniqueness of the measure on
  `S\Γ`; `weil_quotient_radon`, `Foundations/WeilQuotient.lean`), from Tau Ceti's coset measures.
- The integration formula `∫_G f = c ∫_K ∫_P f(p k) dp dk` for `G = P K` with `P` closed and `K`
  compact (`integral_eq_mul_integral_compact_integral`, `Foundations/OpenProductHaar.lean`), from
  the uniqueness of Haar measure on `P × K`.
- The rank lower bound on centralizers in `so(V)` over an algebraically closed field of
  characteristic zero (`jantzen_finrank_soCentMat_ge`, `Foundations/SoCentralizerRank.lean`) and the
  Jordan partition of regular nilpotent elements (`jantzen_regularNil_partition`,
  `GGP/SoRegularNilpotent.lean`), from Tau Ceti's rank lower bound on centralizers of Killing Lie
  algebras, its split orthogonal Cartan subalgebras, the Jacobson–Morozov theorem and principal `sl₂`
  triples.

## Literature axioms

### The rule for axioms

No axiom states for general spin groups a result that its source states for another group. Where
the dissertation adapts a published result (stated for orthogonal or unitary groups, groups with
compact centre, pure inner forms, …) or combines several, the statement is a theorem with `sorry`,
and its docstring names the exact ingredients and sketches the argument.

There are two classes of axiom:

- A **verbatim** axiom is a statement printed in its source, for the group the source treats,
  specialized. (`bp_integrable_kernel_scusp`, `bp_thm_5_5_1_iv` and `weyl_integration_exists` are
  stated without proof in their sources.)
- A **derived** axiom is a short, explicit combination of such statements, or a printed statement
  whose hypotheses are checked for our object in the docstring only; the docstring quotes the
  ingredients and gives the steps. 48 of the 60 are derived (`scripts/derived-axioms.txt`); each is
  described [below](#the-derived-axioms).

### Axioms not used by the main theorem

Fourteen of the 60 are not used by `local_ggp`. They are inputs of steps not yet assembled.

| Axiom | Source | Intended for |
|---|---|---|
| `exists_iwasawaPair_xi_sq_integrable` | Waldspurger 2003, Lemme II.1.5 | estimates of Thesis Ch. 8 and 10 |
| `exists_iwasawaPair_xi_le_sqrt_rho` | Beuzart-Plessis, Prop 1.5.1(ii); Waldspurger 2003, Lemme II.4.4 | estimates of Thesis Ch. 8 and 10 |
| `exists_iwasawaPair_integral_oppU_xi_le` | Waldspurger 2003, Prop II.4.5; cf. Beuzart-Plessis, Prop 1.5.1(iv) | estimates of Thesis Ch. 8 and 10 |
| `waldspurger2003_cartan` | Waldspurger 2003, §I.1 (4), p. 241, and p. 255 | the same (used in the proof of Thesis Lemma 8.2.1(i)–(ii)) |
| `bp_unipotent_xi_integrable` | Beuzart-Plessis, Cor. B.3.2, p. 291 | the same (used in the proof of Thesis Lemma 8.2.1(iii)) |
| `waldspurger2010_whittaker_line` | Waldspurger 2010 (*2ème partie*), §3.5, p. 26 | the Whittaker expansion of the inducing data in Thesis Prop. 9.3.7 |
| `waldspurger2010_lemme_3_7_i` | Waldspurger 2010 (*2ème partie*), Lemme 3.7(i), p. 31 | the same |
| `waldspurger2010_lemme_3_7_ii_top` | Waldspurger 2010 (*2ème partie*), Lemme 3.7(ii), p. 31, for `h = k`, and Lemme 3.6, p. 27 | the same |
| `waldspurger2010_kirillov` | Waldspurger 2010 (*2ème partie*), p. 73 | the same |
| `waldspurger2003_prop_III_4_1_i` | Waldspurger 2003, Prop. III.4.1(i), p. 269, and its proof, for the Levi quotients of `GSpin(W) × GSpin(V)` | the proof of Thesis Thm 9.2.1, Lemma 9.2.3 and Cor. 9.5.1(i) |
| `waldspurger2003_prop_III_4_1_ii` | Waldspurger 2003, Prop. III.4.1(ii), p. 269; Beuzart-Plessis, §2.6, p. 51 | the proof of Thesis Thm 9.2.1 (§9.4) |
| `waldspurger2003_prop_IV_2_2_i` | Waldspurger 2003, Prop. IV.2.2(i), p. 284 | the proof of Thesis Thm 9.2.1 and Lemma 9.2.3 |
| `waldspurger2003_plancherel` | Waldspurger 2003, Théorème VII.2.5 and Théorème VIII.1.1, p. 320, with Prop. VI.3.1, p. 302, and Prop. VII.2.1, p. 317; Beuzart-Plessis, §2.6, p. 51 | the same |
| `waldspurger2010_isIrreducible_unitaryInd_gl` | Waldspurger 2010 (*2ème partie*), §5.3, p. 75; Beuzart-Plessis, p. 172 | Thesis Prop. 9.3.7 for a parabolic subgroup whose Levi subgroup has several `GL` factors |

### Where some of the used axioms enter

- **The limit `lim_{s → 0⁺} m_{geom,s}(θ)`** (Thesis Prop 12.1.1(i), `tendsto_mGeomS_of_mem_QC`, proved
  by the thesis's induction on `dim G`). Five axioms enter here. Four are in the Lie-algebra step:
  - `bp_sqrt_weylDiscLie_mul_locallyBounded` (Beuzart-Plessis, Prop 4.1.1(ii), Lie-algebra half);
  - `bp_prop_4_6_1_i` (Beuzart-Plessis, Prop 4.6.1(i), scaling decomposition of Lie
    quasi-characters);
  - `bp_prop_4_1_1_i_jHat` (Beuzart-Plessis, Prop 4.1.1(i), that `ĵ(O, ·)` is a quasi-character on
    `𝔤(F)`);
  - `bp_eq_3_4_6_gspin` (Beuzart-Plessis, (3.4.6), vanishing of the regular nilpotent Fourier
    transform sum off the quasi-split Cartan, stated without proof in its source).

  The fifth, `hc_exists_isOrbitMeasure_isJHat` (existence of the orbit measures and of the functions
  `ĵ(O, ·)`), is in the semisimple descent step.
- **The Lie-algebra geometric expansion on `so(W) ⊕ so(V)`** (`luo_lie_geomExpansion_SO`,
  `TraceFormula/LuoExpansion.lean`): `waldspurger2010_lemme_6_1_exists_thetaF` (Waldspurger's `θ_f`
  on `so(V)`), `waldspurger2010_thm_7_9` and `waldspurger2010_7_9_locallyIntegrable`. The first two
  also enter through the descent when `W` is a hyperbolic plane (`exists_isThetaFW1_of_hypW`,
  `exists_hypW_descent`, `geomAt_near_hypW`).
- **Special presentations.** `tits_iwasawa_specialStab` (the Iwasawa decomposition for a special
  maximal compact subgroup in lattice form) enters through the existence of special presentations
  (`exists_specialK`) and through the decomposition `g = u a g₀ k` of Waldspurger 2010, §7.2
  (`kappa_spec`).
- **`θ_f` of a strongly cuspidal function.** `weyl_integration_exists` (the Weyl integration
  formula) and the three axioms on Beuzart-Plessis's `θ_f`, `waldspurger2010_lemme_5_3`,
  `waldspurger2010_cor_5_9` and `bp_thm_5_5_1_iv`, enter through `thetaF`, which is Beuzart-Plessis's
  formula for `θ_f`.
- **Lifting near elliptic points.** `waldspurger2010_lift_ell` (Waldspurger 2010, §3.1, Prop 6.4
  and Lemme 6.2), the lift of a quasi-character of `𝔤_x(F)`, `x` elliptic, to a strongly cuspidal
  function on `G(F)`, enters through `exists_scusp_lift_ell`.
- **The geometric expansion near elliptic semisimple points** (Thesis Prop 12.3.1,
  `exists_good_nhd_of_diag_ell`, `TraceFormula/GoodNhdDiagEll.lean`). Six axioms enter here, all by
  descent to `G_x = G'_x · (T_x × T_x)` at `diag x`, `x ∈ GSpin(W)(F)` elliptic:
  - `bp_prop_5_7_1_diag` (Beuzart-Plessis, Prop 5.7.1), the lift from `G_x(F)` to `G(F)`;
  - `bp_3_2_5_HmodAGH` (Beuzart-Plessis, (3.2.5)), the integration formula of semisimple descent for
    `H/A_{G,H}`;
  - `bp_thm_5_5_1_ii_tx` and `bp_thm_5_5_1_iv_tx_ell` (Beuzart-Plessis, Thm 5.5.1(ii), (iv)),
    Arthur's local trace formula on `T_x`;
  - `waldspurger2010_lift_tx_ell` (Waldspurger 2010, §3.1, Prop 6.4 and Lemme 6.2), the lift of a
    quasi-character of `𝔱_x(F)` to `T_x(F)`;
  - `renard_isMulRightInvariant_haar_torusOf` (Renard, V.5.4), unimodularity of `T_x(F)`.
- **Geometric multiplicity of an induced character.** `mGeom_charG_parInd_eq` (Thesis Lemma 7.3.1,
  Prop. 7.4.1(i)) uses seven axioms on Levi subgroups and induced characters:
  `hc_character_exists_admissible_levi`, `hc_character_isQuasiCharacter_admissible_levi` and
  `germ_unique_levi` (Harish-Chandra on `M`), `waldspurger_regular_isInducedFrom` (induction of
  regular nilpotent orbits), `bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3` (the character of
  `i_P^G(σ)` and its germs), and `rodier_germ_one_glPart` (Rodier's theorem on the `GL`-part of
  `M`).

That the three axioms on `θ_f` and `waldspurger2010_lift_ell` say what the sources say rests in part
on three theorems proved here: `finite_parabolics` (so that the weight `v_M` in `θ_f` is not a junk value),
`exists_isCompact_conj_mem` (convergence of the orbital integrals) and `sameWtSpaces_of_M_eq`
(independence of the presentation of `M`). The first two are used in the same way for
`bp_prop_5_7_1_diag`, whose `thetaGxBP` uses the same weight and orbital integrals.

### Two remarks on what the axioms say

**Uniqueness of germs implies existence of orbit measures.** Two verbatim axioms say slightly more
than uniqueness: `germ_unique` and `germLie_unique_SO` (Harish-Chandra's linear independence of the
`μ̂_O`, read as uniqueness of the germ coefficients on regular nilpotent orbits), and likewise the
derived `germ_unique_levi` for a Levi subgroup. They imply that each regular nilpotent orbit carries
an orbit measure and a function `ĵ(O, ·)` in the normalization used here, because `ĵ(O, ·)` is
defined as `0` when no such measure exists and the coefficients would then not be unique. This
existence is part of Harish-Chandra's theory (his statement presupposes `μ_O` and `μ̂_O`); it is not
constructed here, and `GGPData.exists_isOrbitMeasure_isJHat_of_mem_nilReg` uses it. For the group
centralizers `G_x` and all nilpotent orbits, existence is the derived axiom
`hc_exists_isOrbitMeasure_isJHat`.

**Admissible and unitary representations.** The axioms on characters (Harish-Chandra,
Beuzart-Plessis) and on multiplicity one (Pan Yan) are stated, as in their sources, for irreducible
admissible smooth representations; the exception is `rodier_germ_one` (Rodier, Mœglin–Waldspurger),
which is still stated for irreducible tempered unitary representations. The forms of the former for
the unitary representations of the main theorem are proved, from Cartier's corollary of Bernstein's
theorem (admissibility of the smooth vectors of an irreducible unitary representation,
`cartier_admissible`), density of smooth vectors (`UnitaryRep.dense_smoothVectors`, proved here),
and Flath's tensor-product theorem (`flath_tensor_decomposition`), the two axioms both verbatim
(`Literature/SmoothRepresentations.lean`, `Foundations/SmoothRepresentations.lean`,
`GGP/UnitaryCharacters.lean`, `GGP/MultOne.lean`). The same corollary of Cartier, admissibility
only, for the Levi quotient of a parabolic subgroup is the derived axiom
`cartier_admissible_leviQuot`.

### The derived axioms

For each derived axiom: the printed statements it combines, and the steps between the print and the
Lean statement. The docstrings give the full detail.

<details>
<summary>Galois cohomology (3)</summary>

- `exists_rel_torusBar_of_fixerBar`, `finite_H1_normalizerBar`, `finite_H1_torusBar`: applied to
  groups of `F̄`-points whose description as algebraic groups, and for Kottwitz's lemma as a
  fundamental maximal torus, is argued in the docstring.

</details>

<details>
<summary>Waldspurger's Lie-algebra formula for <code>(SO(V), SO(W))</code> (3)</summary>

- `waldspurger2010_lemme_6_1_exists_thetaF`: Waldspurger's `θ_f` for a very cuspidal `f` on `so(V)`:
  a locally integrable quasi-character, continuous on the regular set, representing the orbital
  pairing of `f`. From Waldspurger 2010 §6.1 and Beuzart-Plessis's expansion of the kernel, stated
  without proof in its source, with the Weyl integration formula, which is printed for Schwartz
  functions and applied to `θ_f f'`, as in Waldspurger 2010 §6.1 (proof of (2)) and Beuzart-Plessis
  Prop 5.6.1(i).
- `waldspurger2010_thm_7_9`: Waldspurger's Lie-algebra integral formula for `(SO(V), SO(W))`, with
  his `θ_f`, which is not formalized, replaced by any function representing the orbital pairing of
  `f`. The link uses Beuzart-Plessis's expansion of the kernel, stated without proof in its source,
  and the Weyl integration formula.
- `waldspurger2010_7_9_locallyIntegrable`: local integrability of the integrand of Waldspurger's
  `I(θ, f)` on each `𝔱(F)`, for `V` not a hyperbolic plane, with `θ_f` replaced as in
  `waldspurger2010_thm_7_9`. Waldspurger 2010 §7.9 asserts the absolute convergence of `I(θ, f)` by
  analogy with his Prop 7.3, proved for the group, without writing the proof, and the link to `θ_f`
  uses Beuzart-Plessis's expansion of the kernel, stated without proof in its source, and the Weyl
  integration formula.

</details>

<details>
<summary>Iwasawa and Cartan decompositions, and an estimate of <code>Ξ</code> (4)</summary>

- `tits_iwasawa`: the Iwasawa decomposition as stated by Tits, from the valuation of the root datum
  of Bruhat–Tits. The identification of Tits's `Z(F)U⁺(F)` with a stabilizer of full isotropic flags
  is our own step.
- `tits_iwasawa_specialStab`: `G = P K` for every `P ∈ 𝒫(M)`, with `K` the stabilizer, cut by
  `H_G = 0`, of special lattices of `W` and `V` adapted to `M`. This is Tits's and Waldspurger
  2003's Iwasawa decomposition for the fixer of a special point, the latter stated without proof,
  applied through Waldspurger 2010 §7.1–7.2, stated without proof there, and the Bruhat–Tits
  identification of the buildings of `GSpin` and `SO`. Every step is written in the docstring.
- `waldspurger2003_cartan`: the Cartan decomposition `G = ⋃ K m K` over the closed chamber of the
  Levi subgroup of a minimal parabolic subgroup, printed for connected reductive groups and
  recalled without proof in Waldspurger 2003, §I.1 (4), with the compact set of p. 255, whose
  existence is asserted there without proof, that replaces `m` by an element of the split torus.
  The identification of the split torus and the chamber of `GSpin(V)` with the diagonal elements
  of a maximal hyperbolic frame is written in the docstring.
- `bp_unipotent_xi_integrable`: BP's Cor. B.3.2, the convergence of
  `∫_N Ξ e^{εσ} (1 + |λ|)^{-δ}` over the unipotent radical `N` of a parabolic subgroup, for `λ` a
  non-degenerate additive character of the unipotent radical of a minimal parabolic subgroup inside
  it, stated for connected reductive groups over `p`-adic fields and `ℝ` and applied to `GSpin(V)`
  over `p`-adic fields. The identification of parabolic subgroups with stabilizers of isotropic
  flags, of `Ξ`, and of non-degeneracy (nontrivial on the unipotent radical of every proper
  parabolic subgroup containing the minimal one) is written in the docstring; the source does not
  define "non-degenerate", and the usual meaning is used.

</details>

<details>
<summary>Quasi-characters and the functions <code>ĵ(O, ·)</code> (6)</summary>

- `bp_sqrt_weylDisc_mul_locallyBounded`: BP's local boundedness of `(D^G)^{1/2} θ`, stated for
  connected reductive groups. That a quasi-character in our sense is one in BP's is checked in the
  docstring.
- `bp_sqrt_weylDiscLie_mul_locallyBounded`: the Lie-algebra half of the same statement, for
  `𝔤 = gspin(W) × gspin(V)`, applied to a quasi-character on `𝔤⁰ = so(W) ⊕ so(V)` extended to
  `𝔤 = 𝔷 ⊕ 𝔤⁰` invariantly under the centre `𝔷`. That the extension is a quasi-character in BP's
  sense, and the identification of `D^G` on `𝔤⁰`, are checked in the docstring.
- `bp_prop_4_6_1_i`: BP's Prop 4.6.1(i), scaling decomposition of Lie quasi-characters with
  vanishing regular nilpotent germs at `0`, stated for connected reductive groups and specialized to
  `𝔤 = gspin(W) × gspin(V)`. The identifications between BP's `QC_c(𝔤(F))` and our
  `IsLieQuasiCharacter` / `HasCompactSupportModConj` are checked in the docstring.
- `bp_prop_4_1_1_i_jHat`: BP's Prop 4.1.1(i), second sentence: for every nilpotent orbit `O`,
  `ĵ(O, ·)` is a quasi-character on `𝔤(F)`, stated for connected reductive groups and specialized to
  `𝔤 = gspin(W) × gspin(V)` for one fixed additive character `ψ`. The identifications between BP's
  `ĵ(O, ·)` / `QC(𝔤(F))` and our `jHat` / `IsLieQuasiCharacter` are checked in the docstring;
  restriction to `𝔤⁰` and independence of `ψ` are proved in `TraceFormula/LieJHatQC.lean`.
- `bp_eq_3_4_6_gspin`: BP's (3.4.6), second branch, stated without proof and without citation in BP
  §3.4 via `i_{T_qd}^G(1) = ∑_{O ∈ Nil_reg(𝔤)} ĵ(O, ·)`, integrated against a test function via BP
  §1.8 and specialized to a split odd `GSpin(U, Q)` on `gspin Q` with split Cartan
  `splitCartanGSpin Q w k`. Descent to `soSub Q`, the characteristic-polynomial non-splitting
  criterion, and the deduction of a split family from `(NilReg ...).Nonempty` are proved in
  `GGP/SplitCartanOdd.lean` and `TraceFormula/OddFactorVanish.lean`.
- `hc_exists_isOrbitMeasure_isJHat`: for every nilpotent orbit of the centralizer `𝔤_x` of a
  semisimple `x`, the Kirillov-normalized orbit measure of Beuzart-Plessis §1.6 exists, and its
  Fourier transform is a locally integrable function, continuous on the regular set: Ranga Rao's and
  Deligne's theorem as quoted by Harish-Chandra, 1999, p. 3, with Harish-Chandra's Thm 4.4. That
  Beuzart-Plessis's measure satisfies the chart normalization of `IsOrbitMeasure`, and that `G_x` is
  connected reductive, are identifications written in the docstrings.

</details>

<details>
<summary>The Weyl integration formula (1)</summary>

- `weyl_integration_exists`: the Weyl integration formula as printed by Beuzart-Plessis, without
  proof, for connected reductive groups, for some Haar measures on the maximal tori, together with
  the finiteness of each torus term of its right side for `|f|`, which is the formula for `|f|` read
  in `[0, ∞]` as Beuzart-Plessis reads it when deducing (1.7.1). The identification of maximal tori
  with centralizers of regular semisimple elements, and of the other objects, is written in the
  docstring. The author decided on it as a verbatim citation, and it is labelled derived because of
  these unfolding and identification steps.

</details>

<details>
<summary>Estimates for the function <code>Ξ</code> (3)</summary>

- `exists_iwasawaPair_xi_sq_integrable`: Waldspurger's `∫_G Ξ² (1 + σ)^{-d} < ∞` for connected
  reductive groups. The identification of his special maximal compact subgroup, `Ξ`, and `σ` for a
  lattice basis of `C(W) × C(V)` with ours is written in the docstring.
- `exists_iwasawaPair_xi_le_sqrt_rho`: Beuzart-Plessis, Prop 1.5.1(ii), the all-`g` bound
  `Ξ(g) ≤ C δ₀(m₀(g))^{1/2} (1 + σ(g))^D`, whose `p`-adic reference, Waldspurger 2003 Lemme II.4.4,
  states it for `g = m ū`; its printed proof gives it for all `g` via Lemme II.3.2. The
  identification of the minimal parabolic, special compact subgroup, `δ₀`, `Ξ`, and lattice-basis
  `σ` is written in the docstring.
- `exists_iwasawaPair_integral_oppU_xi_le`: Waldspurger 2003, Prop II.4.5; cf. Beuzart-Plessis, Prop
  1.5.1(iv): integrability and upper bound of
  `δ_P(m)^{-1/2} ∫_Ū Ξ(m ū) (1 + σ(m ū))^{-D'} dū ≤ C Ξ^M(m) (1 + σ(m))^{-D}` for a standard
  parabolic `P = M U`. The identification of `L.P`, `L.M`, `L.opp.U`, `P₀ ⊆ P`, `M ∩ K_s`, `δ_P`,
  `Ξ`, `Ξ^M`, and `σ` is written in the docstring, and existence of the Levi Iwasawa pair `IM` is
  independently proved in `GGP/LeviIwasawa.lean`.

</details>

<details>
<summary><code>θ_f</code> for a strongly cuspidal <code>f ∈ C_c^∞(G(F))</code> (3)</summary>

These are stated for every `θ` that equals Beuzart-Plessis's formula on the regular set for every
presentation with a special maximal compact subgroup in lattice form (`IsBPThetaF`; the lattice
form is Waldspurger 2010 §7.1–7.2, stated without proof there). Their identification steps (`M(x)`,
the special subgroup, the normalizations of `dg`) are written in the docstrings.

- `waldspurger2010_lemme_5_3`: Waldspurger 2010, Lemmes 5.2–5.3: independence of the special
  subgroup, conjugation invariance, local integrability.
- `waldspurger2010_cor_5_9`: Waldspurger 2010, Cor 5.9: `θ_f` is a quasi-character. That his
  quasi-characters are ours is checked in the docstring.
- `bp_thm_5_5_1_iv`: Beuzart-Plessis Thm 5.5.1(iv), the geometric expansion of `J^A`, stated
  without proof in its source, for some Haar measures on the maximal tori. The measure on `A_G(F)`
  is Arthur's `d_c a`, not the exp-lifted one of Beuzart-Plessis's general rule, since it is the only
  one for which the formula can hold; the form for all Haar measures is a theorem.

</details>

<details>
<summary>Representations of Levi subgroups (5)</summary>

- `cartier_admissible_leviQuot`: Cartier's corollary of Bernstein's theorem, that the smooth vectors
  of an irreducible unitary representation form an admissible representation, for the Levi quotient
  `P/U` of a flag stabilizer of `GSpin(W) × GSpin(V)`. That `P/U` is the group of `F`-points of a
  connected reductive group is an identification written in the docstring: `P/U` is isomorphic as a
  topological group to a closed Levi subgroup, proved here, which is the centralizer of a split
  torus, argued in the docstring and not formalized.
- `casselman_isFiniteLength_smoothInd`: Renard, VI.6.2, for an irreducible representation of a Levi
  subgroup, and Casselman's notes, 1995, for an admissible one of finite length: its normalized
  parabolic induction has finite length. Assumed here for an irreducible admissible one, applied to
  the smooth induction `i_P^G(σ^∞)` from the flag stabilizer `P`, with the identifications of
  `cartier_admissible_leviQuot` for `P` and `P/U`, and the identification of `ParIndData.smoothInd`
  with the source's normalized induction written in the docstring. The irreducibility of `σ^∞` for
  an irreducible unitary `σ` of the Levi quotient, needed to apply it, is proved.
- `hc_character_exists_admissible_levi`, `hc_character_isQuasiCharacter_admissible_levi` and
  `germ_unique_levi`: Harish-Chandra's regularity theorem, local character expansion and linear
  independence of the `μ̂_O`, printed for connected reductive groups, stated for the Levi subgroup
  `M` of a flag stabilizer in the same form as `hc_character_exists_admissible`,
  `hc_character_isQuasiCharacter_admissible` and `germ_unique` for `G`. That `M` is the group of
  `F`-points of a connected reductive group with Lie algebra the weight-zero part of `𝔤`, and that
  its regular set is Harish-Chandra's, are identifications written in the docstrings. The second and
  third assume that the trace form is nondegenerate on the centralizers `𝔪_x`, the standing
  hypothesis on the normalizing form, which holds for every flag Levi datum:
  `FlagLeviDatum.restrictForm_lieCentralizer_nondegenerate`.

</details>

<details>
<summary>Tempered representations and the Plancherel formula (5)</summary>

The first four are printed for connected reductive groups and applied to `GSpin(W) × GSpin(V)` and,
for the first, to its Levi quotients; the identifications of parabolic and Levi subgroups with flag data,
of the split centre `A_M(F)`, of smooth and unitary induction, and of square-integrability are
written in the docstrings.

- `waldspurger2003_prop_III_4_1_i`: Waldspurger 2003, Prop. III.4.1(i): an irreducible tempered
  representation of a Levi quotient of `GSpin(W) × GSpin(V)` (the group itself included) occurs in
  a representation induced from an irreducible square-integrable representation of a Levi
  subgroup. The statement is printed for a subquotient; that it is a
  subrepresentation is in the printed proof. Waldspurger's definition of tempered is a bound on
  matrix coefficients, which is proved here for the definition by weak containment.
- `waldspurger2003_prop_III_4_1_ii`: two representations induced from square-integrable
  representations of Levi subgroups that contain the same irreducible representation are equivalent.
  Waldspurger 2003, Prop. III.4.1(ii), says that the inducing pairs `(M, ω)`, `(M', ω')` are then
  conjugate; Beuzart-Plessis, §2.6, p. 51 (attributed to Harish-Chandra, without proof), says that
  representations induced from conjugate pairs are isomorphic. That the common constituent is tempered
  is Waldspurger's Lemme III.2.3. The form for a nonzero bounded intertwining operator is a theorem
  (`GGPData.isEquivalent_parInd_of_intertwining`, `GGP/InducedIntertwining.lean`).
- `waldspurger2003_prop_IV_2_2_i`: Waldspurger 2003, Prop. IV.2.2(i): the induction of an irreducible
  square-integrable `G`-regular representation is irreducible. The identification of `W(G|M)` with
  `N_G(M)/M` is written in the docstring.
- `waldspurger2003_plancherel`: Waldspurger 2003, Théorème VII.2.5 and Théorème VIII.1.1, with
  Prop. VI.3.1 and Prop. VII.2.1: the Plancherel formula on the Harish-Chandra Schwartz space
  `𝒞(G(F))`. A Schwartz function is a finite sum of wave packets of smooth sections `T`, one for each
  of finitely many orbits of unramified twists of square-integrable representations of Levi
  subgroups; the wave packet of `T` is a Schwartz function, its operators on its own orbit are `T`,
  and they are `0` on the orbits that are not associated to it. A section is given as a smooth family
  of operators on the induced representations, invariant under intertwining operators, in the compact
  picture of a special maximal compact subgroup. For such a section the terms of the printed sum over
  the Weyl group are equal (Lemme V.3.1 with its formula (1), IV.1 (11) and Prop. IV.2.2), and the
  constants are absorbed in the density, whose smoothness is Lemme V.2.1. That representations induced
  from conjugate pairs are isomorphic is quoted from Beuzart-Plessis, §2.6, p. 51 (attributed to
  Harish-Chandra, without proof). The statement on one
  orbit (`waldspurger2003_prop_VII_2_1`) is a theorem, and so is its form for an arbitrary compact
  subgroup `K` with `G = P K` (`ParIndData.exists_wavePacket`).
- `waldspurger2010_isIrreducible_unitaryInd_gl`: Waldspurger, arXiv 0904.0314, §5.3, p. 75, and
  Beuzart-Plessis, Astérisque 418, p. 172: on `GL_k(F)`, parabolic induction of an irreducible
  tempered representation is irreducible. Both state it without proof or reference.
  Beuzart-Plessis states it for unitary representations on Hilbert spaces, with induction defined as
  a completion (pp. 44–45), which is the form assumed here, but for `GL` over a quadratic extension;
  Waldspurger states it over every `p`-adic field, for smooth representations. The docstring compares
  the two, checks that weak containment in the regular representation gives the sources' definition
  of "tempered", and identifies the block triangular subgroups with the standard parabolic subgroups.

</details>

<details>
<summary>Induction of regular nilpotent orbits (1)</summary>

- `waldspurger_regular_isInducedFrom`: Waldspurger, arXiv 0904.0314, §2.3, p. 17, printed for
  connected reductive groups: every regular nilpotent orbit of `𝔤(F)` is induced from a regular
  nilpotent orbit of a Levi subalgebra `𝔪(F)`, and the `𝔪`-parts of two elements of `O ∩ (𝔪 + 𝔲)`
  are `M(F)`-conjugate. The uniqueness half is proved there and the existence half is stated without
  proof, with its standard justification from Jantzen, Borel–Tits, Kottwitz and Serre written in the
  docstring. Applied to the centralizers `G_y`, `M_y` of a semisimple `y` in a Levi subgroup `M`;
  that these are connected reductive with `M_y` a Levi subgroup of `G_y`, and the other
  identifications, are written in the docstring.

</details>

<details>
<summary>Induced characters and their germs (3)</summary>

- `bp_eq_3_4_3_parInd`: Beuzart-Plessis (3.4.3) and (3.4.2), p. 70 (stated without proof there),
  and van Dijk, Math. Ann. 199 (1972), Thms 2–3 and unproved Remark on p. 238, with Harish-Chandra
  Thm 16.3: the distribution character of `i_P^G(σ)` for an irreducible tempered representation `σ`
  of `P/U ≃ M` is represented by `i_M^G(θ_σ)` (`GGPData.indFun`). The algebraic-group
  identifications of `G`, `P`, `M`, the invariance of the continuous representative `characterOn`,
  and the independence of the choice of compact `D.K` are checked in the docstring.
- `waldspurger2010_lemme_2_3`: Waldspurger, arXiv 0904.0314, §2.3, Lemme, p. 15: the induced
  function `i_M^G(θ^M)` of a quasi-character of `M(F)` has a local expansion at every semisimple
  `x ∈ G(F)` with regular nilpotent germs given by Waldspurger's formula. The `Γ_{x'}/G_x(F)` sum
  and `[Z_M(x')(F) : M_{x'}(F)]` factor drop because `Z_G(x)` is connected for `GSpin` (Steinberg's
  theorem: Malle–Testerman Thm 14.16(a); `steinberg_centralizer_connected'`), and the a.e. expansion
  upgrades to every regular `X` near `0` by local constancy. Waldspurger's proof cites his earlier
  Lemme 11.4 proved for `SO`, noting it does not use that particularity, and states the existence of
  a regular inducing orbit without proof.
- `rodier_germ_one_glPart`: Beuzart-Plessis Prop 4.8.1(i), p. 103, and proof of Prop 11.5.1(i),
  p. 249, Mœglin–Waldspurger Thm I.16 & Cor I.17 (with Varma Thm 1 removing residue characteristic
  `≠ 2`), Waldspurger 2003 Prop III.4.1(i), and Zelevinsky Thms 9.3 and 9.7(a) (the converse of
  Thm 9.3 stated without proof): for an irreducible tempered representation `ρ` of the `GL`-part
  `C = L.glPart` of a Levi subgroup, every local expansion of its character `θ` at `1` has regular
  nilpotent germ coefficient `1`. The structure `C ≅ ∏ GL(Z_i/Z_{i-1}) × F^× × F^×` (Asgari 2002,
  §2, applied to the split orthogonal complement of `W̃`, `Ṽ`), the passage from `C` to its factors,
  the unlinkedness of the unitary-centred segments, `expA F X ∈ C` for small `X`
  (`eventually_expA_mem_glPart`), and the normalization by the arbitrary nondegenerate invariant
  form `d.bilin|_𝔠` are written in the docstring.

</details>

<details>
<summary>Whittaker and Kirillov models of <code>GL_k</code> (4)</summary>

All four are printed for irreducible tempered representations of `GL_k(F)`, `F` `p`-adic, in
Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2ème partie*
(arXiv:0904.0314). They are stated for the smooth vectors of an irreducible unitary representation
weakly contained in the regular representation; that this is an irreducible tempered representation
in the sense of the source (Bernstein's admissibility theorem, and the bound on coefficients) is
argued in the docstring of the module.

- `waldspurger2010_whittaker_line`: the Whittaker functionals form a line (§3.5, p. 26, stated
  without proof there).
- `waldspurger2010_lemme_3_7_i`: the bound of Whittaker functions on the diagonal torus (p. 31), with
  `1 + ∑ |log |a_i||` for the source's `σ(a)`.
- `waldspurger2010_lemme_3_7_ii_top`: the inner product as an integral over `U_{k−1}\GL_{k−1}`:
  Lemme 3.7(ii), p. 31, for `h = k`, where the outer group and `U^h` are trivial, with the absolute
  convergence from Lemme 3.6, p. 27.
- `waldspurger2010_kirillov`: the Kirillov model contains the functions with compact support modulo
  `U_{k−1}` (p. 73, stated without proof there).

From the bound on the torus, `lintegral_whittakerFn_mul_lt_top`
(`HarmonicAnalysis/WhittakerIntegrability.lean`) proves that a Whittaker function times a function of
tempered growth is absolutely integrable over `U_{k−1}\GL_{k−1}`.

</details>

<details>
<summary>Harmonic analysis near a semisimple point (7)</summary>

Three are on the centralizer `T_x = torusOf x` of a semisimple `x`, a connected reductive group with
an elliptic regular element. That `T_x` is connected reductive with split centre `F^×`, and the
identification of its parabolic subgroups, are argued in the docstrings.

- `bp_thm_5_5_1_ii_tx`: Beuzart-Plessis Thm 5.5.1(ii), integrability of `K^A_{f,f'}(x, x)` on
  `T_x(F)/F^×` for strongly cuspidal `f`, stated without proof in its source.
- `bp_thm_5_5_1_iv_tx_ell`: Beuzart-Plessis Thm 5.5.1(iv), stated without proof in its source, for
  `f, f'` both strongly cuspidal, with Lemma 5.2.1(iii) to keep only the elliptic maximal tori, the
  integrand being taken at their regular elements. The measure on `A_{T_x}(F) = F^×` is Arthur's
  `d_c a`, as for `bp_thm_5_5_1_iv`.
- `waldspurger2010_lift_tx_ell`: Waldspurger 2010, Prop 6.4 and Lemme 6.2 at the central point `x`:
  a Lie quasi-character on `𝔱_x` supported in a good neighbourhood of `0` is `θ_f(x exp ·)` for a
  strongly cuspidal `f` on `T_x`, at elliptic regular points. The existence of good neighbourhoods,
  §3.1, is stated without proof there, and the exponential is identified with the exponential series
  as for `waldspurger_goodNbhd`.

The other four:

- `waldspurger2010_lift_ell`: the same results of Waldspurger 2010 on `G` itself, at a semisimple
  `x` whose centralizer contains that of an elliptic regular `y`: a Lie quasi-character on `𝔤_x(F)`
  supported in a good neighbourhood `ω` of `0` is `θ_f(x exp ·)` on `ω` for a strongly cuspidal `f`
  on `G(F)`, at regular points. The hypotheses of the printed statements, and that `θ_f` is
  Beuzart-Plessis's formula, are checked in the docstring. The existence of good neighbourhoods,
  §3.1, and the versions on the Lie algebra of the results of §§5.1–5.2, §6.1, are stated without
  proof there.
- `bp_prop_5_7_1_diag`: Beuzart-Plessis Prop 5.7.1 at `diag x`: a strongly cuspidal `φ` on
  `G_x = Z_G(diag x)` supported in a good neighbourhood lifts to a strongly cuspidal `f̃` on `G` with
  `(θ_{f̃})_{x,Ω_x} = θ^{G_x}_φ`. The steps argued in the docstring are that `G_x` is connected, that
  every parabolic subgroup of `G_x` is `P ∩ G_x` for a parabolic `P` of `G` containing `diag x` (so
  strong cuspidality on `G_x` is tested on such pairs), that `P ↦ P ∩ G_x` maps `𝒫^G(M)` onto
  `𝒫^{G_x}(M_x)`, and that a compact subgroup `K_x` obtained from a special compact subgroup of the
  factor `G'_x` lies in a special maximal compact subgroup of `G_x(F)` in good position, through
  Bruhat–Tits functoriality for central epimorphisms. `θ^{G_x}_φ` is `thetaGxBP`, written with the
  Levi data of `G`.
- `renard_isMulRightInvariant_haar_torusOf`: Renard, *Représentations des groupes réductifs
  p-adiques*, V.5.4, Prop.: unimodularity of the centralizer `T_x(F) = Z_{GSpin(W''_x)}(x)(F)` for
  every semisimple `x ∈ GSpin(W)(F)`. The identification of `T_x` as the `F`-points of a connected
  reductive algebraic group over `F` is argued in the docstring, and unimodularity of `T_x(F)/F^×`,
  `H̄_x̄(F)` and `G_x(F)` are proved from it in `TraceFormula/HDescentUnimod.lean`.
- `bp_3_2_5_HmodAGH`: Beuzart-Plessis (3.2.5), the integration formula of semisimple descent, for
  the non-reductive group `H̄ = H/A_{G,H} = SO(W) ⋉ N` at the image `x̄` of `diag x`, through the
  Remark at the end of his §3.2, stated without proof there. The axiom has two hypotheses that the
  printed Remark does not state: `η^{H̄}_x̄(y) ≠ 0` for every `y` in the open set, and the
  unimodularity of `H̄(F)` and `H̄_x̄(F)`. The identification of the groups, of the unipotent
  radical of `H̄_x̄` and of the conditions on the image in `SO(W)` is argued in the docstring.

</details>

## Layout

| Folder | Contents |
|---|---|
| `Foundations/` | p-adic groups and their representations; `GSpin` via Clifford algebras; quadratic forms, and the links to Tau Ceti and Mathlib (local fields, the Lipschitz group) |
| `HarmonicAnalysis/` | group-agnostic harmonic analysis on locally compact groups (log-norms, BP §1.2; the function `Ξ^{H\G}` and polynomial growth, BP Prop 6.7.1(i),(iii),(iv)) |
| `GGP/` | GGP triples, inner forms, semisimple descent, Levi subgroups |
| `Literature/` | results assumed from the literature (Harish-Chandra, Waldspurger, Beuzart-Plessis, Arthur, Kottwitz, …) |
| `TraceFormula/` | quasi-characters, `θ_f`, `Γ(G)` and the Weyl integration formula, the distributions `J`, `J^A` and `J^Lie`, `m_geom`, spectral and geometric expansions |
| `Main.lean` | the multiplicity formula and the deduction of the main theorem |
| `Sanity/` | checks of definitions, and of the literature axioms (`Sanity/AxiomRedTeam.lean`), on small examples |

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean-toolchain`; the project depends on a pinned commit of
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) (`lakefile.toml`), and Mathlib comes
through Tau Ceti at the commit recorded in `lake-manifest.json`.

```sh
bash scripts/get-cache.sh   # download prebuilt Mathlib and Tau Ceti
lake build
```

## How this was made

The Lean code was written by AI agents (Anthropic's Claude), directed by the
dissertation's author. Writing the formalization surfaced places where the dissertation's
statements needed adjusting; where a Lean statement deliberately differs from the dissertation,
its docstring says how.

## License

Apache 2.0, see [LICENSE](LICENSE).
