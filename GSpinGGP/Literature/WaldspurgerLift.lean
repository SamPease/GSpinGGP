/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.Waldspurger
import GSpinGGP.TraceFormula.BPThetaF
import GSpinGGP.TraceFormula.LieAlgebra
import GSpinGGP.TraceFormula.StronglyCuspidal

/-!
# Lifting quasi-characters of `𝔤_x(F)` to strongly cuspidal functions (cited: Waldspurger 2010)

W1 = J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad*,
Compositio Math. 146 (2010) 1180–1290, printed page numbers of the published version.  Setting: `F`
non-archimedean of characteristic `0`, `G` connected reductive over `F` (§1.1, p. 1184), arbitrary
in §§2–6 (§2.1, p. 1186).  No condition on the residue characteristic or on the centre of `G`.

* `waldspurger2010_lift_ell`: near an elliptic semisimple `x`, every quasi-character of `𝔤_x(F)`
  supported in a good neighbourhood `ω` of `0` is `X ↦ θ_f(x e^X)` on `ω` for a strongly cuspidal
  `f ∈ C_c^∞(G(F))` (§3.1, Prop. 6.4, §5.1 with §6.1, Lemme 6.2, §5.6).

Very cuspidal functions on `𝔤_x(F)`, their `θ_ϕ` and the parabolic subgroups of `G_x` are not
defined in this development, so the printed statements are combined.  The case where the ambient
group is a centralizer `T_x` and `x` is central in it is `waldspurger2010_lift_tx_ell`
(`Literature/TxHarmonic.lean`).
-/

open Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- **Lift of quasi-characters of `𝔤_x(F)` to strongly cuspidal functions on `G(F)`, near an
elliptic `x`** (W1 §3.1, §5.1, §5.6, §6.1, Prop. 6.4 and Lemme 6.2; derived).  Let `x ∈ G(F)` be
semisimple, and let `y` be elliptic regular with `Z_G(y)(F) ⊆ Z_G(x)(F)`.  There are arbitrarily
small good neighbourhoods `ω` of `0` in `𝔤_x(F)`, with `G`-domain `Ω = (x exp ω)^{G(F)}`, such that
every quasi-character `θ'` of `𝔤_x(F)` vanishing off `ω` is `X ↦ θ_f(x e^X)` on `ω`, at regular
`x e^X`, for a strongly cuspidal `f ∈ C_c^∞(G(F))`.

**Printed statements used.**
* (P1) §3.1, p. 1192, for `x ∈ G_ss(F)`: conditions (1)–(7) of a "bon voisinage" `ω ⊂ 𝔤_x(F)` of
  `0`.  "(1) L'ensemble `ω` est un `G_x`-domaine compact modulo conjugaison, invariant par
  `Z_G(x)(F)` et contenant `0`", "(2) L'exponentielle est définie sur `ω` ; c'est un homéomorphisme
  équivariant pour la conjugaison par `Z_G(x)(F)` de `ω` sur un `G_x`-domaine `exp(ω)` de
  `G_x(F)`".  "De bons voisinages de `0` existent, aussi petits que l'on veut en ce sens que, si
  `ω_0` est un voisinage de `0` dans `𝔤_x(F)`, il existe un bon voisinage `ω` de `0` tel que
  `ω ⊂ ω_0^{G_x}`": **stated without proof.**  Consequences on the same page: "Les conditions (1) et
  (2) entraînent que l'ensemble `Ω = (x exp(ω))^G` est un `G`-domaine dans `G(F)`, compact modulo
  conjugaison"; by (4), `G_{x exp(X)} = (G_x)_X` for `X ∈ ω`.  A `G`-domaine is "ouvert, fermé et
  invariant par conjugaison" (§1.2, p. 1186).
* (P2) §4.2, p. 1194: `θ` on `𝔤(F)` is a quasi-character if at every `X ∈ 𝔤_ss(F)` it has an
  expansion `θ(X + Y) = Σ_{O ∈ Nil(𝔤_X)} c_{θ,O}(X) ĵ(O, Y)`, "presque partout" for `Y` in a
  `G_X`-domaine of `𝔤_X(F)` containing `0`.  Invariance by conjugation is part of the definition on
  `G(F)` (§4.1), which this one "adapte".  Quasi-characters of `𝔤(F)` "ont des propriétés similaires
  à celles des quasi-caractères de `G(F)`", which are locally constant on the regular set (§4.1).
* (P3) Prop. 6.4, p. 1209 (proof pp. 1209–1210): "Soit `θ` un quasi-caractère de `𝔤(F)` à support
  compact modulo conjugaison.  Alors il existe une fonction `f ∈ C_c^∞(𝔤(F))` très cuspidale telle
  que `θ = θ_f`."
* (P4) §5.1, p. 1195: "Si `Ω` est un `G`-domaine dans `G(F)` et si `f` est très cuspidale, alors
  `f 1_Ω` est très cuspidale."  §6.1, p. 1205, for `𝔤(F)`: "Les propriétés énoncées dans les
  §§ 5.1 et 5.2 restent vraies" (**no written proof**; the cut on `𝔤(F)` is used in the proof of
  Prop. 6.4, p. 1210).  Same page: the definition of `θ_f` on `𝔤_reg(F)`, with "des propriétés
  similaires à celles énoncées au lemme 5.3" (p. 1197: invariant, "localement constante" on the
  regular set).
* (P5) Lemme 6.2, p. 1205 (proof pp. 1205–1207): "Soient `x ∈ G_ss(F)`, `ω` un bon voisinage de `0`
  dans `𝔤_x(F)` et `ϕ ∈ C_c^∞(𝔤_x(F))`.  On suppose `ϕ` très cuspidale et à support dans `ω`.  On
  suppose que `θ_ϕ` est invariant par `Z_G(x)(F)` et que `x` est elliptique, c'est-à-dire que
  `A_{G_x} = A_G`.  Alors il existe `f ∈ C_c^∞(G(F))` telle que `f` soit très cuspidale et
  `θ_{f,x,ω} = θ_ϕ`."
* (P6) §5.6, p. 1199: `θ_{f,x,ω}(X) = θ_f(x exp(X))` for `X ∈ ω ∩ 𝔤_{x,reg}(F)`.  §5.3, p. 1196:
  the definition of `θ_f`.

**Hypotheses.**
* `d`, `F`: `G = GSpin(W) × GSpin(V)` is connected reductive over the `p`-adic field `F`, so it is
  one of W1's groups (§1.1, p. 1184).  This is a specialization.
* `hx`: `x ∈ G_ss(F)`, semisimplicity in the faithful representation `C(W) × C(V)`.  The space
  `lieCentralizer d.lie x` is `𝔤_x(F)` (module docstring of `Literature/Waldspurger.lean`).
* `hy`, `hyx`: they give W1's ellipticity `A_{G_x} = A_G` for every connected reductive `G`, with no
  assumption on its derived group.  `y` is regular semisimple, so `T = Z_G(y)⁰` is a maximal torus.
  `T(F) ⊆ Z_G(y)(F) ⊆ Z_G(x)(F)`; the Lie algebra of the `p`-adic Lie group `T(F)` is `𝔱(F)`, so
  `𝔱 ⊆ 𝔤_x`, and `T ⊆ G_x` in characteristic `0`.  `A_{G_x}` is central in `G_x`, so it centralizes
  the maximal torus `T` of the connected reductive group `G_x` and lies in `T`; being split, it lies
  in `A_T`.  `A_T(F)/A_G(F)` is closed in the compact set `Z_G(y)(F)/A_G(F)`, and it is the group
  of points of the split torus `A_T/A_G` (Hilbert 90), so `A_T = A_G`.  Finally `A_G ⊆ A_{G_x}`,
  since `A_G` is a split torus, central in `G` and contained in `G_x`.  Hence
  `A_G ⊆ A_{G_x} ⊆ A_T = A_G`.  Here `d.AG` is `A_G(F)` (it is the whole torus `GSpin(U)(F)` on a
  factor with `U` a hyperbolic plane).
* `hω₀`: a neighbourhood of `0` in the ambient algebra; see step 1.
* `θ'`: a quasi-character of `𝔤_x(F)` in the sense of (P2); see step 2.
* `θ' = 0` off `ω`: by (P1)(1) the support is compact modulo conjugation, as (P3) requires.

**Modelling step (`exp = expA`), not in the source.**  As in `Literature/Waldspurger.lean`: W1's
exponential (§1.2, p. 1186, "On sait que l'on peut définir une application exponentielle") is
identified, on a neighbourhood `U` of `0`, with the exponential series of the faithful
representation `G ⊆ (C(W) × C(V))^×` (Bourbaki, *Lie groups and Lie algebras*, Ch. III).  Both are
equivariant (`expA_units_conj`).

**Derivation.**
1. *`ω` and `Ω`.*  Apply (P1) to `ω₀ ∩ U ∩ 𝔤_x(F)`.  Every `X ∈ ω` is conjugate under `G_x(F)` to
   an element of `ω₀ ∩ U`, so the two exponentials agree on `ω`.  The conjuncts on `ω` are (1) and
   `ω ⊆ ω₀^{G_x}`, with `G_x(F)` weakened to `Z_G(x)(F)` where it is the conjugating group; those
   on `Ω` are the printed consequence of (1) and (2).
2. *`θ'` is a quasi-character in W1's sense.*  Fix one `ψ` (`nonempty_nontrivialAddChar`).  The
   form `d.bilin` is symmetric, invariant, and nondegenerate on `𝔤_x` and on `(𝔤_x)_X` for
   semisimple `X` (centralizers of semisimple elements).  `IsLieQuasiCharacter` gives invariance
   under `Z_G(x)(F)` on the regular set `𝔤_{x,reg}(F)`, which contains invariance under `G_x(F)`,
   and for semisimple `X` the expansion at every regular `Y` in a neighbourhood of `0` in
   `(𝔤_x)_X`.  Shrink that neighbourhood so that `Y` regular in `(𝔤_x)_X` implies
   `X + Y ∈ 𝔤_{x,reg}(F)`: `ad(X + Y)` stays invertible on the `ad(X)`-stable complement of
   `(𝔤_x)_X` in `𝔤_x`.  There both sides are invariant under `(G_x)_X(F)`, so the expansion holds on
   the `(G_x)_X(F)`-saturation, which contains a `(G_x)_X`-domaine containing `0` ((P1) for
   `(G_x)_X` at `1`), at regular points, so almost everywhere.  An orbit in `NilOrbit` is
   an orbit of the centralizer of `X` in `Z_G(x)(F)`; it is a finite union of
   `(G_x)_X(F)`-orbits (one, as these centralizers are connected for our `G`), and its `ĵ` is a
   combination of theirs.  `jHat` is the printed `ĵ` up to a positive constant, absorbed in the
   coefficient, or the fallback `0`, for which the coefficient is taken to be `0`: no existence of
   `orbitMeasure` or `jHat` is assumed.
3. *Lift to `𝔤_x(F)`.*  (P3) for the connected reductive group `G_x` gives `ϕ₀` very cuspidal with
   `θ_{ϕ₀} = θ'` almost everywhere.  Both sides are locally constant on `𝔤_{x,reg}(F)`, so they
   agree at every regular point.  For `θ_{ϕ₀}` this is (P4).  For `θ'`, let `X ∈ 𝔤_{x,reg}(F)`:
   `(𝔤_x)_X = 𝔱` is a Cartan subalgebra, `Nil(𝔱) = {{0}}` and `ĵ({0}, ·) = 1` (proof of Prop. 6.4,
   p. 1209: "La fonction `ĵ({0}, .)` est constante de valeur `1`"), so the expansion in
   `IsLieQuasiCharacter` makes `θ'` constant on a neighbourhood of `X` in `X + 𝔱(F)`.  The map
   `G_x(F) × 𝔱(F) → 𝔤_x(F)`, `(g, Y) ↦ g (X + Y) g⁻¹`, is a submersion at `(1, 0)`, and `θ'` is
   invariant under `G_x(F)` on the regular set, so `θ'` is constant on a neighbourhood of `X` in
   `𝔤_x(F)`.
4. *Cut.*  `ω` is a `G_x`-domaine, so `ϕ = 1_ω ϕ₀` is very cuspidal ((P4) for `G_x`), with support
   in `ω`, and `θ_ϕ = 1_ω θ_{ϕ₀} = θ'`: at `Y`, the integrand of `θ_{1_ω ϕ₀}` involves only
   conjugates of `Y`.
5. *Lift to `G(F)`.*  `θ_ϕ = θ'` is invariant under `Z_G(x)(F)`, by hypothesis (step 2), and
   `A_{G_x} = A_G`.  (P5) gives `f₀` very cuspidal with `θ_{f₀}(x exp X) = θ'(X)` for
   `X ∈ ω ∩ 𝔤_{x,reg}(F)`, by (P6).
6. *Reading the value.*  If `z = x e^X` is regular in `G`, then `(G_x)_X = G_z` is a torus by (P1),
   so `X` is regular in `𝔤_x`.  By (I1)–(I6) of `Literature/BPThetaF.lean`, a function `θ` with
   `d.IsBPThetaF f θ` equals `c · θ_f` on `G_reg(F)`, where `θ_f` is that of (P6) and
   `Measure.haar = c · dg` for W1's `dg`, `0 < c < ∞`, with `c` independent of `z` and of `f`.  Take
   `f = c⁻¹ f₀`.

**What is specific to `GSpin`.**  Nothing in steps 1–6 is an adaptation: `G`, `G_x` and `(G_x)_X`
enter as connected reductive groups.  Two identifications are about this group.  `whittB FW FV` for
a proper flag pair is a proper parabolic subgroup with unipotent radical `whittU FW FV` ((I1); only
this direction is used, since strong cuspidality is a conclusion).  `GoodK.IsSpecial` gives a
special maximal compact subgroup in good position ((I3), from W1 §7.1–7.2, pp. 1211–1212, printed
for special orthogonal groups, and Bruhat–Tits; see `GGP/SpecialK.lean`).  That commuting with an
elliptic regular element implies `hyx` *is* specific to our `G` (Steinberg); it is a theorem
(`GGPData.centG_le_centG_of_mem`), not part of this axiom.

**What is not literally printed.**
* The existence of good neighbourhoods in (P1), and §§ 5.1–5.2 on `𝔤(F)` in (P4), are printed
  statements without a printed proof.
* `exp = expA` near `0`: the modelling step.
* `A_{G_x} = A_G` from `hy` and `hyx`: the torus argument under **Hypotheses**.
* The reading of `IsLieQuasiCharacter` as (P2): step 2 (the shrinking that makes `X + Y` regular,
  pointwise against almost everywhere, orbits of `Z_G(x)(F)` against orbits of `G_x(F)`,
  normalization of `jHat`).
* The local constancy of `θ'` on `𝔤_{x,reg}(F)` and the equality `θ_{ϕ₀} = θ'` at every regular
  point (step 3), and the formula
  `θ_{1_ω ϕ₀} = 1_ω θ_{ϕ₀}` (step 4).
* `GoodK.IsSpecial` as "special in good position" for `GSpin`: (I3), whose ingredients in W1
  §§ 7.1–7.2 are stated there without proof.
* `IsBPThetaF f θ` as `θ = c · θ_f`: step 6.  **This comparison of `thetaFBP` with W1's `θ_f` rests
  on three statements that are not proved in this development (`sorry`)**:
  `FlagLeviDatum.finite_parabolics` (`𝒫(M)` is finite; otherwise the weight `v_M` is a junk value),
  `exists_isCompact_conj_mem` (convergence of the weighted orbital integrals) and
  `ReducedLeviDatum.sameWtSpaces_of_M_eq` (two presentations of the same `M` give the same value).
  The axioms of `Literature/BPThetaF.lean` rest on them in the same way.  They do not appear in the
  output of `#print axioms`.  If one of the first two failed, `thetaFBP` could take the junk value
  `0` with `IsBPThetaF` still satisfiable, and this statement could be false.  If the third failed,
  `IsBPThetaF` could become unsatisfiable, and the value clause vacuous.

**Guard.**  The value clause has the hypothesis `IsBPThetaF`, unsatisfiable if `IsSpecial` were too
strict (`not_isBPThetaF_of_not_exists`) or so loose that two admissible subgroups gave different
values (`not_isBPThetaF_of_ne`).  That it is satisfied by `thetaF d f` is
`isBPThetaF_thetaF`.  `ω` and the lift come from one existential on purpose.  The clauses on `ω`
stated here do not include (3)–(7), and for an `ω` that satisfies only the former the lift can fail:
without (4), `ω` may contain `X`, `X'` not conjugate under `Z_G(x)(F)` with `x e^X`, `x e^{X'}`
conjugate in `G(F)`, and `θ_f` takes the same value at both.

The statement is weaker than the combination of the printed ones: `ω` is existential, condition (2)
appears only through `Ω`, conditions (3)–(7) are omitted, values are asserted only at regular
points, `θ'` is assumed to be a quasi-character for every `ψ`, and nothing is said on the support
of `f`. -/
axiom waldspurger2010_lift_ell {F : Type} [NontriviallyNormedField F] [LocalField F]
    [IsUltrametricDist F] (d : GGPData F) (x y : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (hy : y ∈ ellipticRegularSet d.G d.lie d.AG)
    (hyx : Subgroup.centralizer ({y} : Set ↥d.G) ≤ Subgroup.centralizer {x})
    {ω₀ : Set d.ambient} (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ (ω : Set d.ambient) (Ω : Set ↥d.G),
      ω ⊆ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧ (0 : d.ambient) ∈ ω ∧
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) ∧
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) ∧
      (∀ g : ↥d.G, g * x = x * g → ∀ X ∈ ω,
        ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω) ∧
      (∀ X ∈ ω, ∃ g : ↥d.G, g * x = x * g ∧ ∃ Y ∈ ω₀,
        X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) ∧
      IsOpen Ω ∧ IsClosed Ω ∧
      Ω = {g | ∃ y z : ↥d.G, ∃ X ∈ ω, ((z : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F X ∧ g = y * z * y⁻¹} ∧
      (∃ K : Set ↥d.G, IsCompact K ∧ ∀ g ∈ Ω, ∃ (y k : ↥d.G), k ∈ K ∧ g = y * k * y⁻¹) ∧
      ∀ θ' : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ,
        (∀ ψ : NontrivialAddChar F, IsLieQuasiCharacter (grpCentralizer d.G (x : d.ambientˣ))
          (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ θ') →
        (∀ X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)),
          (X : d.ambient) ∉ ω → θ' X = 0) →
        ∃ f ∈ testFunctions ↥d.G, IsStronglyCuspidalInline d f ∧
          ∀ θ : ↥d.G → ℂ, d.IsBPThetaF f θ →
            ∀ (X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) (z : ↥d.G),
              (X : d.ambient) ∈ ω →
              ((z : d.ambientˣ) : d.ambient) =
                ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient) →
              z ∈ regularSet d.G d.lie → θ z = θ' X

end GSpinGGP
