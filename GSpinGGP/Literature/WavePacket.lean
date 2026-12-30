/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.TraceFormula.Analytic

/-!
# Cited result: wave packets (Harish-Chandra, Waldspurger, Beuzart-Plessis)

* `bp_thm_2_6_1_orbit` — R. Beuzart-Plessis, *A local trace formula for the Gan-Gross-Prasad
  conjecture for unitary groups: the Archimedean case*, Astérisque 418 (2020), Theorem 2.6.1, p. 53
  (the matricial Paley–Wiener theorem and the Plancherel formula), for sections supported on one
  connected component of `𝒳_temp(G)`, specialized to `G = GSpin(W) × GSpin(V)` over a `p`-adic
  field.

Beuzart-Plessis takes the `p`-adic case from J.-L. Waldspurger, *La formule de Plancherel pour les
groupes p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333: Prop. VI.3.1,
p. 302, Théorème VII.2.5 and Théorème VIII.1.1, p. 320.

**Three cases.**  The axiom is non-archimedean, although its source treats `p`-adic fields and `ℝ`
together (§1.1, p. 11), because the condition on `T` differs.  Over `ℝ` the same Theorem 2.6.1 gives
the statement with `i a*_M` in place of the compact torus `i a*_{M,F}` and with the bi-invariance of
`T` under an open subgroup replaced by the finiteness of the seminorms
`sup_σ |||(D T)_σ|||_{u,v} N(σ)^k` of p. 53, for all constant-coefficient differential operators `D`
in `λ`, all `u, v ∈ U(𝔨)` and all `k`.  Over `ℂ`, `G(ℂ)` is the group of real points of the
restriction of scalars of `G`; see also J. Arthur, *A theorem on the Schwartz space of a reductive
Lie group*, Proc. Nat. Acad. Sci. USA 72 (1975), 4718–4719, the Theorem on p. 4719.  The definitions
used in the statement (`IsSquareIntegrableMod`, `twistEquiv`, `IsIntertwiningInvariant`,
`LocalIsSchwartz`) make sense in the three cases.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

/-- **Wave packets on one orbit** (Beuzart-Plessis, Astérisque 418, Theorem 2.6.1, p. 53).

Let `P = MU` be a parabolic subgroup of `G(F)`, `σ` an irreducible square-integrable representation
of `M(F)` and `π_ν = i_P^G(σ_{iν})` for `ν ∈ a*_M`.  There is a smooth function `μ ≥ 0` on
`i a*_{M,F}` such that, for every smooth family `T_ν ∈ End(π_ν)`, bi-invariant under an open
subgroup and invariant under intertwining operators, the function
`f_T(g) = ∫_{i a*_{M,F}} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν` lies in the Harish-Chandra Schwartz space
`𝒞(G(F))` and `π_ν(f_T) = T_ν` for every `ν`.

**The printed statement.**  "Theorem 2.6.1. — (i) The map
`f ∈ 𝒞(G) ↦ (π ∈ Temp(G) ↦ π(f) ∈ End(π)^∞)` induces a topological isomorphism
`𝒞(G) ≃ 𝒞(𝒳_temp(G), ℰ(G))`.  (ii) The inverse of that isomorphism is given by sending
`T ∈ 𝒞(𝒳_temp(G), ℰ(G))` to the function `f_T` defined by
`f_T(g) = ∫_{𝒳_temp(G)} Trace(π(g⁻¹) T_π) μ(π) dπ`."

**The source's definitions** (`G` is connected reductive over a `p`-adic field or `ℝ`).

* P. 51: `𝒳_temp(G)` is "the set of isomorphism classes of tempered representations of `G(F)` which
  are of the form `i_M^G(σ)` where `M` is a Levi subgroup of `G` and `σ ∈ Π₂(M)` is a
  square-integrable representation.  According to Harish-Chandra two such representations `i_M^G(σ)`
  and `i_{M'}^G(σ')` are isomorphic if and only if the pairs `(M, σ)` and `(M', σ')` are conjugate
  under `G(F)`."  Its connected components are the images of the orbits
  `𝒪 ∈ Π₂(M)/i𝒜*_{M,F}`.
* P. 52: the elements of `C^∞(𝒳_temp(G), ℰ(G))` are assignments `T : π ∈ Temp(G) ↦ T_π ∈ End(π)^∞`,
  extended to direct sums "by `π = π₁ ⊕ ⋯ ⊕ π_k ↦ T_π = T_{π₁} ⊕ ⋯ ⊕ T_{π_k}` […] where the `π_i`'s
  are irreducible", "such that for any parabolic subgroup `P = MU` and for all `σ ∈ Π₂(M)`, setting
  `π_K = i_{P∩K}^K(σ|_{P∩K})` and `π_λ = i_P^G(σ_λ)` for all `λ ∈ i𝒜*_M`, the function
  `λ ∈ i𝒜*_M ↦ T_{π_λ} ∈ End(π_λ)^∞ ≃ End(π_K)^∞` is smooth"; `K` is "a maximal compact subgroup
  `K` of `G(F)` which is special in the `p`-adic case".  For `p`-adic `F`, `𝒞(𝒳_temp(G), ℰ(G))` is
  the subspace of the `T` whose support "is contained in a finite union of connected components".
* P. 52: `dπ` is the measure with `∫ φ(π) dπ = ∑_M |W(G,M)|⁻¹ ∑_{𝒪 ∈ Π₂(M)/i𝒜*_{M,F}}
  [i𝒜^∨_{M,σ} : i𝒜^∨_{M,F}]⁻¹ ∫_{i𝒜*_{M,F}} φ(i_P^G(σ_λ)) dλ`, and `μ(π) = d(σ) j(σ)⁻¹` for
  `π = i_M^G(σ)`.
* P. 43: for `π` tempered and `f ∈ 𝒞(G(F))`, the operator `π(f)` is defined on `π^∞` by
  `(π(f)e, e') = ∫_{G(F)} f(g) (π(g)e, e') dg`.  The integral `∫ f(g) π(g)e dg` need not converge
  absolutely, as `f` need not be integrable; so the statement is about coefficients between smooth
  vectors, not about `opOf`.

**Steps.**

1. *`P`, `M`, `σ`.*  As in (a) of `GSpinGGP/Literature/SquareIntegrableInduction.lean`; the
   definition of square-integrability, p. 44, is that of `IsSquareIntegrableMod`.  The characters
   `e^{i⟨ν, H_M(·)⟩}`, `ν ∈ L.aMDual`, are the source's `m ↦ e^{λ(H_M(m))}`, `λ ∈ i𝒜*_M`: `L.HM`
   and the source's `H_M` differ by a linear automorphism of `𝒜_M`, a change of basis.  Under it
   `L.iaMF` is `i𝒜*_{M,F}`.
2. *The section.*  Given `T` as in the statement, define `T_ρ` for `ρ ∈ Temp(G)`: if some unitary
   `G(F)`-embedding `j : ρ → π_ν` exists, `T_ρ = j* T_ν j`; otherwise `T_ρ = 0`.  This is well
   defined: for `j' : ρ → π_{ν'}`, invariance for `A = j' j*` gives `j' j* T_ν = T_{ν'} j' j*`,
   hence `j* T_ν j = j'* T_{ν'} j'`.  Invariance for the projections `j j*` shows that `T_ν` is the
   direct sum of the `T_ρ` over the constituents of `π_ν`.  Since `T_ν` is bi-invariant under an
   open subgroup, `T_ρ ∈ End(ρ)^∞` (p. 42: for `p`-adic `F`, `End(π)^∞` consists of the operators
   bi-invariant under an open subgroup).
3. *Smoothness on `P`.*  The hypothesis is that `ν ↦ T_ν` is smooth in the compact picture of
   `D.K`, which is any compact subgroup with `G = P K`.  Let `K₀` be special maximal compact.  The
   identifications of the `π_ν` with `π_0` attached to `D.K` and `K₀` differ by multiplication by
   `e^{i⟨ν, H_K − H_{K₀}⟩}`, where `H_K` and `H_{K₀}` are the extensions `H_P` of `H_M`.  The
   function `H_K − H_{K₀}` is left `P(F)`-invariant and continuous with values in the discrete group
   `𝒜_{M,F}`, so it takes finitely many values on the compact space `P(F)\G(F)`, and the
   multiplication operator is a finite sum of `e^{i⟨ν, H⟩}` times projections: it is smooth in `ν`
   for the operator norm, with its inverse.  The norms of `π_0` attached to `D.K` and `K₀` are
   proportional (`IwasawaDecomp.exists_integral_K_eq_mul`).  So smoothness for `D.K` and for `K₀`
   are equivalent.  In the picture of `K₀`, all `T_ν` lie in the operators bi-invariant under
   `K' ∩ K₀`, a finite-dimensional space, where smoothness in norm is smoothness in `End(π_K)^∞`.
4. *Smoothness on the other pairs `(P', σ')`.*  If no `i_{P'}^G(σ'_λ)` has a constituent in common
   with some `π_ν`, then `T_{i(σ'_λ)} = 0` for all `λ`.  Otherwise, by Harish-Chandra (Waldspurger
   2003, Prop. III.4.1(ii), p. 269), `(M', σ'_λ)` is conjugate to some `(M, σ_{iν})`.  After
   conjugation, `P'` has Levi subgroup `M` and `σ' = σ_{iν₀}`.  Then `T_{i_{P'}(σ_λ)}` is the
   conjugate of `T_{i_P(σ_λ)}` by the normalized intertwining operator `R_{P'|P}(σ_λ)`, and
   "`λ ↦ R_{P'|P}(σ_λ)` is holomorphic and unitary on `i𝒜*_M`" ((2.4.3), p. 49).  So `T` belongs to
   `𝒞(𝒳_temp(G), ℰ(G))`, with support in one component.
5. *The integral.*  The orbits in `⋃_M Π₂(M)/i𝒜*_{M,F}` with image this component are the
   conjugates of that of `σ`; each contributes the same integral.  So
   `f_T(g) = c ∫_{i𝒜*_{M,F}} Trace(π_ν(g⁻¹) T_ν) μ(π_ν) dν` with a constant `c > 0` independent of
   `T`, which also absorbs the normalizations of the Haar measures (`Measure.haar` on `G(F)`,
   `Measure.addHaar` on `L.iaMF`).  `T_ν` has finite rank, so `hilbertTrace` is the trace, and the
   integrand depends only on the class of `ν` (`IsIntertwiningInvariant.map_add`).  The `μ`
   of the statement is `ν ↦ c μ(π_ν)`.  It is periodic; it is nonnegative and smooth, since
   `d(σ_{iν}) = d(σ)` and `j(σ_{iν})⁻¹` is a positive multiple of Waldspurger's `μ(σ_{iν})` (2003,
   Lemme V.2.1, p. 292:
   "La fonction `μ` est une fonction rationnelle régulière sur `𝒪`. Pour tout `ω ∈ 𝒪`, on a
   `μ(ω) ⩾ 0`").
6. *The Schwartz space.*  `LocalIsSchwartz F IW.xiHC d.logNormG` is `𝒞(G(F))` of §1.5, pp. 24–26.
   Another choice of the minimal parabolic subgroup and of the compact subgroup in `IW` replaces
   `Ξ^G` by an equivalent function, and the space is the same.
7. *The operators.*  `(π(f)e, e')` is `⟪e', π(f) e⟫` in Lean (inner products are linear in the
   second variable).  The integral converges absolutely (Waldspurger 2003, Lemme II.1.5).

The statement is weaker than the print: one component only, no uniqueness of `f_T`, no topology, and
nothing on the `π(f_T)` for `π` outside the component. -/
axiom bp_thm_2_6_1_orbit {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
    (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
    (hsq : L.IsSquareIntegrable (D.leviRep L hL)) :
    ∃ μ : L.aMDual → ℝ, ContDiff ℝ ∞ μ ∧ (∀ ν, 0 ≤ μ ν) ∧
      (∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν) ∧
      ∀ T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H, ContDiff ℝ ∞ T →
        (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T) →
        D.IsIntertwiningInvariant L hL T →
        (∀ IW : d.IwasawaDatum, LocalIsSchwartz F IW.xiHC d.logNormG (D.wavePacket L hL μ T)) ∧
        ∀ ν, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
          ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
          Integrable (fun g => D.wavePacket L hL μ T g *
            ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ) (Measure.haar : Measure ↥d.G) ∧
          ∫ g, D.wavePacket L hL μ T g * ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ
            ∂(Measure.haar : Measure ↥d.G) = ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ

end GSpinGGP
