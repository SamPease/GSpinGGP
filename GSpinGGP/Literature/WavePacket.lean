/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.GGP.SpecialK
import GSpinGGP.TraceFormula.Analytic

/-!
# Cited result: wave packets on one orbit (Harish-Chandra, Waldspurger)

* `waldspurger2003_prop_VII_2_1` — J.-L. Waldspurger, *La formule de Plancherel pour les groupes
  p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Prop. VI.3.1,
  p. 302, and Prop. VII.2.1, p. 317, specialized to `G = GSpin(W) × GSpin(V)`: the wave packets of
  the sections on one orbit of unramified twists lie in the Schwartz space, and their operators are
  the values of the section.

This is the part supported on one connected component of `𝒳_temp(G)` of R. Beuzart-Plessis, *A local
trace formula for the Gan-Gross-Prasad conjecture for unitary groups: the Archimedean case*,
Astérisque 418 (2020), Theorem 2.6.1, p. 53, who takes the `p`-adic case from Waldspurger.

The axiom is for a special maximal compact subgroup `K`, as the source is.  The statement for every
compact `K` with `G = P K` is the theorem `GGPData.ParIndData.exists_wavePacket`
(`GSpinGGP/GGP/WavePacket.lean`).

**Three cases.**  The axiom is non-archimedean, as its source is.  Its real counterpart is
Beuzart-Plessis's Theorem 2.6.1, which treats `p`-adic fields and `ℝ` together (§1.1, p. 11): the
integral is over `i a*_M` in place of the compact torus `i a*_{M,F}`, the bi-invariance of `T`
under an open subgroup is replaced by the finiteness of the seminorms
`sup_σ |||(D T)_σ|||_{u,v} N(σ)^k` of p. 53 (on one orbit `σ = σ_λ`, `N(σ_λ) ≍ 1 + ‖λ‖`), for all
constant-coefficient differential operators `D` in `λ`, all `u, v ∈ U(𝔨)` and all `k`, and
`smoothVectors` (open-stabilizer vectors, a non-archimedean shortcut used here) is replaced by
`localSmoothVectors` (Lie smooth vectors).  Over `ℂ`, `G(ℂ)` is the group of real points of the
restriction of scalars of `G`; see also J. Arthur, *A theorem on the Schwartz space of a reductive
Lie group*, Proc. Nat. Acad. Sci. USA 72 (1975), 4718–4719, the Theorem on p. 4719.  The other
definitions of the statement (`IsSquareIntegrableMod`, `twistEquiv`, `IsIntertwiningInvariant`,
`LocalIsSchwartz`) make sense in the three cases.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

/-- **Wave packets on one orbit** (Waldspurger 2003, Prop. VI.3.1, p. 302, and Prop. VII.2.1,
p. 317).

Let `P = MU` be a parabolic subgroup of `G(F)`, `K` a special maximal compact subgroup in good
position relative to `M`, `σ` an irreducible square-integrable representation of `M(F)` and
`π_ν = i_P^G(σ_{iν})` for `ν ∈ a*_M`.  There is a smooth function `μ ≥ 0` on `i a*_{M,F}` such that,
for every smooth family `T_ν ∈ End(π_ν)`, bi-invariant under an open subgroup and invariant under
intertwining operators, the function `f_T(g) = ∫_{i a*_{M,F}} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν` lies in
the Harish-Chandra Schwartz space `𝒞(G(F))` and `π_ν(f_T) = T_ν` for every `ν`.

**The printed statements.**  `P = MU` is a semi-standard parabolic subgroup, `𝒪 ⊂ E_2(M)` an orbit
of `Im X(M)`, the group of unitary unramified characters, on the classes of irreducible
square-integrable representations of `M`.

* P. 240: "On fixe un sous-groupe compact maximal `K` de `G`, dont on suppose qu'il est le fixateur
  d'un point spécial de l'appartement associé à `A_0` dans l'immeuble de `G`."
* Pp. 295–296: `L(ω, P)` is `I_P^G E ⊗ (I_P^G E)ˇ`, and `C^∞(𝒪, P)` is the set of the functions
  `ω ↦ ψ_ω ∈ L(ω, P)` such that "`ψ_ω` ne dépende que de la classe de `ω`: si
  `(ω, E) ≃ (ω', E')`, `ψ_{ω'}` est l'image de `ψ_ω` par l'isomorphisme ci-dessus" (the one deduced
  from any isomorphism `E ≃ E'`), and which are `C^∞`: "Pour tout `χ ∈ Im X(M)`, `L(ω ⊗ χ, P)`
  s'identifie à `L_K(ω, P)` par restriction à `K`. La fonction `ψ` s'identifie à une fonction sur
  `Im X(M)` à valeurs dans `L_K(ω, P)`. Alors `ψ` est `C^∞` si cette dernière fonction l'est."
* P. 302: "On munit `𝒪` d'une mesure telle que l'application `Im X(M) → 𝒪`, `χ ↦ ω ⊗ χ` préserve
  localement les mesures"; "`f_ψ(g) = ∫_𝒪 μ(ω) (E_P^G ψ_ω)(g) dω`"; "Proposition VI.3.1. Pour tout
  `ψ ∈ C^∞(𝒪, P)`, `f_ψ ∈ 𝒞(G)`. […]"
* P. 317: "Proposition VII.2.1. Soient `ψ ∈ C^∞(𝒪, P)` et `ω' ∈ E_2(M)`. On a l'égalité
  `f̂_ψ(ω', P) = γ(G|M) c(G|M)² Σ_{s ∈ W(G|M); s⁻¹ω' ∈ 𝒪} °c_{P|P}(s, s⁻¹ω') ψ_{s⁻¹ω'}`."
  By p. 313, `f̂(ω, P)` is `d(ω)` times the element of `L(ω, P) ⊂ End(I_P^G E)` given by the
  operator of `f̌ : g ↦ f(g⁻¹)`.
* P. 292: "Lemme V.2.1. La fonction `μ` est une fonction rationnelle régulière sur `𝒪`. Pour tout
  `ω ∈ 𝒪`, on a `• μ(ω) ⩾ 0;` […]"
* P. 295: "Lemme V.3.1. La fonction `ω ↦ °c_{P'|P}(s, ω)` est régulière sur `𝒪`. […]", and (1) of
  its proof: `°c_{P'|P}(s, ω) = J_{P'|s·P}(sω) λ(s) ⊗ J_{s·P|P'}(sω̌)⁻¹ λ(s)`.
* P. 283, IV.1 (11): "Pour tous `f ∈ I_P^G V`, `f̌' ∈ I_{P'}^G V̌`,
  `⟨J_{P'|P}(π) f, f̌'⟩ = ⟨f, J_{P|P'}(π̌) f̌'⟩`."
* P. 284, Prop. IV.2.2: for `π` irreducible, square-integrable and `G`-regular, `I_P^G π` is
  irreducible, `J_{P'|P}` is regular at `π`, and `J_{P'|P}(π)` is an isomorphism.
* P. 294: the set `U` of the `λ ∈ i a*_M` with `ω ⊗ χ_λ` `G`-regular is dense in `i a*_M`.

**Steps.**

1. *`P`, `M`, `σ`.*  As in (a) and (c) of `GSpinGGP/Literature/SquareIntegrableInduction.lean`.  The
   characters `e^{i⟨ν, H_M(·)⟩}`, `ν ∈ L.aMDual`, are the elements of `Im X(M)`, and `L.iaMF` is
   `Im X(M)`: `L.HM` and the source's `H_M` differ by a linear automorphism of `a_M`, a change of
   basis.  So `𝒪 = {σ_{iν}}` is the orbit of `σ`.
2. *`K`.*  `K₀.IsSpecial` says that `K₀` is the fixer of a special point of the apartment of a
   maximal split torus contained in `M` (`GSpinGGP/GGP/SpecialK.lean`); that torus is taken as
   `A_0`, and `P ⊇ M` is then semi-standard.
3. *`T` is an element `ψ` of `C^∞(𝒪, P)`.*  An operator bi-invariant under an open subgroup is an
   element of `I_P^G E ⊗ (I_P^G E)ˇ = L(ω, P)`, for `ω = σ_{iν}` and `E` its smooth vectors
   (`I_P^G E` is admissible).  Let `ψ_{σ_{iν}}` be the one of `T_ν`.  It depends only on the class
   of `σ_{iν}`: an isomorphism `σ_{iν} ≃ σ_{iν'}` induces an isomorphism `A : π_ν → π_{ν'}`, and
   `A T_ν A⁻¹ = T_{ν'}` by intertwining invariance.  The compact picture of `D.K = K₀`
   (`twistEquiv`) is the restriction to `K` of p. 296, and all the `T_ν` lie there in a fixed
   finite-dimensional space, that of the operators bi-invariant under an open subgroup of `K`; so
   smoothness for the operator norm is the smoothness of `ψ`.
4. *The function.*  `(E_P^G ψ_ω)(g)` is the trace of `π_ν(g) T_ν`, so `f_T(g) = c f_ψ(g⁻¹)`, where
   the constant `c > 0`, depending only on `𝒪`, compares the measure of `𝒪` with
   `Measure.addHaar` on `L.iaMF`, a finite covering of `𝒪`.  Hence `f_T ∈ 𝒞(G)` by
   Prop. VI.3.1, as `Ξ(g⁻¹) = Ξ(g)` (Lemme II.1.4, p. 252) and `σ(g⁻¹) = σ(g)`.  `T_ν` has finite
   rank, so `hilbertTrace` is the trace, and the integrand depends only on the class of `ν`
   (`IsIntertwiningInvariant.map_add`).
5. *The terms of Prop. VII.2.1 are equal.*  Let `ω = σ_{iν}, sω ∈ 𝒪`.  If `ω` is `G`-regular, then
   `sω` is `G`-regular and `A = J_{P|s·P}(sω) λ(s) : I_P^G ω → I_P^G(sω)` is a `G`-isomorphism
   (Prop. IV.2.2), a multiple of an isometry as the two are irreducible and unitary (or Lemme V.2.2,
   p. 293), hence extends to a bounded `G`-map on completions.  By (1) of p. 295, IV.1 (11) and the
   adjointness `ᵗλ(s) = λ(s⁻¹)` (p. 290), `°c_{P|P}(s, ω) = A ⊗ ᵗA⁻¹`, so `°c_{P|P}(s, ω) ψ_ω` is
   the operator `A T_ω A⁻¹`.  Composing `A` with the unitary `G`-isomorphism `I_P^G(φ)` induced by a
   unitary `M`-isomorphism `φ : sσ_{iν} ≃ σ_{iν'}` gives a bounded `G`-map `π_ν → π_{ν'}`, so
   intertwining invariance gives `A T_ω A⁻¹ = T_{sω}` (via the class identification of pp. 295–296):
   `°c_{P|P}(s, ω) ψ_ω = ψ_{sω}`.  Because `°c_{P|P}(s, ω)` is `G × G`-equivariant (p. 295), both
   sides lie in the fixed finite-dimensional space `L_{K₀}(sσ, P)^{H×H}` (`H = K' ∩ K₀`) and are
   continuous in `ω ∈ 𝒪` (Lemme V.3.1); since the `G`-regular `ω` are dense (p. 294), the equality
   holds for all `ω ∈ 𝒪`.  With `ω = s⁻¹ω'`, the sum in Prop. VII.2.1, for `ω' ∈ 𝒪`, is
   `|Stab(𝒪, M)| ψ_{ω'}`, where `Stab(𝒪, M) = {s ∈ W(G|M) ; s𝒪 = 𝒪}` (notation of p. 320).
   For intertwining-invariant sections the resulting inversion formula, without a sum over `s`, is
   also printed in Beuzart-Plessis, Theorem 2.6.1, p. 53 (stated there without proof), whose
   sections `π ↦ T_π ∈ End(π)^∞` are defined on isomorphism classes (p. 52).
6. *The operators.*  By steps 4 and 5, `d(ω') π_{ν'}(f_ψ(·⁻¹)) = γ(G|M) c(G|M)² |Stab(𝒪, M)| T_{ν'}`
   for `ω' = σ_{iν'}`, and the formal degree is constant on `𝒪` (p. 316,
   "`d(ω ⊗ χ) = d(ω)` pour tout `χ ∈ Im X(G)`", there for `ω ∈ E_2(G)`, here for `M`).
   So `π_ν(f_T) = T_ν` if `μ` is a suitable positive constant times `ν ↦ μ(σ_{iν})`; the constant
   also absorbs the normalization of the Haar measure of `G(F)`.  By Lemme V.2.1 this `μ` is smooth
   and nonnegative; it is periodic since it depends only on the class of `σ_{iν}`.  (The factor
   `γ(G|M) c(G|M)² |Stab(𝒪, M)|` is the one by which the source divides in Remarque VII.2.4, p. 320,
   to invert `f ↦ f̂`.)
7. *Coefficients.*  The operator of `f ∈ 𝒞(G)` is defined by `⟨π(f) v, v̌⟩ = ∫ f(g) ⟨π(g) v, v̌⟩ dg`
   on smooth vectors, an absolutely convergent integral (Lemme II.1.5, p. 252; Beuzart-Plessis,
   Prop. 1.5.1(v), p. 25, and p. 43).  In Lean `⟨π(f) v, w⟩` is `⟪w, π(f) v⟫`, inner products being
   linear in the second variable.  The integral `∫ f(g) π(g) v dg` need not converge absolutely, as
   `f` need not be integrable; so the statement is about coefficients, not about `opOf`.
8. *The Schwartz space.*  `LocalIsSchwartz F IW.xiHC d.logNormG` is `𝒞(G)`, with `Ξ` attached to
   `IW`.  Another choice of the minimal parabolic subgroup and of the compact subgroup in `IW`
   replaces `Ξ` by an equivalent function (`IwasawaDatum.exists_xiHC_equiv_of_isFull`), and the
   space is the same.

The statement is weaker than the print: nothing is said on the continuity of `ψ ↦ f_ψ`, on the value
of `μ`, or on the operators of `f_T` in representations outside the orbit. -/
axiom waldspurger2003_prop_VII_2_1 {F : Type} [NontriviallyNormedField F] [PAdicField F]
    {d : GGPData F} (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
    (K₀ : d.GoodK L.toFlagLeviDatum) (hK₀ : K₀.IsSpecial) (hDK : D.K = K₀.K)
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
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
