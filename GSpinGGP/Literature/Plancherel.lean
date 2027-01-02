/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndCompact
import GSpinGGP.GGP.SpecialK
import GSpinGGP.TraceFormula.Analytic

/-!
# Cited result: the Plancherel formula on `𝒞(G(F))` (Harish-Chandra, Waldspurger)

* `waldspurger2003_plancherel` — J.-L. Waldspurger, *La formule de Plancherel pour les groupes
  p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Théorème VII.2.5
  and Théorème VIII.1.1, p. 320, specialized to `G = GSpin(W) × GSpin(V)`: every function in the
  Harish-Chandra Schwartz space `𝒞(G(F))` is a finite sum of wave packets, one for each of finitely
  many orbits of square-integrable representations of Levi subgroups, and the operators of a wave
  packet are known.  With Prop. VI.3.1, p. 302, and Prop. VII.2.1, p. 317, on which these rest.

It is the `p`-adic case of R. Beuzart-Plessis, *A local trace formula for the Gan-Gross-Prasad
conjecture for unitary groups: the Archimedean case*, Astérisque 418 (2020), Theorem 2.6.1, p. 53,
taken there from Waldspurger.

Definitions used in the statement:
* `GGPData.OrbitDatum`: an orbit `(𝒪, P = MU)` with a base point `σ` and a compact subgroup `K`;
  `X.rep ν` is `i_P^G(σ_{iν})`;
* `OrbitDatum.IsSmoothSection`: the sections `ν ↦ T_ν ∈ End(X.rep ν)` that have a wave packet;
* `HasWeakOp π f S`: `π(f) = S`, in the sense of coefficients of smooth vectors.

The statement on one orbit (`waldspurger2003_prop_VII_2_1`, `GSpinGGP/Literature/WavePacket.lean`)
is a consequence.

**Three cases.**  The axiom is non-archimedean, as its source is.  Its real counterpart is
Beuzart-Plessis's Theorem 2.6.1, which treats `p`-adic fields and `ℝ` together (§1.1, p. 11): the
integrals are over `i a*_M` in place of the compact tori `i a*_{M,F}`; the sum over the orbits is
infinite; and the bi-invariance under an open subgroup and the finiteness of the sum are replaced by
the finiteness of the seminorms `sup_σ |||(D T)_σ|||_{u,v} N(σ)^k` of p. 53, `σ` in all orbits, for
all constant-coefficient differential operators `D` in `λ`, all `u, v ∈ U(𝔨)` and all `k`.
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

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`π(f) = S`, weakly**: for smooth vectors `v`, `w` of `π` the integral
`∫_{G(F)} f(g) ⟨w, π(g) v⟩ dg` converges absolutely and is `⟨w, S v⟩`.  For a tempered `π` this is
the source's definition of the operator `π(f)` of a Schwartz function `f`; `∫ f(g) π(g) v dg` need
not converge absolutely (`opOf` is for the `f` for which it does). -/
def HasWeakOp {d : GGPData F} (π : UnitaryRep ↥d.G) (f : ↥d.G → ℂ) (S : π.H →L[ℂ] π.H) : Prop :=
  ∀ v ∈ smoothVectors π, ∀ w ∈ smoothVectors π,
    Integrable (fun g => f g * ⟪w, π.ρ g v⟫_ℂ) (Measure.haar : Measure ↥d.G) ∧
    ∫ g, f g * ⟪w, π.ρ g v⟫_ℂ ∂(Measure.haar : Measure ↥d.G) = ⟪w, S v⟫_ℂ

namespace GGPData

/-- **An orbit `(𝒪, P = MU)` of square-integrable representations** (Waldspurger 2003, p. 305: the
elements of `Θ`), with the choices needed to write it down: a Levi subgroup `M = L.M` of `P = D.P`,
an irreducible square-integrable representation `σ = D.σ` of `M(F)`, a base point of the orbit
`𝒪 = {σ_{iν}}` of its unramified twists, and a special maximal compact subgroup `K = D.K` in good
position relative to `M`. -/
structure OrbitDatum (d : GGPData F) where
  /-- the Levi subgroup `M` -/
  L : d.ReducedLeviDatum
  /-- the parabolic subgroup `P`, the representation `σ` and the compact subgroup `K` -/
  D : d.ParIndData
  hL : d.IsLevi D.FW D.FV L.M
  /-- `K` as a good compact subgroup for `M` -/
  K₀ : d.GoodK L.toFlagLeviDatum
  isSpecial : K₀.IsSpecial
  K_eq : D.K = K₀.K
  isSquareIntegrable : L.IsSquareIntegrable (D.leviRep hL)

namespace OrbitDatum

variable {d : GGPData F} (X : d.OrbitDatum)

/-- The representation `π_ν = i_P^G(σ_{iν})`, for `ν ∈ a*_M`. -/
abbrev rep (ν : X.L.aMDual) : UnitaryRep ↥d.G := d.parInd (X.D.unramTwist X.L X.hL ν)

/-- The families of operators `T_ν`, `ν ∈ a*_M`, on the common space `i_{K ∩ P}^K(σ)` of the `π_ν`.
The operator on `π_ν` itself is `X.op T ν`. -/
abbrev Section : Type := X.L.aMDual → (d.parInd X.D).H →L[ℂ] (d.parInd X.D).H

/-- The operator `T_ν` on the space of `π_ν`. -/
abbrev op (T : X.Section) (ν : X.L.aMDual) : (X.rep ν).H →L[ℂ] (X.rep ν).H :=
  X.D.twistConj X.L X.hL ν (T ν)

/-- **The smooth sections on the orbit**: `T` is smooth in `ν`, bi-invariant under an open
subgroup, and invariant under the intertwining operators between the `π_ν`.  These are the elements
of the source's `C^∞(𝒪, P)` that are invariant under `Stab(𝒪, M)` (step 5 of
`waldspurger2003_plancherel`). -/
structure IsSmoothSection (T : X.Section) : Prop where
  contDiff : ContDiff ℝ ∞ T
  isBiInvariant : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
    X.D.IsBiInvariantSection X.L X.hL K' T
  isIntertwiningInvariant : X.D.IsIntertwiningInvariant X.L X.hL T

/-- The wave packet `f_T(g) = ∫_{i a*_{M,F}} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν`. -/
abbrev wavePacket (μ : X.L.aMDual → ℝ) (T : X.Section) : ↥d.G → ℂ :=
  X.D.wavePacket X.L X.hL μ T

end OrbitDatum

end GGPData

/-- **The Plancherel formula on `𝒞(G(F))`** (Waldspurger 2003, Théorème VII.2.5 and
Théorème VIII.1.1, p. 320, with Prop. VI.3.1, p. 302, and Prop. VII.2.1, p. 317).

For every orbit `X = (𝒪, P)` there is a smooth function `μ_X ≥ 0` on `i a*_{M,F}`, and there is a
set `Θ` of orbits, such that, for the wave packets
`f_T(g) = ∫_{i a*_{M,F}} μ_X(ν) Trace(π_ν(g⁻¹) T_ν) dν` of the smooth sections `T` on `X`:

1. `f_T ∈ 𝒞(G(F))` and `π_ν(f_T) = T_ν` for every `ν`, for every orbit `X`;
2. every `i_P^G(σ)`, `σ` square-integrable, is isomorphic to a representation attached to some
   `Y ∈ Θ`;
3. `π(f_T) = 0` for the representations `π` attached to an orbit `Y ∈ Θ`, `Y ≠ X`, if `X ∈ Θ`;
4. every `f ∈ 𝒞(G(F))` is a finite sum of wave packets `f_T` on orbits in `Θ`.

**The printed statements.**  `P = MU` is a semi-standard parabolic subgroup, `𝒪 ⊂ E_2(M)` an orbit
of `Im X(M)`, the group of unitary unramified characters, on the classes of irreducible
square-integrable representations of `M`.  For one orbit:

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

For all orbits:

* P. 305: `Θ` is the set of these couples `(𝒪, P)`.  P. 306: `C^∞(Θ)^inv` is the space of the
  `ψ ∈ ⊕_{(𝒪, P) ∈ Θ} C^∞(𝒪, P)` with `ψ[s𝒪, P']_{sω} = °c_{P'|P}(s, ω) ψ[𝒪, P]_ω` for
  `(𝒪, P = MU) ∈ Θ`, `s ∈ W^G`, `P' ∈ 𝒫(s·M)`.
* P. 316: `ψ_f[𝒪, P]_ω = f̂(ω, P)`; "Proposition VII.1.3. Pour tout `f ∈ 𝒞(G)`, la fonction
  `ψ_f[𝒪, P]` appartient à `C^∞(𝒪, P)`. […]"  P. 317, Lemme VII.1.4:
  `ψ_f[s𝒪, P']_{sω} = °c_{P'|P}(s, ω) ψ_f[𝒪, P]_ω`.
* P. 319: "Corollaire VII.2.3. Soient `P = MU`, `P' = M'U'` deux sous-groupes paraboliques
  semi-standards de `G`, `𝒪 ⊂ E_2(M)` une orbite pour l'action de `Im X(M)`, `ω' ∈ E_2(M')` et
  `ψ ∈ C^∞(𝒪, P)`. Supposons `M'` non conjugué à `M`. Alors `f̂_ψ(ω', P') = 0`."
* P. 320, Remarque VII.2.4: "Disons que deux éléments `(𝒪, P = MU)` et `(𝒪', P' = M'U')` de `Θ` sont
  associés s'il existe `s ∈ W^G` tel que `s · M = M'`, `s𝒪 = 𝒪'`. Fixons un sous-ensemble `Θ/ass`
  [de] représentants dans `Θ` des classes d'association."; then for `ψ ∈ C^∞(Θ)^inv`,
  `κ(ψ) = Σ_{(𝒪, P = MU) ∈ Θ/ass} c(G|M)⁻² γ(G|M)⁻¹ |Stab(𝒪, M)|⁻¹ f_{ψ[𝒪, P]}`.
* P. 320: "Théorème VII.2.5. L'application `κ` est une isométrie de `C^∞(Θ)^inv` sur son image. Pour
  `ψ ∈ C^∞(Θ)^inv` et `(𝒪, P) ∈ Θ`, on a l'égalité `ψ_{κ(ψ)}[𝒪, P] = ψ[𝒪, P]`."
* P. 320: "Théorème VIII.1.1. L'application `κ` est surjective. En vertu du Théorème VII.2.5, cette
  assertion est équivalente aux assertions (1) et (2) suivantes: (1) pour tout `f ∈ 𝒞(G)`,
  l'ensemble des `(𝒪, P) ∈ Θ` tels que `ψ_f[𝒪, P] ≠ 0` est fini; (2) pour tout `f ∈ 𝒞(G)`, on a
  l'égalité […]".
* Beuzart-Plessis, §2.6, p. 51 (attributed to Harish-Chandra, stated without proof):
  representations `i_M^G(σ)`, `i_{M'}^G(σ')`, `σ`, `σ'` square-integrable, "are isomorphic if and
  only if the pairs `(M, σ)` and `(M', σ')` are conjugate under `G(F)`"; in particular
  `i_P^G(σ)` does not depend on `P ∈ 𝒫(M)`.

**Steps.**  Steps 1–8 are for one orbit `X` and give part 1, with `μ = μ_X`; for them the source's
`A_0` and `K` are chosen for `X`, and the statement for `X` involves no other orbit.  Steps 9–12
give parts 2–4.

1. *`P`, `M`, `σ`.*  As in (a) and (c) of `GSpinGGP/Literature/SquareIntegrableInduction.lean`.  The
   characters `e^{i⟨ν, H_M(·)⟩}`, `ν ∈ L.aMDual`, are the elements of `Im X(M)`, and `L.iaMF` is
   `Im X(M)`: `L.HM` and the source's `H_M` differ by a linear automorphism of `a_M`, a change of
   basis.  So `𝒪 = {σ_{iν}}` is the orbit of `σ`, and `X` is an element `(𝒪, P)` of the source's `Θ`
   with a base point of `𝒪`.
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
9. *The set `Θ`.*  Fix a minimal Levi subgroup, its maximal split torus `A_0`, and a special `K`
   that is the stabilizer of lattices adapted to a weight basis of `A_0`.  Let `Θ` be the source's
   `Θ/ass` for these `A_0` and `K`, with a base point chosen in each orbit.  For `M ⊇ A_0` the
   weight spaces of `A_M` are sums of those of `A_0`, so the same basis and the same lattices serve
   for `L`, and `K` satisfies `K₀.IsSpecial`.  For these orbits steps 1–8 are taken with this one
   `A_0` and this one `K`.
10. *Part 2.*  Let `X = (𝒪, P)` be any orbit, with base point `σ`.  The group `M` contains a maximal
   split torus, which is conjugate to `A_0`; conjugating `(P, M, σ)` by an element of `G(F)` does
   not change the class of `i_P^G(σ)`, so assume `M ⊇ A_0`.  Let `(𝒪', P') ∈ Θ/ass` be associated to
   `(𝒪, P)`: `s · M = M'` and `s𝒪 = 𝒪'`.  Then `sσ` is the class of `σ'_{iν}` for some `ν`, where
   `σ'` is the base point of `𝒪'`, so `(M, σ)` and `(M', σ'_{iν})` are conjugate under `G(F)`, and
   `i_P^G(σ) ≃ i_{P'}^G(σ'_{iν})` by the statement of Beuzart-Plessis.  (His representations are
   unitary, on Hilbert spaces, p. 44–45, so this is `UnitaryRep.IsEquivalent`; compare
   `waldspurger2003_prop_III_4_1_ii`.)
11. *Part 3.*  Let `X = (𝒪, P)` and `Y = (𝒪', P')` be distinct elements of `Θ/ass`, so not
   associated, and `ω' ∈ 𝒪'`.  By step 4, `f_T` is a multiple of `g ↦ f_ψ(g⁻¹)`, and it is enough
   that `f̂_ψ(ω', P') = 0`.  If `M'` is not conjugate to `M` this is Cor. VII.2.3.  If `M' = s · M`,
   then by Lemme VII.1.4 `f̂_ψ(ω', P') = °c_{P'|P}(s, s⁻¹ω') f̂_ψ(s⁻¹ω', P)`, and the sum of Prop.
   VII.2.1 for `f̂_ψ(s⁻¹ω', P)` is empty: a `t ∈ W(G|M)` with `t⁻¹s⁻¹ω' ∈ 𝒪` would give
   `st𝒪 = 𝒪'`.  The coefficients converge absolutely by step 7, as `f_T ∈ 𝒞(G)`.
12. *Part 4.*  Apply Théorème VIII.1.1 to `f̌(g) = f(g⁻¹)`, which is in `𝒞(G)` (step 4): `f̌ = κ(ψ)`
   with `ψ ∈ C^∞(Θ)^inv`, a finite sum over `Θ/ass` by the definition of `C^∞(Θ)` as a direct sum.
   For `X = (𝒪, P) ∈ Θ/ass` let `c_G > 0` compare `Measure.haar` on `G(F)` with the source's
   measure (`mes(K) = 1`), and let `T_ν` be `c_G d(σ)⁻¹` times the operator of
   `ψ[𝒪, P]_{σ_{iν}} ∈ L(σ_{iν}, P)`.  By Théorème VII.2.5 and p. 313,
   `ψ[𝒪, P]_ω = ψ_{f̌}[𝒪, P]_ω` is `d(ω)` times the source's operator of `f`, so `T_ν = π_ν(f)`
   (for `Measure.haar`).  It is a smooth section: smooth since `ψ[𝒪, P] ∈ C^∞(𝒪, P)`;
   bi-invariant under an open subgroup because `f` is; and intertwining-invariant because a
   `G`-map commutes with the operators of `f`.  The term of `κ(ψ)` for `(𝒪, P)`, at `g⁻¹`, is
   `c(G|M)⁻² γ(G|M)⁻¹ |Stab(𝒪, M)|⁻¹ c_G⁻¹ d(σ)` times the wave packet of `T` formed with
   `ν ↦ μ(σ_{iν})` and the measure of `𝒪`.  With the measure comparison `c` of step 4, the factor
   is `c⁻¹ c_G⁻¹ d(σ) c(G|M)⁻² γ(G|M)⁻¹ |Stab(𝒪, M)|⁻¹`, the constant of step 6 (the one for
   which `π_ν(f_T) = T_ν`), so the term is `f_T(g)`.

The statement is weaker than the print: nothing is said on the isometry, on the continuity of
`ψ ↦ f_ψ`, on the value of `μ`, or on the finiteness of the set of orbits with nonzero invariants
under a given open compact subgroup (Théorème VIII.1.2 and Remarque VIII.1.3, p. 321).  That the
sections in part 4 are `T_ν = π_ν(f)` is not stated because it follows from parts 1 and 3. -/
axiom waldspurger2003_plancherel (d : GGPData F) :
    ∃ (μ : ∀ X : d.OrbitDatum, X.L.aMDual → ℝ) (Θ : Set d.OrbitDatum),
      -- the functions `μ_X` are smooth, nonnegative and periodic
      (∀ X, ContDiff ℝ ∞ (μ X) ∧ (∀ ν, 0 ≤ μ X ν) ∧
        ∀ ν, ∀ γ ∈ X.L.dualLattice, μ X (ν + γ) = μ X ν) ∧
      -- 1. the wave packets on one orbit
      (∀ (X : d.OrbitDatum) (T : X.Section), X.IsSmoothSection T →
        (∀ IW : d.IwasawaDatum, LocalIsSchwartz F IW.xiHC d.logNormG (X.wavePacket (μ X) T)) ∧
        ∀ ν, HasWeakOp (X.rep ν) (X.wavePacket (μ X) T) (X.op T ν)) ∧
      -- 2. every orbit is associated to one in `Θ`
      (∀ X : d.OrbitDatum, ∃ Y ∈ Θ, ∃ ν, (d.parInd X.D).IsEquivalent (Y.rep ν)) ∧
      -- 3. the operators of a wave packet on the other orbits in `Θ`
      (∀ X ∈ Θ, ∀ Y ∈ Θ, X ≠ Y → ∀ T : X.Section, X.IsSmoothSection T →
        ∀ ν, HasWeakOp (Y.rep ν) (X.wavePacket (μ X) T) 0) ∧
      -- 4. every Schwartz function is a finite sum of wave packets
      ∀ (IW : d.IwasawaDatum) (f : ↥d.G → ℂ), LocalIsSchwartz F IW.xiHC d.logNormG f →
        ∃ (S : Finset d.OrbitDatum) (T : ∀ X : d.OrbitDatum, X.Section), ↑S ⊆ Θ ∧
          (∀ X ∈ S, X.IsSmoothSection (T X)) ∧ ∀ g, f g = ∑ X ∈ S, X.wavePacket (μ X) (T X) g

end GSpinGGP
