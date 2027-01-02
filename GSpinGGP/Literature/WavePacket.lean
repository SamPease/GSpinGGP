/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.Plancherel

/-!
# Wave packets on one orbit (Harish-Chandra, Waldspurger)

* `waldspurger2003_prop_VII_2_1` — J.-L. Waldspurger, *La formule de Plancherel pour les groupes
  p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Prop. VI.3.1,
  p. 302, and Prop. VII.2.1, p. 317, specialized to `G = GSpin(W) × GSpin(V)`: the wave packets of
  the sections on one orbit of unramified twists lie in the Schwartz space, and their operators are
  the values of the section.

It is part 1 of the cited Plancherel formula (`waldspurger2003_plancherel`), whose docstring quotes
the two propositions and gives the steps.  It is for a special maximal compact subgroup `K`, as the
source is.  The statement for every compact `K` with `G = P K` is the theorem
`GGPData.ParIndData.exists_wavePacket` (`GSpinGGP/GGP/WavePacket.lean`).

**Three cases.**  The statement is non-archimedean; its real counterpart is the part of
Beuzart-Plessis, Astérisque 418, Theorem 2.6.1, p. 53, supported on one connected component of
`𝒳_temp(G)` (see `GSpinGGP/Literature/Plancherel.lean`).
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
the Harish-Chandra Schwartz space `𝒞(G(F))` and `π_ν(f_T) = T_ν` for every `ν`. -/
theorem waldspurger2003_prop_VII_2_1 {F : Type} [NontriviallyNormedField F] [PAdicField F]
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
            ∂(Measure.haar : Measure ↥d.G) = ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ := by
  obtain ⟨μ, -, hμ, hT, -⟩ := waldspurger2003_plancherel d
  let X : d.OrbitDatum := ⟨L, D, hL, K₀, hK₀, hDK, hsq⟩
  exact ⟨μ X, (hμ X).1, (hμ X).2.1, (hμ X).2.2, fun T h1 h2 h3 => hT X T ⟨h1, h2, h3⟩⟩

end GSpinGGP
