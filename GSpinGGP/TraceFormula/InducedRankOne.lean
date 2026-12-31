/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.InducedIntertwining
import GSpinGGP.GGP.MultOne
import GSpinGGP.GGP.RegularTwists
import GSpinGGP.GGP.WavePacketChi
import GSpinGGP.Literature.ParabolicInductionFiniteLength
import GSpinGGP.TraceFormula.LpiSmooth
import GSpinGGP.TraceFormula.ParIndFiniteLength

/-!
# Rank-one `𝓛_{π_ν}`, section `T²`, and multiplicity at most one for induced representations

For a reduced Levi datum `L` of `G = GSpin(W) × GSpin(V)` and a parabolic induction datum `D` with
Levi `M = L.M` whose inducing representation `D.leviRep hL` is square-integrable modulo `A_M(F)`,
this file establishes three main results:

1. **The section `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` for square-integrable `σ` without extra hypotheses**
   (`ParIndData.isIntertwiningInvariantOn_LpiOp_smul_of_isSquareIntegrable`,
   `ParIndData.hypotheses_LpiOp_smul_section`): `heq` in
   `ParIndData.isIntertwiningInvariantOn_LpiOp_smul` is discharged by
   `ParIndData.isEquivalent_parInd_unramTwist`, while admissibility and weak containment of `D.σ`
   in `leftRegular (P/U)` are discharged by `ParIndData.isAdmissible_σ_of_isSquareIntegrable` and
   `ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable`. Hence `T²` satisfies all three
   hypotheses of `ParIndData.exists_wavePacketChi` on `L.chiSlice`.

2. **Rank at most one everywhere on the slice** (`ParIndData.Lpi_mul_Lpi_of_isSquareIntegrable`,
   `ParIndData.Lpi_mul_Lpi_parInd_of_isSquareIntegrable`,
   `ParIndData.LpiOp_LpiSandwichOn_of_isSquareIntegrable`): at every `G`-regular twist,
   `i_P^G(σ_ν)` is irreducible (`waldspurger2003_prop_IV_2_2_i`) and admissible, hence has
   `m(π_ν) ≤ 1` (`mult_le_one_of_isIrreducible_smoothRep`). Since `G`-regular twists are dense in
   every translate `ν + (a_M^G)^*` (`ParIndData.dense_isGRegular_unramTwist_shift`), continuity
   (`ParIndData.Lpi_mul_Lpi_of_dense_mult_le_one`) gives
   `𝓛_{π_ν}(a, b) 𝓛_{π_ν}(c, e) = 𝓛_{π_ν}(a, e) 𝓛_{π_ν}(c, b)` on `localSmoothVectors F π_ν` for
   every `ν ∈ L.chiSlice` (in particular at `ν = 0`, for `d.parInd D` itself).

3. **Multiplicity at most one for finite-length induced representations from rank at most one**
   (`GGPData.mult_le_one_of_Lpi_rank_le_one`,
   `ParIndData.mult_parInd_le_one_of_isSquareIntegrable`,
   `ParIndData.mult_parInd_le_one_of_isSquareIntegrable_of_isTempCC`,
   `GGPData.mult_parInd_le_one_of_isometry_squareIntegrable`): given that every irreducible
   constituent `τ` with `m(τ) ≠ 0` has `𝓛_τ ≠ 0` (`h921`), rank `≤ 1` on `π` and orthogonality
   (`Lpi_eq_zero_of_inner_eq_zero`) force at most one irreducible orthogonal summand of `π` to
   have `𝓛_τ ≠ 0` (even in the presence of isotypic multiplicity `> 1`), whence `m(π) ≤ 1` by
   strong induction on `dim π^K`.

**Three cases.** All statements inherit `[PAdicField F]` from `GGPData`, `ReducedLeviDatum`,
`LpiSmooth`, `MultOne`, `waldspurger2003_prop_IV_2_2_i`, and `casselman_isFiniteLength_smoothInd`.
Over `ℝ` and `ℂ`, the counterparts use `(𝔤, K)`-modules, Wallach's irreducibility theorems
(*Real reductive groups II*, Cor. 12.5.4 / Thm. 13.6.1), and Sun–Zhu / Aizenbud–Gourevitch–Rallis–
Schiffmann multiplicity one in place of `waldspurger2003_prop_IV_2_2_i` and `panYan_mult_le_one`.
-/

noncomputable section

open Topology MeasureTheory Module
open scoped ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. The section `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` for square-integrable `σ` -/

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- **Intertwining invariance of `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` for square-integrable `σ`**,
discharging the equivalence hypothesis of `isIntertwiningInvariantOn_LpiOp_smul` via
`isEquivalent_parInd_unramTwist` (no extra hypothesis). -/
theorem isIntertwiningInvariantOn_LpiOp_smul_of_isSquareIntegrable
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) {S : Set L.aMDual}
    {T₀ T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀_inv : D.IsIntertwiningInvariantOn L hL S T₀)
    (hT₁_inv : D.IsIntertwiningInvariantOn L hL S T₁) :
    D.IsIntertwiningInvariantOn L hL S fun ν =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) • T₀ ν := by
  refine D.isIntertwiningInvariantOn_LpiOp_smul L hL (χ := χ) ψ IW hT₀_inv hT₁_inv ?_
  rintro ν _ ν' _ ⟨A, hA0, hA⟩
  exact ParIndData.isEquivalent_parInd_unramTwist hsq hA0 hA

/-- **Packaged wave-packet hypotheses for `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` over `L.chiSlice`**
(counterpart of `exists_lpiSandwichSection` for `T²`, directly feeding `exists_wavePacketChi`):
when `D.leviRep hL` is square-integrable modulo `A_M(F)` and `T⁰, T¹` are smooth along
`(a_M^G)^*` on every component of `L.chiSlice`, `K'`-bi-invariant on `L.chiSlice`, and
intertwining-invariant on `L.chiSlice`, then `T²` satisfies all three hypotheses of
`ParIndData.exists_wavePacketChi` on `L.chiSlice`. -/
theorem hypotheses_LpiOp_smul_section
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T₀ T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀_cd : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₀ (ν + x.val))
    (hT₁_cd : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₁ (ν + x.val))
    (hT₀_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T₀)
    (hT₁_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T₁)
    (hT₀_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T₀)
    (hT₁_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T₁) :
    let T₂ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H := fun ν =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) • T₀ ν
    (∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₂ (ν + x.val)) ∧
    D.IsBiInvariantSectionOn L hL L.chiSlice K' T₂ ∧
    D.IsIntertwiningInvariantOn L hL L.chiSlice T₂ :=
  ⟨fun ν hν => D.contDiff_LpiOp_smul_section_shift L hL ψ IW
      (ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq)
      (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq)
      hχ hK'o hν (hT₀_cd ν hν) (hT₁_cd ν hν) hT₁_bi,
    D.isBiInvariantSectionOn_LpiOp_smul L hL ψ IW hT₀_bi,
    D.isIntertwiningInvariantOn_LpiOp_smul_of_isSquareIntegrable L hL hsq ψ IW hT₀_inv hT₁_inv⟩

/-! ## 2. Rank at most one everywhere on `L.chiSlice` for square-integrable `σ` -/

/-- **Multiplicity at most one at a `G`-regular square-integrable datum**: by
`waldspurger2003_prop_IV_2_2_i`, `D.smoothInd` is irreducible; identifying it with
`smoothRep (d.parInd D)` via `smoothIndEquivParInd` and applying
`mult_le_one_of_isIrreducible_smoothRep` gives `mult ψ d (d.parInd D) ≤ 1`. -/
theorem mult_parInd_le_one_of_isGRegular
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) (hreg : IsGRegular L.M (D.leviRep hL))
    (ψ : NontrivialAddChar F) :
    mult ψ d (d.parInd D) ≤ 1 := by
  have hσ_adm : IsAdmissible D.σ := ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq
  have hirr_ind : D.smoothInd.IsIrreducible := waldspurger2003_prop_IV_2_2_i L D hL hsq hreg
  have e : D.smoothInd.Equiv (smoothRep (d.parInd D)) := D.smoothIndEquivParInd hσ_adm
  have hirr : (smoothRep (d.parInd D)).IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
      (fun g v => LinearMap.congr_fun (e.isIntertwining' g) v) hirr_ind
  have hadm : (smoothRep (d.parInd D)).IsAdmissible :=
    (isAdmissible_iff_isAdmissible_smoothRep (d.parInd D)).1
      (ParIndData.isAdmissible_parInd_of_isSquareIntegrable hsq)
  rw [mult_eq_multiplicity]
  exact mult_le_one_of_isIrreducible_smoothRep d ψ (d.parInd D) hirr hadm

/-- **Rank at most one everywhere on `L.chiSlice`** (Thesis Lemma 9.2.3(ii); Beuzart-Plessis
Lemma 7.2.2(ii), p. 164): for `σ` square-integrable modulo `A_M(F)` and every `ν ∈ L.chiSlice`,
`𝓛_{π_ν}(a, b) 𝓛_{π_ν}(c, e) = 𝓛_{π_ν}(a, e) 𝓛_{π_ν}(c, b)` for all smooth vectors
`a, b, c, e ∈ localSmoothVectors F π_ν`. -/
theorem Lpi_mul_Lpi_of_isSquareIntegrable
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice)
    {a b c e : (d.parInd (D.unramTwist L hL ν)).H}
    (ha : a ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)))
    (hb : b ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)))
    (hc : c ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)))
    (he : e ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν))) :
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) a b *
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) c e =
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) a e *
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) c b := by
  suffices ∀ (ν' : L.aMDual), ν' = ν + ((0 : ↥L.aMGDual) : L.aMDual) →
      ∀ {a b c e : (d.parInd (D.unramTwist L hL ν')).H},
        a ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν')) →
        b ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν')) →
        c ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν')) →
        e ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν')) →
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν')) a b *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν')) c e =
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν')) a e *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν')) c b from
    this ν (add_zero ν).symm ha hb hc he
  rintro _ rfl a b c e ha hb hc he
  exact D.Lpi_mul_Lpi_of_dense_mult_le_one L hL ψ IW
    (ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq)
    (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq)
    hχ hν (D.dense_isGRegular_unramTwist_shift L hL hsq ν)
    (fun x hx => (D.unramTwist L hL (ν + x.val)).mult_parInd_le_one_of_isGRegular L hL
      (ParIndData.isSquareIntegrable_leviRep_unramTwist hsq (ν + x.val)) hx ψ)
    (0 : ↥L.aMGDual) ha hb hc he

/-- **Rank at most one for `d.parInd D` itself** (specialization of
`Lpi_mul_Lpi_of_isSquareIntegrable` at `ν = 0`, transported along `D.twistEquiv L hL 0`). -/
theorem Lpi_mul_Lpi_parInd_of_isSquareIntegrable
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {a b c e : (d.parInd D).H}
    (ha : a ∈ localSmoothVectors F (d.parInd D))
    (hb : b ∈ localSmoothVectors F (d.parInd D))
    (hc : c ∈ localSmoothVectors F (d.parInd D))
    (he : e ∈ localSmoothVectors F (d.parInd D)) :
    d.Lpi χ ψ IW (d.parInd D) a b * d.Lpi χ ψ IW (d.parInd D) c e =
    d.Lpi χ ψ IW (d.parInd D) a e * d.Lpi χ ψ IW (d.parInd D) c b := by
  let U : (d.parInd D).H ≃ₗᵢ[ℂ] (d.parInd (D.unramTwist L hL 0)).H := D.twistEquiv L hL 0
  have hU : ∀ g v, U ((d.parInd D).ρ g v) = (d.parInd (D.unramTwist L hL 0)).ρ g (U v) := by
    intro g v
    rw [← D.compactRho_zero L hL g]
    exact D.twistEquiv_compactRho L hL 0 g v
  have hsm : ∀ {v : (d.parInd D).H}, v ∈ localSmoothVectors F (d.parInd D) →
      U v ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL 0)) := fun {v} hv => by
    rw [localSmoothVectors_of_isUltrametricDist] at hv ⊢
    obtain ⟨K₀, hK₀, hfix⟩ := (mem_smoothVectors_iff _).1 hv
    exact (mem_smoothVectors_iff _).2 ⟨K₀, hK₀, fun k hk => by rw [← hU k v, hfix k hk]⟩
  have hLpi : ∀ x y : (d.parInd D).H,
      d.Lpi χ ψ IW (d.parInd D) x y =
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL 0)) (U x) (U y) := fun x y =>
    (d.Lpi_map ψ IW U.toLinearIsometry x y hU).symm
  rw [hLpi a b, hLpi c e, hLpi a e, hLpi c b]
  exact D.Lpi_mul_Lpi_of_isSquareIntegrable L hL hsq ψ IW hχ L.chiSlice.zero_mem
    (hsm ha) (hsm hb) (hsm hc) (hsm he)

/-- **Operator rank-one identity `𝓛_{π_ν}(S L_{π_ν} T) = 𝓛_{π_ν}(S) 𝓛_{π_ν}(T)` everywhere on
`L.chiSlice`** for `σ` square-integrable modulo `A_M(F)`. -/
theorem LpiOp_LpiSandwichOn_of_isSquareIntegrable
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    [FiniteDimensional ℂ (fixedSpace (d.parInd (D.unramTwist L hL ν)) K')]
    {S T : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν)).H}
    (hS : ∀ k ∈ K', (d.parInd (D.unramTwist L hL ν)).ρ k ∘L S = S ∧
      S ∘L (d.parInd (D.unramTwist L hL ν)).ρ k = S)
    (hT : ∀ k ∈ K', (d.parInd (D.unramTwist L hL ν)).ρ k ∘L T = T ∧
      T ∘L (d.parInd (D.unramTwist L hL ν)).ρ k = T) :
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (d.LpiSandwichOn χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (fixedSpace (d.parInd (D.unramTwist L hL ν)) K') S T) =
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) S *
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) T := by
  have hW_sm : fixedSpace (d.parInd (D.unramTwist L hL ν)) K' ≤
      localSmoothVectors F (d.parInd (D.unramTwist L hL ν)) :=
    (fixedSpace_le_smoothVectors _ hK'o).trans (localSmoothVectors_of_isUltrametricDist _).ge
  exact d.LpiOp_LpiSandwichOn χ ψ IW
    (fun _ ha _ hb _ hc _ he =>
      D.Lpi_mul_Lpi_of_isSquareIntegrable L hL hsq ψ IW hχ hν ha hb hc he)
    hK'o
    (fun _ hx _ hy => D.matCoeff_unramTwist_mem_weakSchwartzChi L hL IW
      (ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq)
      (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq)
      hχ hν (hW_sm hx) (hW_sm hy))
    hS hT

end ParIndData

/-! ## 3. Multiplicity at most one from rank at most one and orthogonal summands -/

/-- Inclusion of smooth vectors of a closed invariant subrepresentation into `smoothVectors`. -/
private theorem coe_mem_smoothVectors_of_subrep {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G]
    {π : UnitaryRep G} {W : Submodule ℂ π.H} (hW : IsClosed (W : Set π.H))
    (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) {v : (π.subrep W hW hWi).H}
    (hv : v ∈ smoothVectors (π.subrep W hW hWi)) :
    v.val ∈ smoothVectors π := by
  obtain ⟨U, hUo, hfix⟩ := (mem_smoothVectors_iff _).1 hv
  exact (mem_smoothVectors_iff _).2 ⟨U, hUo, fun k hk => congrArg Subtype.val (hfix k hk)⟩

/-- `𝓛_{π|_W}(a, b) = 𝓛_π(a, b)` for a closed invariant subrepresentation `W`. -/
private theorem Lpi_subrep_eq (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (π : UnitaryRep ↥d.G)
    (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W)
    (a b : (π.subrep W hW hWi).H) :
    d.Lpi χ ψ IW (π.subrep W hW hWi) a b = d.Lpi χ ψ IW π a.val b.val :=
  (d.Lpi_map ψ IW W.subtypeₗᵢ a b fun _ _ => rfl).symm

/-- Rank at most one of `𝓛_π` passes to any closed invariant subrepresentation `π.subrep W hW hWi`.
-/
private theorem subrep_Lpi_rank_le_one (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (π : UnitaryRep ↥d.G)
    (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W)
    (hrank : ∀ a ∈ smoothVectors π, ∀ b ∈ smoothVectors π,
      ∀ c ∈ smoothVectors π, ∀ e ∈ smoothVectors π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e =
        d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b) :
    ∀ a ∈ smoothVectors (π.subrep W hW hWi),
    ∀ b ∈ smoothVectors (π.subrep W hW hWi),
    ∀ c ∈ smoothVectors (π.subrep W hW hWi),
    ∀ e ∈ smoothVectors (π.subrep W hW hWi),
      d.Lpi χ ψ IW (π.subrep W hW hWi) a b * d.Lpi χ ψ IW (π.subrep W hW hWi) c e =
      d.Lpi χ ψ IW (π.subrep W hW hWi) a e * d.Lpi χ ψ IW (π.subrep W hW hWi) c b := by
  intro a ha b hb c hc e he
  rw [d.Lpi_subrep_eq χ ψ IW π W hW hWi a b, d.Lpi_subrep_eq χ ψ IW π W hW hWi c e,
    d.Lpi_subrep_eq χ ψ IW π W hW hWi a e, d.Lpi_subrep_eq χ ψ IW π W hW hWi c b]
  exact hrank a.val (coe_mem_smoothVectors_of_subrep hW hWi ha)
    b.val (coe_mem_smoothVectors_of_subrep hW hWi hb)
    c.val (coe_mem_smoothVectors_of_subrep hW hWi hc)
    e.val (coe_mem_smoothVectors_of_subrep hW hWi he)

/-- Transport `h921` (`m(τ) ≠ 0 → 𝓛_τ ≠ 0` on irreducible closed invariant subrepresentations)
from `π` to any closed invariant subrepresentation `π.subrep W₀ hW₀ hW₀i`. -/
private theorem subrep_h921_of_subrep (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G}
    {W₀ : Submodule ℂ π.H} (hW₀ : IsClosed (W₀ : Set π.H)) (hW₀i : ∀ g, ∀ v ∈ W₀, π.ρ g v ∈ W₀)
    (h921 : ∀ (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H))
      (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W),
      (π.subrep W hW hWi).IsIrreducible →
      mult ψ d (π.subrep W hW hWi) ≠ 0 →
      ∃ a ∈ smoothVectors (π.subrep W hW hWi),
      ∃ b ∈ smoothVectors (π.subrep W hW hWi),
        d.Lpi χ ψ IW (π.subrep W hW hWi) a b ≠ 0)
    (U : Submodule ℂ (π.subrep W₀ hW₀ hW₀i).H) (hU : IsClosed (U : Set (π.subrep W₀ hW₀ hW₀i).H))
    (hUi : ∀ g, ∀ v ∈ U, (π.subrep W₀ hW₀ hW₀i).ρ g v ∈ U)
    (hUirr : ((π.subrep W₀ hW₀ hW₀i).subrep U hU hUi).IsIrreducible)
    (hUm : mult ψ d ((π.subrep W₀ hW₀ hW₀i).subrep U hU hUi) ≠ 0) :
    ∃ a ∈ smoothVectors ((π.subrep W₀ hW₀ hW₀i).subrep U hU hUi),
    ∃ b ∈ smoothVectors ((π.subrep W₀ hW₀ hW₀i).subrep U hU hUi),
      d.Lpi χ ψ IW ((π.subrep W₀ hW₀ hW₀i).subrep U hU hUi) a b ≠ 0 := by
  let U' : Submodule ℂ π.H := U.map W₀.subtype
  have hU'c : IsClosed (U' : Set π.H) :=
    hW₀.isClosedEmbedding_subtypeVal.isClosedMap _ hU
  have hU'i : ∀ g, ∀ v ∈ U', π.ρ g v ∈ U' := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hUi g x hx, rfl⟩
  let eU : ((π.subrep W₀ hW₀ hW₀i).subrep U hU hUi).H ≃ₗᵢ[ℂ] (π.subrep U' hU'c hU'i).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := LinearMap.codRestrict U' (W₀.subtype.comp U.subtype)
          (fun x => ⟨x.val, x.property, rfl⟩)
        norm_map' := fun _ => rfl }
      (by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have heU : ∀ g v, eU (((π.subrep W₀ hW₀ hW₀i).subrep U hU hUi).ρ g v) =
      (π.subrep U' hU'c hU'i).ρ g (eU v) := fun _ _ => rfl
  have hU'irr : (π.subrep U' hU'c hU'i).IsIrreducible :=
    (UnitaryRep.isIrreducible_congr ⟨eU, heU⟩).1 hUirr
  have hU'm : mult ψ d (π.subrep U' hU'c hU'i) ≠ 0 := by
    rw [mult_eq_multiplicity] at hUm ⊢
    rwa [← multiplicity_congr ⟨eU, heU⟩ d.H (d.xi ψ.toAddChar)]
  obtain ⟨a, ha, b, hb, hab⟩ := h921 U' hU'c hU'i hU'irr hU'm
  refine ⟨eU.symm a, ?_, eU.symm b, ?_, ?_⟩
  · obtain ⟨V, hVo, hfix⟩ := (mem_smoothVectors_iff _).1 ha
    exact (mem_smoothVectors_iff _).2 ⟨V, hVo, fun k hk => by
      apply eU.injective; rw [heU, eU.apply_symm_apply, hfix k hk]⟩
  · obtain ⟨V, hVo, hfix⟩ := (mem_smoothVectors_iff _).1 hb
    exact (mem_smoothVectors_iff _).2 ⟨V, hVo, fun k hk => by
      apply eU.injective; rw [heU, eU.apply_symm_apply, hfix k hk]⟩
  · have hmap := d.Lpi_map (χ := χ) ψ IW eU.toLinearIsometry (eU.symm a) (eU.symm b) heU
    simp only [LinearIsometryEquiv.coe_toLinearIsometry, eU.apply_symm_apply] at hmap
    exact hmap.symm.trans_ne hab

/-- **Core induction for `mult_le_one_of_Lpi_rank_le_one`**: if `π` is admissible, every nonzero
closed invariant subspace meets `π^K`, `𝓛_π` has rank `≤ 1` on `smoothVectors π`, and every
irreducible closed invariant subrepresentation `τ` of `π` satisfies `m(τ) ≠ 0 → 𝓛_τ ≠ 0`, then
`m(π) ≤ 1` and `𝓛_π = 0 → m(π) = 0`. -/
private theorem mult_le_one_and_eq_zero_of_Lpi_rank_le_one
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G)) :
    ∀ (N : ℕ) (π : UnitaryRep ↥d.G),
      IsAdmissible π →
      (∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) →
        W ≠ ⊥ → W ⊓ fixedSpace π K ≠ ⊥) →
      Module.finrank ℂ ↥(fixedSpace π K) ≤ N →
      (∀ a ∈ smoothVectors π, ∀ b ∈ smoothVectors π,
        ∀ c ∈ smoothVectors π, ∀ e ∈ smoothVectors π,
          d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e =
          d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b) →
      (∀ (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H))
        (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W),
        (π.subrep W hW hWi).IsIrreducible →
        mult ψ d (π.subrep W hW hWi) ≠ 0 →
        ∃ a ∈ smoothVectors (π.subrep W hW hWi),
        ∃ b ∈ smoothVectors (π.subrep W hW hWi),
          d.Lpi χ ψ IW (π.subrep W hW hWi) a b ≠ 0) →
      mult ψ d π ≤ 1 ∧
      ((∀ a ∈ smoothVectors π, ∀ b ∈ smoothVectors π, d.Lpi χ ψ IW π a b = 0) →
        mult ψ d π = 0) := by
  intro N
  induction N with
  | zero =>
    intro π hadm hK hN _ _
    have : FiniteDimensional ℂ ↥(fixedSpace π K) := hadm K hKo hKc
    have hbot : fixedSpace π K = ⊥ :=
      Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hN)
    have : Subsingleton π.H := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      have hne := hK ⊤ isClosed_univ (fun _ _ _ => trivial) top_ne_bot
      rw [top_inf_eq, hbot] at hne
      exact hne rfl
    have hm0 : mult ψ d π = 0 := by
      rw [mult_eq_multiplicity]
      exact π.multiplicity_eq_zero_of_subsingleton d.H (d.xi ψ.toAddChar)
    exact ⟨hm0 ▸ zero_le, fun _ => hm0⟩
  | succ N ih =>
    intro π hadm hK hN hrank h921
    by_cases hnt : Nontrivial π.H
    · have : FiniteDimensional ℂ ↥(fixedSpace π K) := hadm K hKo hKc
      obtain ⟨W, hW, hWi, hirr, hne⟩ :=
        π.exists_isIrreducible_subrep K (hadm K hKo hKc) hK
      have hWo : IsClosed (Wᗮ : Set π.H) := Submodule.isClosed_orthogonal W
      have hWoi : ∀ g, ∀ v ∈ Wᗮ, π.ρ g v ∈ Wᗮ :=
        fun g _ hv => π.isUnitary.apply_mem_orthogonal hWi g hv
      let τ₁ := π.subrep W hW hWi
      let τ₂ := π.subrep Wᗮ hWo hWoi
      have hlt : Module.finrank ℂ ↥(fixedSpace τ₂ K) < Module.finrank ℂ ↥(fixedSpace π K) :=
        π.finrank_fixedSpace_subrepOrth_lt K W hWi hne
      have hN₂ : Module.finrank ℂ ↥(fixedSpace τ₂ K) ≤ N := Nat.lt_succ_iff.1 (hlt.trans_le hN)
      obtain ⟨hm₂_le, hm₂_zero⟩ := ih τ₂ (π.isAdmissible_subrep hadm Wᗮ hWo hWoi)
        (π.inf_fixedSpace_ne_bot_subrep K hK Wᗮ hWo hWoi) hN₂
        (d.subrep_Lpi_rank_le_one χ ψ IW π Wᗮ hWo hWoi hrank)
        (d.subrep_h921_of_subrep χ ψ IW hWo hWoi h921)
      have hm₁_le : mult ψ d τ₁ ≤ 1 := by
        rw [mult_eq_multiplicity]
        exact mult_le_one_of_isIrreducible d ψ τ₁ hirr
      have hm₁_zero : (∀ a ∈ smoothVectors τ₁, ∀ b ∈ smoothVectors τ₁,
          d.Lpi χ ψ IW τ₁ a b = 0) → mult ψ d τ₁ = 0 := fun h0 => by
        by_contra hne0
        obtain ⟨a, ha, b, hb, hab⟩ := h921 W hW hWi hirr hne0
        exact hab (h0 a ha b hb)
      have hadd : mult ψ d π = mult ψ d τ₁ + mult ψ d τ₂ := by
        simp only [mult_eq_multiplicity]
        exact π.multiplicity_eq_add_subrep W hW hWi d.H (d.xi ψ.toAddChar)
      -- Orthogonality dichotomy: rank `≤ 1` forces either `𝓛_{τ₁} = 0` or `𝓛_{τ₂} = 0`.
      have hdich : (∀ a ∈ smoothVectors τ₁, ∀ b ∈ smoothVectors τ₁,
            d.Lpi χ ψ IW τ₁ a b = 0) ∨
          (∀ c ∈ smoothVectors τ₂, ∀ e ∈ smoothVectors τ₂,
            d.Lpi χ ψ IW τ₂ c e = 0) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨a, ha, b, hb, hab⟩, ⟨c, hc, e, he, hce⟩⟩ := hboth
        have hae : d.Lpi χ ψ IW π a.val e.val = 0 :=
          d.Lpi_eq_zero_of_inner_eq_zero ψ IW fun h =>
            inner_eq_zero_symm.1 ((hWoi h e.val e.property) a.val a.property)
        have hmul := hrank a.val (coe_mem_smoothVectors_of_subrep hW hWi ha)
          b.val (coe_mem_smoothVectors_of_subrep hW hWi hb)
          c.val (coe_mem_smoothVectors_of_subrep hWo hWoi hc)
          e.val (coe_mem_smoothVectors_of_subrep hWo hWoi he)
        have hprod : d.Lpi χ ψ IW τ₁ a b * d.Lpi χ ψ IW τ₂ c e = 0 :=
          (congrArg₂ (· * ·) (d.Lpi_subrep_eq χ ψ IW π W hW hWi a b)
            (d.Lpi_subrep_eq χ ψ IW π Wᗮ hWo hWoi c e)).trans
            (hmul.trans (by rw [hae, zero_mul]))
        exact mul_ne_zero hab hce hprod
      refine ⟨?_, fun h0 => ?_⟩
      · rw [hadd]
        rcases hdich with h1 | h2
        · rw [hm₁_zero h1, zero_add]; exact hm₂_le
        · rw [hm₂_zero h2, add_zero]; exact hm₁_le
      · rw [hadd,
          hm₁_zero (fun a ha b hb =>
            (d.Lpi_subrep_eq χ ψ IW π W hW hWi a b).trans
              (h0 a.val (coe_mem_smoothVectors_of_subrep hW hWi ha)
                b.val (coe_mem_smoothVectors_of_subrep hW hWi hb))),
          hm₂_zero (fun c hc e he =>
            (d.Lpi_subrep_eq χ ψ IW π Wᗮ hWo hWoi c e).trans
              (h0 c.val (coe_mem_smoothVectors_of_subrep hWo hWoi hc)
                e.val (coe_mem_smoothVectors_of_subrep hWo hWoi he))),
          add_zero]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hm0 : mult ψ d π = 0 := by
        rw [mult_eq_multiplicity]
        exact π.multiplicity_eq_zero_of_subsingleton d.H (d.xi ψ.toAddChar)
      exact ⟨hm0 ▸ zero_le, fun _ => hm0⟩

/-- **Multiplicity at most one from rank at most one on smooth vectors** (general admissible
finite-length `π`): if `π` is admissible with finite-length smooth part, `𝓛_π` has rank at most
one on `localSmoothVectors F π`, and every irreducible closed invariant subrepresentation `τ` of
`π` satisfies `m(τ) ≠ 0 → 𝓛_τ ≠ 0` (`h921`), then `m(π) ≤ 1`. -/
theorem mult_le_one_of_Lpi_rank_le_one
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
    (hfin : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) (smoothRep π).asModule)
    (hrank : ∀ a ∈ localSmoothVectors F π, ∀ b ∈ localSmoothVectors F π,
      ∀ c ∈ localSmoothVectors F π, ∀ e ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e =
        d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    (h921 : ∀ (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H))
      (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W),
      (π.subrep W hW hWi).IsIrreducible →
      mult ψ d (π.subrep W hW hWi) ≠ 0 →
      ∃ a ∈ localSmoothVectors F (π.subrep W hW hWi),
      ∃ b ∈ localSmoothVectors F (π.subrep W hW hWi),
        d.Lpi χ ψ IW (π.subrep W hW hWi) a b ≠ 0) :
    mult ψ d π ≤ 1 := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hG := exists_compactOpenSubgroup_subset (G₀ := ↥d.G)
  have hvd : ∀ N ∈ 𝓝 (1 : ↥d.G), ∃ K : Subgroup ↥d.G, IsOpen (K : Set ↥d.G) ∧ (K : Set ↥d.G) ⊆ N :=
    fun N hN => (hG N hN).imp fun _ h => ⟨h.1, h.2.2⟩
  obtain ⟨K, hKo, hKc, hK⟩ := π.exists_fixed_of_isFiniteLength hG hfin
  have hrank' : ∀ a ∈ smoothVectors π, ∀ b ∈ smoothVectors π,
      ∀ c ∈ smoothVectors π, ∀ e ∈ smoothVectors π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e =
        d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b := by
    simpa only [localSmoothVectors_of_isUltrametricDist] using hrank
  have h921' : ∀ (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H))
      (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W),
      (π.subrep W hW hWi).IsIrreducible →
      mult ψ d (π.subrep W hW hWi) ≠ 0 →
      ∃ a ∈ smoothVectors (π.subrep W hW hWi),
      ∃ b ∈ smoothVectors (π.subrep W hW hWi),
        d.Lpi χ ψ IW (π.subrep W hW hWi) a b ≠ 0 := by
    simpa only [localSmoothVectors_of_isUltrametricDist] using h921
  exact (d.mult_le_one_and_eq_zero_of_Lpi_rank_le_one χ ψ IW hKo hKc
    (Module.finrank ℂ ↥(fixedSpace π K)) π hadm
    (π.inf_fixedSpace_ne_bot_of_smooth hvd K hK) le_rfl hrank' h921').1

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- **Multiplicity at most one for `d.parInd D` with square-integrable inducing representation**,
given `h921` (`m(τ) ≠ 0 → 𝓛_τ ≠ 0`) on irreducible closed invariant subrepresentations of
`d.parInd D`. Admissibility, finite length (`casselman_isFiniteLength_smoothInd`), and rank `≤ 1`
(`Lpi_mul_Lpi_parInd_of_isSquareIntegrable`) are all discharged automatically. -/
theorem mult_parInd_le_one_of_isSquareIntegrable
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (h921 : ∀ (W : Submodule ℂ (d.parInd D).H) (hW : IsClosed (W : Set (d.parInd D).H))
      (hWi : ∀ g, ∀ v ∈ W, (d.parInd D).ρ g v ∈ W),
      ((d.parInd D).subrep W hW hWi).IsIrreducible →
      mult ψ d ((d.parInd D).subrep W hW hWi) ≠ 0 →
      ∃ a ∈ localSmoothVectors F ((d.parInd D).subrep W hW hWi),
      ∃ b ∈ localSmoothVectors F ((d.parInd D).subrep W hW hWi),
        d.Lpi χ ψ IW ((d.parInd D).subrep W hW hWi) a b ≠ 0) :
    mult ψ d (d.parInd D) ≤ 1 := by
  have hσ_adm : IsAdmissible D.σ := ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq
  have hσ_irr : D.σ.IsIrreducible := (D.isTempered_σ_of_isSquareIntegrable L hL hsq).1
  have hσ_sm := d.smoothRep_isIrreducible_isAdmissible_leviQuot hσ_irr
  have hfin : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) (smoothRep (d.parInd D)).asModule :=
    d.isFiniteLength_smoothRep_parInd_of_smoothInd D hσ_adm
      (casselman_isFiniteLength_smoothInd D hσ_sm.1 hσ_sm.2)
  exact d.mult_le_one_of_Lpi_rank_le_one χ ψ IW
    (ParIndData.isAdmissible_parInd_of_isSquareIntegrable hsq) hfin
    (fun _ ha _ hb _ hc _ he =>
      D.Lpi_mul_Lpi_parInd_of_isSquareIntegrable L hL hsq ψ IW hχ ha hb hc he)
    h921

/-- **Multiplicity at most one for `d.parInd D` with `h921` stated for all irreducible tempered
representations with central character `χ` (`IsTempCC χ`)**, taking weak containment of
`d.parInd D` in `leftRegular ↥d.G` as an explicit hypothesis. -/
theorem mult_parInd_le_one_of_isSquareIntegrable_of_isTempCC
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (hweak : WeaklyContainedIn (d.parInd D) (leftRegular ↥d.G))
    (h921 : ∀ τ : UnitaryRep ↥d.G, IsTempCC d χ τ → mult ψ d τ ≠ 0 →
      ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
        d.Lpi χ ψ IW τ a b ≠ 0) :
    mult ψ d (d.parInd D) ≤ 1 := by
  refine D.mult_parInd_le_one_of_isSquareIntegrable L hL hsq ψ IW hχ
    fun W hW hWi hirr hm => h921 ((d.parInd D).subrep W hW hWi) ?_ hm
  exact ⟨⟨hirr, hweak.of_isometry W.subtypeₗᵢ fun _ _ => rfl⟩,
    fun a => ContinuousLinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun (hχ a) v.val)⟩

end ParIndData

/-- **Monotonicity of multiplicity under an isometric intertwining embedding**, and hence
`mult ψ d π ≤ 1` for any unitary representation `π` that embeds isometrically and equivariantly
into a square-integrably induced `d.parInd D'` (e.g., via
`GGPData.parInd_directSummand_of_isometry_stages` for tempered induction). -/
theorem mult_le_one_of_isometry_squareIntegrable
    {L : d.ReducedLeviDatum} {D : d.ParIndData} (hL : d.IsLevi D.FW D.FV L.M)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {π : UnitaryRep ↥d.G} (S : π.H →ₗᵢ[ℂ] (d.parInd D).H)
    (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v))
    (h921 : ∀ (W : Submodule ℂ (d.parInd D).H) (hW : IsClosed (W : Set (d.parInd D).H))
      (hWi : ∀ g, ∀ v ∈ W, (d.parInd D).ρ g v ∈ W),
      ((d.parInd D).subrep W hW hWi).IsIrreducible →
      mult ψ d ((d.parInd D).subrep W hW hWi) ≠ 0 →
      ∃ a ∈ localSmoothVectors F ((d.parInd D).subrep W hW hWi),
      ∃ b ∈ localSmoothVectors F ((d.parInd D).subrep W hW hWi),
        d.Lpi χ ψ IW ((d.parInd D).subrep W hW hWi) a b ≠ 0) :
    mult ψ d π ≤ 1 := by
  let W : Submodule ℂ (d.parInd D).H := S.toLinearMap.range
  have hW : IsClosed (W : Set (d.parInd D).H) := S.isometry.isClosedEmbedding.isClosed_range
  have hWi : ∀ g, ∀ v ∈ W, (d.parInd D).ρ g v ∈ W := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨π.ρ g v, hS g v⟩
  let eW : π.H ≃ₗᵢ[ℂ] ((d.parInd D).subrep W hW hWi).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := S.toLinearMap.rangeRestrict
        norm_map' := fun v => S.norm_map v }
      (fun ⟨_, ⟨v, hv⟩⟩ => ⟨v, Subtype.ext hv⟩)
  have heW : ∀ g v, eW (π.ρ g v) = ((d.parInd D).subrep W hW hWi).ρ g (eW v) := fun g v =>
    Subtype.ext (hS g v)
  have hmult_eq : mult ψ d π = mult ψ d ((d.parInd D).subrep W hW hWi) := by
    simp only [mult_eq_multiplicity]
    exact multiplicity_congr ⟨eW, heW⟩ d.H (d.xi ψ.toAddChar)
  have hadd := (d.parInd D).multiplicity_eq_add_subrep W hW hWi d.H (d.xi ψ.toAddChar)
  have hle : mult ψ d ((d.parInd D).subrep W hW hWi) ≤ mult ψ d (d.parInd D) := by
    simp only [mult_eq_multiplicity]
    rw [hadd]; exact le_self_add
  exact hmult_eq.symm ▸ hle.trans (D.mult_parInd_le_one_of_isSquareIntegrable L hL hsq ψ IW hχ h921)

end GGPData

end GSpinGGP
