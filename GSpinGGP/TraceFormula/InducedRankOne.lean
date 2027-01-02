/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.InducedIntertwining
import GSpinGGP.GGP.MultOne
import GSpinGGP.GGP.ParIndRegular
import GSpinGGP.GGP.RegularTwists
import GSpinGGP.GGP.SquareIntegrableTempered
import GSpinGGP.GGP.WavePacketChi
import GSpinGGP.Literature.ParabolicInductionFiniteLength
import GSpinGGP.TraceFormula.LpiSmooth
import GSpinGGP.TraceFormula.MirabolicComparison
import GSpinGGP.TraceFormula.ParIndFiniteLength

/-!
# Rank-one `𝓛_{π_ν}`, section `T²`, and multiplicity at most one for induced representations

For a reduced Levi datum `L` of `G = GSpin(W) × GSpin(V)` and a parabolic induction datum `D` with
Levi `M = L.M` whose inducing representation `D.leviRep hL` is square-integrable modulo `A_M(F)`,
this file establishes three main results, after two lemmas on a representation that embeds
isometrically in another one: rank at most one passes to it (`GGPData.Lpi_mul_Lpi_of_isometry`), and
its multiplicity is at most that of the larger one (`GGPData.mult_le_mult_of_isometry`).

1. **The section `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` for square-integrable `σ` without extra hypotheses**
   (`ParIndData.isIntertwiningInvariantOn_LpiOp_smul_of_isSquareIntegrable`,
   `ParIndData.hypotheses_LpiOp_smul_section`): `heq` in
   `ParIndData.isIntertwiningInvariantOn_LpiOp_smul` is discharged by
   `ParIndData.isEquivalent_parInd_unramTwist`, while admissibility and weak containment of `D.σ`
   in `leftRegular (P/U)` are discharged by `ParIndData.isAdmissible_σ_of_isSquareIntegrable` and
   `ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable`. Hence `T²` satisfies all three
   hypotheses of `ParIndData.exists_wavePacketChi` on `L.chiSlice`.

2. **Rank at most one everywhere on the slice** (`ParIndData.Lpi_mul_Lpi_of_isSquareIntegrable`,
   `ParIndData.Lpi_mul_Lpi_parInd_of_isSquareIntegrable`): at every `G`-regular twist,
   `i_P^G(σ_ν)` is irreducible (`waldspurger2003_prop_IV_2_2_i`) and admissible, hence has
   `m(π_ν) ≤ 1` (`mult_le_one_of_isIrreducible_smoothRep`). Since `G`-regular twists are dense in
   every translate `ν + (a_M^G)^*` (`ParIndData.dense_isGRegular_unramTwist_shift`), continuity
   (`ParIndData.Lpi_mul_Lpi_of_dense_mult_le_one`) gives
   `𝓛_{π_ν}(a, b) 𝓛_{π_ν}(c, e) = 𝓛_{π_ν}(a, e) 𝓛_{π_ν}(c, b)` on `localSmoothVectors F π_ν` for
   every `ν ∈ L.chiSlice` (in particular at `ν = 0`, for `d.parInd D` itself).

3. **Multiplicity at most one for finite-length induced representations from rank at most one**
   (`ParIndData.mult_parInd_le_one_of_isSquareIntegrable`,
   `ParIndData.mult_parInd_le_one_of_isSquareIntegrable_of_isTempCC`,
   `GGPData.mult_le_one_of_isometry_squareIntegrable`): given that every irreducible unitary
   representation `τ` embedding isometrically and equivariantly into `π` with `m(τ) ≠ 0` has
   `𝓛_τ ≠ 0` (`h921`), rank `≤ 1` on `π` and orthogonality (`Lpi_eq_zero_of_inner_eq_zero`) force
   at most one irreducible orthogonal summand of `π` to have `𝓛_τ ≠ 0` (even in the presence of
   isotypic multiplicity `> 1`), whence `m(π) ≤ 1` by strong induction on `dim π^K`.  In the second
   of these theorems `h921` is asked only of tempered `τ` with central character `χ`; this suffices
   because `d.parInd D` has central character `χ` and is weakly contained in the regular
   representation of `G` (`GGPData.weaklyContainedIn_parInd`).  The general statement
   (`GGPData.mult_le_one_and_eq_zero_of_Lpi_rank_le_one_of_isFiniteLength`), for admissible `π` of
   finite length with `𝓛_π` of rank `≤ 1`, also gives `𝓛_π = 0 → m(π) = 0`.

**Three cases.** All statements inherit `[PAdicField F]` from `ReducedLeviDatum`, `LpiOp`
(`TraceFormula/LpiSmooth.lean`), `GGP/MultOne.lean`, `waldspurger2003_prop_IV_2_2_i`, and
`casselman_isFiniteLength_smoothInd`. Over `ℝ` and `ℂ`, the counterparts use `(𝔤, K)`-modules,
Wallach's irreducibility theorems (*Real reductive groups II*, Cor. 12.5.4 / Thm. 13.6.1), and
archimedean multiplicity one for `GSpin` (Emory–Kim–Maiti, arXiv:2409.09320 in the codimension-one
case; the general Bessel case `r > 0` requires its own reference or argument) in place of
`waldspurger2003_prop_IV_2_2_i` and `panYan_mult_le_one`.  The weak containment of `d.parInd D` in
the regular representation is available over every local field
(`GGPData.weaklyContainedIn_parInd_of_isCoeffLimit_one`) once two things are known: that the
trivial representation of the unipotent radical `U` is weakly contained in `λ_U`, and that `D.σ` is
weakly contained in the regular representation of the Levi quotient.  Both are proved here for `F`
non-archimedean (`GGPData.isCoeffLimit_one_whittU`,
`ParIndData.weaklyContainedIn_σ_of_isSquareIntegrable`); over `ℝ` and `ℂ` the second is
Harish-Chandra's theorem that square-integrable representations are tempered.
-/

noncomputable section

open Topology MeasureTheory Module
open scoped ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## Transport along an isometric embedding

Rank at most one and the bound on the multiplicity pass from `π'` to a representation `π` that
embeds isometrically in `π'`. -/

/-- Rank at most one passes to a representation that embeds isometrically. -/
theorem Lpi_mul_Lpi_of_isometry {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π π' : UnitaryRep ↥d.G} (S : π.H →ₗᵢ[ℂ] π'.H)
    (hS : ∀ g v, S (π.ρ g v) = π'.ρ g (S v))
    (hrank : ∀ a ∈ localSmoothVectors F π', ∀ b ∈ localSmoothVectors F π',
      ∀ c ∈ localSmoothVectors F π', ∀ e ∈ localSmoothVectors F π',
        d.Lpi χ ψ IW π' a b * d.Lpi χ ψ IW π' c e = d.Lpi χ ψ IW π' a e * d.Lpi χ ψ IW π' c b)
    {a b c e : π.H} (ha : a ∈ localSmoothVectors F π) (hb : b ∈ localSmoothVectors F π)
    (hc : c ∈ localSmoothVectors F π) (he : e ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b := by
  have hsm {v : π.H} (hv : v ∈ localSmoothVectors F π) : S v ∈ localSmoothVectors F π' := by
    rw [localSmoothVectors_of_isUltrametricDist] at hv ⊢
    exact map_mem_smoothVectors (A := S.toContinuousLinearMap) hS hv
  simp only [← d.Lpi_map (χ := χ) ψ IW S _ _ hS]
  exact hrank _ (hsm ha) _ (hsm hb) _ (hsm hc) _ (hsm he)

/-- `m(π) ≤ m(π')` if `π` embeds isometrically in `π'`. -/
theorem mult_le_mult_of_isometry (ψ : NontrivialAddChar F) {π π' : UnitaryRep ↥d.G}
    (S : π.H →ₗᵢ[ℂ] π'.H) (hS : ∀ g v, S (π.ρ g v) = π'.ρ g (S v)) :
    mult ψ d π ≤ mult ψ d π' := by
  let W : Submodule ℂ π'.H := S.toLinearMap.range
  have hW : IsClosed (W : Set π'.H) := S.isometry.isClosedEmbedding.isClosed_range
  have hWi : ∀ g, ∀ v ∈ W, π'.ρ g v ∈ W := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨π.ρ g v, hS g v⟩
  let eW : π.H ≃ₗᵢ[ℂ] (π'.subrep W hW hWi).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := S.toLinearMap.rangeRestrict
        norm_map' := fun v => S.norm_map v }
      (fun ⟨_, ⟨v, hv⟩⟩ => ⟨v, Subtype.ext hv⟩)
  have heW : ∀ g v, eW (π.ρ g v) = (π'.subrep W hW hWi).ρ g (eW v) := fun g v =>
    Subtype.ext (hS g v)
  simp only [mult_eq_multiplicity]
  rw [multiplicity_congr ⟨eW, heW⟩ d.H (d.xi ψ.toAddChar),
    π'.multiplicity_eq_add_subrep W hW hWi d.H (d.xi ψ.toAddChar)]
  exact le_self_add

/-! ## 1. The section `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` for square-integrable `σ` -/

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- Every unramified twist `i_P^G(σ_{iν})` of a square-integrable induction datum is admissible. -/
theorem isAdmissible_parInd_unramTwist {D : d.ParIndData} {L : d.ReducedLeviDatum}
    {hL : d.IsLevi D.FW D.FV L.M} (hsq : L.IsSquareIntegrable (D.leviRep hL)) (ν : L.aMDual) :
    IsAdmissible (d.parInd (D.unramTwist L hL ν)) :=
  isAdmissible_parInd_of_isSquareIntegrable (isSquareIntegrable_leviRep_unramTwist hsq ν)

/-- Matrix coefficients of smooth vectors of `π_ν` (`ν ∈ L.chiSlice`) lie in `𝒞^w`. -/
theorem matCoeff_unramTwist_mem {D : d.ParIndData} {L : d.ReducedLeviDatum}
    {hL : d.IsLevi D.FW D.FV L.M} {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice) :
    ∀ x ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
      ∀ y ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) x y ∈ d.WeakSchwartzChi χ IW :=
  fun _ hx _ hy => D.matCoeff_unramTwist_mem_weakSchwartzChi L hL IW
    (isAdmissible_σ_of_isSquareIntegrable hsq)
    (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq) hχ hν hx hy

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
    d.Lpi χ ψ IW (d.parInd D) a e * d.Lpi χ ψ IW (d.parInd D) c b :=
  Lpi_mul_Lpi_of_isometry ψ IW (π := d.parInd D) (π' := d.parInd (D.unramTwist L hL 0))
    (D.twistEquiv L hL 0).toLinearIsometry
    (fun g v => by
      rw [← D.compactRho_zero L hL g]
      exact D.twistEquiv_compactRho L hL 0 g v)
    (fun _ ha _ hb _ hc _ he => D.Lpi_mul_Lpi_of_isSquareIntegrable L hL hsq ψ IW hχ
      L.chiSlice.zero_mem ha hb hc he) ha hb hc he

end ParIndData

/-! ## 3. Multiplicity at most one from rank at most one and orthogonal summands -/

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
  simp only [← localSmoothVectors_of_isUltrametricDist (F := F)] at hrank ha hb hc he
  exact Lpi_mul_Lpi_of_isometry ψ IW W.subtypeₗᵢ (fun _ _ => rfl) hrank ha hb hc he

/-- **Core induction for `mult_le_one_and_eq_zero_of_Lpi_rank_le_one_of_isFiniteLength`**: if `π` is
admissible, every nonzero closed invariant subspace meets `π^K`, `𝓛_π` has rank `≤ 1` on
`smoothVectors π`, and every irreducible `τ` embedding isometrically and equivariantly into `π`
satisfies `m(τ) ≠ 0 → 𝓛_τ ≠ 0`, then `m(π) ≤ 1` and `𝓛_π = 0 → m(π) = 0`. -/
private theorem mult_le_one_and_eq_zero_of_Lpi_rank_le_one
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G)) :
    ∀ (N : ℕ) (π : UnitaryRep ↥d.G),
      IsAdmissible π →
      (∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) →
        W ≠ ⊥ → W ⊓ fixedSpace π K ≠ ⊥) →
      Module.finrank ℂ ↥(fixedSpace π K) = N →
      (∀ a ∈ smoothVectors π, ∀ b ∈ smoothVectors π,
        ∀ c ∈ smoothVectors π, ∀ e ∈ smoothVectors π,
          d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e =
          d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b) →
      (∀ (τ : UnitaryRep ↥d.G) (T : τ.H →ₗᵢ[ℂ] π.H),
        (∀ g v, T (τ.ρ g v) = π.ρ g (T v)) → τ.IsIrreducible → mult ψ d τ ≠ 0 →
        ∃ a ∈ smoothVectors τ, ∃ b ∈ smoothVectors τ, d.Lpi χ ψ IW τ a b ≠ 0) →
      mult ψ d π ≤ 1 ∧
      ((∀ a ∈ smoothVectors π, ∀ b ∈ smoothVectors π, d.Lpi χ ψ IW π a b = 0) →
        mult ψ d π = 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro π hadm hK hN hrank h921
    by_cases hnt : Nontrivial π.H
    · -- Step 1: split off an irreducible closed invariant subrepresentation `W` and its
      -- orthogonal complement `Wᗮ`, whose `K`-fixed dimension strictly drops.
      have : FiniteDimensional ℂ ↥(fixedSpace π K) := hadm K hKo hKc
      obtain ⟨W, hW, hWi, hirr, hne⟩ :=
        π.exists_isIrreducible_subrep K (hadm K hKo hKc) hK
      have hWo : IsClosed (Wᗮ : Set π.H) := Submodule.isClosed_orthogonal W
      have hWoi : ∀ g, ∀ v ∈ Wᗮ, π.ρ g v ∈ Wᗮ :=
        fun g _ hv => π.isUnitary.apply_mem_orthogonal hWi g hv
      let τ₁ := π.subrep W hW hWi
      let τ₂ := π.subrep Wᗮ hWo hWoi
      have hlt : Module.finrank ℂ ↥(fixedSpace τ₂ K) < N :=
        hN ▸ π.finrank_fixedSpace_subrepOrth_lt K W hWi hne
      -- Step 2: apply the induction hypothesis to `τ₂`, and multiplicity one / `h921` to `τ₁`.
      obtain ⟨hm₂_le, hm₂_zero⟩ := ih _ hlt τ₂ (π.isAdmissible_subrep hadm Wᗮ hWo hWoi)
        (π.inf_fixedSpace_ne_bot_subrep K hK Wᗮ hWo hWoi) rfl
        (d.subrep_Lpi_rank_le_one χ ψ IW π Wᗮ hWo hWoi hrank)
        (fun τ T hT => h921 τ (Wᗮ.subtypeₗᵢ.comp T) (fun g v => congrArg Subtype.val (hT g v)))
      have hm₁_le : mult ψ d τ₁ ≤ 1 := by
        rw [mult_eq_multiplicity]
        exact mult_le_one_of_isIrreducible d ψ τ₁ hirr
      have hm₁_zero : (∀ a ∈ smoothVectors τ₁, ∀ b ∈ smoothVectors τ₁,
          d.Lpi χ ψ IW τ₁ a b = 0) → mult ψ d τ₁ = 0 := fun h0 => by
        by_contra hne0
        obtain ⟨a, ha, b, hb, hab⟩ := h921 τ₁ W.subtypeₗᵢ (fun _ _ => rfl) hirr hne0
        exact hab (h0 a ha b hb)
      have hadd : mult ψ d π = mult ψ d τ₁ + mult ψ d τ₂ := by
        simp only [mult_eq_multiplicity]
        exact π.multiplicity_eq_add_subrep W hW hWi d.H (d.xi ψ.toAddChar)
      have hcoe₁ := fun {v : τ₁.H} (hv : v ∈ smoothVectors τ₁) =>
        map_mem_smoothVectors (A := W.subtypeₗᵢ.toContinuousLinearMap) (fun _ _ => rfl) hv
      have hcoe₂ := fun {v : τ₂.H} (hv : v ∈ smoothVectors τ₂) =>
        map_mem_smoothVectors (A := Wᗮ.subtypeₗᵢ.toContinuousLinearMap) (fun _ _ => rfl) hv
      -- Step 3: orthogonality dichotomy — rank `≤ 1` forces either `𝓛_{τ₁} = 0` or `𝓛_{τ₂} = 0`.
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
        have hmul := hrank a.val (hcoe₁ ha) b.val (hcoe₁ hb) c.val (hcoe₂ hc) e.val (hcoe₂ he)
        have hprod : d.Lpi χ ψ IW τ₁ a b * d.Lpi χ ψ IW τ₂ c e = 0 :=
          (congrArg₂ (· * ·) (d.Lpi_subrep_eq χ ψ IW π W hW hWi a b)
            (d.Lpi_subrep_eq χ ψ IW π Wᗮ hWo hWoi c e)).trans
            (hmul.trans (by rw [hae, zero_mul]))
        exact mul_ne_zero hab hce hprod
      -- Step 4: combine via `m(π) = m(τ₁) + m(τ₂)`.
      refine ⟨?_, fun h0 => ?_⟩
      · rw [hadd]
        rcases hdich with h1 | h2
        · rw [hm₁_zero h1, zero_add]; exact hm₂_le
        · rw [hm₂_zero h2, add_zero]; exact hm₁_le
      · rw [hadd,
          hm₁_zero (fun a ha b hb =>
            (d.Lpi_subrep_eq χ ψ IW π W hW hWi a b).trans (h0 a.val (hcoe₁ ha) b.val (hcoe₁ hb))),
          hm₂_zero (fun c hc e he =>
            (d.Lpi_subrep_eq χ ψ IW π Wᗮ hWo hWoi c e).trans
              (h0 c.val (hcoe₂ hc) e.val (hcoe₂ he))),
          add_zero]
    · -- Base case: `π.H` is trivial, so `m(π) = 0`.
      rw [not_nontrivial_iff_subsingleton] at hnt
      have hm0 : mult ψ d π = 0 := by
        rw [mult_eq_multiplicity]
        exact π.multiplicity_eq_zero_of_subsingleton d.H (d.xi ψ.toAddChar)
      exact ⟨hm0 ▸ zero_le, fun _ => hm0⟩

/-- **Multiplicity at most one, and zero if `𝓛_π = 0`, from rank at most one on smooth vectors**
(general admissible finite-length `π`): if `π` is admissible with finite-length smooth part, `𝓛_π`
has rank at most one on `localSmoothVectors F π`, and every irreducible `τ` embedding isometrically
and equivariantly into `π` satisfies `m(τ) ≠ 0 → 𝓛_τ ≠ 0` (`h921`), then `m(π) ≤ 1`, and
`m(π) = 0` if `𝓛_π = 0` (Beuzart-Plessis, Astérisque 418, proof of Cor. 7.6.1(i), pp. 183–184).

Admissibility of `π` follows from the finite length of its smooth part (`π` is then a finite
orthogonal sum of irreducible unitary representations, each admissible); that derivation is not
formalized here, and every use has the hypothesis at hand, so it is kept as a hypothesis.

For `F` non-archimedean, as `Lpi` is.  Over `ℝ` and `ℂ` the statement is the same, with finite
length of the underlying Harish-Chandra module. -/
theorem mult_le_one_and_eq_zero_of_Lpi_rank_le_one_of_isFiniteLength
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
    (hfin : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) (smoothRep π).asModule)
    (hrank : ∀ a ∈ localSmoothVectors F π, ∀ b ∈ localSmoothVectors F π,
      ∀ c ∈ localSmoothVectors F π, ∀ e ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e =
        d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    (h921 : ∀ (τ : UnitaryRep ↥d.G) (T : τ.H →ₗᵢ[ℂ] π.H),
      (∀ g v, T (τ.ρ g v) = π.ρ g (T v)) → τ.IsIrreducible → mult ψ d τ ≠ 0 →
      d.LpiNeZero χ ψ IW τ) :
    mult ψ d π ≤ 1 ∧ (¬ d.LpiNeZero χ ψ IW π → mult ψ d π = 0) := by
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
  have h921' : ∀ (τ : UnitaryRep ↥d.G) (T : τ.H →ₗᵢ[ℂ] π.H),
      (∀ g v, T (τ.ρ g v) = π.ρ g (T v)) → τ.IsIrreducible → mult ψ d τ ≠ 0 →
      ∃ a ∈ smoothVectors τ, ∃ b ∈ smoothVectors τ, d.Lpi χ ψ IW τ a b ≠ 0 := by
    simpa only [LpiNeZero, localSmoothVectors_of_isUltrametricDist] using h921
  have h := d.mult_le_one_and_eq_zero_of_Lpi_rank_le_one χ ψ IW hKo hKc
    (Module.finrank ℂ ↥(fixedSpace π K)) π hadm
    (π.inf_fixedSpace_ne_bot_of_smooth hvd K hK) rfl hrank' h921'
  refine ⟨h.1, fun h0 => h.2 fun a ha b hb => by_contra fun hab => h0 ⟨a, ?_, b, ?_, hab⟩⟩
  · rwa [localSmoothVectors_of_isUltrametricDist]
  · rwa [localSmoothVectors_of_isUltrametricDist]

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- **Multiplicity at most one for `d.parInd D` with square-integrable inducing representation**,
given `h921` (`m(τ) ≠ 0 → 𝓛_τ ≠ 0`) on irreducible unitary representations `τ` embedding
isometrically and equivariantly into `d.parInd D`. Admissibility, finite length
(`casselman_isFiniteLength_smoothInd`), and rank `≤ 1`
(`Lpi_mul_Lpi_parInd_of_isSquareIntegrable`) are all discharged automatically.

The tempered nonvanishing theorem (Thesis Thm 9.2.1, over `Temp(G, χ)`) supplies `h921`, because
`d.parInd D` is weakly contained in `leftRegular ↥d.G` and has central character `χ` (`hχ`), and
hence so does every such `τ`; see
`mult_parInd_le_one_of_isSquareIntegrable_of_isTempCC`. -/
theorem mult_parInd_le_one_of_isSquareIntegrable
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (h921 : ∀ (τ : UnitaryRep ↥d.G) (T : τ.H →ₗᵢ[ℂ] (d.parInd D).H),
      (∀ g v, T (τ.ρ g v) = (d.parInd D).ρ g (T v)) → τ.IsIrreducible → mult ψ d τ ≠ 0 →
      ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
        d.Lpi χ ψ IW τ a b ≠ 0) :
    mult ψ d (d.parInd D) ≤ 1 := by
  have hσ_adm : IsAdmissible D.σ := ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq
  have hσ_irr : D.σ.IsIrreducible := (D.isTempered_σ_of_isSquareIntegrable L hL hsq).1
  have hσ_sm := d.smoothRep_isIrreducible_isAdmissible_leviQuot hσ_irr
  have hfin : IsFiniteLength (MonoidAlgebra ℂ ↥d.G) (smoothRep (d.parInd D)).asModule :=
    d.isFiniteLength_smoothRep_parInd_of_smoothInd D hσ_adm
      (casselman_isFiniteLength_smoothInd D hσ_sm.1 hσ_sm.2)
  exact (d.mult_le_one_and_eq_zero_of_Lpi_rank_le_one_of_isFiniteLength χ ψ IW
    (ParIndData.isAdmissible_parInd_of_isSquareIntegrable hsq) hfin
    (fun _ ha _ hb _ hc _ he =>
      D.Lpi_mul_Lpi_parInd_of_isSquareIntegrable L hL hsq ψ IW hχ ha hb hc he)
    h921).1

/-- **Multiplicity at most one for `d.parInd D` with `h921` stated for all irreducible tempered
representations with central character `χ` (`IsTempCC d χ`)**.

Thesis Thm 9.2.1 supplies `h921` on `Temp(G, χ)`. It applies to the irreducible isometric
subrepresentations `τ` of `d.parInd D` because `d.parInd D` is weakly contained in
`leftRegular ↥d.G` (`GGPData.weaklyContainedIn_parInd`, applied to the square-integrable `D.σ`;
compare Beuzart-Plessis, *Astérisque* 418, §2.3 p. 44, and Waldspurger 2003, Lemme III.2.3, p. 266),
and weak containment passes to `τ` (`WeaklyContainedIn.of_isometry`), as does the central character
`χ` of `d.parInd D` (`hχ`).

`F` is non-archimedean here. In the statement, `ReducedLeviDatum`, `IsSquareIntegrable` and `Lpi`
are defined only in that case. In the proof, so are finite length
(`casselman_isFiniteLength_smoothInd`), irreducibility at regular twists
(`waldspurger2003_prop_IV_2_2_i`), multiplicity one for irreducible representations, and the two
inputs of the weak containment of `d.parInd D`:
* a square-integrable `D.σ` is weakly contained in the regular representation of the Levi quotient
  (`weaklyContainedIn_σ_of_isSquareIntegrable`); over `ℝ` and `ℂ` this is Harish-Chandra's theorem
  that square-integrable representations are tempered;
* the trivial representation of the unipotent radical `U` is weakly contained in `λ_U`
  (`GGPData.isCoeffLimit_one_whittU`); this is true over `ℝ` and `ℂ` as well, since `U` is
  nilpotent, hence amenable.

Given these two, `GGPData.weaklyContainedIn_parInd_of_isCoeffLimit_one` gives the weak containment
of `d.parInd D` over every local field. -/
theorem mult_parInd_le_one_of_isSquareIntegrable_of_isTempCC
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (h921 : ∀ τ : UnitaryRep ↥d.G, IsTempCC d χ τ → mult ψ d τ ≠ 0 →
      ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
        d.Lpi χ ψ IW τ a b ≠ 0) :
    mult ψ d (d.parInd D) ≤ 1 := by
  have hweak : WeaklyContainedIn (d.parInd D) (leftRegular ↥d.G) :=
    weaklyContainedIn_parInd D (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq)
  refine D.mult_parInd_le_one_of_isSquareIntegrable L hL hsq ψ IW hχ
    fun τ T hT hirr hm => h921 τ ?_ hm
  refine ⟨⟨hirr, hweak.of_isometry T hT⟩, fun a => ContinuousLinearMap.ext fun v => T.injective ?_⟩
  rw [hT, DFunLike.congr_fun (hχ a) (T v)]
  simp

end ParIndData

/-- **Monotonicity of multiplicity under an isometric intertwining embedding**: `mult ψ d π ≤ 1`
for any unitary representation `π` that embeds isometrically and equivariantly into a
square-integrably induced `d.parInd D`.

This is the form used for general tempered parabolic induction (Thesis Cor. 9.5.1(i);
Beuzart-Plessis Cor. 7.6.1(i), pp. 183–184): given a tempered inducing representation embedding in
a square-integrably induced Levi representation, `GGPData.parInd_directSummand_of_isometry_stages`
produces the isometric intertwiner `S` into `d.parInd D`. As in
`ParIndData.mult_parInd_le_one_of_isSquareIntegrable`, Thesis Thm 9.2.1 supplies `h921`, because
`d.parInd D` is weakly contained in `leftRegular ↥d.G` (`GGPData.weaklyContainedIn_parInd`) and has
central character `χ` (`hχ`), and both pass to `τ`. -/
theorem mult_le_one_of_isometry_squareIntegrable
    {L : d.ReducedLeviDatum} {D : d.ParIndData} (hL : d.IsLevi D.FW D.FV L.M)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {π : UnitaryRep ↥d.G} (S : π.H →ₗᵢ[ℂ] (d.parInd D).H)
    (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v))
    (h921 : ∀ (τ : UnitaryRep ↥d.G) (T : τ.H →ₗᵢ[ℂ] (d.parInd D).H),
      (∀ g v, T (τ.ρ g v) = (d.parInd D).ρ g (T v)) → τ.IsIrreducible → mult ψ d τ ≠ 0 →
      ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
        d.Lpi χ ψ IW τ a b ≠ 0) :
    mult ψ d π ≤ 1 := by
  have h1 := D.mult_parInd_le_one_of_isSquareIntegrable L hL hsq ψ IW hχ h921
  have h2 := mult_le_mult_of_isometry ψ S hS
  exact h2.trans h1

end GGPData

end GSpinGGP
