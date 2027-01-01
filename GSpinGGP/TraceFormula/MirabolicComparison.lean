/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OuterTensorRep
import GSpinGGP.GGP.GLLiftLevi
import GSpinGGP.TraceFormula.CodimOneInduction

/-!
# The comparison for the mirabolic triple, as a statement

The outer tensor product `μ ⊠ π` is described by `IsOuterTensor`
(`GSpinGGP/Foundations/OuterTensorRep.lean`).

* `GGPData.IsMirabolicLeviMap`: the identification of `GL(Z') × GSpin(W̃) × GSpin(Ṽ)` with the Levi
  quotient of the stabilizer of `Z'` in `GSpin(Ṽ) × GSpin(V₁)`.
* `GGPData.LpiNeZero`: `𝓛_π ≠ 0`.
* `GGPData.MirabolicComparison F`: for this parabolic subgroup `Q̄`, `μ` irreducible tempered on
  `GL(Z')` and `π` tempered, if `H Q̄` is open, `𝓛_{i(μ ⊠ π)} ≠ 0 ⇔ 𝓛_π ≠ 0`.
  This is the first step of the proof of Thesis Prop. 9.3.7 (Beuzart-Plessis, Astérisque 418,
  Prop. 7.4.1, pp. 172–180, first case): codimension one and `(a, b) = (0, 1)`, for the pair
  `(Ṽ, V₁)`.
  It is a statement here; the proof is
  `GGPData.mirabolicComparison` in `GSpinGGP/TraceFormula/MirabolicInduction.lean`.

The first is for every local field.  The last two are stated for non-archimedean `F`, as `Lpi` is;
over `ℝ` and `ℂ` the statement is the same, with the smooth vectors of the Lie group.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

open scoped ComplexConjugate InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F]

/-- **The identification `GL(Z') × G̃ → P/U`** for the parabolic subgroup of `GSpin(Ṽ) × GSpin(V₁)`
stabilizing `Z'`: the class of `(g_Ṽ, (A, g_W̃))`, with the factors of `G̃ = GSpin(W̃) × GSpin(Ṽ)`
exchanged.  Unified: every local field. -/
def IsMirabolicLeviMap [LocalField F] {d : GGPData F} {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV}
    (j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot FW FV) : Prop :=
  ∀ A g, ∃ p : ↥(d.auxData.whittB FW FV),
    (p : ↥d.auxData.G) = d.auxData.pair (GSpin.map d.auxIso.toIsometry d.nondeg_QV (d.snd g),
      glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux (A, d.fst g)) ∧
    j (A, g) = QuotientGroup.mk p

section PAdic

variable [PAdicField F]

/-- `𝓛_π ≠ 0` on the smooth vectors of `π`. -/
def LpiNeZero (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (π : UnitaryRep ↥d.G) : Prop :=
  ∃ e ∈ localSmoothVectors F π, ∃ e' ∈ localSmoothVectors F π, d.Lpi χ ψ IW π e e' ≠ 0

/-- `A_G(F)` acts through `D.σ` by `χ`. -/
def ParIndData.AGActsBy {d : GGPData F} (D : d.ParIndData) (χ : CentralCharOn d) : Prop :=
  ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
    (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1

/-- **The comparison for the mirabolic triple** `(W̃, Ṽ) ⊂ (Ṽ, V₁)`, as a statement; it is
proved as `GGPData.mirabolicComparison`.  For the stabilizer `Q̄` of `Z'` in
`GSpin(Ṽ) × GSpin(V₁)`: the Levi quotient is `GL(Z') × G̃(F)`, and for `μ` irreducible tempered on
`GL(Z')` and `π` tempered, if `H Q̄` is open and `μ ⊠ π` is tempered, `𝓛_{i(μ ⊠ π)} ≠ 0` if and only
if `𝓛_π ≠ 0`.  `π` may be reducible.

Both conditions hold for this `Q̄`: `GGPData.lpiNeZero_parInd_iff_of_isOuterTensor`.  The first is
Beuzart-Plessis, Astérisque 418, p. 174. -/
structure MirabolicComparison (F : Type) [NontriviallyNormedField F] [PAdicField F] : Prop where
  exists_leviMap (d : GGPData F) (FW : IsotropicFlag d.auxData.QW)
    (FV : IsotropicFlag d.auxData.QV) (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    ∃ j : (GL (Fin (d.r + 1)) F × ↥d.G) ≃ₜ* d.auxData.LeviQuot FW FV,
      IsMirabolicLeviMap (j.toMulEquiv.toMonoidHom)
  lpiNeZero_iff : ∀ (d : GGPData F) (D : d.auxData.ParIndData), D.FW.top = ⊥ → D.FV.len ≤ 1 →
    D.FV.top = Submodule.span F (Set.range d.auxE) →
    IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (D.P : Set ↥d.auxData.G)) →
    WeaklyContainedIn D.σ (leftRegular (d.auxData.LeviQuot D.FW D.FV)) →
    ∀ χ₁ : CentralCharOn d.auxData, D.AGActsBy χ₁ →
    ∀ [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
      (μ : UnitaryRep (GL (Fin (d.r + 1)) F)), IsTempered μ →
    ∀ (χ : CentralCharOn d) (π : UnitaryRep ↥d.G), d.IsTemperedChi χ π →
    ∀ j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot D.FW D.FV, IsMirabolicLeviMap j →
    ∀ B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H, IsOuterTensor j μ π D.σ B →
    ∀ (ψ : NontrivialAddChar F) (IW₁ : d.auxData.IwasawaDatum) (IW : d.IwasawaDatum),
      d.auxData.LpiNeZero χ₁ ψ IW₁ (d.auxData.parInd D) ↔ d.LpiNeZero χ ψ IW π

end PAdic

end GGPData

end GSpinGGP
