/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TemperedInduction
import GSpinGGP.TraceFormula.InducedRankOne

/-!
# Rank at most one and multiplicity at most one for induction from tempered representations

Let `Q` be a parabolic subgroup of `G = GSpin(W) × GSpin(V)` and `σ` an irreducible tempered
representation of `M_Q(F)`, `M_Q = Q/U_Q`.  For `π = i_Q^G(σ)` the form `𝓛_π` has rank at most one,
and `m(π) ≤ 1` if `m(τ) ≠ 0` implies `𝓛_τ ≠ 0` for the `τ ∈ Temp(G, χ)` (Thesis Cor. 9.5.1(i);
Beuzart-Plessis, Astérisque 418, Cor. 7.6.1(i), pp. 183–184).  Both hold for the representations
`i_P^G(ω)` with `ω` square-integrable (`TraceFormula/InducedRankOne.lean`; for the rank this is part
of Thesis Lemma 9.2.3(ii) and of Beuzart-Plessis, Lemma 7.2.2(ii), p. 164, which are for irreducible
`π` and for these `i_P^G(ω)`).  They pass to subrepresentations, and `π` is one of some `i_P^G(ω)`
(`ParIndData.exists_isometry_parInd_of_isTempered`).

* `GGPData.ParIndData.Lpi_mul_Lpi_parInd_of_isTempered`: rank at most one.
* `GGPData.ParIndData.mult_parInd_le_one_of_isTempered`: multiplicity at most one.
* `GGPData.IsTempIndData.hasCentralChar_parInd`: the hypothesis on the central character holds for
  the data of Thesis Cor. 9.5.1(i).

`Q = G` is allowed, and so is `i_Q^G(σ) = 0`, where both statements are trivial.

**Three cases.**  The statements are for `F` non-archimedean, as `ReducedLeviDatum`, `Lpi` and the
results for square-integrable `ω` are; the deduction from them is the same over every local field,
with the counterparts over `ℝ` named in `GGP/TemperedInduction.lean` and
`TraceFormula/InducedRankOne.lean`.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ParIndData

variable (D : d.ParIndData)

/-- **Rank at most one for `i_Q^G(σ)`, `σ` irreducible tempered** (Thesis Lemma 9.2.3(ii) and
Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(ii), p. 164, are for `π` irreducible or induced from a
square-integrable representation; `i_Q^G(σ)` is a subrepresentation of one of the latter). -/
theorem Lpi_mul_Lpi_parInd_of_isTempered (hσ : IsTempered D.σ)
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {a b c e : (d.parInd D).H}
    (ha : a ∈ localSmoothVectors F (d.parInd D)) (hb : b ∈ localSmoothVectors F (d.parInd D))
    (hc : c ∈ localSmoothVectors F (d.parInd D)) (he : e ∈ localSmoothVectors F (d.parInd D)) :
    d.Lpi χ ψ IW (d.parInd D) a b * d.Lpi χ ψ IW (d.parInd D) c e =
    d.Lpi χ ψ IW (d.parInd D) a e * d.Lpi χ ψ IW (d.parInd D) c b := by
  cases subsingleton_or_nontrivial (d.parInd D).H with
  | inl h => rw [Subsingleton.elim b e]
  | inr h =>
    obtain ⟨L, D', hL, -, -, hsq, S, hS⟩ := D.exists_isometry_parInd_of_isTempered hσ
    have hχ' := ParIndData.hasCentralChar_parInd_of_isometry
      (D'.isTempered_σ_of_isSquareIntegrable L hL hsq).1 hχ S hS
    exact Lpi_mul_Lpi_of_isometry ψ IW (π := d.parInd D) (π' := d.parInd D') S hS
      (fun _ ha _ hb _ hc _ he =>
        D'.Lpi_mul_Lpi_parInd_of_isSquareIntegrable L hL hsq ψ IW hχ' ha hb hc he) ha hb hc he

/-- **Multiplicity at most one for `i_Q^G(σ)`, `σ` irreducible tempered**, given the implication
`m(τ) ≠ 0 → 𝓛_τ ≠ 0` of Thesis Thm 9.2.1 on `Temp(G, χ)`. -/
theorem mult_parInd_le_one_of_isTempered (hσ : IsTempered D.σ)
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (h921 : ∀ τ : UnitaryRep ↥d.G, IsTempCC d χ τ → mult ψ d τ ≠ 0 →
      ∃ a ∈ localSmoothVectors F τ, ∃ b ∈ localSmoothVectors F τ,
        d.Lpi χ ψ IW τ a b ≠ 0) :
    mult ψ d (d.parInd D) ≤ 1 := by
  cases subsingleton_or_nontrivial (d.parInd D).H with
  | inl h =>
    rw [mult_eq_multiplicity, (d.parInd D).multiplicity_eq_zero_of_subsingleton d.H]
    exact zero_le
  | inr h =>
    obtain ⟨L, D', hL, -, -, hsq, S, hS⟩ := D.exists_isometry_parInd_of_isTempered hσ
    have hχ' := ParIndData.hasCentralChar_parInd_of_isometry
      (D'.isTempered_σ_of_isSquareIntegrable L hL hsq).1 hχ S hS
    have h1 := D'.mult_parInd_le_one_of_isSquareIntegrable_of_isTempCC L hL hsq ψ IW hχ' h921
    have h2 := mult_le_mult_of_isometry ψ S hS
    exact h2.trans h1

end ParIndData

/-- **The data of Thesis Cor. 9.5.1(i) satisfy the hypotheses**: `i_Q^G(σ)` has central character
`χ` for `IsTempIndData χ D`. -/
theorem IsTempIndData.hasCentralChar_parInd {χ : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData χ D) :
    HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)) :=
  ParIndData.hasCentralChar_parInd_of_sigma (χ := fun a => ((χ.toHom a : Circle) : ℂ))
    fun a => hD.centralChar a

end GSpinGGP.GGPData
