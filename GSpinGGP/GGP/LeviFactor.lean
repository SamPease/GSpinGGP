/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.TemperedSubfactor
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.GGP.LeviStructure
import GSpinGGP.Literature.SmoothRepresentationsLevi

/-!
# The `G̃`-factor of an irreducible tempered representation of a Levi subgroup

For `i_P^G(σ)` properly induced with `σ` irreducible tempered on `M = P/U`, and a Levi embedding
`ι : G̃(F) → M`, `exists_leviFactor` gives an irreducible tempered representation `σ̃` of `G̃(F)`
inside `σ ∘ ι` (Thesis §9.3, (9.3.4)–(9.3.6)).  Every factor of `σ` is weakly contained in
`L²(G̃(F))` (`GGPData.IsLeviFactor.weaklyContainedIn`).

Scope: `F` `p`-adic.  For `F = ℝ` the same statement is the factorization of `σ` along
`M = GL-part × G̃` for real reductive groups; it is not formalized here.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F)

/-- **The `G̃`-factor of an irreducible tempered representation of the Levi** (Thesis §9.3
(9.3.4)–(9.3.6): `σ = σ^{GL} ⊠ σ̃`, with `σ̃` tempered).  Let `i_P^G(σ)` be properly induced with
`σ` irreducible tempered on `M = P/U`, and let `ι : G̃(F) → M` be a Levi embedding.  Then some
irreducible tempered `σ̃` of `G̃(F)` embeds isometrically and equivariantly into `σ ∘ ι`.

Proved by `exists_tempered_subfactor_of_commute_mul` (`Foundations/TemperedSubfactor.lean`), from
`M(F) = C · ι(G̃(F))` (`GGPData.IsLeviEmbedding.exists_commute_mul`), properness of `ι`
(`GGPData.IsLeviEmbedding.isProperMap`), van Dantzig on `G̃(F)` and `M(F)`
(`exists_compactOpenSubgroup_subset`, `GGPData.exists_compactOpenSubgroup_subset_leviQuot`), and
Cartier's Corollary 2.3 for `M` (`cartier_admissible_leviQuot`). -/
theorem exists_leviFactor {η : CentralCharOn d} {D : d.ParIndData} (hD : d.IsTempIndData η D)
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot D.FW D.FV}
    (hι : d.IsLeviEmbedding D.FW D.FV d' ι) :
    ∃ σ' : UnitaryRep ↥d'.G, IsTempered σ' ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] D.σ.H, ∀ g v, T (σ'.ρ g v) = D.σ.ρ (ι g) (T v) := by
  have : T2Space (d.LeviQuot D.FW D.FV) := d.t2Space_leviQuot D.FW D.FV
  have := totallyDisconnectedSpace_subgroup F d'.ambient d'.G
  have := subgroup_secondCountableTopology F d'.ambient d'.G
  have := subgroup_secondCountableTopology F d.ambient d.G
  obtain ⟨σ', hσ', -, h⟩ := exists_tempered_subfactor_of_commute_mul
    exists_compactOpenSubgroup_subset
    (d.exists_compactOpenSubgroup_subset_leviQuot D.FW D.FV) (hι.isProperMap d)
    (GGPData.IsLeviEmbedding.exists_commute_mul d hι) hD.tempered
    (cartier_admissible_leviQuot d D.FW D.FV D.σ hD.tempered.1)
  exact ⟨σ', hσ', h⟩

/-- A tempered induction datum has a factor `σ'`, for some datum `d'` and some Levi embedding.
Scope: `F` `p`-adic, as in `exists_leviFactor`. -/
theorem exists_leviEmbedding_factor {χ : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData χ D) :
    ∃ (d' : GGPData F) (ι : ↥d'.G →* d.LeviQuot D.FW D.FV) (σ' : UnitaryRep ↥d'.G),
      d.IsLeviEmbedding D.FW D.FV d' ι ∧ IsTempered σ' ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] D.σ.H, ∀ g v, T (σ'.ρ g v) = D.σ.ρ (ι g) (T v) := by
  obtain ⟨d', hd'⟩ := d.exists_leviSpec D.FW D.FV
  obtain ⟨ι, hι⟩ := d.exists_isLeviEmbedding D.FW D.FV hd'
  obtain ⟨σ', hσ', h⟩ := exists_leviFactor d hD hι
  exact ⟨d', ι, σ', hι, hσ', h⟩

variable {d} in
/-- **The `G̃`-factor of a representation weakly contained in `L²(M)` is weakly contained in
`L²(G̃(F))`**: a Levi embedding is proper.  Scope: `F` `p`-adic; over `ℝ` and `ℂ` the statement is
the same. -/
theorem GGPData.IsLeviFactor.weaklyContainedIn {d' : GGPData F} {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {σ : UnitaryRep (d.LeviQuot FW FV)} {σ' : UnitaryRep ↥d'.G}
    (hf : d.IsLeviFactor FW FV d' σ σ') (hσ : WeaklyContainedIn σ (leftRegular _)) :
    WeaklyContainedIn σ' (leftRegular ↥d'.G) := by
  obtain ⟨ι, hι, T, hT⟩ := hf
  have : T2Space (d.LeviQuot FW FV) := d.t2Space_leviQuot FW FV
  exact (hσ.comap_leftRegular ι (hι.isProperMap d)).of_isometry T hT

end GSpinGGP
