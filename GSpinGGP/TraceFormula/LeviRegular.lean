/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Spectral
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.GGP.LeviEmbeddingTopology

/-!
# The regular representation of the Levi quotient restricted to `G̃(F)`

* `GGPData.IsLeviEmbedding.weaklyContainedIn_leftRegular`: for a Levi embedding
  `ι : G̃(F) → M`, `λ_M ∘ ι ≺ λ_{G̃}` (`weaklyContainedIn_comap_leftRegular`, with `ι` proper by
  `IsLeviEmbedding.isProperMap` and van Dantzig for `M`,
  `GGPData.exists_compactOpenSubgroup_subset_leviQuot`).
* `exists_leviFactor_of_cartier`: `exists_leviFactor` from Cartier's Corollary 2.3 for `σ` on `M`
  alone.
-/

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

namespace GGPData

/-- **Restriction of `λ_M` to `G̃(F)`**: for a Levi embedding `ι`, `λ_M ∘ ι ≺ λ_{G̃}` (the input
`hreg` of `exists_leviFactor_of_cartier_of_reg`). -/
theorem IsLeviEmbedding.weaklyContainedIn_leftRegular {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV}
    (hι : d.IsLeviEmbedding FW FV d' ι) :
    WeaklyContainedIn ((leftRegular (d.LeviQuot FW FV)).comap ι (IsLeviEmbedding.continuous d hι))
      (leftRegular ↥d'.G) :=
  weaklyContainedIn_comap_leftRegular (d.exists_compactOpenSubgroup_subset_leviQuot FW FV) ι
    (hι.isProperMap d)

end GGPData

/-- **`exists_leviFactor` from Cartier's Corollary 2.3 for `σ` on `M`** (P. Cartier,
*Representations of p-adic groups: a survey*, PSPUM 33 Part 1 (1979), §2.7, Cor. 2.3, p. 133:
the smooth vectors of `σ` are dense and `σ^∞` is admissible); the other two inputs of
`exists_leviFactor_of_commute_mul` are proved (`IsLeviEmbedding.exists_commute_mul`,
`IsLeviEmbedding.weaklyContainedIn_leftRegular`). -/
theorem exists_leviFactor_of_cartier {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot D.FW D.FV}
    (hι : d.IsLeviEmbedding D.FW D.FV d' ι)
    (hcart : Dense (smoothVectors D.σ : Set D.σ.H) ∧ (smoothRep D.σ).IsAdmissible) :
    ∃ σ' : UnitaryRep ↥d'.G, IsTempered σ' ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] D.σ.H, ∀ g v, T (σ'.ρ g v) = D.σ.ρ (ι g) (T v) :=
  exists_leviFactor_of_cartier_of_reg d hD hι hcart (hι.weaklyContainedIn_leftRegular d)

end GSpinGGP
