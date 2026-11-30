/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Spectral
import GSpinGGP.Foundations.RegularRestriction

/-!
# The regular representation of the Levi quotient restricted to `G̃(F)`

* `GGPData.exists_compactOpenSubgroup_subset_leviQuot`: `M = P/U` has arbitrarily small compact
  open subgroups (van Dantzig for `P(F)` and the open quotient map).
* `GGPData.IsLeviEmbedding.weaklyContainedIn_leftRegular_of_isProperMap`: for a Levi embedding
  `ι : G̃(F) → M` that is a proper map, `λ_M ∘ ι ≺ λ_{G̃}`
  (`weaklyContainedIn_comap_leftRegular`).
* `exists_leviFactor_of_cartier_of_isProperMap`: `exists_leviFactor` from Cartier's Corollary 2.3
  for `σ` on `M` and the properness of `ι`.
-/

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

namespace GGPData

/-- **van Dantzig for `M = P/U`**: every neighbourhood of `1` in the Levi quotient contains a
compact open subgroup (the image of one of `P(F)` under the open quotient map). -/
theorem exists_compactOpenSubgroup_subset_leviQuot (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) :
    ∀ U ∈ 𝓝 (1 : d.LeviQuot FW FV), ∃ K : Subgroup (d.LeviQuot FW FV),
      IsOpen (K : Set (d.LeviQuot FW FV)) ∧ IsCompact (K : Set (d.LeviQuot FW FV)) ∧
      (K : Set (d.LeviQuot FW FV)) ⊆ U := by
  intro U hU
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  set N := (d.whittU FW FV).subgroupOf (d.whittB FW FV)
  have hmk : Continuous (QuotientGroup.mk' N) := continuous_quotient_mk'
  have hpre : (QuotientGroup.mk' N) ⁻¹' U ∈ 𝓝 (1 : ↥(d.whittB FW FV)) :=
    hmk.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hU)
  obtain ⟨KP, hKPo, hKPc, hKPU⟩ := exists_compactOpenSubgroup_subset _ hpre
  refine ⟨KP.map (QuotientGroup.mk' N), ?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ hKPo
  · rw [Subgroup.coe_map]
    exact hKPc.image hmk
  · rintro _ ⟨k, hk, rfl⟩
    exact hKPU hk

/-- **Restriction of `λ_M` to `G̃(F)`** along a proper Levi embedding: `λ_M ∘ ι ≺ λ_{G̃}`. -/
theorem IsLeviEmbedding.weaklyContainedIn_leftRegular_of_isProperMap {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV}
    (hι : d.IsLeviEmbedding FW FV d' ι) (hp : IsProperMap ι) :
    WeaklyContainedIn ((leftRegular (d.LeviQuot FW FV)).comap ι (IsLeviEmbedding.continuous d hι))
      (leftRegular ↥d'.G) :=
  weaklyContainedIn_comap_leftRegular (d.exists_compactOpenSubgroup_subset_leviQuot FW FV) ι hp

end GGPData

/-- **`exists_leviFactor` from Cartier's Corollary 2.3 for `σ` on `M` and the properness of the
Levi embedding** (`exists_leviFactor_of_cartier_of_reg` with
`IsLeviEmbedding.weaklyContainedIn_leftRegular_of_isProperMap`). -/
theorem exists_leviFactor_of_cartier_of_isProperMap {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot D.FW D.FV}
    (hι : d.IsLeviEmbedding D.FW D.FV d' ι)
    (hcart : Dense (smoothVectors D.σ : Set D.σ.H) ∧ (smoothRep D.σ).IsAdmissible)
    (hp : IsProperMap ι) :
    ∃ σ' : UnitaryRep ↥d'.G, IsTempered σ' ∧
      ∃ T : σ'.H →ₗᵢ[ℂ] D.σ.H, ∀ g v, T (σ'.ρ g v) = D.σ.ρ (ι g) (T v) :=
  exists_leviFactor_of_cartier_of_reg d hD hι hcart
    (hι.weaklyContainedIn_leftRegular_of_isProperMap d hp)

end GSpinGGP
