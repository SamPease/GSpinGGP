/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.VanDantzig
import TauCeti.RepresentationTheory.Smooth.Admissible

/-!
# Admissibility over a field, written out

`isAdmissible_iff`: a representation over a field is admissible iff it is smooth and `V^K` is
finite-dimensional for every compact open subgroup `K`. This is the definition of Cartier,
*Representations of p-adic groups: a survey*, PSPUM 33 Part 1 (1979), §1.5, Definition 1.2, p. 119,
and of Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, AMS ULS 16
(1999), preface, p. ix.

`not_isAdmissible_trivial_finsupp`: the finiteness condition is not automatic. For a group with a
compact open subgroup the trivial action on `ℂ^(ℕ)` is smooth and not admissible; in particular
this holds for the group `G(F)` of a GGP triple over a non-archimedean `F`.
-/

namespace GSpinGGP.Sanity

/-- Over a field `k`, `ρ` is admissible iff it is smooth and `dim_k V^K < ∞` for every compact open
subgroup `K`. -/
theorem isAdmissible_iff {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} :
    ρ.IsAdmissible ↔ ρ.IsSmooth ∧ ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
      FiniteDimensional k ↥(Representation.invariants (ρ.comp K.subtype)) :=
  Representation.isAdmissible_iff.trans <| and_congr_right fun _ =>
    ⟨fun h K hKo hKc => h ⟨K, hKo⟩ hKc, fun h U hUc => h U U.isOpen hUc⟩

/-- The trivial action on `ℂ^(ℕ)` of a group with a compact open subgroup is smooth but not
admissible. -/
theorem not_isAdmissible_trivial_finsupp {G : Type*} [Group G] [TopologicalSpace G]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) :
    (Representation.trivial ℂ G (ℕ →₀ ℂ)).IsSmooth ∧
      ¬(Representation.trivial ℂ G (ℕ →₀ ℂ)).IsAdmissible := by
  refine ⟨inferInstance, fun h => ?_⟩
  have := (Representation.isAdmissible_iff_finite_of_isTrivial hG).1 h
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
  exact not_finite ℕ

/-- The trivial action of `G(F)` on `ℂ^(ℕ)` is smooth but not admissible, for `F`
non-archimedean. -/
theorem not_isAdmissible_trivial_finsupp_G {F : Type} [NontriviallyNormedField F] [LocalField F]
    [IsUltrametricDist F] (d : GGPData F) :
    (Representation.trivial ℂ ↥d.G (ℕ →₀ ℂ)).IsSmooth ∧
      ¬(Representation.trivial ℂ ↥d.G (ℕ →₀ ℂ)).IsAdmissible := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
  obtain ⟨K, hKo, hKc, -⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _ Filter.univ_mem
  exact not_isAdmissible_trivial_finsupp ⟨⟨K, hKo⟩, hKc⟩

end GSpinGGP.Sanity
