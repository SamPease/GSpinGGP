/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.RepresentationTheory.Intertwining
import GSpinGGP.Literature.GSpin
import GSpinGGP.GGP.UnitaryCharacters

/-!
# Multiplicity at most one for irreducible admissible and tempered unitary representations

* `mult_le_one_of_isIrreducible_smoothRep`: `m(π) ≤ 1` for every unitary representation `π` of
  `G(F) = GSpin(W) × GSpin(V)` whose smooth part `π^∞` is irreducible and admissible, from Flath's
  tensor decomposition (`flath_tensor_decomposition`) and Pan Yan's Theorem 1.1
  (`panYan_mult_le_one`).
* `mult_le_one_of_isIrreducible`: `m(π) ≤ 1` for every irreducible unitary representation `π` of
  `G(F)`, combining Cartier's Corollary 2.3 (`smoothRep_isIrreducible_isAdmissible`) with
  `mult_le_one_of_isIrreducible_smoothRep`.
* `emoryTakeda_mult_le_one`: `m(π) ≤ 1` for every irreducible tempered unitary representation `π`
  of `G(F)` (Thesis Thm 5.5.1), as a corollary of `mult_le_one_of_isIrreducible`.

All three theorems bind `[PAdicField F]` (inherited from `flath_tensor_decomposition`,
`panYan_mult_le_one`, and `cartier_smoothVectors_dense_admissible`), with `F : Type*`.
-/

open MeasureTheory Topology

noncomputable section


namespace GSpinGGP

open HarishChandra

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]


/-- **Multiplicity at most one for any unitary representation with irreducible admissible smooth
part**: `m(π) = dim Hom_{H(F)}(π^∞, ξ) ≤ 1`, from Flath's tensor decomposition and Pan Yan's
Theorem 1.1 (`panYan_mult_le_one`). Non-archimedean (`[PAdicField F]` from `panYan_mult_le_one`
and `flath_tensor_decomposition`). -/
theorem mult_le_one_of_isIrreducible_smoothRep (d : GGPData F) (ψ : NontrivialAddChar F)
    (π : UnitaryRep ↥d.G) :
    haveI := subgroup_isTopologicalGroup F d.ambient d.G
    haveI := subgroup_t2Space F d.ambient d.G
    haveI := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
    (smoothRep π).IsIrreducible → (smoothRep π).IsAdmissible →
      multiplicity π d.H (d.xi ψ.toAddChar) ≤ 1 := by
  intro hirr hadm
  have hirr' : Representation.IsIrreducible ((smoothRep π).comp d.pair) :=
    (d.pair.isIrreducible_comp_surjective_iff d.surjective_pair _).2 hirr
  have hadm' : Representation.IsAdmissible ((smoothRep π).comp d.pair) :=
    (Representation.isAdmissible_comp_continuousMulEquiv_iff d.pairEquiv).2 hadm
  have := subgroup_isTopologicalGroup F (CliffordAlgebra d.QW) (GSpin d.QW)
  have := subgroup_isTopologicalGroup F (CliffordAlgebra d.QV) (GSpin d.QV)
  have := subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QW)
  have := subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QV)
  have := totallyDisconnectedSpace_subgroup F (CliffordAlgebra d.QW) (GSpin d.QW)
  have := totallyDisconnectedSpace_subgroup F (CliffordAlgebra d.QV) (GSpin d.QV)
  obtain ⟨V₁, V₂, _, _, _, _, ρ₀, ρ, h₀, h₀', h₁, h₁', ⟨e⟩⟩ :=
    flath_tensor_decomposition _ hirr' hadm'
  rw [← multiplicity_smoothRep]
  have hcomp : (smoothRep π) = ((smoothRep π).comp d.pair).comp (d.fst.prod d.snd) := by
    rw [MonoidHom.comp_assoc, d.pair_comp_prod, MonoidHom.comp_id]
  rw [hcomp, Representation.formMultiplicity_eq_of_equiv (e.res (d.fst.prod d.snd))]
  exact panYan_mult_le_one d ψ ρ₀ ρ h₀ h₀' h₁ h₁'

/-- **Multiplicity at most one for any irreducible unitary representation of `G(F)`**:
`m(π) ≤ 1`, combining Cartier's Corollary 2.3 (`smoothRep_isIrreducible_isAdmissible`) with
`mult_le_one_of_isIrreducible_smoothRep`. Non-archimedean (`[PAdicField F]` from
`cartier_smoothVectors_dense_admissible`, `flath_tensor_decomposition`, and `panYan_mult_le_one`).
-/
theorem mult_le_one_of_isIrreducible (d : GGPData F) (ψ : NontrivialAddChar F)
    (π : UnitaryRep ↥d.G) :
    haveI := subgroup_isTopologicalGroup F d.ambient d.G
    haveI := subgroup_t2Space F d.ambient d.G
    haveI := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
    π.IsIrreducible → multiplicity π d.H (d.xi ψ.toAddChar) ≤ 1 := by
  intro hπ
  obtain ⟨hirr, hadm⟩ := smoothRep_isIrreducible_isAdmissible d hπ
  exact mult_le_one_of_isIrreducible_smoothRep d ψ π hirr hadm

/-- **Multiplicity at most one** (Thesis Thm. 5.5.1). For every GGP datum `d`, nontrivial additive
character `ψ`, and irreducible tempered unitary representation `π` of `G(F)`,
`m(π) = dim Hom_{H(F)}(π^∞, ξ) ≤ 1`. From Pan Yan's Theorem 1.1 (`panYan_mult_le_one`), with
Cartier's Corollary 2.3 and Flath's Theorem 1 (see the module docstring). -/
theorem emoryTakeda_mult_le_one (d : GGPData F) (ψ : NontrivialAddChar F) (π : UnitaryRep ↥d.G) :
    haveI := subgroup_isTopologicalGroup F d.ambient d.G
    haveI := subgroup_t2Space F d.ambient d.G
    haveI := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
    IsTempered π → multiplicity π d.H (d.xi ψ.toAddChar) ≤ 1 :=
  fun hπ => mult_le_one_of_isIrreducible d ψ π hπ.1

end GSpinGGP
