/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Schur's lemma for irreducible unitary representations

For a strongly continuous unitary representation `π` whose only closed `π(G)`-stable subspaces
are `0` and `H`, every bounded operator commuting with `π(G)` is a scalar (Dixmier, *Les
C\*-algèbres et leurs représentations*, 13.1.4 (i) ⇒ (ii); the same for involutive algebras is
2.3.1).

This is Tau Ceti's Schur lemma for continuous representations on Hilbert spaces
(`ContRepresentation.IsTopologicallyIrreducible.exists_eq_smul_one`), restated for `UnitaryRep`.

## Main results

* `dixmier_commutant_scalar`: Schur's lemma for irreducible unitary representations.
* `schur_central`: the centre acts by scalars.
-/

namespace GSpinGGP

/-- **Schur's lemma for unitary representations** (Dixmier, *Les C\*-algèbres et leurs
représentations*, Gauthier-Villars 1964, 13.1.4, p. 250, (i) ⇒ (ii); the same for involutive
algebras is 2.3.1): for a continuous unitary representation `π` of a topological group `G` whose
only closed `π(G)`-stable subspaces are `0` and `H`, the commutant of `π(G)` in `L(H)` consists of
the scalars. Continuity of `π` is not used. -/
theorem dixmier_commutant_scalar {G : Type*} [Group G] [TopologicalSpace G] (π : UnitaryRep G)
    (hπ : π.IsIrreducible) (T : π.H →L[ℂ] π.H) (hT : ∀ g, T * π.ρ g = π.ρ g * T) :
    ∃ c : ℂ, T = c • (1 : π.H →L[ℂ] π.H) :=
  have : Nontrivial π.H := hπ.1
  ((ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant
    π.toContRepresentation).2 hπ).exists_eq_smul_one π.isUnitary fun g => (hT g).symm

/-- **The centre acts by scalars** in an irreducible unitary representation (used for the central
character of tempered representations, Thesis §3.1.2): `π(z)` commutes with `π(G)` for `z` central,
so it is a scalar by `dixmier_commutant_scalar`. -/
theorem schur_central {G : Type*} [Group G] [TopologicalSpace G] (π : UnitaryRep G)
    (hπ : π.IsIrreducible) :
    ∃ χ : ↥(Subgroup.center G) → ℂ, HasCentralChar π (Subgroup.center G) χ := by
  choose χ hχ using fun z : ↥(Subgroup.center G) =>
    dixmier_commutant_scalar π hπ (π.ρ z) fun g => by
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 z.property g).symm]
  exact ⟨χ, hχ⟩

end GSpinGGP
