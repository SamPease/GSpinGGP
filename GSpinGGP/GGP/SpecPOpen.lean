/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Descent
import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.SpecialOrthogonal

/-!
# `GSpin(V)(F) → SO(V)(F)` is open

The projection `P : GSpin(V)(F) → SO(V)(F)` is a continuous surjection (Hilbert 90,
`range_specP_eq_SOGrp`) from a `σ`-compact group onto a locally compact group, hence open
(`isOpenMap_specP`).  Here `SO(V)(F)` has the topology of `GL(V)`.
-/

open Topology

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] {V : Type*} [AddCommGroup V]
  [Module F V] [Module.Finite F V]

/-- `P : GSpin(V)(F) → SO(V)(F)` is an open map. -/
theorem isOpenMap_specP {Q : QuadraticForm F V} (hQ : IsNondeg Q) :
    IsOpenMap ((specP Q).codRestrict (SOGrp Q) fun g =>
      (range_specP_eq_SOGrp hQ).le ⟨g, rfl⟩) := by
  let _ : TopologicalSpace V := moduleTopology F V
  have : IsModuleTopology F V := ⟨rfl⟩
  have hcl : IsClosed (SOGrp Q : Set (V ≃ₗ[F] V)) := by
    rw [SOGrp_eq_specialOrthogonalGroup]
    exact TauCeti.QuadraticMap.isClosed_specialOrthogonalGroup Q
  have : LocallyCompactSpace ↥(SOGrp Q) := hcl.locallyCompactSpace
  have : SigmaCompactSpace (GSpin Q) :=
    subgroup_sigmaCompactSpace_of_isClosed F (CliffordAlgebra Q) (GSpin Q) (isClosed_GSpin Q)
  refine MonoidHom.isOpenMap_of_sigmaCompact _ ?_ ?_
  · rintro ⟨g, hg⟩
    obtain ⟨x, rfl⟩ := (range_specP_eq_SOGrp hQ).ge hg
    exact ⟨x, rfl⟩
  · refine continuous_induced_rng.2 (TauCeti.continuous_linearEquiv_iff.2 ⟨?_, ?_⟩)
    · exact continuous_specP_toEnd continuous_id
    · exact (continuous_specP_toEnd (Q := Q) continuous_inv).congr fun g => by
        rw [map_inv]; rfl

end GSpinGGP
