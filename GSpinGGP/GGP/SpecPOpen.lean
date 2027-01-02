/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Descent
import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.Compact.SpecialOrthogonal
import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.SpecialOrthogonal
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# `GSpin(V)(F) → SO(V)(F)` is open

The projection `P : GSpin(V)(F) → SO(V)(F)` is a continuous surjection (Hilbert 90,
`range_specP_eq_SOGrp`) from a `σ`-compact group onto a locally compact group, hence open
(`isOpenMap_specP`).  Here `SO(V)(F)` has the topology of `GL(V)`.

If `V` is anisotropic, `SO(V)(F)` is compact, so `GSpin(V)(F)` is compact modulo scalars
(`exists_isCompact_mul_scalarGSpin`).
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

/-- `GSpin(V)` is compact modulo scalars for an anisotropic `V`.  Unified: every local
field. -/
theorem exists_isCompact_mul_scalarGSpin {Q : QuadraticForm F V} (hQ : IsNondeg Q)
    (ha : Q.Anisotropic) :
    ∃ C : Set ↥(GSpin Q), IsCompact C ∧ ∀ g, ∃ k ∈ C, ∃ t : Fˣ, g = k * scalarGSpin Q t := by
  have hc : IsCompact (SOGrp Q : Set (V ≃ₗ[F] V)) := by
    rw [SOGrp_eq_specialOrthogonalGroup]
    exact TauCeti.QuadraticMap.isCompact_specialOrthogonalGroup Q ha
  have : CompactSpace ↥(SOGrp Q) := isCompact_iff_compactSpace.1 hc
  have := GSpin.locallyCompactSpace Q
  obtain ⟨C, hC, h⟩ := (isOpenMap_specP hQ).exists_isCompact_subset_image isCompact_univ
    fun x _ => by
      obtain ⟨g, hg⟩ := (range_specP_eq_SOGrp hQ).ge x.2
      exact ⟨g, Subtype.ext hg⟩
  refine ⟨C, hC, fun g => ?_⟩
  obtain ⟨k, hk, hkg⟩ := h (Set.mem_univ ⟨specP Q g, (range_specP_eq_SOGrp hQ).le ⟨g, rfl⟩⟩)
  obtain ⟨c, hc⟩ := exists_eq_mul_scalarGSpin_of_specP_eq hQ (congrArg Subtype.val hkg).symm
  exact ⟨k, hk, c, hc⟩

end GSpinGGP
