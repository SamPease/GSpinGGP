/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FixedTrace
import GSpinGGP.Foundations.Representations

/-!
# Linear forms on smooth vectors that are constant on an orbit

`GSpinGGP.exists_inner_eq_of_forall_rho`: if `π` is an admissible unitary representation and `K` a
compact open subgroup, a linear form on `π^∞` is given by the inner product with one vector of `π^K`
at every `v` on whose `K`-orbit it is constant.
-/

noncomputable section

open scoped InnerProductSpace

namespace GSpinGGP

/-- **A linear form on `π^∞`, `π` admissible, agrees with a fixed inner product at every `v` on
whose `K`-orbit it is constant**: both are unchanged when `v` is replaced by its average
`e_K v ∈ π^K`, and `π^K` is a finite-dimensional Hilbert space. -/
theorem exists_inner_eq_of_forall_rho {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (π : UnitaryRep G) (hπ : IsAdmissible π) {K : Subgroup G}
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (ℓ : ↥(smoothVectors π) →ₗ[ℂ] ℂ) :
    ∃ w ∈ fixedSpace π K, ∀ v : ↥(smoothVectors π),
      (∀ k ∈ K, ∀ u : ↥(smoothVectors π), (u : π.H) = π.ρ k v → ℓ u = ℓ v) →
        ℓ v = ⟪w, (v : π.H)⟫_ℂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have := hπ K hKo hKc
  have : (smoothRep π).IsSmooth :=
    inferInstanceAs π.toRepresentation.smoothVectors.toRepresentation.IsSmooth
  -- the vector representing `ℓ` on `π^K`
  let w := (InnerProductSpace.toDual ℂ ↥(fixedSpace π K)).symm
    (LinearMap.toContinuousLinearMap
      (ℓ ∘ₗ Submodule.inclusion (fixedSpace_le_smoothVectors π hKo)))
  have hw : ∀ u : ↥(fixedSpace π K), ⟪(w : π.H), (u : π.H)⟫_ℂ =
      ℓ (Submodule.inclusion (fixedSpace_le_smoothVectors π hKo) u) := fun u =>
    (Submodule.coe_inner _ w u).symm.trans InnerProductSpace.toDual_symm_apply
  refine ⟨w, w.2, fun v hv => ?_⟩
  let p : ↥(smoothVectors π) := (smoothRep π).fixedProj K v
  have hp : (p : π.H) ∈ fixedSpace π K := fun k hk =>
    congrArg Subtype.val (((smoothRep π).fixedProj K v).2 ⟨k, hk⟩)
  have h1 : ℓ p = ℓ v := Representation.map_smoothAverage_of_forall_apply_eq
    ((smoothRep π).comp K.subtype) _ ℓ fun k => hv k k.2 _ rfl
  have h2 := (smoothRep π).map_fixedProj K
    (f := (innerSL ℂ (w : π.H)).toLinearMap ∘ₗ (smoothVectors π).subtype) (fun k hk v => by
      have h : ⟪π.ρ k w, π.ρ k (v : π.H)⟫_ℂ = _ := π.isUnitary.inner_map_map k _ _
      rw [w.2 k hk] at h
      exact h) v
  rw [← h1]
  exact (hw ⟨p, hp⟩).symm.trans h2

end GSpinGGP
