/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OuterTensorRep
import GSpinGGP.GGP.Levi

/-!
# Outer tensor products and isomorphisms of topological groups

* `IsOuterTensor.comapCME`: transport of `σ ∘ j = μ ⊠ π` along an isomorphism `L' ≃ L`.
* `IsOuterTensor.weaklyContainedIn_of_isHomeomorph`: `σ ≺ λ_L` if `σ ∘ j = μ ⊠ π` for an isomorphism
  `j : A × C → L` of topological groups, `μ ≺ λ_A` and `π ≺ λ_C`.

The first holds for all topological groups, the second for locally compact Hausdorff groups with `A`
and `C` second countable.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

universe u

/-- Transport of an outer tensor product along an isomorphism `e : L' ≃ L` of topological groups:
if `σ ∘ j = μ ⊠ π`, then `(σ ∘ e) ∘ (e⁻¹ ∘ j) = μ ⊠ π`. -/
theorem IsOuterTensor.comapCME {A C L L' : Type u} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] [Group L] [TopologicalSpace L] [Group L'] [TopologicalSpace L']
    {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C} {σ : UnitaryRep L}
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} (hB : IsOuterTensor j μ π σ B) (e : L' ≃ₜ* L) :
    IsOuterTensor (σ := σ.comapCME e) (e.symm.toMulEquiv.toMonoidHom.comp j) μ π B :=
  ⟨hB.inner_map, hB.dense, fun a c w v => by
    change σ.ρ (e (e.symm (j (a, c)))) _ = _
    rw [e.apply_symm_apply]
    exact hB.map_rho a c w v⟩

/-- **`μ ⊠ π` is tempered if `μ` and `π` are**, for an outer tensor product along an isomorphism
`j : A × C → L` of topological groups. -/
theorem IsOuterTensor.weaklyContainedIn_of_isHomeomorph {A C L : Type u}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C]
    [SecondCountableTopology C] [T2Space C] [MeasurableSpace C] [BorelSpace C]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    [T2Space L] [MeasurableSpace L] [BorelSpace L]
    {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C} {σ : UnitaryRep L}
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} (hB : IsOuterTensor j μ π σ B) (hj : IsHomeomorph j)
    (hμ : WeaklyContainedIn μ (leftRegular A)) (hπ : WeaklyContainedIn π (leftRegular C)) :
    WeaklyContainedIn σ (leftRegular L) := by
  have := (hj.homeomorph j).symm.secondCountableTopology
  let e : A × C ≃ₜ* L :=
    { MulEquiv.ofBijective j hj.bijective with
      continuous_toFun := hj.continuous
      continuous_invFun := (hj.homeomorph j).symm.continuous }
  have he : e.symm.toMulEquiv.toMonoidHom.comp j = MonoidHom.id (A × C) :=
    MonoidHom.ext fun x => e.symm_apply_apply x
  have h := hB.comapCME e
  rw [he] at h
  exact (weaklyContainedIn_comapCME_iff e σ).1 (h.weaklyContainedIn hμ hπ)

end GSpinGGP
