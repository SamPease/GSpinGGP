/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# The modular character of a closed normal subgroup

`TopologicalGroup.IsSES.modularCharacter_map`: for a short exact sequence `1 → A → B → C → 1` of
locally compact groups, the modular character of `B` restricts to that of `A`.

`MeasureTheory.Measure.modularCharacter_continuousMulEquiv`: an isomorphism of topological groups
carries one modular character to the other.
-/

open MeasureTheory Measure

noncomputable section

namespace TopologicalGroup.IsSES

/-- **The modular character restricts to a closed normal subgroup** (Bourbaki, *Intégration*,
Ch. VII, §2, n° 7): for a short exact sequence `1 → A →^φ B →^ψ C → 1` of locally compact
topological groups with `B` Hausdorff, `Δ_B(φ a) = Δ_A(a)`. -/
theorem modularCharacter_map {A B C : Type*} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B]
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ) (a : A) :
    Measure.modularCharacter (φ a) = Measure.modularCharacter a := by
  borelize A
  have : T2Space A := H.isClosedEmbedding.isEmbedding.t2Space
  let α : A ≃ₜ* A := TauCeti.ContinuousAut.conj a
  have hα : ∀ x, α x = a * x * a⁻¹ := fun _ => rfl
  have h1 := H.modularCharacter_eq_mul_mulEquivHaarChar (φ a) α fun x => by
    rw [hα, map_mul, map_mul, map_inv]
  -- the same formula for `1 → A → A → 1 → 1`
  have H' : TopologicalGroup.IsSES (MonoidHom.id A) (1 : A →* Unit) :=
    { isClosedEmbedding := .id
      isOpenQuotientMap := ⟨fun _ => ⟨1, rfl⟩, continuous_const, fun _ _ => isOpen_discrete _⟩
      mulExact := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩ }
  have h2 := H'.modularCharacter_eq_mul_mulEquivHaarChar a α hα
  have h3 : ψ (φ a) = 1 := (H.mulExact _).2 ⟨a, rfl⟩
  rw [h1, h2, h3, map_one, MonoidHom.one_apply]
  exact congrArg (· * _) (map_one _).symm

end TopologicalGroup.IsSES

/-- **The modular character is invariant under isomorphisms of topological groups**: the case
`C = 1` of `TopologicalGroup.IsSES.modularCharacter_map`. -/
theorem MeasureTheory.Measure.modularCharacter_continuousMulEquiv {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [T2Space B] (e : A ≃ₜ* B) (a : A) :
    modularCharacter (e a) = modularCharacter a :=
  TopologicalGroup.IsSES.modularCharacter_map (φ := e.toMulEquiv.toMonoidHom)
    (ψ := (1 : B →* Unit))
    { isClosedEmbedding := e.toHomeomorph.isClosedEmbedding
      isOpenQuotientMap := ⟨fun _ => ⟨1, rfl⟩, continuous_const, fun _ _ => isOpen_discrete _⟩
      mulExact := fun x => ⟨fun _ => e.surjective x, fun _ => rfl⟩ } a
