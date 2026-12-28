/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Homomorphisms with a continuous section are open quotient maps

Let `f : P → A` be a homomorphism of locally compact Hausdorff groups with closed kernel and a
continuous homomorphic section, `A` σ-compact.  Then `f` is continuous, open and surjective
(`isOpenQuotientMap_of_section`): the section induces a continuous bijective homomorphism
`A → P / ker f`, open by the open mapping theorem for σ-compact groups.  So the projection of a
closed semidirect product `P = N ⋊ A` onto `A` is an open quotient map, and its continuity is a
conclusion.
-/

open Topology

namespace GSpinGGP

/-- **A homomorphism with closed kernel and a continuous homomorphic section is an open quotient
map**, for locally compact Hausdorff groups with σ-compact target.  Continuity of `f` is not
assumed. -/
theorem isOpenQuotientMap_of_section {P A : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [LocallyCompactSpace P] [T2Space P]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [SigmaCompactSpace A] (f : P →* A) (s : A →* P) (hs : Continuous s)
    (hfs : ∀ a, f (s a) = a) (hker : IsClosed (f.ker : Set P)) : IsOpenQuotientMap f := by
  have : T2Space (P ⧸ f.ker) := inferInstance
  let σ : A →* P ⧸ f.ker := (QuotientGroup.mk' f.ker).comp s
  have hσ : Continuous σ := QuotientGroup.continuous_mk.comp hs
  have hmk : ∀ p, σ (f p) = QuotientGroup.mk p := fun p =>
    QuotientGroup.eq.2 (by rw [MonoidHom.mem_ker, map_mul, map_inv, hfs, inv_mul_cancel])
  have hinj : Function.Injective σ := fun a b h => by
    have h' := QuotientGroup.eq.1 h
    rwa [MonoidHom.mem_ker, map_mul, map_inv, hfs, hfs, inv_mul_eq_one] at h'
  have hsurj : Function.Surjective σ := fun q => by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨f p, hmk p⟩
  let e : A ≃ₜ P ⧸ f.ker := (Equiv.ofBijective σ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hσ
    (σ.isOpenMap_of_sigmaCompact hsurj hσ)
  have hf : (f : P → A) = e.symm ∘ (QuotientGroup.mk : P → P ⧸ f.ker) :=
    funext fun p => (e.symm_apply_eq.2 (hmk p).symm).symm
  rw [hf]
  exact e.symm.isOpenQuotientMap.comp QuotientGroup.isOpenQuotientMap_mk

end GSpinGGP
