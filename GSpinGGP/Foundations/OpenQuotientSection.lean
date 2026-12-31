/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Homomorphisms with a continuous section are open quotient maps

Let `f : P → A` be a homomorphism of topological groups with closed kernel and a continuous
homomorphic section, `P / ker f` locally compact and `A` σ-compact.  Then `f` is continuous, open
and surjective (`isOpenQuotientMap_of_section`): the section induces a continuous bijective
homomorphism `A → P / ker f`, open by the open mapping theorem for σ-compact groups.  So the
projection of a closed semidirect product `P = N ⋊ A` onto `A` is an open quotient map, and its
continuity is a conclusion.

Two open quotient homomorphisms with the same kernel have isomorphic targets
(`exists_continuousMulEquiv_of_isOpenQuotientMap`).
-/

open Topology

namespace GSpinGGP

/-- **A homomorphism with closed kernel and a continuous homomorphic section is an open quotient
map**, for topological groups `P`, `A` with `P ⧸ ker f` locally compact and `A` σ-compact.
Continuity of `f` is not assumed. -/
theorem isOpenQuotientMap_of_section {P A : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SigmaCompactSpace A] (f : P →* A) [LocallyCompactSpace (P ⧸ f.ker)] (s : A →* P)
    (hs : Continuous s) (hfs : ∀ a, f (s a) = a) (hker : IsClosed (f.ker : Set P)) :
    IsOpenQuotientMap f := by
  let σ : A →* P ⧸ f.ker := (QuotientGroup.mk' f.ker).comp s
  have hσ : Continuous σ := QuotientGroup.continuous_mk.comp hs
  let E := QuotientGroup.quotientKerEquivOfRightInverse f s hfs
  have hE : ∀ a, σ a = E.symm a := fun _ => rfl
  have hsurj : Function.Surjective σ := fun q => ⟨E q, by rw [hE, E.symm_apply_apply]⟩
  let e : P ⧸ f.ker ≃ₜ A := (E.symm.toEquiv.toHomeomorphOfContinuousOpen hσ
    (σ.isOpenMap_of_sigmaCompact hsurj hσ)).symm
  exact e.isOpenQuotientMap.comp QuotientGroup.isOpenQuotientMap_mk

/-- Two open quotient homomorphisms with the same kernel have isomorphic targets.
(Stated for arbitrary topological groups.) -/
theorem exists_continuousMulEquiv_of_isOpenQuotientMap {A B C : Type*} [Group A] [Group B]
    [Group C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] {f : A →* B}
    {g : A →* C} (hf : IsOpenQuotientMap f) (hg : IsOpenQuotientMap g)
    (h : ∀ a, f a = 1 ↔ g a = 1) : ∃ e : B ≃ₜ* C, ∀ a, e (f a) = g a := by
  have hker : f.ker = g.ker := Subgroup.ext h
  let e : B ≃* C := (QuotientGroup.quotientKerEquivOfSurjective f hf.surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg.surjective))
  have he : ∀ a, e (f a) = g a := fun a => by
    have : (QuotientGroup.quotientKerEquivOfSurjective f hf.surjective).symm (f a) =
        QuotientGroup.mk a := (MulEquiv.symm_apply_eq _).2 rfl
    simp only [e, MulEquiv.trans_apply, this]
    rfl
  have he' : ∀ a, e.symm (g a) = f a := fun a => (MulEquiv.symm_apply_eq _).2 (he a).symm
  exact ⟨{ e with
    continuous_toFun := hf.continuous_comp_iff.1 (hg.continuous.congr fun a => (he a).symm)
    continuous_invFun := hg.continuous_comp_iff.1 (hf.continuous.congr fun a => (he' a).symm) },
    he⟩

/-- Topological group isomorphism between equal subgroups `H₁ = H₂`, built on
`MulEquiv.subgroupCongr`. -/
def subgroupEquivOfEqCME {G : Type*} [Group G] [TopologicalSpace G]
    {H₁ H₂ : Subgroup G} (h : H₁ = H₂) : ↥H₁ ≃ₜ* ↥H₂ where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- The image `(P ∩ Q) / U` of a closed subgroup `P ≤ Q` under an open quotient homomorphism
`π : Q → M` with kernel `U ≤ P` is closed in `M`. -/
theorem isClosed_map_of_ker_le {G M : Type*} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] {P Q U : Subgroup G} (hPc : IsClosed (P : Set G))
    (hUP : U ≤ P) {π : ↥Q →* M} (hπ : IsOpenQuotientMap π)
    (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    IsClosed (((P.subgroupOf Q).map π : Subgroup M) : Set M) := by
  rw [← hπ.isQuotientMap.isClosed_preimage]
  have hpre : π ⁻¹' (((P.subgroupOf Q).map π : Subgroup M) : Set M) =
      (P.subgroupOf Q : Set ↥Q) := by
    ext q
    simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨p, hp, hpq⟩
      have h1 : π (p⁻¹ * q) = 1 := by rw [map_mul, map_inv, hpq, inv_mul_cancel]
      have hu : ((p⁻¹ * q : ↥Q) : G) ∈ U := (hker _).1 h1
      have : (q : G) = (p : G) * ((p⁻¹ * q : ↥Q) : G) := by simp
      rw [this]
      exact P.mul_mem hp (hUP hu)
    · intro hq; exact ⟨q, hq, rfl⟩
  rw [hpre]
  exact hPc.preimage continuous_subtypeVal

/-- Restriction of an open quotient homomorphism `π : Q → M` to `P → P/U` is an open quotient map
when `ker π = U ≤ P`. -/
theorem isOpenQuotientMap_restrict_of_ker_le {G M : Type*} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] {P Q U : Subgroup G} (hPQ : P ≤ Q) (hUP : U ≤ P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    let πP : ↥P →* ↥((P.subgroupOf Q).map π) :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun p =>
        ⟨⟨p, hPQ p.property⟩, p.property, rfl⟩
    IsOpenQuotientMap πP := by
  intro πP
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, Subtype.ext rfl⟩
  · exact (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  · intro V hV
    rw [isOpen_induced_iff] at hV ⊢
    obtain ⟨W, hW, rfl⟩ := hV
    refine ⟨π '' (Subtype.val ⁻¹' W : Set ↥Q),
      hπ.isOpenMap _ (hW.preimage continuous_subtypeVal), ?_⟩
    ext ⟨m, q₀, hq₀, hm⟩
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨q, hqW, hqm⟩
      have h1 : π (q₀⁻¹ * q) = 1 := by rw [map_mul, map_inv, hqm, hm, inv_mul_cancel]
      have hu : ((q₀⁻¹ * q : ↥Q) : G) ∈ U := (hker _).1 h1
      have hqP : (q : G) ∈ P := by
        have : (q : G) = (q₀ : G) * ((q₀⁻¹ * q : ↥Q) : G) := by simp
        rw [this]; exact P.mul_mem hq₀ (hUP hu)
      exact ⟨⟨q, hqP⟩, hqW, Subtype.ext hqm⟩
    · rintro ⟨p, hpW, hpm⟩
      exact ⟨⟨p, hPQ p.property⟩, hpW, congrArg Subtype.val hpm⟩

end GSpinGGP
