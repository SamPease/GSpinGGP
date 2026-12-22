/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilMeasure

/-!
# Topology of a coset space

For a topological group `Γ` and `ι : S →* Γ`, the coset space `ι(S)\Γ` (`CosetSpace ι`, right
cosets `ι(S)γ`) is the orbit space of the left action of `ι(S)` on `Γ`. From Mathlib's results on
orbit spaces:

* it is locally compact if `Γ` is (`CosetSpace.instLocallyCompactSpace`), and second countable if
  `Γ` is (`CosetSpace.instSecondCountableTopology`), since the projection is an open quotient map;
* it is Hausdorff if `ι(S)` is closed (`CosetSpace.instT2Space`), since a closed subgroup acts
  properly by left translation.

It is compact exactly when some compact subset of `Γ` meets every coset
(`CosetSpace.compactSpace_of_forall_eq_mul`, and `CosetSpace.exists_isCompact_forall_eq_mul` for
locally compact `Γ`).  Any open quotient map `f : Γ → Y` whose fibres are the right cosets of
`ι(S)` induces a homeomorphism `ι(S)\Γ ≃ₜ Y` (`CosetSpace.homeomorphOfIsOpenQuotientMap`).

Consequently, when `Γ` is locally compact and second countable and `ι(S)` is closed, instance
search shows every Borel measure on `ι(S)\Γ` that is finite on compact sets to be outer regular
(the space is metrizable by Urysohn's theorem; Mathlib's
`WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite`).
-/

open MeasureTheory Topology

namespace GSpinGGP

namespace CosetSpace

variable {S Γ : Type*} [Group S] [Group Γ] [TopologicalSpace Γ] (ι : S →* Γ)

/-- The projection `Γ → ι(S)\Γ` is an open quotient map. -/
theorem isOpenQuotientMap_mk [ContinuousMul Γ] : IsOpenQuotientMap (mk ι) :=
  MulAction.isOpenQuotientMap_quotientMk (Γ := ι.range) (T := Γ)

/-- `ι(S)\Γ` is locally compact if `Γ` is. -/
instance instLocallyCompactSpace [ContinuousMul Γ] [LocallyCompactSpace Γ] :
    LocallyCompactSpace (CosetSpace ι) :=
  (isOpenQuotientMap_mk ι).locallyCompactSpace

/-- `ι(S)\Γ` is second countable if `Γ` is. -/
instance instSecondCountableTopology [ContinuousMul Γ] [SecondCountableTopology Γ] :
    SecondCountableTopology (CosetSpace ι) :=
  ContinuousConstSMul.secondCountableTopology (Γ := ι.range) (T := Γ)

/-- `ι(S)\Γ` is Hausdorff if `ι(S)` is closed: a closed subgroup acts properly on `Γ` by left
translation (`t2Space_quotient_mulAction_of_properSMul`). -/
instance instT2Space [IsTopologicalGroup Γ] [IsClosed (ι.range : Set Γ)] :
    T2Space (CosetSpace ι) :=
  t2Space_quotient_mulAction_of_properSMul (G := ι.range) (X := Γ)

/-- **`ι(S)\Γ` is compact if a compact set meets every coset.** -/
theorem compactSpace_of_forall_eq_mul {C : Set Γ} (hC : IsCompact C)
    (h : ∀ γ : Γ, ∃ s : S, ∃ c ∈ C, γ = ι s * c) : CompactSpace (CosetSpace ι) := by
  refine ⟨?_⟩
  have : (Set.univ : Set (CosetSpace ι)) = mk ι '' C := by
    refine (Set.eq_univ_of_forall fun q => ?_).symm
    induction q using CosetSpace.ind with
    | h γ =>
      obtain ⟨s, c, hc, rfl⟩ := h γ
      exact ⟨c, hc, (mk_eq_mk_iff ι _ _).2 ((rel_iff ι _ _).2 ⟨s, rfl⟩)⟩
  rw [this]
  exact hC.image (continuous_mk ι)

/-- **A compact set meeting every coset**, for `ι(S)\Γ` compact and `Γ` locally compact
(`exists_isCompact_image_superset` applied to the whole space). -/
theorem exists_isCompact_forall_eq_mul [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [CompactSpace (CosetSpace ι)] :
    ∃ C : Set Γ, IsCompact C ∧ ∀ γ : Γ, ∃ s : S, ∃ c ∈ C, γ = ι s * c := by
  obtain ⟨C, hC, hcov⟩ := exists_isCompact_image_superset ι isCompact_univ
  refine ⟨C, hC, fun γ => ?_⟩
  obtain ⟨c, hc, he⟩ := hcov (Set.mem_univ (mk ι γ))
  obtain ⟨s, hs⟩ := (rel_iff ι c γ).1 ((mk_eq_mk_iff ι c γ).1 he)
  exact ⟨s, c, hc, hs⟩

/-- An open quotient map `f : Γ → Y` whose fibres are the right cosets `ι(S)γ` induces a
homeomorphism `ι(S)\Γ ≃ₜ Y`, `mk γ ↦ f γ`. -/
noncomputable def homeomorphOfIsOpenQuotientMap {Y : Type*} [TopologicalSpace Y]
    {f : Γ → Y} (hf : IsOpenQuotientMap f)
    (hrel : ∀ a b, f a = f b ↔ QuotientGroup.rightRel ι.range a b) : CosetSpace ι ≃ₜ Y :=
  have hcont : Continuous (Quotient.lift f fun a b h => (hrel a b).2 h : CosetSpace ι → Y) :=
    continuous_of_comp_mk ι hf.continuous
  (IsHomeomorph.mk hcont
    (fun U hU => by
      have : (Quotient.lift f fun a b h => (hrel a b).2 h : CosetSpace ι → Y) '' U =
          f '' (mk ι ⁻¹' U) := by
        ext y; constructor
        · rintro ⟨q, hq, rfl⟩
          induction q using ind with | h γ => exact ⟨γ, hq, rfl⟩
        · rintro ⟨γ, hγ, rfl⟩; exact ⟨mk ι γ, hγ, rfl⟩
      rw [this]; exact hf.isOpenMap _ (hU.preimage (continuous_mk ι)))
    ⟨fun q₁ q₂ h => by
      induction q₁ using ind with | h a =>
      induction q₂ using ind with | h b =>
      exact (mk_eq_mk_iff ι a b).2 ((hrel a b).1 h),
     fun y => (hf.surjective y).imp' (mk ι) fun _ hγ => hγ⟩).homeomorph _

@[simp] theorem homeomorphOfIsOpenQuotientMap_mk {Y : Type*} [TopologicalSpace Y]
    {f : Γ → Y} (hf : IsOpenQuotientMap f)
    (hrel : ∀ a b, f a = f b ↔ QuotientGroup.rightRel ι.range a b) (γ : Γ) :
    homeomorphOfIsOpenQuotientMap ι hf hrel (mk ι γ) = f γ := rfl

end CosetSpace

end GSpinGGP
