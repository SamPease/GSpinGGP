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
An invariant continuous function on `Γ` gives a continuous function on `ι(S)\Γ`, with compact
support if its support is contained in `ι(S) C`, `C` compact (`CosetSpace.continuous_comp_out`,
`CosetSpace.hasCompactSupport_comp_out`).  `isClosed_map_mk'` is the closedness of the image in
`Γ/N` of a closed subgroup containing `N`.  `exists_isCompact_of_locally_conj` is a criterion for
`Z_Γ(x)\Γ → Γ`, `g ↦ g⁻¹ x g`, to be proper.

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

/-- A continuous left `ι(S)`-invariant function on `Γ`, read on representatives, is continuous on
`ι(S)\Γ`. -/
theorem continuous_comp_out {β : Type*} [TopologicalSpace β] {Φ : Γ → β}
    (hΦ : Continuous Φ) (hinv : ∀ s x, Φ (ι s * x) = Φ x) : Continuous fun q => Φ (out ι q) :=
  continuous_of_comp_mk ι (hΦ.congr fun x => (apply_out_mk ι hinv x).symm)

/-- A function on `Γ` supported in `ι(S) C`, `C` compact, read on representatives, has compact
support on `ι(S)\Γ`. -/
theorem hasCompactSupport_comp_out [IsTopologicalGroup Γ] [IsClosed (ι.range : Set Γ)]
    {β : Type*} [Zero β] {Φ : Γ → β} {C : Set Γ} (hC : IsCompact C)
    (hs : ∀ x, Φ x ≠ 0 → ∃ s, ∃ c ∈ C, x = ι s * c) : HasCompactSupport fun q => Φ (out ι q) := by
  refine HasCompactSupport.intro (hC.image (continuous_mk ι)) fun q hq => ?_
  by_contra h0
  obtain ⟨s, c, hc, e⟩ := hs _ h0
  exact hq ⟨c, hc, by rw [← mk_out ι q, mk_eq_mk_iff, rel_iff]; exact ⟨s, e⟩⟩

end CosetSpace

/-- The image in `Γ/N` of a closed subgroup that contains `N` is closed. -/
theorem isClosed_map_mk' {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {N S : Subgroup Γ} [N.Normal]
    (h : N ≤ S) (hS : IsClosed (S : Set Γ)) :
    IsClosed (S.map (QuotientGroup.mk' N) : Set (Γ ⧸ N)) := by
  rw [← (QuotientGroup.isQuotientMap_mk (N := N)).isClosed_preimage]
  exact (congrArg (fun T : Subgroup Γ => IsClosed (T : Set Γ))
    (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N).trans_le h))).mpr hS

/-- **A criterion for properness of an orbit map** `Z_Γ(x)\Γ → Γ`, `g ↦ g⁻¹ x g`.  Suppose that for
every `y₀` in the compact set `C` there is a compact `N ⊆ Γ` such that every conjugate of `x` near
`y₀` is `h y₀ h⁻¹` with `h ∈ N`.  Then the `g` with `g⁻¹ x g ∈ C` lie in `Z_Γ(x) C'` for a compact
`C'`. -/
theorem exists_isCompact_of_locally_conj {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {x : Γ} {C : Set Γ} (hC : IsCompact C)
    (hloc : ∀ y₀ ∈ C, ∃ N : Set Γ, IsCompact N ∧
      ∀ᶠ y in 𝓝 y₀, ∀ g, y = g⁻¹ * x * g → ∃ h ∈ N, y = h * y₀ * h⁻¹) :
    ∃ C' : Set Γ, IsCompact C' ∧
      ∀ g, g⁻¹ * x * g ∈ C → ∃ c ∈ Subgroup.centralizer {x}, ∃ c' ∈ C', g = c * c' := by
  refine hC.induction_on (p := fun S => ∃ C' : Set Γ, IsCompact C' ∧
    ∀ g, g⁻¹ * x * g ∈ S → ∃ c ∈ Subgroup.centralizer {x}, ∃ c' ∈ C', g = c * c')
    ⟨∅, isCompact_empty, fun _ h => h.elim⟩
    (fun _ _ hst ⟨C', h, h'⟩ => ⟨C', h, fun g hg => h' g (hst hg)⟩) ?_ fun y₀ hy₀ => ?_
  · rintro S T ⟨C₁, h₁, h₁'⟩ ⟨C₂, h₂, h₂'⟩
    refine ⟨C₁ ∪ C₂, h₁.union h₂, fun g hg => ?_⟩
    rcases hg with hg | hg
    · obtain ⟨c, hc, c', hc', e⟩ := h₁' g hg; exact ⟨c, hc, c', .inl hc', e⟩
    · obtain ⟨c, hc, c', hc', e⟩ := h₂' g hg; exact ⟨c, hc, c', .inr hc', e⟩
  obtain ⟨N, hN, hev⟩ := hloc y₀ hy₀
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hev, ?_⟩
  by_cases hk : ∃ k, y₀ = k⁻¹ * x * k
  · -- `y₀ = k⁻¹ x k`: take `C' = k N⁻¹`
    obtain ⟨k, hk⟩ := hk
    refine ⟨(fun h => k * h⁻¹) '' N, hN.image (by fun_prop), fun g hg => ?_⟩
    obtain ⟨h, hh, e⟩ := hg g rfl
    refine ⟨g * (k * h⁻¹)⁻¹, Subgroup.mem_centralizer_singleton_iff.2 ?_, _, ⟨h, hh, rfl⟩,
      by group⟩
    have e' : x * g = g * (h * (k⁻¹ * x * k) * h⁻¹) := by rw [← hk, ← e]; group
    calc g * (k * h⁻¹)⁻¹ * x = g * (h * (k⁻¹ * x * k) * h⁻¹) * (h * k⁻¹) := by group
      _ = x * (g * (k * h⁻¹)⁻¹) := by rw [← e']; group
  · -- `y₀` is not a conjugate of `x`: there is no such `g`
    refine ⟨∅, isCompact_empty, fun g hg => (hk ?_).elim⟩
    obtain ⟨h, -, e⟩ := hg g rfl
    exact ⟨g * h, by
      calc y₀ = h⁻¹ * (h * y₀ * h⁻¹) * h := by group
        _ = (g * h)⁻¹ * x * (g * h) := by rw [← e]; group⟩

end GSpinGGP
