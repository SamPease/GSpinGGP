/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceTopology
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Measurability on a coset space

For a locally compact, Hausdorff, second countable group `Γ` and `ι : S →* Γ` with closed image,
the projection `mk : Γ → ι(S)\Γ` is a measurable surjection from a standard Borel space onto a
countably separated one. By Souslin's theorem (Mathlib's `measurable_comp_iff_of_surjective`), a map
`g` out of `ι(S)\Γ` is then measurable as soon as `g ∘ mk` is.

The main consequence is `CosetSpace.measurable_comp_out`: if `G : Γ → β` is measurable and left
`ι(S)`-invariant, then `q ↦ G (out q)` is measurable, although the section `out` of `mk` is chosen
by `Quotient.out` and need not be measurable itself.

## Main statements

* `CosetSpace.measurable_iff_comp_mk`;
* `CosetSpace.measurable_comp_out`, `CosetSpace.stronglyMeasurable_comp_out`;
* `Topology.IsClosedEmbedding.prodMk_of_continuous`: `x ↦ (f x, g x)` is a closed embedding when `f`
  is continuous into a Hausdorff space and `g` is a closed embedding;
* `isClosedEmbedding_prod_subtype`: the graph `{(ρ s, s)}` of a continuous homomorphism
  `ρ : S → A` on a closed subgroup `S ≤ B` is closed in `A × B`, and `ρ.prod S.subtype` is a closed
  embedding.
-/

open MeasureTheory Topology

namespace GSpinGGP

namespace CosetSpace

variable {S Γ : Type*} [Group S] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
  [MeasurableSpace Γ] [BorelSpace Γ] (ι : S →* Γ) [IsClosed (ι.range : Set Γ)]

/-- **A map out of `ι(S)\Γ` is measurable iff its composite with `mk` is** (Souslin). -/
theorem measurable_iff_comp_mk {β : Type*} [MeasurableSpace β] {g : CosetSpace ι → β} :
    Measurable g ↔ Measurable (g ∘ mk ι) := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace Γ
  exact (Measurable.measurable_comp_iff_of_surjective (measurable_mk ι)
    fun q => ⟨out ι q, mk_out ι q⟩).symm

/-- **Invariant functions at the representatives are measurable**: if `G` is measurable and
`G (ι s * x) = G x`, then `q ↦ G (out q)` is measurable on `ι(S)\Γ`. -/
theorem measurable_comp_out {β : Type*} [MeasurableSpace β] {G : Γ → β} (hG : Measurable G)
    (hinv : ∀ s x, G (ι s * x) = G x) : Measurable fun q => G (out ι q) := by
  refine (measurable_iff_comp_mk ι).2 ?_
  convert hG using 1
  funext x
  obtain ⟨s, hs⟩ := exists_out_mk ι x
  simp only [Function.comp_apply]
  conv_rhs => rw [hs, hinv]

/-- The strongly measurable form of `measurable_comp_out` (any pseudo-metrizable codomain). -/
theorem stronglyMeasurable_comp_out {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {G : Γ → E} (hG : StronglyMeasurable G)
    (hinv : ∀ s x, G (ι s * x) = G x) : StronglyMeasurable fun q => G (out ι q) := by
  borelize E
  exact stronglyMeasurable_iff_measurable_separable.2
    ⟨measurable_comp_out ι hG.measurable hinv,
      hG.isSeparable_range.mono (Set.range_comp_subset_range (out ι) G)⟩

end CosetSpace

/-- If `f : X → Y` is continuous with `Y` Hausdorff and `g : X → Z` is a closed embedding, then
`x ↦ (f x, g x)` is a closed embedding. -/
theorem _root_.Topology.IsClosedEmbedding.prodMk_of_continuous {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] {f : X → Y}
    {g : X → Z} (hg : IsClosedEmbedding g) (hf : Continuous f) :
    IsClosedEmbedding fun x => (f x, g x) := by
  have hgraph : IsClosedEmbedding fun x => (x, f x) :=
    ⟨isEmbedding_graph hf, by
      convert hf.isClosed_graph using 1
      ext ⟨x, y⟩
      simp [Function.graph, eq_comm]⟩
  exact ((IsClosedEmbedding.id.prodMap hg).comp
    ((Homeomorph.prodComm X Y).isClosedEmbedding.comp hgraph) :)

/-- The graph `{(ρ s, s)}` of a continuous homomorphism `ρ : S → A` on a closed subgroup `S ≤ B`
is closed in `A × B`: `ρ.prod S.subtype` is a closed embedding. -/
theorem isClosedEmbedding_prod_subtype {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [T2Space A] {S : Subgroup B} (hS : IsClosed (S : Set B))
    {ρ : ↥S →* A} (hρ : Continuous ρ) : IsClosedEmbedding (ρ.prod S.subtype) :=
  hS.isClosedEmbedding_subtypeVal.prodMk_of_continuous hρ

end GSpinGGP
