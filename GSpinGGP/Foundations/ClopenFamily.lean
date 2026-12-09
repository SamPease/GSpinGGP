/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Topology.Compactness.Compact

/-!
# Open and closed sets through closed embeddings, and finite families of them

* `Set.finite_range_of_eq_of_eq`: a family that is constant on the fibres of a map with finite
  range has finite range.
* `isOpen_preimage_image_of_isEmbedding`, `isClosed_preimage_image_of_isClosedEmbedding`:
  for a closed embedding `ι : X → Y` and a continuous `f : Z → Y` with values in the range of
  `ι`, the set `f⁻¹(ι(S))` is open (resp. closed) when `S` is.
* `isOpen_setOf_forall_mem_of_isCompact` (tube lemma), `isClosed_setOf_forall_mem`: the set of
  `x` with `f(x, y) ∈ U` for all `y` in a compact `K` is open when `U` is open, and closed when
  `U` is closed.
-/

open Set Topology

/-- A family `M` that is constant on the fibres of `κ` has finite range when `κ` has. -/
theorem Set.finite_range_of_eq_of_eq {ι α β : Type*} (M : ι → α) (κ : ι → β)
    (hκ : (range κ).Finite) (h : ∀ i j, κ i = κ j → M i = M j) : (range M).Finite := by
  have := hκ.to_subtype
  refine (finite_range fun b : range κ => M b.property.choose).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨κ i, i, rfl⟩, h _ _ (⟨κ i, i, rfl⟩ : range κ).property.choose_spec⟩

section Embedding

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {ι : X → Y} {f : Z → Y} {S : Set X}

/-- For a closed embedding `ι` and a continuous `f`, `f⁻¹(ι(S))` is closed when `S` is. -/
theorem isClosed_preimage_image_of_isClosedEmbedding (hι : IsClosedEmbedding ι)
    (hf : Continuous f) (hS : IsClosed S) : IsClosed (f ⁻¹' (ι '' S)) :=
  (hι.isClosedMap S hS).preimage hf

/-- For an embedding `ι` and a continuous `f` with values in the range of `ι`, `f⁻¹(ι(S))` is
open when `S` is. -/
theorem isOpen_preimage_image_of_isEmbedding (hι : IsEmbedding ι) (hf : Continuous f)
    (hr : ∀ z, f z ∈ range ι) (hS : IsOpen S) : IsOpen (f ⁻¹' (ι '' S)) := by
  obtain ⟨O, hO, rfl⟩ := hι.isInducing.isOpen_iff.1 hS
  convert hO.preimage hf using 1
  ext z
  obtain ⟨x₀, hx₀⟩ := hr z
  simp only [mem_preimage, mem_image, ← hx₀]
  exact ⟨fun ⟨a, ha, e⟩ => hι.injective e ▸ ha, fun h => ⟨x₀, h, rfl⟩⟩

end Embedding

section Tube

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Tube lemma**: for `K` compact, `f` jointly continuous and `U` open, the set of `x` with
`f x y ∈ U` for all `y ∈ K` is open. -/
theorem isOpen_setOf_forall_mem_of_isCompact {K : Set Y} (hK : IsCompact K) {f : X → Y → Z}
    (hf : Continuous fun p : X × Y => f p.1 p.2) {U : Set Z} (hU : IsOpen U) :
    IsOpen {x | ∀ y ∈ K, f x y ∈ U} :=
  isOpen_iff_mem_nhds.2 fun _ hx₀ => hK.eventually_forall_of_forall_eventually fun y hy =>
    hf.continuousAt.preimage_mem_nhds (hU.mem_nhds (hx₀ y hy))

omit [TopologicalSpace Y] in
/-- The set of `x` with `f x y ∈ U` for all `y ∈ K` is closed when `U` is closed and each
`f · y` is continuous. -/
theorem isClosed_setOf_forall_mem {K : Set Y} {f : X → Y → Z} (hf : ∀ y, Continuous (f · y))
    {U : Set Z} (hU : IsClosed U) : IsClosed {x | ∀ y ∈ K, f x y ∈ U} := by
  have e : {x | ∀ y ∈ K, f x y ∈ U} = ⋂ y ∈ K, (f · y) ⁻¹' U := by
    ext x; simp
  rw [e]
  exact isClosed_biInter fun y _ => hU.preimage (hf y)

end Tube
