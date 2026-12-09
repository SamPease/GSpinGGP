/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Open and closed sets through closed embeddings, and finite families of them

* `Set.finite_range_of_eq_of_eq`: a family that is constant on the fibres of a map with finite
  range has finite range.
* `isOpen_preimage_image_of_isEmbedding`, `isClosed_preimage_image_of_isClosedEmbedding`:
  for a closed embedding `ι : X → Y` and a continuous `f : Z → Y` with values in the range of
  `ι`, the set `f⁻¹(ι(S))` is open (resp. closed) when `S` is.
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
