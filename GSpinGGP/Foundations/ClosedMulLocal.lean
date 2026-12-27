/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Products `S * L` that are locally `S * (compact)`

In a topological group, `S * C` is closed for `S` closed and `C` compact
(`IsClosed.mul_right_of_isCompact`).  `isClosed_mul_of_locally_subset_mul_isCompact` localizes
this: if near every point `S * L` is contained in `S * C` for a compact `C ⊆ L`, then `S * L` is
closed.  Typical use: `L` a closed noncompact subgroup and a locally constant function that
separates the translates `S * ℓ` up to a compact part of `L`.

`isProperMap_mul_of_isClosed_of_isCompact`: for `S` closed and `C` compact the multiplication map
`S × C → G` is moreover proper.
-/

open Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **`S * L` is closed if it is locally contained in `S * C`, `C ⊆ L` compact**: `S` closed and,
for every point `q`, a neighbourhood `V` of `q` and a compact `C ⊆ L` with
`V ∩ (S * L) ⊆ S * C`. -/
theorem isClosed_mul_of_locally_subset_mul_isCompact {S L : Set G} (hS : IsClosed S)
    (h : ∀ q : G, ∃ V ∈ 𝓝 q, ∃ C : Set G, IsCompact C ∧ C ⊆ L ∧ V ∩ (S * L) ⊆ S * C) :
    IsClosed (S * L) := by
  refine isClosed_of_closure_subset fun q hq => ?_
  obtain ⟨V, hV, C, hC, hCL, hsub⟩ := h q
  have hq' : q ∈ closure (S * C) := by
    rw [mem_closure_iff_nhds] at hq ⊢
    intro W hW
    obtain ⟨y, ⟨hyW, hyV⟩, hyS⟩ := hq (W ∩ V) (Filter.inter_mem hW hV)
    exact ⟨y, hyW, hsub ⟨hyV, hyS⟩⟩
  rw [(hS.mul_right_of_isCompact hC).closure_eq] at hq'
  exact Set.mul_subset_mul_left hCL hq'

/-- **Multiplication `S × C → G` is proper** for `S` closed and `C` compact: it is the inclusion
`S × C → G × C`, a closed embedding, followed by the homeomorphism `(g, c) ↦ (g c, c)` of `G × C`
and the first projection, which is proper because `C` is compact. -/
theorem isProperMap_mul_of_isClosed_of_isCompact {S C : Set G} (hS : IsClosed S)
    (hC : IsCompact C) : IsProperMap fun x : S × C => (x.1 : G) * x.2 := by
  have := isCompact_iff_compactSpace.1 hC
  let e : G × C ≃ₜ G × C :=
    { toFun := fun x => (x.1 * x.2, x.2)
      invFun := fun x => (x.1 * (x.2 : G)⁻¹, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isProperMap_fst_of_compactSpace.comp
    (e.isProperMap.comp (hS.isClosedEmbedding_subtypeVal.isProperMap.prodMap isProperMap_id))
