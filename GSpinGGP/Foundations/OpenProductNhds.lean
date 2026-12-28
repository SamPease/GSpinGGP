/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.Group

/-!
# Open products of subgroups

If `H` and `B` are closed subgroups of a second countable locally compact group and `H B` is open,
then `(h, b) ↦ h b` is an open map onto `H B` (the open mapping theorem for the action of `H × B`).

* `Subgroup.inter_mul_inter_mem_nhds_one`: the products `h b` with `h ∈ H` and `b ∈ B` close to `1`
  fill a neighbourhood of `1`.
-/

open Topology Set
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G]

/-- If `H` and `B` are closed subgroups with `H B` open and `V` is a neighbourhood of `1`, then
`(H ∩ V) (B ∩ V)` is a neighbourhood of `1`. -/
theorem inter_mul_inter_mem_nhds_one {H B : Subgroup G} (hH : IsClosed (H : Set G))
    (hB : IsClosed (B : Set G)) (hopen : IsOpen ((H : Set G) * (B : Set G))) {V : Set G}
    (hV : V ∈ 𝓝 (1 : G)) : ((H : Set G) ∩ V) * ((B : Set G) ∩ V) ∈ 𝓝 (1 : G) := by
  have : LocallyCompactSpace ↥H := hH.locallyCompactSpace
  have : LocallyCompactSpace ↥B := hB.locallyCompactSpace
  have : LocallyCompactSpace ↥((H : Set G) * (B : Set G)) := hopen.locallyCompactSpace
  let act : MulAction (↥H × ↥B) ↥((H : Set G) * (B : Set G)) :=
    { smul := fun p x => ⟨p.1 * x * (p.2 : G)⁻¹, by
        obtain ⟨h, hh, b, hb, e⟩ := x.2
        exact ⟨p.1 * h, H.mul_mem p.1.2 hh, b * (p.2 : G)⁻¹, B.mul_mem hb (B.inv_mem p.2.2), by
          simp only [← e, mul_assoc]⟩⟩
      one_smul := fun x => Subtype.ext (by
        change (1 : G) * x * (1 : G)⁻¹ = x
        simp)
      mul_smul := fun p q x => Subtype.ext (by
        change (p.1 * q.1 : G) * x * (p.2 * q.2 : G)⁻¹ = p.1 * (q.1 * x * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
        group) }
  have hsmul : ∀ (p : ↥H × ↥B) (x : ↥((H : Set G) * (B : Set G))),
      ((p • x : ↥((H : Set G) * (B : Set G))) : G) = p.1 * x * (p.2 : G)⁻¹ := fun _ _ => rfl
  have : ContinuousSMul (↥H × ↥B) ↥((H : Set G) * (B : Set G)) :=
    ⟨Continuous.subtype_mk (by fun_prop) _⟩
  let x₀ : ↥((H : Set G) * (B : Set G)) := ⟨1, 1, H.one_mem, 1, B.one_mem, mul_one 1⟩
  have : MulAction.IsPretransitive (↥H × ↥B) ↥((H : Set G) * (B : Set G)) := by
    refine (MulAction.isPretransitive_iff_base x₀).2 ?_
    rintro ⟨_, h, hh, b, hb, rfl⟩
    exact ⟨(⟨h, hh⟩, ⟨b, hb⟩⁻¹), Subtype.ext (by rw [hsmul]; simp [x₀])⟩
  have : SecondCountableTopology ↥H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : SecondCountableTopology ↥B := TopologicalSpace.Subtype.secondCountableTopology (B : Set G)
  have hmap := isOpenMap_smul_of_sigmaCompact (G := ↥H × ↥B) x₀
  -- the image of `(H ∩ V) × (B ∩ V)⁻¹`
  have h1 : {p : ↥H × ↥B | (p.1 : G) ∈ V ∧ (p.2 : G)⁻¹ ∈ V} ∈ 𝓝 (1 : ↥H × ↥B) := by
    have c1 : Filter.Tendsto (fun p : ↥H × ↥B => (p.1 : G)) (𝓝 1) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have c2 : Filter.Tendsto (fun p : ↥H × ↥B => (p.2 : G)⁻¹) (𝓝 1) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (c1.eventually_mem hV).and (c2.eventually_mem hV)
  have h2 := hmap.image_mem_nhds h1
  rw [one_smul] at h2
  have h3 := (hopen.isOpenEmbedding_subtypeVal.isOpenMap).image_mem_nhds h2
  refine Filter.mem_of_superset h3 ?_
  rintro _ ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
  exact ⟨p.1, ⟨p.1.2, hp1⟩, (p.2 : G)⁻¹, ⟨B.inv_mem p.2.2, hp2⟩, by
    change _ = (p.1 : G) * 1 * (p.2 : G)⁻¹
    rw [mul_one]⟩

end Subgroup
