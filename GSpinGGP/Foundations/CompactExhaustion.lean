/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.VanDantzig
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-!
# Contracted subgroups are exhausted by compact open subgroups

Let `G` be a totally disconnected locally compact Hausdorff group, `U` a closed subgroup and
`c ∈ G` with `c^k u c^{-k} → 1` for every `u ∈ U`.  Then every compact subset of `U` lies in a
compact open subgroup of `U` (`exists_isOpen_isCompact_subgroup_of_tendsto_conj`).  The example is
the unipotent radical of a parabolic subgroup of a reductive `p`-adic group.
-/

open Filter Topology

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Contracted subgroups are exhausted by compact open subgroups.**  For a compact open subgroup
`K₀` of `G`, the subgroups `Vₙ = {u ∈ U | c^k u c^{-k} ∈ K₀ for k ≥ n}` are compact and increase
to `U`; by Baire's theorem one of them, hence every later one, is open. -/
theorem exists_isOpen_isCompact_subgroup_of_tendsto_conj {U : Subgroup G}
    (hU : IsClosed (U : Set G)) {c : G}
    (hc : ∀ u ∈ U, Tendsto (fun k : ℕ => c ^ k * u * (c ^ k)⁻¹) atTop (𝓝 1))
    {C : Set U} (hC : IsCompact C) :
    ∃ V : Subgroup U, IsOpen (V : Set U) ∧ IsCompact (V : Set U) ∧ C ⊆ V := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨K₀, hKo, hKc, -⟩ := exists_compactOpenSubgroup_subset (G₀ := G) Set.univ univ_mem
  let V : ℕ → Subgroup U := fun n =>
    ⨅ k : ℕ, ⨅ _ : n ≤ k, (K₀.comap (MulAut.conj (c ^ k)).toMonoidHom).subgroupOf U
  have hV : ∀ n (u : U), u ∈ V n ↔ ∀ k, n ≤ k → c ^ k * u * (c ^ k)⁻¹ ∈ K₀ := fun n u => by
    simp only [V, Subgroup.mem_iInf, Subgroup.mem_subgroupOf, Subgroup.mem_comap,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hmono : Monotone V := fun n m hnm u hu =>
    (hV m u).2 fun k hk => (hV n u).1 hu k (hnm.trans hk)
  have hclosed : ∀ n, IsClosed (V n : Set U) := fun n => by
    have : (V n : Set U) = ⋂ k : ℕ, ⋂ _ : n ≤ k,
        (fun u : U => c ^ k * (u : G) * (c ^ k)⁻¹) ⁻¹' (K₀ : Set G) := by
      ext u; simp [hV]
    rw [this]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      hKc.isClosed.preimage (by fun_prop)
  have hcover : ⋃ n, (V n : Set U) = Set.univ := Set.eq_univ_of_forall fun u => by
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((hc u u.2).eventually (hKo.mem_nhds K₀.one_mem))
    exact Set.mem_iUnion.2 ⟨n, (hV n u).2 hn⟩
  obtain ⟨n₀, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hopen : ∀ n, IsOpen (V (n₀ + n) : Set U) := fun n =>
    Subgroup.isOpen_mono (hmono (Nat.le_add_right n₀ n))
      ((V n₀).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx))
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n => (V (n₀ + n) : Set U)) hopen
    (fun u _ => by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ u)
      exact Set.mem_iUnion.2 ⟨m, hmono (Nat.le_add_left m n₀) hm⟩)
    (directed_of_isDirected_le fun a b hab => hmono (Nat.add_le_add_left hab n₀))
  refine ⟨V (n₀ + n), hopen n, ?_, hn⟩
  -- `V` is closed in `U` and contained in the compact set `c^{-(n₀+n)} K₀ c^{n₀+n}`
  refine IsCompact.of_isClosed_subset
    (hU.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hKc.image (f := fun g => (c ^ (n₀ + n))⁻¹ * g * c ^ (n₀ + n)) (by fun_prop)))
    (hclosed _) fun u hu => ⟨_, (hV _ u).1 hu _ le_rfl, by group⟩

end GSpinGGP
