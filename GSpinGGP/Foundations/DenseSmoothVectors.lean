/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations

/-!
# Smooth vectors are dense

For a unitary representation `π` of a topological group `G` in which every neighbourhood of `1`
contains an open subgroup (van Dantzig: every locally profinite group, e.g. `G(F)` for `F`
`p`-adic), the smooth vectors `π^∞` are dense.

This is the density half of P. Cartier, *Representations of p-adic groups: a survey*, PSPUM 33
Part 1 (1979), §2.7, Corollary 2.3, p. 133 ("Then `V_∞` is dense in `V`"), which holds for every
such group; only the admissibility half of that corollary needs `G` reductive.

The proof uses no Haar measure: for `v` and an open subgroup `K` moving `v` by at most `ε`, the
closed convex hull of the orbit `π(K) v` is `π(K)`-stable and lies in the closed `ε`-ball around
`v`; its point of minimal norm is unique, hence `K`-fixed.

## Main results
* `UnitaryRep.exists_fixed_dist_le`: a `K`-fixed vector within `ε` of `v`.
* `UnitaryRep.dense_smoothVectors`: `π^∞` is dense.
* `Dense.clm_ext_of_inner`: a bounded operator is determined by its coefficients on dense sets, so
  in particular by those of smooth vectors.
-/

open Topology Set

/-- **A bounded operator is determined by its coefficients `⟨w, S v⟩`**, `v` and `w` in dense
sets. -/
theorem Dense.clm_ext_of_inner {𝕜 E E' : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] {D : Set E} {D' : Set E'}
    (hD : Dense D) (hD' : Dense D') {S S' : E →L[𝕜] E'}
    (h : ∀ v ∈ D, ∀ w ∈ D', inner 𝕜 w (S v) = inner 𝕜 w (S' v)) : S = S' :=
  DFunLike.coe_injective (S.continuous.ext_on hD S'.continuous fun v hv =>
    hD'.eq_of_inner_right (𝕜 := 𝕜) (h v hv))

namespace GSpinGGP

namespace UnitaryRep

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **A fixed vector near an almost fixed one**: if every `π(k)`, `k ∈ K`, moves `v` by at most
`ε`, then some `K`-fixed vector lies within `ε` of `v` (the point of minimal norm of the closed
convex hull of `π(K) v`). -/
theorem exists_fixed_dist_le (π : UnitaryRep G) (K : Subgroup G) (v : π.H) {ε : ℝ}
    (hK : ∀ k ∈ K, ‖π.ρ k v - v‖ ≤ ε) :
    ∃ u : π.H, (∀ k ∈ K, π.ρ k u = u) ∧ ‖u - v‖ ≤ ε := by
  let _ : InnerProductSpace ℝ π.H := InnerProductSpace.complexToReal
  set S : Set π.H := closure (convexHull ℝ (range fun k : K => π.ρ k v)) with hS
  have hconv : Convex ℝ S := (convex_convexHull ℝ _).closure
  have hne : S.Nonempty := ⟨v, subset_closure (subset_convexHull ℝ _ ⟨1, by simp⟩)⟩
  obtain ⟨u, huS, hu⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete hconv 0
  have hball : S ⊆ Metric.closedBall v ε := by
    refine closure_minimal (convexHull_min ?_ (convex_closedBall v ε)) Metric.isClosed_closedBall
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hK k k.property
  have hstab : ∀ k ∈ K, ∀ w ∈ S, π.ρ k w ∈ S := by
    intro k hk w hw
    let T : π.H →L[ℝ] π.H := (π.ρ k).restrictScalars ℝ
    have himg : T '' convexHull ℝ (range fun k' : K => π.ρ k' v) ⊆
        convexHull ℝ (range fun k' : K => π.ρ k' v) := by
      rw [show (T : π.H → π.H) = (T.toLinearMap : π.H → π.H) from rfl,
        LinearMap.image_convexHull]
      refine convexHull_mono ?_
      rintro _ ⟨_, ⟨k', rfl⟩, rfl⟩
      exact ⟨⟨k * k', K.mul_mem hk k'.property⟩, by simp [T, map_mul]⟩
    exact closure_mono himg (image_closure_subset_closure_image T.continuous ⟨w, hw, rfl⟩)
  have huniq : ∀ u' ∈ S, ‖(0 : π.H) - u'‖ = ⨅ w : S, ‖(0 : π.H) - w‖ → u' = u := by
    intro u' hu'S hu'
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv huS).1 hu u' hu'S
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hconv hu'S).1 hu' u huS
    have hsq : Inner.inner ℝ (u' - u) (u' - u) =
        Inner.inner ℝ ((0 : π.H) - u) (u' - u) + Inner.inner ℝ ((0 : π.H) - u') (u - u') := by
      simp only [zero_sub, inner_neg_left, inner_sub_left, inner_sub_right, real_inner_comm u u']
      ring
    have h0 : ‖u' - u‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, hsq]
      linarith
    have : ‖u' - u‖ = 0 := by nlinarith [norm_nonneg (u' - u)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  refine ⟨u, fun k hk => huniq _ (hstab k hk u huS) ?_, ?_⟩
  · rw [zero_sub, norm_neg]
    rw [zero_sub, norm_neg] at hu
    rw [← hu]
    exact π.isUnitary.norm_map k u
  · have := hball huS
    rwa [Metric.mem_closedBall, dist_eq_norm] at this

variable [SeparatelyContinuousMul G]

/-- **Smooth vectors are dense** (the density half of Cartier, *Representations of p-adic groups:
a survey*, PSPUM 33 Part 1 (1979), §2.7, Corollary 2.3, p. 133, which holds for any group whose
neighbourhoods of `1` contain open subgroups). -/
theorem dense_smoothVectors (π : UnitaryRep G)
    (hvd : ∀ N ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ (K : Set G) ⊆ N) :
    Dense (smoothVectors π : Set π.H) := by
  refine Metric.dense_iff.2 fun v r hr => ?_
  have hN : (fun g => π.ρ g v) ⁻¹' Metric.ball v (r / 2) ∈ 𝓝 (1 : G) := by
    refine (π.strongCont v).continuousAt.preimage_mem_nhds ?_
    rw [map_one]
    exact Metric.ball_mem_nhds v (half_pos hr)
  obtain ⟨K, hKo, hKN⟩ := hvd _ hN
  obtain ⟨u, hu, hd⟩ := π.exists_fixed_dist_le K v (ε := r / 2) fun k hk => by
    have := hKN hk
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    exact this.le
  refine ⟨u, ?_, (mem_smoothVectors_iff π).2 ⟨K, hKo, hu⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

end UnitaryRep

/-- Density of smooth vectors, from a basis of compact open subgroups. -/
theorem dense_smoothVectors_of_compactOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U) (π : UnitaryRep G) :
    Dense (smoothVectors π : Set π.H) :=
  π.dense_smoothVectors fun N hN => (hG N hN).imp fun _ h => ⟨h.1, h.2.2⟩

/-- The smooth vectors of a nonzero unitary representation are nonzero when they are dense. -/
theorem smoothVectors_ne_bot_of_dense {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {π : UnitaryRep G} [Nontrivial π.H]
    (hdense : Dense (smoothVectors π : Set π.H)) : smoothVectors π ≠ ⊥ := by
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
  have : x ∈ closure (smoothVectors π : Set π.H) := hdense x
  rw [h0, Submodule.bot_coe, closure_singleton] at this
  exact hx this

end GSpinGGP
