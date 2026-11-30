/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IrreducibleSubrep
import GSpinGGP.Foundations.DenseSmoothVectors

/-!
# Finite decompositions of unitary representations

Let `π` be a unitary representation which is admissible and has a compact open subgroup `K` such
that every nonzero closed invariant subspace has a nonzero `K`-fixed vector.  Then `π` is, up to
the bookkeeping of traces and multiplicities, a finite sum of irreducible representations.  For an
admissible smooth representation of finite length this condition holds: choose `K` fixing a nonzero
vector of each quotient `V_j / V_{j-1}` of a composition series; for a nonzero subrepresentation
`U` and the least `j` with `U ∩ V_j ≠ 0`, `U ∩ V_j` embeds in, hence is isomorphic to, the
irreducible `V_j / V_{j-1}`.  (Finite length of parabolically induced representations: W. Casselman,
*Introduction to the theory of admissible representations of p-adic reductive groups*, 1995 notes,
Corollary of the Corollary 6.3.8, p. 60.)  `inf_fixedSpace_ne_bot_of_smooth` passes from smooth
subrepresentations to closed invariant subspaces, by density of smooth vectors.

## Main results

* `UnitaryRep.exists_isIrreducible_subrep`: an irreducible closed invariant subspace.
* `UnitaryRep.multiplicity_eq_add_subrep`, `UnitaryRep.traceOf_eq_add_subrep`: multiplicities
  and traces add over `H = W ⊕ Wᗮ`, `W` closed invariant.
* `UnitaryRep.exists_decomp_traceOf_multiplicity`: irreducible `σ_1, …, σ_n` with
  `tr π(f) = Σ_i tr σ_i(f)` for all test functions `f` and `m(π) = Σ_i m(σ_i)`; by induction on
  `dim π^K`, splitting off an irreducible `W` and continuing with `Wᗮ`.
-/

open scoped InnerProductSpace
open MeasureTheory Topology

namespace GSpinGGP

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace UnitaryRep

/-- The orthogonal complement of a closed invariant subspace is invariant. -/
theorem mapsTo_orthogonal (π : UnitaryRep G) {W : Submodule ℂ π.H}
    (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) : ∀ g, ∀ v ∈ Wᗮ, π.ρ g v ∈ Wᗮ :=
  fun g _ hv => π.isUnitary.apply_mem_orthogonal hWi g hv

/-- The subrepresentation on the orthogonal complement of a closed invariant subspace. -/
noncomputable abbrev subrepOrth (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) : UnitaryRep G :=
  π.subrep Wᗮ (Submodule.isClosed_orthogonal W) (π.mapsTo_orthogonal hWi)

/-- **An irreducible closed invariant subspace.**  If `π^K` is finite-dimensional and every
nonzero closed invariant subspace meets `π^K` nontrivially, and `π ≠ 0`, then some closed invariant
`W` with `W ∩ π^K ≠ 0` carries an irreducible subrepresentation: take `W ≠ 0` minimizing
`dim (W ∩ π^K)`; a closed invariant `U ≤ W` and `Uᗮ ∩ W` cannot both be nonzero, since their
`K`-fixed parts are disjoint subspaces of `W ∩ π^K`. -/
theorem exists_isIrreducible_subrep (π : UnitaryRep G) (K : Subgroup G)
    (hfin : FiniteDimensional ℂ ↥(fixedSpace π K))
    (hK : ∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) →
      W ≠ ⊥ → W ⊓ fixedSpace π K ≠ ⊥) [Nontrivial π.H] :
    ∃ (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W),
      (π.subrep W hW hWi).IsIrreducible ∧ W ⊓ fixedSpace π K ≠ ⊥ := by
  classical
  set Fx := fixedSpace π K
  let Adm : Submodule ℂ π.H → Prop := fun W =>
    IsClosed (W : Set π.H) ∧ (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) ∧ W ≠ ⊥
  have hfinW : ∀ W : Submodule ℂ π.H, FiniteDimensional ℂ ↥(W ⊓ Fx) := fun W =>
    Submodule.finiteDimensional_of_le inf_le_right
  have hex : ∃ n, ∃ W, Adm W ∧ Module.finrank ℂ ↥(W ⊓ Fx) = n :=
    ⟨_, ⊤, ⟨isClosed_univ, fun _ _ _ => trivial, top_ne_bot⟩, rfl⟩
  obtain ⟨W, ⟨hWc, hWi, hW0⟩, hWn⟩ := Nat.find_spec hex
  have hmin : ∀ W', Adm W' → Nat.find hex ≤ Module.finrank ℂ ↥(W' ⊓ Fx) :=
    fun W' hW' => Nat.find_min' hex ⟨W', hW', rfl⟩
  refine ⟨W, hWc, hWi, ⟨?_, ?_⟩, hK W hWc hWi hW0⟩
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    exact ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  · intro X hXc hXi
    set U : Submodule ℂ π.H := X.map W.subtype with hU_def
    have hUc : IsClosed (U : Set π.H) :=
      (hWc.isClosedEmbedding_subtypeVal).isClosedMap _ hXc
    have hUi : ∀ g, ∀ v ∈ U, π.ρ g v ∈ U := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, hXi g x hx, rfl⟩
    have hUW : U ≤ W := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have : CompleteSpace U := hUc.completeSpace_coe
    set U' := Uᗮ ⊓ W
    have hU'c : IsClosed (U' : Set π.H) := (Submodule.isClosed_orthogonal U).inter hWc
    have hU'i : ∀ g, ∀ v ∈ U', π.ρ g v ∈ U' := fun g v hv =>
      ⟨π.isUnitary.apply_mem_orthogonal hUi g hv.1, hWi g v hv.2⟩
    have hcase : U = ⊥ ∨ U' = ⊥ := by
      by_contra! h
      obtain ⟨h1, h2⟩ := h
      have hU1 : Adm U := ⟨hUc, hUi, h1⟩
      have hU2 : Adm U' := ⟨hU'c, hU'i, h2⟩
      have hdisj : (U ⊓ Fx) ⊓ (U' ⊓ Fx) = ⊥ := by
        rw [eq_bot_iff]
        rintro v ⟨⟨hvU, -⟩, ⟨hvU', -⟩, -⟩
        exact (Submodule.inf_orthogonal_eq_bot U).le ⟨hvU, hvU'⟩
      have hsup : (U ⊓ Fx) ⊔ (U' ⊓ Fx) ≤ W ⊓ Fx :=
        sup_le (inf_le_inf_right _ hUW) (inf_le_inf_right _ inf_le_right)
      have hrank := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ Fx) (U' ⊓ Fx)
      rw [hdisj, finrank_bot, add_zero] at hrank
      have hle := Submodule.finrank_mono hsup
      have hp1 := Submodule.finrank_eq_zero.not.2 (hK U hUc hUi h1)
      have hp2 := Submodule.finrank_eq_zero.not.2 (hK U' hU'c hU'i h2)
      have m1 := hmin U hU1
      have m2 := hmin U' hU2
      omega
    rcases hcase with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have hxU : x.1 ∈ U := ⟨x, hx, rfl⟩
      rw [h] at hxU
      exact (Submodule.mem_bot ℂ).2 (Subtype.ext ((Submodule.mem_bot ℂ).1 hxU))
    · right
      rw [eq_top_iff]
      intro x _
      have hPv : x.1 - U.starProjection x.1 ∈ U' :=
        ⟨U.sub_starProjection_mem_orthogonal x.1,
          W.sub_mem x.2 (hUW (U.starProjection_apply_mem x.1))⟩
      rw [h, Submodule.mem_bot, sub_eq_zero] at hPv
      have hxU : x.1 ∈ U := hPv ▸ U.starProjection_apply_mem x.1
      obtain ⟨y, hy, hyx⟩ := hxU
      have : y = x := Subtype.ext hyx
      exact this ▸ hy

/-- The inclusion `(π|_W)^K → π^K`. -/
noncomputable def fixIncl (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (K : Subgroup G) :
    ↥(fixedSpace (π.subrep W hW hWi) K) →ₗ[ℂ] ↥(fixedSpace π K) :=
  LinearMap.codRestrict (fixedSpace π K)
    (W.subtype ∘ₗ (fixedSpace (π.subrep W hW hWi) K).subtype) fun w k hk =>
      congrArg Subtype.val (w.2 k hk)

/-- `fixIncl` is injective. -/
theorem fixIncl_injective (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (K : Subgroup G) :
    Function.Injective (π.fixIncl W hW hWi K) := fun a b h => by
  have h' : (a.1 : W).1 = (b.1 : W).1 := congrArg (fun x : ↥(fixedSpace π K) => (x : π.H)) h
  exact Subtype.ext (Subtype.ext h')

/-- The orthogonal projection `π^K → (π|_W)^K`. -/
noncomputable def fixProj (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (K : Subgroup G) :
    ↥(fixedSpace π K) →ₗ[ℂ] ↥(fixedSpace (π.subrep W hW hWi) K) :=
  haveI : CompleteSpace W := hW.completeSpace_coe
  LinearMap.codRestrict (fixedSpace (π.subrep W hW hWi) K)
    (LinearMap.codRestrict W (W.starProjection.toLinearMap ∘ₗ (fixedSpace π K).subtype)
      fun v => W.starProjection_apply_mem _) fun v k hk => by
      refine Subtype.ext ?_
      change π.ρ k (W.starProjection v) = W.starProjection v
      exact (π.isUnitary.starProjection_apply_comm hWi k v).symm.trans (congrArg _ (v.2 k hk))

/-- A subrepresentation of an admissible representation is admissible. -/
theorem isAdmissible_subrep (π : UnitaryRep G) (hπ : IsAdmissible π) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) :
    IsAdmissible (π.subrep W hW hWi) := fun K hKo hKc =>
  have := hπ K hKo hKc
  Module.Finite.of_injective (π.fixIncl W hW hWi K) (π.fixIncl_injective W hW hWi K)

/-- The condition "every nonzero closed invariant subspace has nonzero `K`-fixed vectors" passes
to subrepresentations. -/
theorem inf_fixedSpace_ne_bot_subrep (π : UnitaryRep G) (K : Subgroup G)
    (hK : ∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) →
      W ≠ ⊥ → W ⊓ fixedSpace π K ≠ ⊥)
    (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) :
    ∀ X : Submodule ℂ (π.subrep W hW hWi).H, IsClosed (X : Set (π.subrep W hW hWi).H) →
      (∀ g, ∀ v ∈ X, (π.subrep W hW hWi).ρ g v ∈ X) → X ≠ ⊥ →
      X ⊓ fixedSpace (π.subrep W hW hWi) K ≠ ⊥ := by
  intro X hXc hXi hX0
  set U : Submodule ℂ π.H := X.map W.subtype
  have hUc : IsClosed (U : Set π.H) := (hW.isClosedEmbedding_subtypeVal).isClosedMap _ hXc
  have hUi : ∀ g, ∀ v ∈ U, π.ρ g v ∈ U := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hXi g x hx, rfl⟩
  have hU0 : U ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX0
    refine fun h => hx0 ?_
    have : W.subtype x ∈ U := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact Subtype.ext this
  obtain ⟨v, ⟨⟨x, hx, rfl⟩, hvK⟩, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hK U hUc hUi hU0)
  refine fun h => hv0 ?_
  set y : (π.subrep W hW hWi).H := x
  have hxK : y ∈ fixedSpace (π.subrep W hW hWi) K := fun k hk => Subtype.ext (hvK k hk)
  have hy : y ∈ X ⊓ fixedSpace (π.subrep W hW hWi) K := ⟨hx, hxK⟩
  have h0 : y = 0 := (Submodule.mem_bot ℂ).1 (h ▸ hy)
  change ((x : W) : π.H) = 0
  rw [show x = 0 from h0]
  rfl

/-- The `K`-fixed vectors of `Wᗮ` have smaller dimension than those of `π`, when `W` has a nonzero
`K`-fixed vector. -/
theorem finrank_fixedSpace_subrepOrth_lt (π : UnitaryRep G) (K : Subgroup G)
    [FiniteDimensional ℂ ↥(fixedSpace π K)] (W : Submodule ℂ π.H)
    (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (hne : W ⊓ fixedSpace π K ≠ ⊥) :
    Module.finrank ℂ ↥(fixedSpace (π.subrepOrth W hWi) K) <
      Module.finrank ℂ ↥(fixedSpace π K) := by
  set j := π.fixIncl Wᗮ (Submodule.isClosed_orthogonal W) (π.mapsTo_orthogonal hWi) K
  have hj := π.fixIncl_injective Wᗮ (Submodule.isClosed_orthogonal W)
    (π.mapsTo_orthogonal hWi) K
  rw [← LinearMap.finrank_range_of_inj hj]
  refine Submodule.finrank_lt (fun h => ?_)
  obtain ⟨v, ⟨hvW, hvK⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmem : (⟨v, hvK⟩ : ↥(fixedSpace π K)) ∈ LinearMap.range j := h ▸ Submodule.mem_top
  obtain ⟨y, hy⟩ := hmem
  have hvo : v ∈ Wᗮ := by
    have : (y.1 : Wᗮ).1 = v := congrArg (fun x : ↥(fixedSpace π K) => (x : π.H)) hy
    exact this ▸ (y.1 : Wᗮ).2
  exact hv0 ((Submodule.mem_bot ℂ).1 ((Submodule.inf_orthogonal_eq_bot W).le ⟨hvW, hvo⟩))

section Smooth

variable [IsTopologicalGroup G]

/-- The inclusion `(π|_W)^∞ → π^∞` of smooth vectors of a subrepresentation. -/
noncomputable def smoothIncl (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) :
    ↥(smoothVectors (π.subrep W hW hWi)) →ₗ[ℂ] ↥(smoothVectors π) :=
  LinearMap.codRestrict (smoothVectors π)
    (W.subtype ∘ₗ (smoothVectors (π.subrep W hW hWi)).subtype) fun w => by
      obtain ⟨U, hU, hfix⟩ := (mem_smoothVectors_iff _).1 w.2
      exact (mem_smoothVectors_iff π).2 ⟨U, hU, fun u hu => congrArg Subtype.val (hfix u hu)⟩

/-- The orthogonal projection `π^∞ → (π|_W)^∞` of smooth vectors onto a subrepresentation. -/
noncomputable def smoothProj (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) :
    ↥(smoothVectors π) →ₗ[ℂ] ↥(smoothVectors (π.subrep W hW hWi)) :=
  haveI : CompleteSpace W := hW.completeSpace_coe
  LinearMap.codRestrict (smoothVectors (π.subrep W hW hWi))
    (LinearMap.codRestrict W (W.starProjection.toLinearMap ∘ₗ (smoothVectors π).subtype)
      fun v => W.starProjection_apply_mem _) fun v => by
      obtain ⟨U, hU, hfix⟩ := (mem_smoothVectors_iff π).1 v.2
      refine (mem_smoothVectors_iff _).2 ⟨U, hU, fun u hu => Subtype.ext ?_⟩
      change π.ρ u (W.starProjection v) = W.starProjection v
      exact (π.isUnitary.starProjection_apply_comm hWi u v).symm.trans (congrArg _ (hfix u hu))

/-- `smoothIncl` is an intertwiner. -/
theorem smoothIncl_smoothAction (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (g : G)
    (w : ↥(smoothVectors (π.subrep W hW hWi))) :
    π.smoothIncl W hW hWi (smoothAction _ g w) = smoothAction π g (π.smoothIncl W hW hWi w) :=
  rfl

/-- `smoothProj` is an intertwiner. -/
theorem smoothProj_smoothAction (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (g : G)
    (v : ↥(smoothVectors π)) :
    π.smoothProj W hW hWi (smoothAction π g v) = smoothAction _ g (π.smoothProj W hW hWi v) := by
  have : CompleteSpace W := hW.completeSpace_coe
  refine Subtype.ext (Subtype.ext ?_)
  change W.starProjection (π.ρ g v) = π.ρ g (W.starProjection v)
  exact π.isUnitary.starProjection_apply_comm hWi g v

/-- **Multiplicities add over `H = W ⊕ Wᗮ`**: `m(π) = m(π|_W) + m(π|_{Wᗮ})`, for `W` closed
invariant.  The orthogonal projections commute with `π`, so `π^∞ = (π|_W)^∞ ⊕ (π|_{Wᗮ})^∞` and an
`(S, ξ)`-equivariant form on `π^∞` is a pair of such forms. -/
theorem multiplicity_eq_add_subrep (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (S : Subgroup G)
    (ξ : ↥S → ℂ) :
    multiplicity π S ξ = multiplicity (π.subrep W hW hWi) S ξ +
      multiplicity (π.subrepOrth W hWi) S ξ := by
  have : CompleteSpace W := hW.completeSpace_coe
  have hWo := Submodule.isClosed_orthogonal W
  have hWoi := π.mapsTo_orthogonal hWi
  set i₁ := π.smoothIncl W hW hWi
  set i₂ := π.smoothIncl Wᗮ hWo hWoi
  set p₁ := π.smoothProj W hW hWi
  set p₂ := π.smoothProj Wᗮ hWo hWoi
  have hsum : ∀ v, i₁ (p₁ v) + i₂ (p₂ v) = v := fun v =>
    Subtype.ext (W.starProjection_add_starProjection_orthogonal (v : π.H))
  have h11 : ∀ w, p₁ (i₁ w) = w := fun w => Subtype.ext (Subtype.ext
    (W.starProjection_mem_subspace_eq_self (w.1 : W)))
  have h22 : ∀ w, p₂ (i₂ w) = w := fun w => Subtype.ext (Subtype.ext
    (Wᗮ.starProjection_mem_subspace_eq_self (w.1 : Wᗮ)))
  have h21 : ∀ w, p₂ (i₁ w) = 0 := fun w => Subtype.ext (Subtype.ext
    (Submodule.starProjection_orthogonal_apply_eq_zero (w.1 : W).2))
  have h12 : ∀ w, p₁ (i₂ w) = 0 := fun w => Subtype.ext (Subtype.ext
    ((Submodule.starProjection_apply_eq_zero_iff W).2 (w.1 : Wᗮ).2))
  let E₁ := equivariantForms (π.subrep W hW hWi) S ξ
  let E₂ := equivariantForms (π.subrepOrth W hWi) S ξ
  let E := equivariantForms π S ξ
  let Φ : E →ₗ[ℂ] E₁ × E₂ :=
    { toFun := fun ℓ => (⟨ℓ.1 ∘ₗ i₁, fun s w => by
          change ℓ.1 (i₁ (smoothAction (π.subrep W hW hWi) s w)) = _
          rw [π.smoothIncl_smoothAction W hW hWi]
          exact ℓ.2 s _⟩,
        ⟨ℓ.1 ∘ₗ i₂, fun s w => by
          change ℓ.1 (i₂ (smoothAction (π.subrepOrth W hWi) s w)) = _
          rw [π.smoothIncl_smoothAction Wᗮ hWo hWoi]
          exact ℓ.2 s _⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ψ : E₁ × E₂ →ₗ[ℂ] E :=
    { toFun := fun ℓ => ⟨ℓ.1.1 ∘ₗ p₁ + ℓ.2.1 ∘ₗ p₂, fun s v => by
          change ℓ.1.1 (p₁ (smoothAction π s v)) + ℓ.2.1 (p₂ (smoothAction π s v)) =
            ξ s * (ℓ.1.1 (p₁ v) + ℓ.2.1 (p₂ v))
          rw [π.smoothProj_smoothAction W hW hWi, π.smoothProj_smoothAction Wᗮ hWo hWoi,
            ℓ.1.2 s, ℓ.2.2 s, mul_add]⟩
      map_add' := fun ℓ ℓ' => by
        ext v
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.add_comp,
          LinearMap.add_apply, LinearMap.comp_apply]
        ring
      map_smul' := fun c ℓ => by
        ext v
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, LinearMap.smul_comp,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply,
          smul_eq_mul]
        ring }
  let e : E ≃ₗ[ℂ] E₁ × E₂ := LinearEquiv.ofLinearMap Φ Ψ
    (by
      refine LinearMap.ext fun ℓ => Prod.ext (Subtype.ext (LinearMap.ext fun w => ?_))
        (Subtype.ext (LinearMap.ext fun w => ?_))
      · change ℓ.1.1 (p₁ (i₁ w)) + ℓ.2.1 (p₂ (i₁ w)) = ℓ.1.1 w
        rw [h11, h21, map_zero, add_zero]
      · change ℓ.1.1 (p₁ (i₂ w)) + ℓ.2.1 (p₂ (i₂ w)) = ℓ.2.1 w
        rw [h22, h12, map_zero, zero_add])
    (by
      refine LinearMap.ext fun ℓ => Subtype.ext (LinearMap.ext fun v => ?_)
      change ℓ.1 (i₁ (p₁ v)) + ℓ.1 (i₂ (p₂ v)) = ℓ.1 v
      rw [← map_add, hsum])
  unfold multiplicity
  rw [e.rank_eq, rank_prod', map_add]

/-- The multiplicity of the zero representation is `0`. -/
theorem multiplicity_eq_zero_of_subsingleton (π : UnitaryRep G) [Subsingleton π.H]
    (S : Subgroup G) (ξ : ↥S → ℂ) : multiplicity π S ξ = 0 := by
  have : Subsingleton ↥(equivariantForms π S ξ) := by
    refine ⟨fun a b => Subtype.ext (LinearMap.ext fun v => ?_)⟩
    have : v = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [this, map_zero, map_zero]
  unfold multiplicity
  rw [rank_subsingleton', map_zero]

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- On a subrepresentation, `π(f)` is the restriction of `π(f)`. -/
theorem coe_opOf_subrep (π : UnitaryRep G) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) {f : G → ℂ}
    (hf : f ∈ testFunctions G) (w : (π.subrep W hW hWi).H) :
    (opOf (π.subrep W hW hWi) f w : W).1 = opOf π f (w : W).1 := by
  rw [opOf_apply _ (opIntegrable_of_mem_testFunctions _ hf),
    opOf_apply _ (opIntegrable_of_mem_testFunctions _ hf)]
  have h := (W.subtypeL).integral_comp_comm (opIntegrable_of_mem_testFunctions
    (π.subrep W hW hWi) hf w)
  exact h.symm

omit [T2Space G] in
/-- **Traces add over `H = W ⊕ Wᗮ`**: `tr π(f) = tr π|_W(f) + tr π|_{Wᗮ}(f)` for `π` admissible,
`W` closed invariant and `f` a test function (bi-invariant under a compact open `K`): on
`π^K = (π|_W)^K ⊕ (π|_{Wᗮ})^K` the operator `π(f)` is block diagonal. -/
theorem traceOf_eq_add_subrep (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    (π : UnitaryRep G) (hπ : IsAdmissible π) (W : Submodule ℂ π.H)
    (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) {f : G → ℂ}
    (hf : f ∈ testFunctions G) :
    traceOf π f = traceOf (π.subrep W hW hWi) f + traceOf (π.subrepOrth W hWi) f := by
  classical
  have : CompleteSpace W := hW.completeSpace_coe
  have hWo := Submodule.isClosed_orthogonal W
  have hWoi := π.mapsTo_orthogonal hWi
  obtain ⟨K, hKo, hKc, hKb⟩ := exists_biInvariant hG hf
  set τ₁ := π.subrep W hW hWi
  set τ₂ := π.subrepOrth W hWi
  set j₁ := π.fixIncl W hW hWi K
  set j₂ := π.fixIncl Wᗮ hWo hWoi K
  set q₁ := π.fixProj W hW hWi K
  set q₂ := π.fixProj Wᗮ hWo hWoi K
  have hfin : FiniteDimensional ℂ ↥(fixedSpace π K) := hπ K hKo hKc
  have hfin₁ : FiniteDimensional ℂ ↥(fixedSpace τ₁ K) :=
    Module.Finite.of_injective j₁ (π.fixIncl_injective W hW hWi K)
  have hfin₂ : FiniteDimensional ℂ ↥(fixedSpace τ₂ K) :=
    Module.Finite.of_injective j₂ (π.fixIncl_injective Wᗮ hWo hWoi K)
  have hD : TraceDatum π f K :=
    ⟨hKo, hKc, hKb, hfin, fun v hv => opOf_mem_fixedSpace π hf hKb hv⟩
  have hD₁ : TraceDatum τ₁ f K :=
    ⟨hKo, hKc, hKb, hfin₁, fun v hv => opOf_mem_fixedSpace τ₁ hf hKb hv⟩
  have hD₂ : TraceDatum τ₂ f K :=
    ⟨hKo, hKc, hKb, hfin₂, fun v hv => opOf_mem_fixedSpace τ₂ hf hKb hv⟩
  rw [traceOf_eq π f K hD, traceOf_eq τ₁ f K hD₁, traceOf_eq τ₂ f K hD₂]
  set T := (opOf π f).toLinearMap.restrict hD.2.2.2.2
  set T₁ := (opOf τ₁ f).toLinearMap.restrict hD₁.2.2.2.2
  set T₂ := (opOf τ₂ f).toLinearMap.restrict hD₂.2.2.2.2
  -- `fixedSpace π K ≃ fixedSpace τ₁ K × fixedSpace τ₂ K`
  let e : (↥(fixedSpace τ₁ K) × ↥(fixedSpace τ₂ K)) ≃ₗ[ℂ] ↥(fixedSpace π K) :=
    LinearEquiv.ofLinearMap (j₁.coprod j₂) (q₁.prod q₂)
      (by
        refine LinearMap.ext fun v => Subtype.ext ?_
        exact W.starProjection_add_starProjection_orthogonal (v : π.H))
      (by
        refine LinearMap.ext fun x => Prod.ext (Subtype.ext (Subtype.ext ?_))
          (Subtype.ext (Subtype.ext ?_))
        · change W.starProjection ((x.1.1 : W).1 + (x.2.1 : Wᗮ).1) = (x.1.1 : W).1
          rw [map_add, W.starProjection_mem_subspace_eq_self (x.1.1 : W),
            (Submodule.starProjection_apply_eq_zero_iff W).2 (x.2.1 : Wᗮ).2, add_zero]
        · change Wᗮ.starProjection ((x.1.1 : W).1 + (x.2.1 : Wᗮ).1) = (x.2.1 : Wᗮ).1
          rw [map_add, Wᗮ.starProjection_mem_subspace_eq_self (x.2.1 : Wᗮ),
            Submodule.starProjection_orthogonal_apply_eq_zero (x.1.1 : W).2, zero_add])
  have hTe : ∀ x, T (e x) = e (T₁.prodMap T₂ x) := by
    intro x
    refine Subtype.ext ?_
    change opOf π f ((x.1.1 : W).1 + (x.2.1 : Wᗮ).1) =
      (opOf τ₁ f x.1.1 : W).1 + (opOf τ₂ f x.2.1 : Wᗮ).1
    rw [map_add, π.coe_opOf_subrep W hW hWi hf, π.coe_opOf_subrep Wᗮ hWo hWoi hf]
  have hT : T = e.conj (T₁.prodMap T₂) := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply, ← hTe, LinearEquiv.apply_symm_apply]
  rw [hT, LinearMap.trace_conj', LinearMap.trace_prodMap']

omit [T2Space G] in
/-- The trace of the zero representation is `0`. -/
theorem traceOf_eq_zero_of_subsingleton (π : UnitaryRep G) [Subsingleton π.H] (f : G → ℂ) :
    traceOf π f = 0 := by
  unfold traceOf
  split_ifs with h
  · have : Subsingleton ↥(fixedSpace π h.choose) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Subsingleton.elim ((opOf π f).toLinearMap.restrict h.choose_spec.2.2.2.2) 0, map_zero]
  · rfl

omit [T2Space G] in
/-- **Finite decomposition.**  Let `π` be admissible, and `K` compact open such that every nonzero
closed invariant subspace of `π` has a nonzero `K`-fixed vector.  Then there are finitely many
irreducible unitary representations `σ_i` (subrepresentations of iterated orthogonal complements
in `π`) with `tr π(f) = Σ_i tr σ_i(f)` for every test function `f` and `m(π) = Σ_i m(σ_i)`. -/
theorem exists_decomp_traceOf_multiplicity (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    (π : UnitaryRep G) (hπ : IsAdmissible π) {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G))
    (hK : ∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) →
      W ≠ ⊥ → W ⊓ fixedSpace π K ≠ ⊥) (S : Subgroup G) (ξ : ↥S → ℂ) :
    ∃ (n : ℕ) (σ : Fin n → UnitaryRep G), (∀ i, (σ i).IsIrreducible) ∧
      (∀ f ∈ testFunctions G, traceOf π f = ∑ i, traceOf (σ i) f) ∧
      multiplicity π S ξ = ∑ i, multiplicity (σ i) S ξ := by
  suffices h : ∀ (N : ℕ) (π : UnitaryRep G), Module.finrank ℂ ↥(fixedSpace π K) = N →
      IsAdmissible π →
      (∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ g, ∀ v ∈ W, π.ρ g v ∈ W) →
        W ≠ ⊥ → W ⊓ fixedSpace π K ≠ ⊥) →
      ∃ (n : ℕ) (σ : Fin n → UnitaryRep G), (∀ i, (σ i).IsIrreducible) ∧
        (∀ f ∈ testFunctions G, traceOf π f = ∑ i, traceOf (σ i) f) ∧
        multiplicity π S ξ = ∑ i, multiplicity (σ i) S ξ from h _ π rfl hπ hK
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro π hN hπ hK
  rcases subsingleton_or_nontrivial π.H with hs | hs
  · refine ⟨0, Fin.elim0, fun i => i.elim0, fun f _ => ?_, ?_⟩
    · rw [traceOf_eq_zero_of_subsingleton, Finset.univ_eq_empty, Finset.sum_empty]
    · rw [multiplicity_eq_zero_of_subsingleton, Finset.univ_eq_empty, Finset.sum_empty]
  have hfin : FiniteDimensional ℂ ↥(fixedSpace π K) := hπ K hKo hKc
  obtain ⟨W, hW, hWi, hirr, hne⟩ := π.exists_isIrreducible_subrep K hfin hK
  have hlt := π.finrank_fixedSpace_subrepOrth_lt K W hWi hne
  obtain ⟨m, σ', hσ', htr, hmult⟩ := ih _ (hN ▸ hlt) (π.subrepOrth W hWi) rfl
    (π.isAdmissible_subrep hπ _ _ _) (π.inf_fixedSpace_ne_bot_subrep K hK _ _ _)
  refine ⟨m + 1, Fin.cons (π.subrep W hW hWi) σ', fun i => ?_, fun f hf => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hirr
    · simpa using hσ' j
  · rw [Fin.sum_univ_succ, Fin.cons_zero, π.traceOf_eq_add_subrep hG hπ W hW hWi hf, htr f hf]
    simp
  · rw [Fin.sum_univ_succ, Fin.cons_zero, π.multiplicity_eq_add_subrep W hW hWi S ξ, hmult]
    simp

end Smooth

/-- **From smooth subrepresentations to closed invariant subspaces.**  If every nonzero invariant
subspace of `π^∞` has a nonzero `K`-fixed vector, then so does every nonzero closed invariant
subspace `W`: `W ∩ π^∞` is nonzero, since smooth vectors of `π|_W` are dense
(`dense_smoothVectors`). -/
theorem inf_fixedSpace_ne_bot_of_smooth [SeparatelyContinuousMul G]
    (hvd : ∀ N ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ (K : Set G) ⊆ N)
    (π : UnitaryRep G) (K : Subgroup G)
    (hK : ∀ X : Submodule ℂ π.H, X ≤ smoothVectors π → (∀ g, ∀ v ∈ X, π.ρ g v ∈ X) →
      X ≠ ⊥ → X ⊓ fixedSpace π K ≠ ⊥)
    (W : Submodule ℂ π.H) (hW : IsClosed (W : Set π.H)) (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W)
    (hW0 : W ≠ ⊥) : W ⊓ fixedSpace π K ≠ ⊥ := by
  set τ := π.subrep W hW hWi
  -- `τ` has a nonzero smooth vector (smooth vectors are dense)
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hdense := τ.dense_smoothVectors hvd
  have hS0 : smoothVectors τ ≠ ⊥ := by
    intro h0
    have : (⟨x, hxW⟩ : W) ∈ closure (smoothVectors τ : Set τ.H) := hdense _
    rw [h0, Submodule.bot_coe, closure_singleton] at this
    exact hx0 (congrArg Subtype.val this)
  -- its image in `π.H`
  set X : Submodule ℂ π.H := (smoothVectors τ).map W.subtype
  have hXs : X ≤ smoothVectors π := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨U, hU, hfix⟩ := (mem_smoothVectors_iff τ).1 hw
    exact (mem_smoothVectors_iff π).2 ⟨U, hU, fun u hu => congrArg Subtype.val (hfix u hu)⟩
  have hXi : ∀ g, ∀ v ∈ X, π.ρ g v ∈ X := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨τ.ρ g w, (smoothRep τ g ⟨w, hw⟩).2, rfl⟩
  have hX0 : X ≠ ⊥ := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
    intro h
    have : W.subtype w ∈ X := ⟨w, hw, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hw0 (Subtype.ext this)
  obtain ⟨v, ⟨⟨w, -, rfl⟩, hvK⟩, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hK X hXs hXi hX0)
  intro h
  have : W.subtype w ∈ W ⊓ fixedSpace π K := ⟨w.2, hvK⟩
  rw [h, Submodule.mem_bot] at this
  exact hv0 this

end UnitaryRep

end GSpinGGP
