/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OuterTensorRep

/-!
# Commutativity and associativity of the outer tensor product

* `swapCME`: the exchange `A × B ≃ B × A`;
* `exists_linearIsometryEquiv_of_family`: two families of vectors in Hilbert spaces with the same
  inner products and dense spans differ by a unitary map;
* `IsOuterTensor.exists_comm`: `μ ⊠ π ≃ π ⊠ μ`, over the exchange of the two groups;
* `IsOuterTensor.exists_assoc`: `μ ⊠ (π ⊠ ρ) ≃ (μ ⊠ π) ⊠ ρ`.

Unified: any topological groups.
-/

noncomputable section

open scoped InnerProductSpace

namespace GSpinGGP

/-- Exchange of the two factors. -/
def swapCME (A B : Type*) [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] :
    A × B ≃ₜ* B × A :=
  { MulEquiv.prodComm with
    continuous_toFun := continuous_swap
    continuous_invFun := continuous_swap }

section Family

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **Two families with the same inner products and with dense spans differ by a unitary map.** -/
theorem exists_linearIsometryEquiv_of_family {ι : Type*} {u : ι → H} {u' : ι → H'}
    (h : ∀ a b, ⟪u a, u b⟫_ℂ = ⟪u' a, u' b⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range u) : Set H))
    (hd' : Dense (Submodule.span ℂ (Set.range u') : Set H')) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ a, U (u a) = u' a := by
  have hr : DenseRange (Finsupp.linearCombination ℂ u) := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]; exact hd
  have hr' : DenseRange (Finsupp.linearCombination ℂ u') := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]; exact hd'
  have hn : ∀ x : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ u' x‖ =
      ‖Finsupp.linearCombination ℂ u x‖ := fun x => by
    have : ⟪Finsupp.linearCombination ℂ u' x, Finsupp.linearCombination ℂ u' x⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ u x, Finsupp.linearCombination ℂ u x⟫_ℂ := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, h]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), this, ← norm_eq_sqrt_re_inner]
  refine ⟨(LinearEquiv.refl ℂ (ι →₀ ℂ)).extendOfIsometry _ _ hr hr' hn, fun a => ?_⟩
  have := LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (ι →₀ ℂ)) _ _ hr hr' hn
    (Finsupp.single a 1)
  simpa using this

end Family

variable {A B C L : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group C] [TopologicalSpace C] [Group L] [TopologicalSpace L]

/-- If `S`, `S'` have dense spans, so do the tensors `w ⊗ v` with `w ∈ S`, `v ∈ S'`. -/
theorem IsOuterTensor.dense_span_image2 {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C}
    {σ : UnitaryRep L} {T : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} (hT : IsOuterTensor j μ π σ T)
    {S : Set μ.H} {S' : Set π.H} (hS : Dense (Submodule.span ℂ S : Set μ.H))
    (hS' : Dense (Submodule.span ℂ S' : Set π.H)) :
    Dense (Submodule.span ℂ (Set.image2 (fun w v => T w v) S S') : Set σ.H) := by
  set M := Submodule.span ℂ (Set.image2 (fun w v => T w v) S S')
  rw [Submodule.dense_iff_topologicalClosure_eq_top] at hS hS' ⊢
  have h1 : ∀ w ∈ S, ∀ v, T w v ∈ M.topologicalClosure := fun w hw v => by
    have h : (Submodule.span ℂ S').topologicalClosure ≤
        M.topologicalClosure.comap (hT.left w).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun v hv => ?_)
        (M.isClosed_topologicalClosure.preimage (hT.left w).continuous)
      exact M.le_topologicalClosure (Submodule.subset_span ⟨w, hw, v, hv, rfl⟩)
    exact h (hS' ▸ Submodule.mem_top)
  have h2 : ∀ w v, T w v ∈ M.topologicalClosure := fun w v => by
    have h : (Submodule.span ℂ S).topologicalClosure ≤
        M.topologicalClosure.comap (hT.right v).toLinearMap :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun w hw => h1 w hw v)
        (M.isClosed_topologicalClosure.preimage (hT.right v).continuous)
    exact h (hS ▸ Submodule.mem_top)
  refine top_le_iff.1 ((Submodule.dense_iff_topologicalClosure_eq_top.1 hT.dense).ge.trans ?_)
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    M.isClosed_topologicalClosure
  rintro _ ⟨w, v, rfl⟩
  exact h2 w v

/-- A unitary map intertwines two representations if it does so on a family of dense span. -/
private theorem intertwines_of_family {σ : UnitaryRep A} {σ' : UnitaryRep B} {ι : Type*}
    {u : ι → σ.H} (hd : Dense (Submodule.span ℂ (Set.range u) : Set σ.H)) (U : σ.H ≃ₗᵢ[ℂ] σ'.H)
    {a : A} {b : B} (h : ∀ i, U (σ.ρ a (u i)) = σ'.ρ b (U (u i))) (v : σ.H) :
    U (σ.ρ a v) = σ'.ρ b (U v) := by
  let U' : σ.H →L[ℂ] σ'.H := U.toContinuousLinearEquiv.toContinuousLinearMap
  have := ContinuousLinearMap.ext_on (f := U'.comp (σ.ρ a)) (g := (σ'.ρ b).comp U') hd (by
    rintro _ ⟨i, rfl⟩; exact h i)
  exact DFunLike.congr_fun this v

/-- The values `w ⊗ v` of an outer tensor product span a dense subspace. -/
private theorem IsOuterTensor.dense_range {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C}
    {σ : UnitaryRep L} {T : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} (hT : IsOuterTensor j μ π σ T) :
    Dense (Submodule.span ℂ (Set.range fun x : μ.H × π.H => T x.1 x.2) : Set σ.H) :=
  hT.dense.mono (Submodule.span_mono (by rintro _ ⟨w, v, rfl⟩; exact ⟨(w, v), rfl⟩))

/-- Two outer tensor products `μ ⊠ π` and `π ⊠ μ` are unitarily equivalent. -/
theorem IsOuterTensor.exists_comm {L' : Type*} [Group L'] [TopologicalSpace L']
    {j : A × C →* L} {j' : C × A →* L'} {μ : UnitaryRep A} {π : UnitaryRep C} {σ : UnitaryRep L}
    {σ' : UnitaryRep L'} {T : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} {T' : π.H →ₗ[ℂ] μ.H →ₗ[ℂ] σ'.H}
    (h : IsOuterTensor j μ π σ T) (h' : IsOuterTensor j' π μ σ' T') :
    ∃ U : σ.H ≃ₗᵢ[ℂ] σ'.H, ∀ a c v, U (σ.ρ (j (a, c)) v) = σ'.ρ (j' (c, a)) (U v) := by
  have hd : Dense (Submodule.span ℂ (Set.range fun x : μ.H × π.H => T' x.2 x.1) : Set σ'.H) :=
    h'.dense.mono (Submodule.span_mono (by rintro _ ⟨w, v, rfl⟩; exact ⟨(v, w), rfl⟩))
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_family
    (u := fun x : μ.H × π.H => T x.1 x.2) (u' := fun x : μ.H × π.H => T' x.2 x.1)
    (fun x y => by rw [h.inner_map, h'.inner_map, mul_comm]) h.dense_range hd
  refine ⟨U, fun a c => intertwines_of_family h.dense_range U fun x => ?_⟩
  exact ((congrArg U (h.map_rho a c x.1 x.2)).trans (hU (μ.ρ a x.1, π.ρ c x.2))).trans
    ((h'.map_rho c a x.2 x.1).symm.trans (congrArg _ (hU x).symm))

/-- Two outer tensor products `μ ⊠ (π ⊠ ρ)` and `(μ ⊠ π) ⊠ ρ` are unitarily equivalent. -/
theorem IsOuterTensor.exists_assoc {M N L' : Type*} [Group M] [TopologicalSpace M] [Group N]
    [TopologicalSpace N] [Group L'] [TopologicalSpace L'] {j₁ : B × C →* M} {j₂ : A × M →* L}
    {j₃ : A × B →* N} {j₄ : N × C →* L'} {μ : UnitaryRep A} {π : UnitaryRep B} {ρ : UnitaryRep C}
    {σ₁ : UnitaryRep M} {σ₂ : UnitaryRep L} {σ₃ : UnitaryRep N} {σ₄ : UnitaryRep L'}
    {T₁ : π.H →ₗ[ℂ] ρ.H →ₗ[ℂ] σ₁.H} {T₂ : μ.H →ₗ[ℂ] σ₁.H →ₗ[ℂ] σ₂.H}
    {T₃ : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ₃.H} {T₄ : σ₃.H →ₗ[ℂ] ρ.H →ₗ[ℂ] σ₄.H}
    (h₁ : IsOuterTensor j₁ π ρ σ₁ T₁) (h₂ : IsOuterTensor j₂ μ σ₁ σ₂ T₂)
    (h₃ : IsOuterTensor j₃ μ π σ₃ T₃) (h₄ : IsOuterTensor j₄ σ₃ ρ σ₄ T₄) :
    ∃ U : σ₂.H ≃ₗᵢ[ℂ] σ₄.H, ∀ a b c v,
      U (σ₂.ρ (j₂ (a, j₁ (b, c))) v) = σ₄.ρ (j₄ (j₃ (a, b), c)) (U v) := by
  have hd : Dense (Submodule.span ℂ
      (Set.range fun x : μ.H × π.H × ρ.H => T₂ x.1 (T₁ x.2.1 x.2.2)) : Set σ₂.H) := by
    refine (h₂.dense_span_image2 (S := Set.univ) (by simp) h₁.dense_range).mono
      (Submodule.span_mono ?_)
    rintro _ ⟨w, -, _, ⟨x, rfl⟩, rfl⟩
    exact ⟨(w, x), rfl⟩
  have hd' : Dense (Submodule.span ℂ
      (Set.range fun x : μ.H × π.H × ρ.H => T₄ (T₃ x.1 x.2.1) x.2.2) : Set σ₄.H) := by
    refine (h₄.dense_span_image2 (S' := Set.univ) h₃.dense_range (by simp)).mono
      (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨x, rfl⟩, w, -, rfl⟩
    exact ⟨(x.1, x.2, w), rfl⟩
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_family
    (fun x y => by rw [h₂.inner_map, h₁.inner_map, h₄.inner_map, h₃.inner_map, mul_assoc]) hd hd'
  refine ⟨U, fun a b c => intertwines_of_family hd U fun x => ?_⟩
  have e1 := (h₂.map_rho a (j₁ (b, c)) x.1 (T₁ x.2.1 x.2.2)).trans
    (congrArg (T₂ (μ.ρ a x.1)) (h₁.map_rho b c x.2.1 x.2.2))
  have e2 := (h₄.map_rho (j₃ (a, b)) c (T₃ x.1 x.2.1) x.2.2).trans
    (congrArg (fun z => T₄ z (ρ.ρ c x.2.2)) (h₃.map_rho a b x.1 x.2.1))
  exact ((congrArg U e1).trans (hU (μ.ρ a x.1, π.ρ b x.2.1, ρ.ρ c x.2.2))).trans
    (e2.symm.trans (congrArg _ (hU x).symm))

end GSpinGGP
