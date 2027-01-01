/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CoeffLimit
import GSpinGGP.Foundations.IrreducibleSubrep
import GSpinGGP.Foundations.UnitarySchur
import GSpinGGP.TraceFormula.MirabolicComparison
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Outer tensor products of unitary representations

`IsOuterTensor j μ π σ B` says that `σ ∘ j = μ ⊠ π` for a homomorphism `j : A × C → L`, with the
tensors `B w v = w ⊗ v`.  For arbitrary topological groups `A`, `C`, `L`:

* `exists_isOuterTensor`: the outer tensor product exists, on the completed tensor product of the
  two Hilbert spaces;
* `IsOuterTensor.isEquivalent`: if `j` is onto, it is unique up to unitary equivalence, and depends
  only on the classes of `μ` and `π`;
* `IsOuterTensor.isIrreducible`: it is irreducible if `μ` and `π` are;
* `exists_isOuterTensor_of_isIrreducible`: an irreducible representation of `A × C` whose
  restriction to `C` contains an irreducible `π` is `μ ⊠ π` with `μ` irreducible.

For locally compact, second countable Hausdorff groups:

* `IsOuterTensor.weaklyContainedIn`: `μ ⊠ π ≺ λ_{A × C}` if `μ ≺ λ_A` and `π ≺ λ_C`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology

open scoped InnerProductSpace TensorProduct

namespace GSpinGGP

universe u

/-! ## Schur's lemma for two intertwining operators -/

/-- Let `ρ` be irreducible and `X`, `Y` bounded operators from `ρ` to a Hilbert space `H`,
intertwining `ρ` with a family `u` of inner-product preserving operators of `H`.  Then
`⟪Y v', X v⟫ = c ⟪v', v⟫` for a constant `c`. -/
private theorem exists_inner_eq_mul_of_intertwines {D : Type*} [Group D] [TopologicalSpace D]
    {ρ : UnitaryRep D} (hρ : ρ.IsIrreducible) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X Y : ρ.H →L[ℂ] H} {u : D → H → H}
    (hu : ∀ d x y, ⟪u d x, u d y⟫_ℂ = ⟪x, y⟫_ℂ) (hX : ∀ d v, X (ρ.ρ d v) = u d (X v))
    (hY : ∀ d v, Y (ρ.ρ d v) = u d (Y v)) :
    ∃ c : ℂ, ∀ v v', ⟪Y v', X v⟫_ℂ = c * ⟪v', v⟫_ℂ := by
  obtain ⟨c, hc⟩ := dixmier_commutant_scalar ρ hρ (ContinuousLinearMap.adjoint Y ∘L X) fun d => by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun v' => ?_
    obtain ⟨v', rfl⟩ : ∃ w, ρ.ρ d w = v' := ⟨ρ.ρ d⁻¹ v', by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
    change ⟪ρ.ρ d v', ContinuousLinearMap.adjoint Y (X (ρ.ρ d v))⟫_ℂ =
      ⟪ρ.ρ d v', ρ.ρ d (ContinuousLinearMap.adjoint Y (X v))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, hX, hY, hu]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm.trans
      (ρ.isUnitary.inner_map_map d _ _).symm
  refine ⟨c, fun v v' => ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_smul_right]
  exact congrArg (inner ℂ v') (DFunLike.congr_fun hc v)

/-! ## First properties -/

section Basic

variable {A C L : Type*} [Group A] [TopologicalSpace A] [Group C] [TopologicalSpace C]
  [Group L] [TopologicalSpace L]

namespace IsOuterTensor

variable {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C} {σ : UnitaryRep L}
  {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H}

theorem norm_map (hB : IsOuterTensor j μ π σ B) (w : μ.H) (v : π.H) : ‖B w v‖ = ‖w‖ * ‖v‖ := by
  have h := hB.inner_map w w v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow]
  exact_mod_cast h

/-- The operator `v ↦ w ⊗ v`. -/
def left (hB : IsOuterTensor j μ π σ B) (w : μ.H) : π.H →L[ℂ] σ.H :=
  (B w).mkContinuous ‖w‖ fun v => (hB.norm_map w v).le

/-- The operator `w ↦ w ⊗ v`. -/
def right (hB : IsOuterTensor j μ π σ B) (v : π.H) : μ.H →L[ℂ] σ.H :=
  (B.flip v).mkContinuous ‖v‖ fun w => ((hB.norm_map w v).trans (mul_comm _ _)).le

@[simp] theorem left_apply (hB : IsOuterTensor j μ π σ B) (w : μ.H) (v : π.H) :
    hB.left w v = B w v := rfl

@[simp] theorem right_apply (hB : IsOuterTensor j μ π σ B) (w : μ.H) (v : π.H) :
    hB.right v w = B w v := rfl

/-- Bounded operators which agree on the tensors are equal. -/
theorem clm_ext (hB : IsOuterTensor j μ π σ B) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S T : σ.H →L[ℂ] E} (h : ∀ w v, S (B w v) = T (B w v)) : S = T :=
  ContinuousLinearMap.ext_on hB.dense (by rintro _ ⟨w, v, rfl⟩; exact h w v)

/-- A vector is determined by its inner products with the tensors. -/
private theorem ext_inner (hB : IsOuterTensor j μ π σ B) {x y : σ.H}
    (h : ∀ w v, ⟪B w v, x⟫_ℂ = ⟪B w v, y⟫_ℂ) : x = y := by
  have h1 : innerSL ℂ x = innerSL ℂ y := hB.clm_ext fun w v => by
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_conj_symm, h, inner_conj_symm]
  exact ext_inner_right ℂ fun z => DFunLike.congr_fun h1 z

theorem map_rho_one_left (hB : IsOuterTensor j μ π σ B) (c : C) (w : μ.H) (v : π.H) :
    σ.ρ (j (1, c)) (B w v) = B w (π.ρ c v) := by
  rw [hB.map_rho, map_one]; rfl

theorem map_rho_one_right (hB : IsOuterTensor j μ π σ B) (a : A) (w : μ.H) (v : π.H) :
    σ.ρ (j (a, 1)) (B w v) = B (μ.ρ a w) v := by
  rw [hB.map_rho, map_one]; rfl

/-- Transport along a unitary equivalence `σ ≃ σ'`. -/
theorem congr_right (hB : IsOuterTensor j μ π σ B) {σ' : UnitaryRep L} (U : σ.H ≃ₗᵢ[ℂ] σ'.H)
    (hU : ∀ g v, U (σ.ρ g v) = σ'.ρ g (U v)) :
    IsOuterTensor j μ π σ' (B.compr₂ U.toLinearEquiv.toLinearMap) where
  inner_map w w' v v' := (U.inner_map_map _ _).trans (hB.inner_map w w' v v')
  dense := by
    refine (U.surjective.denseRange.dense_image U.continuous hB.dense).mono ?_
    rw [Set.image_subset_iff]
    refine (Submodule.span_le (p := (Submodule.span ℂ _).comap U.toLinearEquiv.toLinearMap)).2 ?_
    rintro _ ⟨w, v, rfl⟩
    exact Submodule.subset_span ⟨w, v, rfl⟩
  map_rho a c w v := (hU _ _).symm.trans (congrArg U (hB.map_rho a c w v))

/-- The closed span of the tensors `w ⊗ v`, `w` in an `A`-invariant subspace `W`, is invariant. -/
private theorem rho_mem_closure_span (hB : IsOuterTensor j μ π σ B) {W : Submodule ℂ μ.H}
    (hW : ∀ a, ∀ w ∈ W, μ.ρ a w ∈ W) (g : A × C) {x : σ.H}
    (hx : x ∈ (Submodule.span ℂ {x | ∃ w ∈ W, ∃ v, x = B w v}).topologicalClosure) :
    σ.ρ (j g) x ∈ (Submodule.span ℂ {x | ∃ w ∈ W, ∃ v, x = B w v}).topologicalClosure := by
  refine (Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_) :
    _ ≤ ((Submodule.span ℂ {x | ∃ w ∈ W, ∃ v, x = B w v}).topologicalClosure.comap
      (σ.ρ (j g)).toLinearMap).topologicalClosure).trans
    (IsClosed.submodule_topologicalClosure_eq ?_).le hx
  · rintro _ ⟨w, hw, v, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨_, hW g.1 w hw, _, hB.map_rho g.1 g.2 w v⟩)
  · exact (Submodule.isClosed_topologicalClosure _).preimage (σ.ρ (j g)).continuous

end IsOuterTensor

end Basic

/-! ## Linear maps on the algebraic tensor product -/

section Lift

variable {E E' H H' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Two bilinear maps whose values have the same inner products define maps on `E ⊗ E'` with the
same norms. -/
private theorem norm_lift_eq_of_inner_eq {B : E →ₗ[ℂ] E' →ₗ[ℂ] H} {B' : E →ₗ[ℂ] E' →ₗ[ℂ] H'}
    (h : ∀ w w' v v', ⟪B w v, B w' v'⟫_ℂ = ⟪B' w v, B' w' v'⟫_ℂ) (x : E ⊗[ℂ] E') :
    ‖TensorProduct.lift B x‖ = ‖TensorProduct.lift B' x‖ := by
  have key : ∀ x y : E ⊗[ℂ] E', ⟪TensorProduct.lift B x, TensorProduct.lift B y⟫_ℂ =
      ⟪TensorProduct.lift B' x, TensorProduct.lift B' y⟫_ℂ := fun x y => by
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
    | tmul w v =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
      | tmul w' v' => simpa using h w w' v v'
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, key]

/-- The range of `E ⊗ E' → H` is the span of the values of the bilinear map. -/
private theorem denseRange_lift {B : E →ₗ[ℂ] E' →ₗ[ℂ] H}
    (h : Dense (Submodule.span ℂ {x | ∃ w v, x = B w v} : Set H)) :
    DenseRange (TensorProduct.lift B) := by
  refine h.mono ((Submodule.span_le (p := LinearMap.range (TensorProduct.lift B))).2 ?_)
  rintro _ ⟨w, v, rfl⟩
  exact ⟨w ⊗ₜ v, TensorProduct.lift.tmul _ _⟩

/-- Two bilinear maps with the same inner products of values, both with values of dense span, differ
by a unitary map. -/
theorem exists_linearIsometryEquiv_of_inner_eq [CompleteSpace H] [CompleteSpace H']
    {B : E →ₗ[ℂ] E' →ₗ[ℂ] H} {B' : E →ₗ[ℂ] E' →ₗ[ℂ] H'}
    (h : ∀ w w' v v', ⟪B w v, B w' v'⟫_ℂ = ⟪B' w v, B' w' v'⟫_ℂ)
    (hd : Dense (Submodule.span ℂ {x | ∃ w v, x = B w v} : Set H))
    (hd' : Dense (Submodule.span ℂ {x | ∃ w v, x = B' w v} : Set H')) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ w v, U (B w v) = B' w v := by
  refine ⟨(LinearEquiv.refl ℂ (E ⊗[ℂ] E')).extendOfIsometry (TensorProduct.lift B)
    (TensorProduct.lift B') (denseRange_lift hd) (denseRange_lift hd')
    fun x => (norm_lift_eq_of_inner_eq h x).symm, fun w v => ?_⟩
  have := LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (E ⊗[ℂ] E')) (TensorProduct.lift B)
    (TensorProduct.lift B') (denseRange_lift hd) (denseRange_lift hd')
    (fun x => (norm_lift_eq_of_inner_eq h x).symm) (w ⊗ₜ v)
  simpa using this

end Lift

/-! ## Existence, uniqueness and irreducibility -/

section OuterTensor

variable {A C L : Type u} [Group A] [TopologicalSpace A] [Group C] [TopologicalSpace C]
  [Group L] [TopologicalSpace L]

open UniformSpace TensorProduct in
/-- **The outer tensor product exists** (Hilbert tensor product). -/
theorem exists_isOuterTensor (μ : UnitaryRep A) (π : UnitaryRep C) :
    ∃ (σ : UnitaryRep (A × C)) (B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H),
      IsOuterTensor (MonoidHom.id (A × C)) μ π σ B := by
  let R : A × C →* (Completion (μ.H ⊗[ℂ] π.H) →L[ℂ] Completion (μ.H ⊗[ℂ] π.H)) :=
    { toFun := fun g => mapLCompletion (μ.ρ g.1) (π.ρ g.2)
      map_one' := by
        rw [Prod.fst_one, Prod.snd_one, map_one, map_one]
        exact mapLCompletion_id
      map_mul' := fun g h => by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mapLCompletion_mul] }
  have hR : ∀ g w v, R g ((w ⊗ₜ[ℂ] v : μ.H ⊗[ℂ] π.H) : Completion (μ.H ⊗[ℂ] π.H)) =
      ((μ.ρ g.1 w ⊗ₜ[ℂ] π.ρ g.2 v : μ.H ⊗[ℂ] π.H) : Completion (μ.H ⊗[ℂ] π.H)) :=
    fun g w v => mapLCompletion_tmul _ _ w v
  have hu : ∀ g, R g ∈ unitary (Completion (μ.H ⊗[ℂ] π.H) →L[ℂ] Completion (μ.H ⊗[ℂ] π.H)) := by
    intro g
    have h1 := (ContRepresentation.isUnitary_iff_mem_unitary _).1 μ.isUnitary g.1
    have h2 := (ContRepresentation.isUnitary_iff_mem_unitary _).1 π.isUnitary g.2
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · change star (mapLCompletion (μ.ρ g.1) (π.ρ g.2)) * mapLCompletion (μ.ρ g.1) (π.ρ g.2) = 1
      rw [star_mapLCompletion, ← mapLCompletion_mul, show star (μ.ρ g.1) * μ.ρ g.1 = 1 from
        Unitary.star_mul_self_of_mem h1, show star (π.ρ g.2) * π.ρ g.2 = 1 from
        Unitary.star_mul_self_of_mem h2]
      exact mapLCompletion_id
    · change mapLCompletion (μ.ρ g.1) (π.ρ g.2) * star (mapLCompletion (μ.ρ g.1) (π.ρ g.2)) = 1
      rw [star_mapLCompletion, ← mapLCompletion_mul, show μ.ρ g.1 * star (μ.ρ g.1) = 1 from
        Unitary.mul_star_self_of_mem h1, show π.ρ g.2 * star (π.ρ g.2) = 1 from
        Unitary.mul_star_self_of_mem h2]
      exact mapLCompletion_id
  -- strong continuity, first on the algebraic tensor product
  have hc0 : ∀ x : μ.H ⊗[ℂ] π.H, Continuous fun g => R g (x : Completion (μ.H ⊗[ℂ] π.H)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [Completion.coe_add, map_add]
      exact hx.add hy
    | tmul w v =>
      simp only [hR]
      exact (Completion.continuous_coe _).comp (continuous_tmul.comp
        (((μ.strongCont w).comp continuous_fst).prodMk ((π.strongCont v).comp continuous_snd)))
  have hn : ∀ g x, ‖R g x‖ = ‖x‖ := fun g x =>
    Unitary.norm_map ⟨R g, hu g⟩ x
  have hc : ∀ x, Continuous fun g => R g x := by
    intro x
    refine continuous_iff_continuousAt.2 fun g₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x (show 0 < ε / 3 by positivity)
    filter_upwards [Metric.tendsto_nhds.1 (hc0 y).continuousAt (ε / 3) (by positivity)] with g hg
    have h1 : ∀ g, dist (R g x) (R g y) < ε / 3 := fun g => by
      rw [dist_eq_norm, ← map_sub, hn, ← dist_eq_norm]; exact hy
    calc dist (R g x) (R g₀ x) ≤ dist (R g x) (R g y) + dist (R g y) (R g₀ y) +
          dist (R g₀ y) (R g₀ x) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact h1 g
        · rw [dist_comm]; exact h1 g₀
      _ = ε := by ring
  refine ⟨.ofMonoidHom _ R hu hc,
    (TensorProduct.mk ℂ μ.H π.H).compr₂ (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap, ?_, ?_, ?_⟩
  · intro w w' v v'
    exact (Completion.inner_coe (w ⊗ₜ[ℂ] v) (w' ⊗ₜ[ℂ] v')).trans
      (TensorProduct.inner_tmul ℂ w w' v v')
  · refine Submodule.dense_iff_topologicalClosure_eq_top.2 ?_
    refine Eq.trans (congrArg (fun S => (Submodule.span ℂ S).topologicalClosure) ?_)
      (dense_span_coe_tmul (𝕜 := ℂ) (E := μ.H) (F := π.H))
    exact Set.ext fun x => ⟨fun ⟨w, v, h⟩ => ⟨(w, v), h.symm⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h.symm⟩⟩
  · exact fun a c w v => hR (a, c) w v

/-- It is determined up to unitary equivalence, if `j` is onto. -/
theorem IsOuterTensor.isEquivalent {j : A × C →* L} (hj : Function.Surjective j)
    {μ μ' : UnitaryRep A} {π π' : UnitaryRep C} {σ σ' : UnitaryRep L}
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} {B' : μ'.H →ₗ[ℂ] π'.H →ₗ[ℂ] σ'.H}
    (hB : IsOuterTensor j μ π σ B) (hB' : IsOuterTensor j μ' π' σ' B')
    (hμ : μ.IsEquivalent μ') (hπ : π.IsEquivalent π') : σ.IsEquivalent σ' := by
  obtain ⟨S, hS⟩ := hμ
  obtain ⟨T, hT⟩ := hπ
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_inner_eq (B := B)
    (B' := B'.compl₁₂ S.toLinearEquiv.toLinearMap T.toLinearEquiv.toLinearMap)
    (fun w w' v v' => by
      change _ = ⟪B' (S w) (T v), B' (S w') (T v')⟫_ℂ
      rw [hB.inner_map, hB'.inner_map, S.inner_map_map, T.inner_map_map]) hB.dense (by
      convert hB'.dense using 3
      ext x
      exact ⟨fun ⟨w, v, h⟩ => ⟨S w, T v, h⟩, fun ⟨w, v, h⟩ => ⟨S.symm w, T.symm v, by
        change x = B' (S (S.symm w)) (T (T.symm v))
        rw [S.apply_symm_apply, T.apply_symm_apply, h]⟩⟩)
  have hU' : ∀ w v, U (B w v) = B' (S w) (T v) := hU
  refine ⟨U, fun g v => ?_⟩
  obtain ⟨⟨a, c⟩, rfl⟩ := hj g
  refine DFunLike.congr_fun (hB.clm_ext
    (S := U.toContinuousLinearEquiv.toContinuousLinearMap ∘L σ.ρ (j (a, c)))
    (T := σ'.ρ (j (a, c)) ∘L U.toContinuousLinearEquiv.toContinuousLinearMap) fun w v => ?_) v
  change U (σ.ρ (j (a, c)) (B w v)) = σ'.ρ (j (a, c)) (U (B w v))
  rw [hB.map_rho, hU', hU', hB'.map_rho, hS, hT]

/-- `μ ⊠ π` is irreducible if `μ` and `π` are. -/
theorem IsOuterTensor.isIrreducible {j : A × C →* L} {μ : UnitaryRep A} {π : UnitaryRep C}
    {σ : UnitaryRep L} {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H} (hB : IsOuterTensor j μ π σ B)
    (hμ : μ.IsIrreducible) (hπ : π.IsIrreducible) : σ.IsIrreducible := by
  have := hμ.1
  have := hπ.1
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : μ.H)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : π.H)
  refine ⟨⟨B w₀ v₀, 0, norm_ne_zero_iff.1 ?_⟩, fun W hWc hW => ?_⟩
  · rw [hB.norm_map]
    exact mul_ne_zero (norm_ne_zero_iff.2 hw₀) (norm_ne_zero_iff.2 hv₀)
  have : CompleteSpace W := hWc.completeSpace_coe
  have hP : ∀ g x, W.starProjection (σ.ρ g x) = σ.ρ g (W.starProjection x) :=
    fun g x => σ.isUnitary.starProjection_apply_comm hW g x
  -- the projection `P` onto `W` is a scalar: first in the second variable, then in the first
  have h1 : ∀ w w', ∃ c : ℂ, ∀ v v', ⟪B w' v', W.starProjection (B w v)⟫_ℂ = c * ⟪v', v⟫_ℂ :=
    fun w w' => exists_inner_eq_mul_of_intertwines hπ (X := W.starProjection ∘L hB.left w)
      (Y := hB.left w') (u := fun c => σ.ρ (j (1, c))) (fun c => σ.isUnitary.inner_map_map _)
      (fun c v => by
        change W.starProjection (B w (π.ρ c v)) = σ.ρ _ (W.starProjection (B w v))
        rw [← hP, hB.map_rho_one_left])
      fun c v => (hB.map_rho_one_left c w' v).symm
  obtain ⟨k, hk⟩ : ∃ k : ℂ, ∀ w w', ⟪B w' v₀, W.starProjection (B w v₀)⟫_ℂ = k * ⟪w', w⟫_ℂ :=
    exists_inner_eq_mul_of_intertwines hμ (X := W.starProjection ∘L hB.right v₀)
      (Y := hB.right v₀) (u := fun a => σ.ρ (j (a, 1))) (fun a => σ.isUnitary.inner_map_map _)
      (fun a w => by
        change W.starProjection (B (μ.ρ a w) v₀) = σ.ρ _ (W.starProjection (B w v₀))
        rw [← hP, hB.map_rho_one_right])
      fun a w => (hB.map_rho_one_right a w v₀).symm
  have hv0 : ⟪v₀, v₀⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hv₀
  have hPk : ∀ x, W.starProjection x = (k / ⟪v₀, v₀⟫_ℂ) • x := by
    refine DFunLike.congr_fun (hB.clm_ext (S := W.starProjection)
      (T := (k / ⟪v₀, v₀⟫_ℂ) • ContinuousLinearMap.id ℂ σ.H) fun w v =>
        hB.ext_inner fun w' v' => ?_)
    obtain ⟨c, hc⟩ := h1 w w'
    have h2 := (hc v₀ v₀).symm.trans (hk w w')
    change _ = ⟪B w' v', (k / ⟪v₀, v₀⟫_ℂ) • B w v⟫_ℂ
    rw [hc, inner_smul_right, hB.inner_map, eq_div_of_mul_eq hv0 h2]
    ring
  by_cases hk0 : k / ⟪v₀, v₀⟫_ℂ = 0
  · refine .inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    rw [← Submodule.starProjection_eq_self_iff.2 hx, hPk, hk0, zero_smul]
  · refine .inr (Submodule.eq_top_iff'.2 fun x => ?_)
    have := W.smul_mem (k / ⟪v₀, v₀⟫_ℂ)⁻¹ (W.starProjection_apply_mem x)
    rwa [hPk, inv_smul_smul₀ hk0] at this

/-- The first factor of an irreducible outer tensor product is irreducible. -/
theorem IsOuterTensor.isIrreducible_left {j : A × C →* L} (hj : Function.Surjective j)
    {μ : UnitaryRep A} {π : UnitaryRep C} {σ : UnitaryRep L} {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H}
    (hB : IsOuterTensor j μ π σ B) (hσ : σ.IsIrreducible) : μ.IsIrreducible := by
  have := hσ.1
  obtain ⟨w₀, v₀, h₀⟩ : ∃ w v, B w v ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := exists_ne (0 : σ.H)
    exact hx (hB.ext_inner fun w v => by rw [h, inner_zero_left, inner_zero_left])
  have hw₀ : w₀ ≠ 0 := fun h => h₀ (by rw [h, map_zero, LinearMap.zero_apply])
  have hv₀ : v₀ ≠ 0 := fun h => h₀ (by rw [h, map_zero])
  refine ⟨⟨w₀, 0, hw₀⟩, fun W hWc hW => or_iff_not_imp_left.2 fun hW0 => ?_⟩
  have : CompleteSpace W := hWc.completeSpace_coe
  -- the closed span of the `w ⊗ v`, `w ∈ W`, is everything
  have htop := (hσ.2 _ (Submodule.isClosed_topologicalClosure
    (Submodule.span ℂ {x | ∃ w ∈ W, ∃ v, x = B w v})) fun g x hx => by
      obtain ⟨g, rfl⟩ := hj g
      exact hB.rho_mem_closure_span hW g hx).resolve_left fun h => by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    have h1 : B w v₀ ∈ (⊥ : Submodule ℂ σ.H) :=
      h ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, hw, v₀, rfl⟩)
    have h2 := hB.norm_map w v₀
    rw [(Submodule.mem_bot ℂ).1 h1, norm_zero] at h2
    exact mul_ne_zero (norm_ne_zero_iff.2 hw0) (norm_ne_zero_iff.2 hv₀) h2.symm
  refine (Submodule.orthogonal_eq_bot_iff).1 ((Submodule.eq_bot_iff _).2 fun w' hw' => ?_)
  -- `w' ⊗ v₀` is orthogonal to all of them if `w' ∈ Wᗮ`
  have h3 : innerSL ℂ (B w' v₀) = 0 := ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 htop) (by
      rintro _ ⟨w, hw, v, rfl⟩
      change ⟪B w' v₀, B w v⟫_ℂ = 0
      rw [hB.inner_map, Submodule.inner_left_of_mem_orthogonal hw hw', zero_mul])
  have h4 : ⟪B w' v₀, B w' v₀⟫_ℂ = 0 := DFunLike.congr_fun h3 (B w' v₀)
  rw [hB.inner_map] at h4
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (inner_self_ne_zero.2 hv₀))

/-- **An irreducible representation of `A × C` containing an irreducible `π` of `C` is `μ ⊠ π`**,
where the space of `μ` is that of the intertwining operators `π → σ|_C`; it is realized in `σ` as
the space of the vectors `S v₀`, `S` an intertwining operator and `v₀` a unit vector of `π`. -/
theorem exists_isOuterTensor_of_isIrreducible {σ : UnitaryRep (A × C)} (hσ : σ.IsIrreducible)
    {π : UnitaryRep C} (hπ : π.IsIrreducible) (T : π.H →ₗᵢ[ℂ] σ.H)
    (hT : ∀ c v, T (π.ρ c v) = σ.ρ (1, c) (T v)) :
    ∃ (μ : UnitaryRep A) (B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H), μ.IsIrreducible ∧
      IsOuterTensor (MonoidHom.id (A × C)) μ π σ B := by
  have := hπ.1
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq π.H zero_le_one
  have hv1 : ⟪v₀, v₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀]; simp
  -- the intertwining operators, and Schur's lemma for two of them
  let M : Submodule ℂ (π.H →L[ℂ] σ.H) :=
    { carrier := {S | ∀ c v, S (π.ρ c v) = σ.ρ (1, c) (S v)}
      zero_mem' := fun c v => (map_zero (σ.ρ (1, c))).symm
      add_mem' := fun {S S'} hS hS' c v => by
        change S _ + S' _ = σ.ρ (1, c) (S v + S' v)
        rw [hS, hS', map_add]
      smul_mem' := fun z S hS c v => by
        change z • S _ = σ.ρ (1, c) (z • S v)
        rw [hS, map_smul] }
  have hin : ∀ S S' : M, ∀ v v', ⟪(S : π.H →L[ℂ] σ.H) v, (S' : π.H →L[ℂ] σ.H) v'⟫_ℂ =
      ⟪(S : π.H →L[ℂ] σ.H) v₀, (S' : π.H →L[ℂ] σ.H) v₀⟫_ℂ * ⟪v, v'⟫_ℂ := fun S S' v v' => by
    obtain ⟨c, hc⟩ := exists_inner_eq_mul_of_intertwines hπ (u := fun c => σ.ρ (1, c))
      (fun c => σ.isUnitary.inner_map_map _) S'.property S.property
    rw [hc, hc, hv1, mul_one]
  -- evaluation at `v₀` is an isometry onto a closed subspace `E`
  have hnorm : ∀ S : M, ‖(S : π.H →L[ℂ] σ.H) v₀‖ = ‖S‖ := fun S => by
    refine le_antisymm (((S : π.H →L[ℂ] σ.H).le_opNorm v₀).trans_eq (by rw [hv₀, mul_one]; rfl))
      ((S : π.H →L[ℂ] σ.H).opNorm_le_bound (norm_nonneg _) fun v => ?_)
    have h := hin S S v v
    simp only [inner_self_eq_norm_sq_to_K] at h
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_)
    rw [mul_pow]
    exact_mod_cast h
  let ev : M →ₗᵢ[ℂ] σ.H :=
    { toFun := fun S => (S : π.H →L[ℂ] σ.H) v₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := hnorm }
  have hMc : IsClosed (M : Set (π.H →L[ℂ] σ.H)) := by
    simp only [M, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk,
      Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun v => isClosed_eq
      (ContinuousLinearMap.apply ℂ σ.H (π.ρ c v)).continuous
      ((σ.ρ (1, c)).continuous.comp (ContinuousLinearMap.apply ℂ σ.H v).continuous)
  have : CompleteSpace M := hMc.completeSpace_coe
  let E : Submodule ℂ σ.H := LinearMap.range ev.toLinearMap
  have hEc : IsClosed (E : Set σ.H) := by
    have h : (E : Set σ.H) = Set.range ev := LinearMap.coe_range _
    rw [h]
    exact ev.isometry.isClosedEmbedding.isClosed_range
  -- `A` acts on the intertwining operators by composition, so `E` is invariant
  let σA : UnitaryRep A := σ.comap (MonoidHom.inl A C) (continuous_id.prodMk continuous_const)
  have hcomm : ∀ a c x, σ.ρ (a, 1) (σ.ρ (1, c) x) = σ.ρ (a, c) x := fun a c x => by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  have hcomm' : ∀ a c x, σ.ρ (1, c) (σ.ρ (a, 1) x) = σ.ρ (a, c) x := fun a c x => by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  let act : A → M → M := fun a S => ⟨σ.ρ (a, 1) ∘L (S : π.H →L[ℂ] σ.H), fun c v => by
    change σ.ρ (a, 1) ((S : π.H →L[ℂ] σ.H) (π.ρ c v)) = σ.ρ (1, c) (σ.ρ (a, 1) (S.val v))
    rw [S.property, hcomm, hcomm']⟩
  have hEi : ∀ a, ∀ x ∈ E, σA.ρ a x ∈ E := by
    rintro a _ ⟨S, rfl⟩
    exact ⟨act a S, rfl⟩
  let e : M ≃ₗ[ℂ] E := LinearEquiv.ofInjective ev.toLinearMap ev.injective
  have he : ∀ w : E, ((e.symm w : M) : π.H →L[ℂ] σ.H) v₀ = w := fun w =>
    congrArg Subtype.val (e.apply_symm_apply w)
  let μ : UnitaryRep A := σA.subrep E hEc hEi
  have hact : ∀ a (w : μ.H), e.symm (μ.ρ a w) = act a (e.symm w) := fun a w => by
    refine e.injective (Subtype.ext ?_)
    refine (congrArg Subtype.val (e.apply_symm_apply (μ.ρ a w))).trans ?_
    exact congrArg (σ.ρ (a, 1)) (he w).symm
  let B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H :=
    (ContinuousLinearMap.coeLM ℂ).comp (M.subtype.comp e.symm.toLinearMap)
  have hBe : ∀ (w : μ.H) v, B w v = (e.symm w : M).val v := fun _ _ => rfl
  have hrho : ∀ a c (w : μ.H) v, σ.ρ (a, c) (B w v) = B (μ.ρ a w) (π.ρ c v) :=
    fun a c w v => by
      rw [hBe, hBe, hact]
      change _ = σ.ρ (a, 1) ((e.symm w : M).val (π.ρ c v))
      rw [(e.symm w).property, hcomm]
  -- the span of the tensors is dense: its closure is invariant and contains `T v₀`
  have hdense : Dense (Submodule.span ℂ {x | ∃ w v, x = B w v} : Set σ.H) := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.2 ((hσ.2 _
      (Submodule.isClosed_topologicalClosure _) fun g x hx => ?_).resolve_left fun h => ?_)
    · refine (Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_) :
        _ ≤ ((Submodule.span ℂ {x | ∃ w v, x = B w v}).topologicalClosure.comap
          (σ.ρ g).toLinearMap).topologicalClosure).trans
        (IsClosed.submodule_topologicalClosure_eq ((Submodule.isClosed_topologicalClosure
          _).preimage (σ.ρ g).continuous)).le hx
      rintro _ ⟨w, v, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, _, hrho g.1 g.2 w v⟩)
    · have h1 : T v₀ ∈ (⊥ : Submodule ℂ σ.H) := h ▸ Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨e ⟨T.toContinuousLinearMap, hT⟩, v₀,
          (congrArg (fun S : M => S.val v₀) (e.symm_apply_apply
            ⟨T.toContinuousLinearMap, hT⟩)).symm⟩)
      have h2 := T.norm_map v₀
      rw [(Submodule.mem_bot ℂ).1 h1, norm_zero, hv₀] at h2
      exact zero_ne_one h2
  have hB : IsOuterTensor (MonoidHom.id (A × C)) μ π σ B :=
    ⟨fun w w' v v' => by
      refine (hin _ _ v v').trans ?_
      exact congrArg₂ (fun x y => ⟪x, y⟫_ℂ * ⟪v, v'⟫_ℂ) (he w) (he w'), hdense, hrho⟩
  exact ⟨μ, B, hB.isIrreducible_left Function.surjective_id hσ, hB⟩

/-! ## Weak containment in the regular representation -/

variable [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [IsTopologicalGroup C] [LocallyCompactSpace C] [T2Space C]
  [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]

/-- The product of a diagonal coefficient of `λ_A` and one of `λ_C` is a diagonal coefficient of
`λ_{A × C}`. -/
private theorem exists_inner_leftRegular_prod (x : Lp ℂ 2 (haar : Measure A))
    (y : Lp ℂ 2 (haar : Measure C)) :
    ∃ z : (leftRegular (A × C)).H, ∀ a c, ⟪(leftRegular (A × C)).ρ (a, c) z, z⟫_ℂ =
      ⟪(leftRegular A).ρ a x, x⟫_ℂ * ⟪(leftRegular C).ρ c y, y⟫_ℂ := by
  have hx : MemLp (x : Lp ℂ 2 (haar : Measure A)) 2 (haar : Measure A) := Lp.memLp x
  have hy : MemLp (y : Lp ℂ 2 (haar : Measure C)) 2 (haar : Measure C) := Lp.memLp y
  -- Haar measure of `A × C` is a multiple of the product measure
  set k := haarScalarFactor (haar : Measure (A × C)) ((haar : Measure A).prod (haar : Measure C))
  have hk : (haar : Measure (A × C)) = k • (haar : Measure A).prod (haar : Measure C) :=
    isMulLeftInvariant_eq_smul _ _
  have hk0 : 0 < k := haarScalarFactor_pos_of_isHaarMeasure _ _
  have hf : MemLp (fun p : A × C => x p.1 * y p.2) 2 (haar : Measure (A × C)) := by
    rw [hk]
    exact (hx.mul_prod hy).smul_measure ENNReal.coe_ne_top
  refine ⟨(√((k : ℝ)⁻¹) : ℂ) • hf.toLp _, fun a c => ?_⟩
  refine (inner_sqrt_smul (leftRegular (A × C)) (by positivity) (a, c) (hf.toLp _)).trans ?_
  refine (congrArg (fun z : ℂ => (k : ℝ)⁻¹ • z) (inner_leftRegular_toLp hf (a, c))).trans ?_
  have h1 : ⟪(leftRegular A).ρ a x, x⟫_ℂ = regCoeff (x : Lp ℂ 2 (haar : Measure A)) a := by
    rw [← inner_leftRegular_toLp hx, Lp.toLp_coeFn]; rfl
  have h2 : ⟪(leftRegular C).ρ c y, y⟫_ℂ = regCoeff (y : Lp ℂ 2 (haar : Measure C)) c := by
    rw [← inner_leftRegular_toLp hy, Lp.toLp_coeFn]; rfl
  refine Eq.trans ?_ (congrArg₂ (fun z w : ℂ => z * w) h1 h2).symm
  simp only [regCoeff]
  rw [hk, integral_smul_nnreal_measure, ← integral_prod_mul, NNReal.smul_def, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hk0.ne'), one_smul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change star (x (a⁻¹ * p.1) * y (c⁻¹ * p.2)) * (x p.1 * y p.2) = _
  rw [star_mul']
  ring

/-- `μ ⊠ π` is weakly contained in the regular representation of `A × C` if `μ` and `π` are in
those of `A` and `C`. -/
theorem IsOuterTensor.weaklyContainedIn {μ : UnitaryRep A} {π : UnitaryRep C}
    {σ : UnitaryRep (A × C)} {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H}
    (hB : IsOuterTensor (MonoidHom.id (A × C)) μ π σ B)
    (hμ : WeaklyContainedIn μ (leftRegular A)) (hπ : WeaklyContainedIn π (leftRegular C)) :
    WeaklyContainedIn σ (leftRegular (A × C)) := by
  refine weaklyContainedIn_of_dense_span hB.dense ?_
  rintro _ ⟨w, v, rfl⟩ K hK ε hε
  -- approximate the two coefficients on the projections of `K`
  set δ : ℝ := min 1 (ε / (‖w‖ ^ 2 + ‖v‖ ^ 2 + 2))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨n, x, hx⟩ := hμ w (Prod.fst '' K) (hK.image continuous_fst) δ hδ
  obtain ⟨m, y, hy⟩ := hπ v (Prod.snd '' K) (hK.image continuous_snd) δ hδ
  choose z hz using fun i k => exists_inner_leftRegular_prod (x i) (y k)
  refine ⟨n * m, fun l => z (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2,
    fun ⟨a, c⟩ hg => ?_⟩
  have h1 := hx a ⟨_, hg, rfl⟩
  have h2 := hy c ⟨_, hg, rfl⟩
  set P := ∑ i, ⟪(leftRegular A).ρ a (x i), x i⟫_ℂ
  set Q := ∑ i, ⟪(leftRegular C).ρ c (y i), y i⟫_ℂ
  have hsum : ∑ l : Fin (n * m), ⟪(leftRegular (A × C)).ρ (a, c)
      (z (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2),
      z (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2⟫_ℂ = P * Q := by
    rw [finProdFinEquiv.symm.sum_comp (fun q : Fin n × Fin m =>
      ⟪(leftRegular (A × C)).ρ (a, c) (z q.1 q.2), z q.1 q.2⟫_ℂ), Fintype.sum_prod_type]
    simp only [hz, P, Q, Finset.sum_mul_sum]
  have hcoef : ⟪σ.ρ (a, c) (B w v), B w v⟫_ℂ = ⟪μ.ρ a w, w⟫_ℂ * ⟪π.ρ c v, v⟫_ℂ := by
    rw [show σ.ρ (a, c) (B w v) = _ from hB.map_rho a c w v, hB.inner_map]
  change ‖⟪σ.ρ (a, c) (B w v), B w v⟫_ℂ - _‖ < ε
  rw [hsum, hcoef]
  have hθ : ‖⟪μ.ρ a w, w⟫_ℂ‖ ≤ ‖w‖ ^ 2 :=
    (norm_inner_le_norm _ _).trans_eq (by rw [show ‖μ.ρ a w‖ = _ from μ.isUnitary.norm_map a w, sq])
  have hθ' : ‖⟪π.ρ c v, v⟫_ℂ‖ ≤ ‖v‖ ^ 2 :=
    (norm_inner_le_norm _ _).trans_eq (by rw [show ‖π.ρ c v‖ = _ from π.isUnitary.norm_map c v, sq])
  have hQ : ‖Q‖ ≤ ‖v‖ ^ 2 + 1 := by
    have := norm_le_norm_add_norm_sub (⟪π.ρ c v, v⟫_ℂ) Q
    linarith [min_le_left 1 (ε / (‖w‖ ^ 2 + ‖v‖ ^ 2 + 2))]
  calc ‖⟪μ.ρ a w, w⟫_ℂ * ⟪π.ρ c v, v⟫_ℂ - P * Q‖
      = ‖⟪μ.ρ a w, w⟫_ℂ * (⟪π.ρ c v, v⟫_ℂ - Q) + (⟪μ.ρ a w, w⟫_ℂ - P) * Q‖ := by congr 1; ring
    _ ≤ ‖w‖ ^ 2 * δ + δ * (‖v‖ ^ 2 + 1) := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]; gcongr)
    _ < δ * (‖w‖ ^ 2 + ‖v‖ ^ 2 + 2) := by linarith
    _ ≤ ε := by
        rw [← le_div_iff₀ (by positivity)]
        exact min_le_right _ _

end OuterTensor

end GSpinGGP
