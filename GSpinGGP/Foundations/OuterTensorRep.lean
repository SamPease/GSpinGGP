/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CoeffLimit
import GSpinGGP.Foundations.DenseSpan
import GSpinGGP.Foundations.IrreducibleSubrep
import GSpinGGP.Foundations.SmoothRepresentations
import GSpinGGP.Foundations.UnitarySchur
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Equiv
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.RepresentationTheory.Continuous.TensorProduct.Completion

/-!
# Outer tensor products of unitary representations

`IsOuterTensor j μ π σ B` says that `σ ∘ j = μ ⊠ π` for a homomorphism `j : A × C → L`, with the
tensors `B w v = w ⊗ v`.  For arbitrary topological groups `A`, `C`, `L`:

* `UnitaryRep.outerTensor`, `isOuterTensor_outerTensor`: the outer tensor product on the completed
  tensor product of the two Hilbert spaces (Tau Ceti's `externalTensorCompletion`);
* `UnitaryRep.outerTensor_comm`, `UnitaryRep.outerTensor_assoc`: `μ ⊠ π ≃ π ⊠ μ` over the exchange
  `swapCME` of the two groups, and `μ ⊠ (π ⊠ ρ) ≃ (μ ⊠ π) ⊠ ρ`;
* `UnitaryRep.outerTensor_congr`, `UnitaryRep.outerTensor_left_comm`: `μ ⊠ π` depends only on the
  classes of `μ` and `π`, and `μ ⊠ (π ⊠ ρ) ≃ π ⊠ (μ ⊠ ρ)`;
* `IsOuterTensor.fixedSpace_le_topologicalClosure_span`: the tensors of fixed vectors are dense in
  the vectors fixed by `K_A × K_C`; `IsOuterTensor.map_mem_smoothVectors`: tensors of smooth vectors
  are smooth;
* `exists_isOpen_prod_le`: an open subgroup of `A × C` contains some `K_A × K_C` with `K_A`, `K_C`
  open;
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

/-- **`σ ∘ j = μ ⊠ π`**: the unitary representation `σ` of `L`, pulled back along `j : A × C → L`,
is the outer tensor product of `μ` and `π`, given by the map `B : (w, v) ↦ w ⊗ v`.  `π` may be
reducible.  The model is `UnitaryRep.outerTensor` (`isOuterTensor_outerTensor`).  Unified: any
topological groups. -/
structure IsOuterTensor {A C L : Type*} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] [Group L] [TopologicalSpace L] (j : A × C →* L) (μ : UnitaryRep A)
    (π : UnitaryRep C) (σ : UnitaryRep L) (B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H) : Prop where
  inner_map (w w' : μ.H) (v v' : π.H) : ⟪B w v, B w' v'⟫_ℂ = ⟪w, w'⟫_ℂ * ⟪v, v'⟫_ℂ
  dense : Dense (Submodule.span ℂ {x | ∃ w v, x = B w v} : Set σ.H)
  map_rho (a : A) (c : C) (w : μ.H) (v : π.H) : σ.ρ (j (a, c)) (B w v) = B (μ.ρ a w) (π.ρ c v)

/-- Exchange of the two factors. -/
def swapCME (A B : Type*) [MulOneClass A] [TopologicalSpace A] [MulOneClass B]
    [TopologicalSpace B] :
    A × B ≃ₜ* B × A :=
  { MulEquiv.prodComm with
    continuous_toFun := continuous_swap
    continuous_invFun := continuous_swap }

/-! ## First properties -/

section Basic

variable {A C L : Type*} [Group A] [TopologicalSpace A] [Group C] [TopologicalSpace C]
  [Group L] [TopologicalSpace L]

/-- An open subgroup of `A × C` contains `K_A × K_C` for open subgroups `K_A`, `K_C`. -/
theorem exists_isOpen_prod_le {U : Subgroup (A × C)} (hU : IsOpen (U : Set (A × C))) :
    ∃ (KA : Subgroup A) (KC : Subgroup C), IsOpen (KA : Set A) ∧ IsOpen (KC : Set C) ∧
      KA.prod KC ≤ U :=
  ⟨U.comap (.inl A C), U.comap (.inr A C), hU.preimage (.prodMk_left _),
    hU.preimage (.prodMk_right _), Subgroup.prod_le_iff.2
      ⟨Subgroup.map_comap_le _ _, Subgroup.map_comap_le _ _⟩⟩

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

/-- Elements acting by scalars on `μ` and on `π` act by the product on `μ ⊠ π`. -/
theorem rho_eq_smul (hB : IsOuterTensor j μ π σ B) {a : A} {c : C} {z w : ℂ} (ha : μ.ρ a = z • 1)
    (hc : π.ρ c = w • 1) : σ.ρ (j (a, c)) = (z * w) • 1 :=
  hB.clm_ext fun x v => by
    rw [hB.map_rho, ha, hc]
    change B (z • x) (w • v) = (z * w) • B x v
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm w z]

/-- A tensor of fixed vectors is fixed. -/
theorem map_mem_fixedSpace (hB : IsOuterTensor j μ π σ B) {KA : Subgroup A} {KC : Subgroup C}
    {w : μ.H} (hw : w ∈ fixedSpace μ KA) {v : π.H} (hv : v ∈ fixedSpace π KC) :
    B w v ∈ fixedSpace σ ((KA.prod KC).map j) := by
  rintro _ ⟨⟨a, c⟩, h, rfl⟩
  rw [hB.map_rho, hw a h.1, hv c h.2]

/-- **Pure tensors are dense in the vectors of `μ ⊠ π` fixed by `K_A × K_C`**, for arbitrary
subgroups `K_A`, `K_C`: if `z` is fixed, then `⟪z, w ⊗ v⟫` does not change when `w` and `v` are
projected to the fixed vectors. -/
theorem fixedSpace_le_topologicalClosure_span (hB : IsOuterTensor j μ π σ B) (KA : Subgroup A)
    (KC : Subgroup C) : fixedSpace σ ((KA.prod KC).map j) ≤
      (Submodule.span ℂ {x | ∃ w ∈ fixedSpace μ KA, ∃ v ∈ fixedSpace π KC, x = B w v}
        ).topologicalClosure := by
  set M := Submodule.span ℂ {x | ∃ w ∈ fixedSpace μ KA, ∃ v ∈ fixedSpace π KC, x = B w v}
  have hMfix : M.topologicalClosure ≤ fixedSpace σ ((KA.prod KC).map j) :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
      rintro _ ⟨w, hw, v, hv, rfl⟩; exact hB.map_mem_fixedSpace hw hv)) (σ.isClosed_fixedSpace _)
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := M.topologicalClosure.exists_add_mem_mem_orthogonal x
  have hzf : z ∈ fixedSpace σ ((KA.prod KC).map j) :=
    (Submodule.add_mem_iff_right _ (hMfix hy)).1 hx
  have : CompleteSpace ↥(fixedSpace μ KA) := (μ.isClosed_fixedSpace KA).completeSpace_coe
  have : CompleteSpace ↥(fixedSpace π KC) := (π.isClosed_fixedSpace KC).completeSpace_coe
  -- `⟪z, σ(j k) x⟫ = ⟪z, x⟫` for `k ∈ K_A × K_C`
  have hinv : ∀ k ∈ KA.prod KC, ∀ x, ⟪z, σ.ρ (j k) x⟫_ℂ = ⟪z, x⟫_ℂ := fun k hk x => by
    conv_lhs => rw [← hzf (j k) ⟨k, hk, rfl⟩]
    exact σ.isUnitary.inner_map_map _ _ _
  have h0 : innerSL ℂ z = 0 := hB.clm_ext fun w v => by
    have h1 := μ.apply_orthogonalProjectionOnto_fixedSpace KA (φ := innerSL ℂ z ∘L hB.right v)
      (fun k hk w => by
        have h := hinv (k, 1) ⟨hk, KC.one_mem⟩ (B w v)
        rwa [hB.map_rho_one_right] at h) w
    have h2 := π.apply_orthogonalProjectionOnto_fixedSpace KC
      (φ := innerSL ℂ z ∘L hB.left ((fixedSpace μ KA).orthogonalProjectionOnto w : μ.H))
      (fun k hk v => by
        have h := hinv (1, k) ⟨KA.one_mem, hk⟩
          (B ((fixedSpace μ KA).orthogonalProjectionOnto w : μ.H) v)
        rwa [hB.map_rho_one_left] at h) v
    refine h1.symm.trans (h2.symm.trans ?_)
    exact Submodule.inner_left_of_mem_orthogonal (M.le_topologicalClosure (Submodule.subset_span
      ⟨_, Submodule.coe_mem _, _, Submodule.coe_mem _, rfl⟩)) hz
  have hz0 : z = 0 := inner_self_eq_zero.1 (DFunLike.congr_fun h0 z)
  rwa [hz0, add_zero]

/-- A tensor of smooth vectors is smooth, if `j` is an open map. -/
theorem map_mem_smoothVectors [IsTopologicalGroup A] [IsTopologicalGroup C] [IsTopologicalGroup L]
    (hB : IsOuterTensor j μ π σ B) (hj : IsOpenMap j)
    {w : μ.H} (hw : w ∈ smoothVectors μ) {v : π.H} (hv : v ∈ smoothVectors π) :
    B w v ∈ smoothVectors σ := by
  obtain ⟨KA, hKA, hw⟩ := (mem_smoothVectors_iff μ).1 hw
  obtain ⟨KC, hKC, hv⟩ := (mem_smoothVectors_iff π).1 hv
  exact (mem_smoothVectors_iff σ).2 ⟨_, hj _ (hKA.prod hKC), hB.map_mem_fixedSpace hw hv⟩

/-- The operator `v ↦ w ⊗ v`, as an intertwining map for `C`. -/
def leftInt (hB : IsOuterTensor j μ π σ B) (w : μ.H) : ContIntertwiningMap π.toContRepresentation
    (σ.toContRepresentation.restrict (j.comp (MonoidHom.inr A C))) where
  toContinuousLinearMap := hB.left w
  isIntertwining' c := ContinuousLinearMap.ext fun v => (hB.map_rho_one_left c w v).symm

/-- The operator `w ↦ w ⊗ v`, as an intertwining map for `A`. -/
def rightInt (hB : IsOuterTensor j μ π σ B) (v : π.H) : ContIntertwiningMap μ.toContRepresentation
    (σ.toContRepresentation.restrict (j.comp (MonoidHom.inl A C))) where
  toContinuousLinearMap := hB.right v
  isIntertwining' a := ContinuousLinearMap.ext fun w => (hB.map_rho_one_right a w v).symm

/-- Transport along a unitary equivalence `σ ≃ σ'`. -/
theorem congr_right (hB : IsOuterTensor j μ π σ B) {σ' : UnitaryRep L} (U : σ.H ≃ₗᵢ[ℂ] σ'.H)
    (hU : ∀ g v, U (σ.ρ g v) = σ'.ρ g (U v)) :
    IsOuterTensor j μ π σ' (B.compr₂ U.toLinearEquiv.toLinearMap) where
  inner_map w w' v v' := (U.inner_map_map _ _).trans (hB.inner_map w w' v v')
  dense := dense_span_of_image_subset (T := U.toLinearEquiv.toLinearMap) U.continuous
    U.surjective.denseRange hB.dense (by
      rintro _ ⟨w, v, rfl⟩
      exact Submodule.subset_span ⟨w, v, rfl⟩)
  map_rho a c w v := (hU _ _).symm.trans (congrArg U (hB.map_rho a c w v))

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

open UniformSpace in
/-- **The outer tensor product** `μ ⊠ π`, on the completed tensor product of the Hilbert spaces. -/
def UnitaryRep.outerTensor (μ : UnitaryRep A) (π : UnitaryRep C) : UnitaryRep (A × C) where
  H := Completion (μ.H ⊗[ℂ] π.H)
  toContRepresentation := μ.toContRepresentation.externalTensorCompletion π.toContRepresentation
  isUnitary := μ.isUnitary.externalTensorCompletion π.isUnitary
  strongCont := ContRepresentation.continuous_externalTensorCompletion_apply μ.strongCont
    π.strongCont μ.isUnitary.exists_norm_le π.isUnitary.exists_norm_le

open UniformSpace TensorProduct in
theorem isOuterTensor_outerTensor (μ : UnitaryRep A) (π : UnitaryRep C) :
    IsOuterTensor (MonoidHom.id (A × C)) μ π (μ.outerTensor π)
      ((TensorProduct.mk ℂ μ.H π.H).compr₂ (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap) where
  inner_map w w' v v' := (Completion.inner_coe (w ⊗ₜ[ℂ] v) (w' ⊗ₜ[ℂ] v')).trans
    (TensorProduct.inner_tmul ℂ w w' v v')
  dense := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.2 ?_
    refine Eq.trans (congrArg (fun S => (Submodule.span ℂ S).topologicalClosure) ?_)
      (dense_span_coe_tmul (𝕜 := ℂ) (E := μ.H) (F := π.H))
    exact Set.ext fun x =>
      ⟨fun ⟨w, v, h⟩ => ⟨(w, v), h.symm⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h.symm⟩⟩
  map_rho a c w v := ContRepresentation.externalTensorCompletion_apply_coe_tmul (a, c) w v

/-- **`μ ⊠ π ≃ π ⊠ μ`**, over the exchange of the two groups. -/
theorem UnitaryRep.outerTensor_comm (μ : UnitaryRep A) (π : UnitaryRep C) :
    ∃ U : (μ.outerTensor π).H ≃ₗᵢ[ℂ] (π.outerTensor μ).H, ∀ a c v,
      U ((μ.outerTensor π).ρ (a, c) v) = (π.outerTensor μ).ρ (c, a) (U v) :=
  ⟨(TensorProduct.commIsometry ℂ μ.H π.H).completion, fun a c v =>
    (TensorProduct.mapLCompletion_commIsometry_completion (μ.ρ a) (π.ρ c) v).symm⟩

/-- **`μ ⊠ (π ⊠ ρ) ≃ (μ ⊠ π) ⊠ ρ`**. -/
theorem UnitaryRep.outerTensor_assoc (μ : UnitaryRep A) (π : UnitaryRep C) (ρ : UnitaryRep L) :
    ∃ U : (μ.outerTensor (π.outerTensor ρ)).H ≃ₗᵢ[ℂ] ((μ.outerTensor π).outerTensor ρ).H,
      ∀ a c l v, U ((μ.outerTensor (π.outerTensor ρ)).ρ (a, c, l) v) =
        ((μ.outerTensor π).outerTensor ρ).ρ ((a, c), l) (U v) := by
  let U := TensorProduct.assocIsometryCompletion ℂ μ.H π.H ρ.H
  refine ⟨U.symm, fun a c l v => U.symm_apply_eq.2 ?_⟩
  have h := TensorProduct.mapLCompletion_mapLCompletion_assocIsometryCompletion (μ.ρ a) (π.ρ c)
    (ρ.ρ l) (U.symm v)
  rw [show TensorProduct.assocIsometryCompletion ℂ μ.H π.H ρ.H (U.symm v) = v from
    U.apply_symm_apply v] at h
  exact h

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

/-- `μ ⊠ π` depends only on the classes of `μ` and `π`. -/
theorem UnitaryRep.outerTensor_congr {μ μ' : UnitaryRep A} {π π' : UnitaryRep C}
    (hμ : μ.IsEquivalent μ') (hπ : π.IsEquivalent π') :
    (μ.outerTensor π).IsEquivalent (μ'.outerTensor π') :=
  (isOuterTensor_outerTensor μ π).isEquivalent Function.surjective_id
    (isOuterTensor_outerTensor μ' π') hμ hπ

/-- `π ⊠ (τ ∘ φ) ≃ (π ⊠ τ) ∘ (id × φ)`. -/
private theorem outerTensor_comap_right {D : Type u} [Group D] [TopologicalSpace D]
    (π : UnitaryRep C) (τ : UnitaryRep L) (φ : D →* L) (hφ : Continuous φ) :
    (π.outerTensor (τ.comap φ hφ)).IsEquivalent
      ((π.outerTensor τ).comap ((MonoidHom.id C).prodMap φ) (continuous_id.prodMap hφ)) := by
  have hB := isOuterTensor_outerTensor π τ
  have hB' : IsOuterTensor (MonoidHom.id (C × D)) π (τ.comap φ hφ)
      ((π.outerTensor τ).comap ((MonoidHom.id C).prodMap φ) (continuous_id.prodMap hφ)) _ :=
    ⟨hB.inner_map, hB.dense, fun c x w v => hB.map_rho c (φ x) w v⟩
  exact (isOuterTensor_outerTensor π _).isEquivalent Function.surjective_id hB' (.refl _) (.refl _)

/-- `(ρ ∘ f) ⊠ μ ≃ (μ ⊠ ρ) ∘ φ` for `φ (x, a) = (a, f x)`. -/
private theorem comap_outerTensor_comm {D : Type u} [Group D] [TopologicalSpace D]
    (μ : UnitaryRep A) (f : D →* L) (hf : Continuous f) (ρ : UnitaryRep L)
    (φ : D × A →* A × L) (hφ : Continuous φ) (h : ∀ x a, φ (x, a) = (a, f x)) :
    ((ρ.comap f hf).outerTensor μ).IsEquivalent ((μ.outerTensor ρ).comap φ hφ) := by
  obtain ⟨B, hB⟩ : ∃ B, IsOuterTensor (MonoidHom.id (A × L)) μ ρ (μ.outerTensor ρ) B :=
    ⟨_, isOuterTensor_outerTensor μ ρ⟩
  have hB' : IsOuterTensor (MonoidHom.id (D × A)) (ρ.comap f hf) μ ((μ.outerTensor ρ).comap φ hφ)
      B.flip :=
    ⟨fun w w' v v' => (hB.inner_map v v' w w').trans (mul_comm _ _), by
      convert hB.dense using 3
      ext x
      exact exists_comm, fun x a w v =>
        (congrArg (fun p => (μ.outerTensor ρ).ρ p (B v w)) (h x a)).trans (hB.map_rho a (f x) v w)⟩
  exact (isOuterTensor_outerTensor _ μ).isEquivalent Function.surjective_id hB' (.refl _) (.refl _)

/-- **`μ ⊠ (π ⊠ ρ) ≃ π ⊠ (μ ⊠ ρ)`**, over the exchange of `A` and `C` and a homomorphism
`f : D → L`. -/
theorem UnitaryRep.outerTensor_left_comm {D : Type u} [Group D] [TopologicalSpace D]
    (μ : UnitaryRep A) (π : UnitaryRep C) (f : D →* L) (hf : Continuous f) (ρ : UnitaryRep L) :
    ∃ U : (μ.outerTensor (π.outerTensor (ρ.comap f hf))).H ≃ₗᵢ[ℂ]
        (π.outerTensor (μ.outerTensor ρ)).H,
      ∀ a c x v, U ((μ.outerTensor (π.outerTensor (ρ.comap f hf))).ρ (a, c, x) v) =
        (π.outerTensor (μ.outerTensor ρ)).ρ (c, a, f x) (U v) := by
  -- `μ ⊠ (π ⊠ ρ) = (π ⊠ ρ) ⊠ μ = π ⊠ (ρ ⊠ μ) = π ⊠ (μ ⊠ ρ)`
  obtain ⟨U₁, h₁⟩ := μ.outerTensor_comm (π.outerTensor (ρ.comap f hf))
  obtain ⟨U₂, h₂⟩ := π.outerTensor_assoc (ρ.comap f hf) μ
  let φ : D × A →* A × L := (MonoidHom.snd D A).prod (f.comp (MonoidHom.fst D A))
  have hφ : Continuous φ := continuous_snd.prodMk (hf.comp continuous_fst)
  obtain ⟨U₃, h₃⟩ := (UnitaryRep.outerTensor_congr (.refl π)
    (comap_outerTensor_comm μ f hf ρ φ hφ fun _ _ => rfl)).trans
      (outerTensor_comap_right π (μ.outerTensor ρ) φ hφ)
  refine ⟨(U₁.trans U₂.symm).trans U₃, fun a c x v => ?_⟩
  have h4 : U₂.symm (U₁ ((μ.outerTensor (π.outerTensor (ρ.comap f hf))).ρ (a, c, x) v)) =
      (π.outerTensor ((ρ.comap f hf).outerTensor μ)).ρ (c, x, a) (U₂.symm (U₁ v)) := by
    rw [U₂.symm_apply_eq, h₂, U₂.apply_symm_apply, h₁]
  exact (congrArg U₃ h4).trans (h₃ (c, x, a) _)

/-- An intertwining map for `G` is one for every group mapping to `G`. -/
private def restrictInt {G D : Type*} [Group G] [Group D] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {τ : ContRepresentation ℂ G H} (P : ContIntertwiningMap τ τ)
    (φ : D →* G) : ContIntertwiningMap (τ.restrict φ) (τ.restrict φ) :=
  ⟨P.toContinuousLinearMap, fun d => P.isIntertwining' (φ d)⟩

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
  let P : ContIntertwiningMap σ.toContRepresentation σ.toContRepresentation :=
    ⟨W.starProjection, fun g =>
      ContinuousLinearMap.ext (σ.isUnitary.starProjection_apply_comm hW g)⟩
  -- the projection `P` onto `W` is a scalar: first in the second variable, then in the first
  have h1 : ∀ w w', ∃ c : ℂ, ∀ v v', ⟪B w' v', W.starProjection (B w v)⟫_ℂ = c * ⟪v', v⟫_ℂ :=
    fun w w' => exists_inner_eq_mul_of_intertwining hπ (σ.isUnitary.restrict _)
      ((restrictInt P _).comp (hB.leftInt w)) (hB.leftInt w')
  obtain ⟨k, hk⟩ : ∃ k : ℂ, ∀ w w', ⟪B w' v₀, W.starProjection (B w v₀)⟫_ℂ = k * ⟪w', w⟫_ℂ :=
    exists_inner_eq_mul_of_intertwining hμ (σ.isUnitary.restrict _)
      ((restrictInt P _).comp (hB.rightInt v₀)) (hB.rightInt v₀)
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

/-- In an irreducible representation, a `G`-stable set with a nonzero element has dense span. -/
private theorem dense_span_of_invariant {G : Type*} [Group G] [TopologicalSpace G]
    {σ : UnitaryRep G} (hσ : σ.IsIrreducible) {S : Set σ.H} (hS : ∀ g, ∀ x ∈ S, σ.ρ g x ∈ S)
    (h0 : ∃ x ∈ S, x ≠ 0) : Dense (Submodule.span ℂ S : Set σ.H) := by
  obtain ⟨x, hx, hx0⟩ := h0
  refine dense_of_invariant σ hσ (fun g => ?_) fun h => hx0 ((Submodule.mem_bot ℂ).1
    (h ▸ Submodule.subset_span hx))
  exact Submodule.span_le (p := (Submodule.span ℂ S).comap (σ.ρ g).toLinearMap).2 fun x hx =>
    Submodule.subset_span (hS g x hx)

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
  obtain ⟨w₁, hw₁, hw10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  -- the closed span of the `w ⊗ v`, `w ∈ W`, is everything
  have hd := dense_span_of_invariant hσ (S := {x | ∃ w ∈ W, ∃ v, x = B w v})
    (fun g x ⟨w, hw, v, h⟩ => by
      obtain ⟨g, rfl⟩ := hj g
      exact ⟨_, hW g.1 w hw, _, h ▸ hB.map_rho g.1 g.2 w v⟩)
    ⟨_, ⟨w₁, hw₁, v₀, rfl⟩, norm_ne_zero_iff.1 (by
      rw [hB.norm_map]
      exact mul_ne_zero (norm_ne_zero_iff.2 hw10) (norm_ne_zero_iff.2 hv₀))⟩
  refine (Submodule.orthogonal_eq_bot_iff).1 ((Submodule.eq_bot_iff _).2 fun w' hw' => ?_)
  -- `w' ⊗ v₀` is orthogonal to all of them if `w' ∈ Wᗮ`
  have h3 : innerSL ℂ (B w' v₀) = 0 := ContinuousLinearMap.ext_on hd (by
      rintro _ ⟨w, hw, v, rfl⟩
      change ⟪B w' v₀, B w v⟫_ℂ = 0
      rw [hB.inner_map, Submodule.inner_left_of_mem_orthogonal hw hw', zero_mul])
  have h4 : ⟪B w' v₀, B w' v₀⟫_ℂ = 0 := DFunLike.congr_fun h3 (B w' v₀)
  rw [hB.inner_map] at h4
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (inner_self_ne_zero.2 hv₀))

/-! ## Recognition of an outer tensor product -/

/-- The operators `π.H → σ.H` which intertwine the actions of `C`. -/
private def intertwiners (σ : UnitaryRep (A × C)) (π : UnitaryRep C) :
    Submodule ℂ (π.H →L[ℂ] σ.H) where
  carrier := {S | ∀ c v, S (π.ρ c v) = σ.ρ (1, c) (S v)}
  zero_mem' := fun c _ => (map_zero (σ.ρ (1, c))).symm
  add_mem' := fun {S S'} hS hS' c v => by
    change S _ + S' _ = σ.ρ (1, c) (S v + S' v)
    rw [hS, hS', map_add]
  smul_mem' := fun z S hS c v => by
    change z • S _ = σ.ρ (1, c) (z • S v)
    rw [hS, map_smul]

private theorem isClosed_intertwiners (σ : UnitaryRep (A × C)) (π : UnitaryRep C) :
    IsClosed (intertwiners σ π : Set (π.H →L[ℂ] σ.H)) := by
  simp only [intertwiners, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk,
    AddSubsemigroup.coe_set_mk, Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun v => isClosed_eq
    (ContinuousLinearMap.apply ℂ σ.H (π.ρ c v)).continuous
    ((σ.ρ (1, c)).continuous.comp (ContinuousLinearMap.apply ℂ σ.H v).continuous)

/-- Schur's lemma: `⟪S v, S' v'⟫ = ⟪S v₀, S' v₀⟫ ⟪v, v'⟫` for a unit vector `v₀`. -/
private theorem inner_intertwiners {σ : UnitaryRep (A × C)} {π : UnitaryRep C}
    (hπ : π.IsIrreducible) {v₀ : π.H} (hv₀ : ‖v₀‖ = 1) (S S' : intertwiners σ π) (v v' : π.H) :
    ⟪S.val v, S'.val v'⟫_ℂ = ⟪S.val v₀, S'.val v₀⟫_ℂ * ⟪v, v'⟫_ℂ := by
  let I (S : intertwiners σ π) : ContIntertwiningMap π.toContRepresentation
      (σ.toContRepresentation.restrict (MonoidHom.inr A C)) :=
    ⟨S.val, fun c => ContinuousLinearMap.ext (S.property c)⟩
  obtain ⟨c, hc⟩ := exists_inner_eq_mul_of_intertwining hπ (σ.isUnitary.restrict _) (I S') (I S)
  have h : ∀ v v', ⟪S.val v, S'.val v'⟫_ℂ = c * ⟪v, v'⟫_ℂ := fun v v' => hc v' v
  rw [h, h, inner_self_eq_norm_sq_to_K, hv₀]
  simp

/-- Evaluation at a unit vector is an isometry on the intertwining operators. -/
private def evalIsometry {σ : UnitaryRep (A × C)} {π : UnitaryRep C} (hπ : π.IsIrreducible)
    {v₀ : π.H} (hv₀ : ‖v₀‖ = 1) : intertwiners σ π →ₗᵢ[ℂ] σ.H where
  toFun S := S.val v₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' S := by
    change ‖S.val v₀‖ = ‖S.val‖
    refine le_antisymm ((S.val.le_opNorm v₀).trans_eq (by rw [hv₀, mul_one]))
      (S.val.opNorm_le_bound (norm_nonneg _) fun v => ?_)
    have h := inner_intertwiners hπ hv₀ S S v v
    simp only [inner_self_eq_norm_sq_to_K] at h
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_)
    rw [mul_pow]
    exact_mod_cast h

/-- `A` acts on the intertwining operators by composition.  With the inner product
`⟪S v₀, S' v₀⟫` this is a unitary representation `μ`. -/
private theorem exists_rep_intertwiners {σ : UnitaryRep (A × C)} {π : UnitaryRep C}
    (hπ : π.IsIrreducible) {v₀ : π.H} (hv₀ : ‖v₀‖ = 1) :
    ∃ (μ : UnitaryRep A) (e : intertwiners σ π ≃ₗ[ℂ] μ.H),
      (∀ S S', ⟪e S, e S'⟫_ℂ = ⟪S.val v₀, S'.val v₀⟫_ℂ) ∧
      ∀ a c (w : μ.H) v, σ.ρ (a, c) ((e.symm w).val v) = (e.symm (μ.ρ a w)).val (π.ρ c v) := by
  have : CompleteSpace (intertwiners σ π) := (isClosed_intertwiners σ π).completeSpace_coe
  let ev := evalIsometry (σ := σ) hπ hv₀
  let E : Submodule ℂ σ.H := LinearMap.range ev.toLinearMap
  have hEc : IsClosed (E : Set σ.H) := by
    have h : (E : Set σ.H) = Set.range ev := LinearMap.coe_range _
    rw [h]
    exact ev.isometry.isClosedEmbedding.isClosed_range
  let σA : UnitaryRep A := σ.comap (MonoidHom.inl A C) (continuous_id.prodMk continuous_const)
  have hcomm : ∀ a c x, σ.ρ (a, 1) (σ.ρ (1, c) x) = σ.ρ (a, c) x := fun a c x => by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  have hcomm' : ∀ a c x, σ.ρ (1, c) (σ.ρ (a, 1) x) = σ.ρ (a, c) x := fun a c x => by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  let act (a : A) (S : intertwiners σ π) : intertwiners σ π :=
    ⟨σ.ρ (a, 1) ∘L S.val, fun c v => by
      change σ.ρ (a, 1) (S.val (π.ρ c v)) = σ.ρ (1, c) (σ.ρ (a, 1) (S.val v))
      rw [S.property, hcomm, hcomm']⟩
  have hEi : ∀ a, ∀ x ∈ E, σA.ρ a x ∈ E := by
    rintro a _ ⟨S, rfl⟩
    exact ⟨act a S, rfl⟩
  let e : intertwiners σ π ≃ₗ[ℂ] E := LinearEquiv.ofInjective ev.toLinearMap ev.injective
  refine ⟨σA.subrep E hEc hEi, e, fun _ _ => rfl, fun a c w v => ?_⟩
  obtain ⟨S, rfl⟩ := e.surjective w
  have h1 : e.symm ((σA.subrep E hEc hEi).ρ a (e S)) = act a S := e.symm_apply_eq.2 rfl
  have h2 : e.symm (e S) = S := e.symm_apply_apply S
  refine (congrArg (fun S' : intertwiners σ π => σ.ρ (a, c) (S'.val v)) h2).trans
    (Eq.trans ?_ (congrArg (fun S' : intertwiners σ π => S'.val (π.ρ c v)) h1).symm)
  change _ = σ.ρ (a, 1) (S.val (π.ρ c v))
  rw [S.property, hcomm]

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
  obtain ⟨μ, e, he, hrho⟩ := exists_rep_intertwiners (σ := σ) hπ hv₀
  let B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] σ.H :=
    (ContinuousLinearMap.coeLM ℂ).comp ((intertwiners σ π).subtype.comp e.symm.toLinearMap)
  have hB : IsOuterTensor (MonoidHom.id (A × C)) μ π σ B :=
    { inner_map := fun w w' v v' => by
        refine (inner_intertwiners hπ hv₀ (e.symm w) (e.symm w') v v').trans ?_
        rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      dense := by
        refine dense_span_of_invariant hσ ?_ ⟨_, ⟨e ⟨T.toContinuousLinearMap, hT⟩, v₀, rfl⟩, ?_⟩
        · rintro g _ ⟨w, v, rfl⟩
          exact ⟨_, _, hrho g.1 g.2 w v⟩
        · change (e.symm (e _)).val v₀ ≠ 0
          rw [e.symm_apply_apply]
          exact norm_ne_zero_iff.1 (((T.norm_map v₀).trans hv₀).trans_ne one_ne_zero)
      map_rho := hrho }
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
  have h3 : ∀ z : ℂ, (k : ℝ)⁻¹ • k • z = z := fun z => inv_smul_smul₀ (a := (k : ℝ))
    (by exact_mod_cast hk0.ne') z
  rw [hk, integral_smul_nnreal_measure, h3, ← integral_prod_mul]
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
