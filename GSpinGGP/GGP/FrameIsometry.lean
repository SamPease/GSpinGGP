/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLift
import GSpinGGP.GGP.LeviDiagConj
import GSpinGGP.GGP.GSpinIsomAut

/-!
# Isometries between spaces with hyperbolic frames

A space `V` with a hyperbolic frame `e, f` of `n` pairs and complement `V'` is `V' ⊥ H^n`.  So for
two such spaces an isometry of the complements extends to an isometry of the spaces which carries
one frame to the other (`IsHypFrame.exists_isometryEquiv_extend`).  Such an isometry carries the flag
of the frame to the flag of the frame (`IsHypFrame.stepFlag_map`) and the embedding
`GL_n × GSpin(V') → GSpin(V)` to the corresponding one (`map_glLeviHom`).

Unified: any field with `2` invertible.
-/

noncomputable section

open QuadraticMap Module

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V V' V₂ V₂' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₂'] [Module K V₂']
  {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} {Q₂ : QuadraticForm K V₂}
  {Q₂' : QuadraticForm K V₂'} {j : Q' →qᵢ Q} {j₂ : Q₂' →qᵢ Q₂} {n : ℕ} {e f : Fin n → V}
  {e₂ f₂ : Fin n → V₂}

namespace IsHypFrame

/-- `(y, a, b) ↦ j y + ∑ aᵢ eᵢ + ∑ bᵢ fᵢ`. -/
private def frameMap (j : Q' →qᵢ Q) (e f : Fin n → V) : V' × (Fin n → K) × (Fin n → K) →ₗ[K] V :=
  j.toLinearMap.coprod ((Fintype.linearCombination K e).coprod (Fintype.linearCombination K f))

omit [Invertible (2 : K)] in
private theorem frameMap_apply (y : V') (a b : Fin n → K) :
    frameMap j e f (y, a, b) = j y + (∑ i, a i • e i + ∑ i, b i • f i) := rfl

omit [Invertible (2 : K)] in
private theorem polar_frameMap_e (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (y : V') (a b : Fin n → K) (i : Fin n) : polar Q (frameMap j e f (y, a, b)) (e i) = b i := by
  rw [frameMap_apply, polar_add_left, hF.polar_map_e, zero_add, ← Finset.sum_add_distrib,
    hF.polar_sum_e]

omit [Invertible (2 : K)] in
private theorem polar_frameMap_f (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (y : V') (a b : Fin n → K) (i : Fin n) : polar Q (frameMap j e f (y, a, b)) (f i) = a i := by
  rw [frameMap_apply, polar_add_left, hF.polar_map_f, zero_add, ← Finset.sum_add_distrib,
    hF.polar_sum_f]

private theorem frameMap_bijective (hQ' : IsNondeg Q')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) :
    Function.Bijective (frameMap j e f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨y, a, b⟩ h
    have ha : a = 0 := funext fun i => by
      rw [← hF.polar_frameMap_f y a b i, h]; simp
    have hb : b = 0 := funext fun i => by
      rw [← hF.polar_frameMap_e y a b i, h]; simp
    subst ha hb
    have hy : j y = 0 := by simpa [frameMap_apply] using h
    rw [injective_of_isNondeg j hQ' (hy.trans (map_zero j).symm)]
    rfl
  · intro v
    obtain ⟨y, hy⟩ := hF.proj_mem v
    refine ⟨(y, fun i => polar Q v (f i), fun i => polar Q v (e i)), ?_⟩
    have hy' : j y = v - frameSum Q e f v := hy
    rw [frameMap_apply, ← Finset.sum_add_distrib, hy']
    exact sub_add_cancel _ _

/-- `Q(j y + ∑ aᵢ eᵢ + ∑ bᵢ fᵢ) = Q'(y) + ∑ aᵢ bᵢ`. -/
private theorem apply_frameMap (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) (y : V')
    (a b : Fin n → K) : Q (frameMap j e f (y, a, b)) = Q' y + ∑ i, a i * b i := by
  refine mul_left_cancel₀ (Invertible.ne_zero (2 : K)) ?_
  have h1 : ∀ v, 2 * Q v = polar Q v v := fun v => by
    rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : ∀ x : V, polar Q x (frameMap j e f (y, a, b)) =
      polar Q x (j y) + (∑ i, a i * polar Q x (e i) + ∑ i, b i * polar Q x (f i)) := fun x => by
    rw [frameMap_apply, polar_add_right, polar_add_right]
    simp only [← polarBilin_apply_apply, map_sum, map_smul, smul_eq_mul]
  have h3 : polar Q (frameMap j e f (y, a, b)) (j y) = 2 * Q' y := by
    rw [polar_comm, h2, ← j.map_app, h1 (j y)]
    simp [hF.polar_map_e, hF.polar_map_f]
  rw [h1, h2, h3]
  simp only [hF.polar_frameMap_e, hF.polar_frameMap_f]
  rw [mul_add, two_mul (∑ i, a i * b i)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **An isometry of the complements extends to an isometry carrying one frame to the other.**
(`exists_isometryEquiv` is the case of two frames in one space, without control of the
complements.) -/
theorem exists_isometryEquiv_extend (hQ' : IsNondeg Q') (hQ₂' : IsNondeg Q₂')
    (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (hF₂ : IsHypFrame Q₂ (LinearMap.range j₂.toLinearMap) e₂ f₂) (β : Q'.IsometryEquiv Q₂') :
    ∃ γ : Q.IsometryEquiv Q₂, (∀ y, γ (j y) = j₂ (β y)) ∧ (∀ i, γ (e i) = e₂ i) ∧
      ∀ i, γ (f i) = f₂ i := by
  let E := LinearEquiv.ofBijective _ (hF.frameMap_bijective hQ')
  let E₂ := LinearEquiv.ofBijective _ (hF₂.frameMap_bijective hQ₂')
  let L : V ≃ₗ[K] V₂ := E.symm.trans ((β.toLinearEquiv.prodCongr (.refl K _)).trans E₂)
  have hL : ∀ y a b, L (frameMap j e f (y, a, b)) = frameMap j₂ e₂ f₂ (β y, a, b) := fun y a b => by
    change E₂ ((β.toLinearEquiv.prodCongr (.refl K _)) (E.symm (E (y, a, b)))) = _
    rw [E.symm_apply_apply]
    rfl
  refine ⟨⟨L, fun v => ?_⟩, fun y => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨⟨y, a, b⟩, rfl⟩ := (hF.frameMap_bijective hQ').2 v
    change Q₂ (L _) = _
    rw [hL, hF₂.apply_frameMap, hF.apply_frameMap, β.map_app]
  · have h := hL y 0 0
    change L _ = _
    simpa [frameMap_apply] using h
  · have h := hL 0 (Pi.single i 1) 0
    change L _ = _
    simpa [frameMap_apply, Pi.single_apply, ite_smul] using h
  · have h := hL 0 0 (Pi.single i 1)
    change L _ = _
    simpa [frameMap_apply, Pi.single_apply, ite_smul] using h

/-- An isometry carrying `e` to `e₂` carries the flag `0 ⊂ ⟨e⟩` to the flag `0 ⊂ ⟨e₂⟩`. -/
theorem stepFlag_map {W : Submodule K V} {W₂ : Submodule K V₂} {e f : Fin (n + 1) → V}
    {e₂ f₂ : Fin (n + 1) → V₂} (hF : IsHypFrame Q W e f) (hF₂ : IsHypFrame Q₂ W₂ e₂ f₂)
    (γ : Q.IsometryEquiv Q₂) (he : ∀ i, γ (e i) = e₂ i) : hF.stepFlag.map γ = hF₂.stepFlag := by
  have h : (Submodule.span K (Set.range e)).map (γ.toLinearEquiv : V →ₗ[K] V₂) =
      Submodule.span K (Set.range e₂) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext he))
  simp only [stepFlag, IsotropicFlag.map]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Submodule.map_bot _
  · rw [Fin.fin_one_eq_zero i]
    exact h

end IsHypFrame

variable [FiniteDimensional K V] [FiniteDimensional K V'] [FiniteDimensional K V₂]
  [FiniteDimensional K V₂']

/-- The lift of `GL_n` to `GSpin(V)` commutes with isometries of frames. -/
theorem map_glLift {W : Submodule K V} {W₂ : Submodule K V₂} (hQ : IsNondeg Q) (hQ₂ : IsNondeg Q₂)
    (hF : IsHypFrame Q W e f) (hF₂ : IsHypFrame Q₂ W₂ e₂ f₂) (γ : Q.IsometryEquiv Q₂)
    (he : ∀ i, γ (e i) = e₂ i) (hf : ∀ i, γ (f i) = f₂ i) (g : GL (Fin n) K) :
    GSpin.map γ.toIsometry hQ (glLift hQ hF g) = glLift hQ₂ hF₂ g := by
  have hs : ∀ v, specP Q₂ (GSpin.map γ.toIsometry hQ (glLift hQ hF g)) (γ v) =
      γ (specP Q (glLift hQ hF g) v) := specP_map_apply γ.toIsometry hQ _
  have hsum : ∀ (c : Fin n → K) (u : Fin n → V), γ (∑ i, c i • u i) = ∑ i, c i • γ (u i) :=
    fun c u => by
      change γ.toLinearEquiv _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul γ.toLinearEquiv _ _
  refine ((glLift_eq_iff _ _).2 ⟨fun k => ?_, fun k => ?_, fun w hw => ?_, ?_⟩).symm
  · rw [← he, hs, specP_glLift_e, hsum]
    simp only [he]
  · rw [← hf, hs, specP_glLift_f, hsum]
    simp only [hf]
    exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  · have hw' : γ.symm w ∈ W := (hF.mem_iff _).2 fun i => by
      have h := (hF₂.mem_iff w).1 hw i
      rw [← he, ← hf] at h
      rw [← polar_isometry γ.toIsometry, ← polar_isometry γ.toIsometry]
      change polar Q₂ (γ (γ.symm w)) (γ (e i)) = 0 ∧ polar Q₂ (γ (γ.symm w)) (γ (f i)) = 0
      rwa [γ.apply_symm_apply]
    rw [← γ.apply_symm_apply w, hs, specP_glLift_of_mem hQ hF g hw']
  · obtain ⟨c, hc⟩ := (isGLLift_glLift hQ hF g).exists_eq
    refine ⟨fun i => CliffordAlgebra.map γ.toIsometry (c i), ?_⟩
    rw [GSpin.coe_map, hc, map_add, map_one, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, CliffordAlgebra.map_apply_ι]
    exact congrArg (fun v => CliffordAlgebra.ι Q₂ v * _) (he i)

/-- **The Levi embedding `GL_n × GSpin(V') → GSpin(V)` commutes with isometries of frames.** -/
theorem map_glLeviHom (hQ : IsNondeg Q) (hQ' : IsNondeg Q') (hQ₂ : IsNondeg Q₂)
    (hQ₂' : IsNondeg Q₂') (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (hF₂ : IsHypFrame Q₂ (LinearMap.range j₂.toLinearMap) e₂ f₂) (β : Q'.IsometryEquiv Q₂')
    (γ : Q.IsometryEquiv Q₂) (hj : ∀ y, γ (j y) = j₂ (β y)) (he : ∀ i, γ (e i) = e₂ i)
    (hf : ∀ i, γ (f i) = f₂ i) (x : GL (Fin n) K × GSpin Q') :
    GSpin.map γ.toIsometry hQ (glLeviHom hQ hQ' hF x) =
      glLeviHom hQ₂ hQ₂' hF₂ (x.1, GSpin.map β.toIsometry hQ' x.2) := by
  have h : γ.toIsometry.comp j = j₂.comp β.toIsometry := QuadraticMap.Isometry.ext hj
  rw [← Prod.mk.eta (p := x), glLeviHom_apply, glLeviHom_apply, map_mul,
    map_glLift hQ hQ₂ hF hF₂ γ he hf, ← GSpin.map_comp _ _ hQ' hQ, ← GSpin.map_comp _ _ hQ' hQ₂', h]

end GSpinGGP
