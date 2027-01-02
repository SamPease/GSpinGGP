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
one frame to the other (`IsHypFrame.exists_isometryEquiv_extend`, in
`Foundations/QuadraticForms.lean`).  Such an isometry carries the flag of the frame to the flag of
the frame (`IsHypFrame.stepFlag_map`) and the embedding `GL_n × GSpin(V') → GSpin(V)` to the
corresponding one (`map_glLeviHom`).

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
