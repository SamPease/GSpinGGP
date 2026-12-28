/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HypFrame
import GSpinGGP.Foundations.QuadraticForms
import GSpinGGP.Foundations.WittFrame

/-!
# Enlarging a hyperbolic frame

* `IsHypFrame.append`: a frame `(e, f)` of `(V, Q)` with orthogonal complement `U`, preceded by a
  frame of `U`, is a frame of `V`.
* `IsHypFrame.exists_anisotropic`: for nondegenerate `Q` the complement `U` has a frame with
  anisotropic complement, so every frame extends to a maximal one.
* `IsHypFrame.inl`: a frame of `V₁` is a frame of `V₁ ⊕ V₂`, with complement `W ⊕ V₂`.

Algebra over a field; characteristic `≠ 2` where stated.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

namespace IsHypFrame

variable {Q : QuadraticForm K V} {U : Submodule K V} {n s : ℕ} {e f : Fin n → V}

theorem append (hF : IsHypFrame Q U e f) {W : Submodule K ↥U} {e₁ f₁ : Fin s → ↥U}
    (h₁ : IsHypFrame (Q.restrict U) W e₁ f₁) :
    IsHypFrame Q (W.map U.subtype) (Fin.append (fun i => (e₁ i : V)) e)
      (Fin.append (fun i => (f₁ i : V)) f) := by
  have hU : ∀ (u : ↥U) i, polar Q (u : V) (e i) = 0 ∧ polar Q (u : V) (f i) = 0 := fun u =>
    (hF.mem_iff _).1 u.2
  have hU' : ∀ (u : ↥U) i, polar Q (e i) (u : V) = 0 ∧ polar Q (f i) (u : V) = 0 := fun u i => by
    rw [polar_comm, polar_comm Q (f i)]; exact hU u i
  have hr : ∀ x y : ↥U, polar Q (x : V) (y : V) = polar (Q.restrict U) x y := fun _ _ => rfl
  have hne : ∀ (i : Fin s) (j : Fin n), Fin.castAdd n i ≠ Fin.natAdd s j := fun i j h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun v => ⟨?_, fun h => ?_⟩⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right, hU, hU', hr, hF.polar_ee, h₁.polar_ee]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right, hU, hU', hr, hF.polar_ff, h₁.polar_ff]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right, hU, hU', hr, hF.polar_ef, h₁.polar_ef,
        Fin.castAdd_inj, Fin.natAdd_inj, hne, Ne.symm (hne _ _), ite_false]
  · rintro ⟨w, hw, rfl⟩ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact (h₁.mem_iff w).1 hw i
    · simp only [Fin.append_right]; exact hU w i
  · have hv : v ∈ U := (hF.mem_iff v).2 fun i => by
      simpa only [Fin.append_right] using h (Fin.natAdd s i)
    exact ⟨⟨v, hv⟩, (h₁.mem_iff _).2 fun i => by
      have := h (Fin.castAdd n i)
      simp only [Fin.append_left] at this
      exact this, rfl⟩

/-- The complement of a frame of a nondegenerate space has a frame with anisotropic complement. -/
theorem exists_anisotropic [Invertible (2 : K)] [FiniteDimensional K V] (hQ : IsNondeg Q)
    (hF : IsHypFrame Q U e f) :
    ∃ (s : ℕ) (W : Submodule K ↥U) (e₁ f₁ : Fin s → ↥U), IsHypFrame (Q.restrict U) W e₁ f₁ ∧
      ((Q.restrict U).restrict W).Anisotropic := by
  have hrad : (Q.restrict U).radical = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : ∀ y : ↥U, polar Q (x : V) (y : V) = 0 := fun y =>
      LinearMap.congr_fun hx.2 y
    refine (Submodule.mem_bot K).2 (Subtype.ext (hQ.1 _ fun v => ?_))
    have h0 : polar Q (x : V) v = 0 := by
      have h1 := (hF.mem_iff _).1 x.2
      rw [← sub_add_cancel v (frameSum Q e f v), polar_add_right, hx' ⟨_, hF.proj_mem v⟩, zero_add,
        frameSum, ← polarBilin_apply_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_add, map_smul, map_smul, polarBilin_apply_apply, polarBilin_apply_apply, (h1 j).1,
        (h1 j).2, smul_zero, smul_zero, add_zero]
    rw [polar_eq_two_mul_bform] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Invertible.ne_zero 2)
  obtain ⟨s, e₁, f₁, -, hee, hff, hef, han⟩ := QuadraticForm.exists_hypSystem_anisotropic _ hrad
  exact ⟨s, orthFrame _ e₁ f₁, e₁, f₁, isHypFrame_orthFrame hee hff hef, fun x hx =>
    Subtype.ext (han x (mem_orthFrame.1 x.2) hx)⟩

/-- A frame of `V₁` is a frame of `V₁ ⊕ V₂`, with complement `W ⊕ V₂`. -/
theorem inl {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} (Q₂ : QuadraticForm K V₂) {W : Submodule K V₁} {e f : Fin n → V₁}
    (hF : IsHypFrame Q₁ W e f) :
    IsHypFrame (Q₁.prod Q₂) (W.prod ⊤) (fun i => (e i, (0 : V₂))) fun i => (f i, (0 : V₂)) where
  polar_ee i j := by simpa [polar] using hF.polar_ee i j
  polar_ff i j := by simpa [polar] using hF.polar_ff i j
  polar_ef i j := by simpa [polar] using hF.polar_ef i j
  mem_iff v := by
    have h : ∀ w : V₁, polar (Q₁.prod Q₂) v (w, 0) = polar Q₁ v.1 w := fun w => by simp [polar]
    simp only [Submodule.mem_prod, Submodule.mem_top, and_true, h]
    exact hF.mem_iff v.1

end IsHypFrame

end GSpinGGP
