/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusPair
import GSpinGGP.Literature.Cartan

/-!
# Checks of `waldspurger2003_cartan`

* (V) `cartan_check_line`: for `dim V = 1` (`n = 0`, `W = V`) every element of `GSpin(V)` acts
  trivially on `V`, so it is diagonal, and the conclusion holds with `Γ = {1}`; proved without the
  axiom.  The group `GSpin(V) = F^×` is not compact: the centre is carried by `a`, not by `Γ`.
* (V) `cartan_check_split_plane`: for a hyperbolic plane (`n = 1`, `W = 0`) the group is the torus
  of the frame, and the conclusion holds with `Γ = {1}`; proved without the axiom.  The chamber
  is the whole torus here, which is why the axiom asks `‖tᵢ‖ ≤ 1` only for `W ≠ 0`.
* (C) `cartan_frame_swap`: the hypotheses are symmetric under the exchange of `e` and `f`,
  so the axiom gives the decomposition for the opposite chamber as well, as it should (`g ↦ g⁻¹`).

Not covered: proper chambers (`n = 1`, `W ≠ 0`, or `n ≥ 2`), where the axiom has content.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP.AxiomRedTeam

open Steinberg

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The conclusion of `waldspurger2003_cartan`. -/
def CartanConclusion (Q : QuadraticForm F V) (W : Submodule F V) {n : ℕ} (e f : Fin n → V) : Prop :=
  ∃ Γ : Set ↥(GSpin Q), IsCompact Γ ∧ ∀ g : ↥(GSpin Q), ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ,
    ∃ (a : ↥(GSpin Q)) (t : Fin n → Fˣ), IsHypFrame.IsDiag Q W e f a t ∧
      (∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖ ∧ ‖(t i : F)‖ * ‖(t j : F)‖ ≤ 1) ∧
      (W ≠ ⊥ → ∀ i, ‖(t i : F)‖ ≤ 1) ∧ g = γ₁ * a * γ₂

/-- The axiom is the implication from its hypotheses to `CartanConclusion`. -/
theorem cartanConclusion_of_axiom (Q : QuadraticForm F V) (hQ : IsNondeg Q) {W : Submodule F V}
    {n : ℕ} {e f : Fin n → V} (hF : IsHypFrame Q W e f) (hW : (Q.restrict W).Anisotropic) :
    CartanConclusion Q W e f :=
  waldspurger2003_cartan Q hQ hF hW

/-- **(V) The conclusion for `dim V = 1`**, without the axiom. -/
theorem cartan_check_line (Q : QuadraticForm F V) (h1 : finrank F V = 1) (e f : Fin 0 → V) :
    CartanConclusion Q ⊤ e f := by
  refine ⟨{1}, isCompact_singleton, fun g => ⟨1, rfl, 1, rfl, g, Fin.elim0, ⟨fun w _ => ?_,
    fun i => i.elim0⟩, fun i => i.elim0, fun _ i => i.elim0, by simp⟩⟩
  obtain ⟨c, hc⟩ := (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1
    (specP Q g : V →ₗ[F] V)).exists
  have hd := det_specP g
  rw [hc, LinearMap.det_smul, h1, pow_one, LinearMap.det_id, mul_one] at hd
  have := LinearMap.congr_fun hc w
  rwa [hd, one_smul] at this

/-- **(V) The conclusion for a hyperbolic plane**, without the axiom: isometries of determinant `1`
of a hyperbolic plane are diagonal. -/
theorem cartan_check_split_plane (Q : QuadraticForm F V) (hQ : IsNondeg Q)
    (h2 : finrank F V = 2) {e f : Fin 1 → V} (hF : IsHypFrame Q ⊥ e f) :
    CartanConclusion Q ⊥ e f := by
  -- it is enough that `P(g) e = t e` with `t ≠ 0`, `P(g) f = t⁻¹ f`
  suffices h : ∀ g : ↥(GSpin Q), ∃ t : Fˣ, specP Q g (e 0) = (t : F) • e 0 ∧
      specP Q g (f 0) = ((t⁻¹ : Fˣ) : F) • f 0 by
    refine ⟨{1}, isCompact_singleton, fun g => ?_⟩
    obtain ⟨t, ht⟩ := h g
    refine ⟨1, rfl, 1, rfl, g, fun _ => t, ⟨fun w hw => ?_, fun i => ?_⟩, fun i j hij => ?_,
      fun hW => absurd rfl hW, by simp⟩
    · rw [(Submodule.mem_bot F).1 hw, map_zero]
    · rw [Subsingleton.elim i 0]; exact ht
    · exact absurd (Subsingleton.elim i j) hij.ne
  intro g
  have hexp : ∀ v : V, v = polar Q v (f 0) • e 0 + polar Q v (e 0) • f 0 := fun v => by
    have h := (Submodule.mem_bot F).1 (hF.proj_mem v)
    simpa [IsHypFrame.frameSum] using sub_eq_zero.1 h
  have hpol : ∀ u v, polar Q (specP Q g u) (specP Q g v) = polar Q u v := fun u v => by
    simp only [polar, ← map_add, specP_isometry]
  have hef := hpol (e 0) (f 0)
  have hee := hpol (e 0) (e 0)
  have hff := hpol (f 0) (f 0)
  rw [hF.polar_ef_self] at hef
  rw [hF.polar_ee] at hee
  rw [hF.polar_ff] at hff
  have he := hexp (specP Q g (e 0))
  have hf := hexp (specP Q g (f 0))
  set a := polar Q (specP Q g (e 0)) (f 0)
  set b := polar Q (specP Q g (e 0)) (e 0)
  set c := polar Q (specP Q g (f 0)) (f 0)
  set d := polar Q (specP Q g (f 0)) (e 0)
  have hbil : ∀ x y x' y' : F, polar Q (x • e 0 + y • f 0) (x' • e 0 + y' • f 0) =
      x * y' + y * x' := fun x y x' y' => by
    simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, hF.polar_ee,
      hF.polar_ff, hF.polar_ef_self, hF.polar_fe, smul_eq_mul, ite_true]
    ring
  rw [he, hf, hbil] at hef
  rw [he, hbil] at hee
  rw [hf, hbil] at hff
  have h2F : (2 : F) ≠ 0 := two_ne_zero
  have hab : a * b = 0 :=
    (mul_eq_zero.1 (show 2 * (a * b) = 0 by linear_combination hee)).resolve_left h2F
  have hcd : c * d = 0 :=
    (mul_eq_zero.1 (show 2 * (c * d) = 0 by linear_combination hff)).resolve_left h2F
  rcases mul_eq_zero.1 hab with h0 | h0
  · -- the exchange of the two lines has determinant `-1`
    exfalso
    rw [h0, zero_mul, zero_add] at hef
    have hb0 : b ≠ 0 := left_ne_zero_of_mul_eq_one hef
    have hd0 : d = 0 := (mul_eq_zero.1 hcd).resolve_left (right_ne_zero_of_mul_eq_one hef)
    obtain ⟨hv, hre, hrf⟩ := quadReflection_hypPair (hF.apply_e_eq_zero 0) (hF.apply_f_eq_zero 0)
      (hF.polar_ef_self 0) hb0
    have hP : (specP Q g : V →ₗ[F] V) = quadReflection Q (e 0 - b • f 0) := by
      refine hF.linearMap_ext (fun w hw => ?_) (fun k => ?_) (fun k => ?_)
      · rw [(Submodule.mem_bot F).1 hw, map_zero, map_zero]
      · rw [Subsingleton.elim k 0, hre, LinearEquiv.coe_coe, he, h0, zero_smul, zero_add]
      · rw [Subsingleton.elim k 0, hrf, LinearEquiv.coe_coe, hf, hd0, zero_smul, add_zero,
          eq_inv_of_mul_eq_one_right hef]
    have hdet := det_specP g
    rw [hP, det_quadReflection (by rw [hv]; exact neg_ne_zero.2 hb0)] at hdet
    exact h2F (by linear_combination -hdet)
  · rw [h0, zero_mul, add_zero] at hef
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hef
    have hc0 : c = 0 := (mul_eq_zero.1 hcd).resolve_right (right_ne_zero_of_mul_eq_one hef)
    refine ⟨Units.mk0 a ha0, ?_, ?_⟩
    · rw [he, h0, zero_smul, add_zero, Units.val_mk0]
    · rw [hf, hc0, zero_smul, zero_add, Units.val_inv_eq_inv_val, Units.val_mk0,
        eq_inv_of_mul_eq_one_right hef]

omit [PAdicField F] [FiniteDimensional F V] in
/-- **(C)** The hypotheses are symmetric under the exchange of `e` and `f`. -/
theorem cartan_frame_swap {Q : QuadraticForm F V} {W : Submodule F V} {n : ℕ} {e f : Fin n → V}
    (hF : IsHypFrame Q W e f) : IsHypFrame Q W f e where
  polar_ee := hF.polar_ff
  polar_ff := hF.polar_ee
  polar_ef i j := (hF.polar_fe i j).trans (if_congr eq_comm rfl rfl)
  mem_iff v := (hF.mem_iff v).trans (forall_congr' fun _ => and_comm)

end GSpinGGP.AxiomRedTeam
