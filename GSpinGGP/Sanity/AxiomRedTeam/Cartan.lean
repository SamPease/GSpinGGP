/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.Cartan

/-!
# Checks of `waldspurger2003_cartan`

* (V) `cartan_check_line`: for `dim V = 1` (`n = 0`, `W = V`) every element of `GSpin(V)` acts
  trivially on `V`, so it is diagonal, and the conclusion holds with `Γ = {1}`; proved without the
  axiom.  The group `GSpin(V) = F^×` is not compact: the centre is carried by `a`, not by `Γ`.
* (V) `cartan_check_split_plane`: for a hyperbolic plane (`n = 1`, `W = 0`) the group is the torus
  of the frame, and the conclusion holds with `Γ = {1}`; proved without the axiom.  The chamber
  is the whole torus here, which is why the axiom asks `‖tᵢ‖ ≤ 1` only for `W ≠ 0`.
* (V) `cartan_check_torus_rank_one`: for `n = 1` and `W ≠ 0`, where the chamber `‖t₀‖ ≤ 1` is
  proper, the conclusion holds for the elements of the torus of the frame, with `Γ` finite; proved
  without the axiom.
* (C) `cartan_opposite_chamber`: the axiom for the frame `(f, e)` is the decomposition over the
  opposite chamber of `(e, f)`, as it should be (`g ↦ g⁻¹`).
* Automation: in the degenerate instances the axiom does not close `False`.

Not covered: the full group in a case with a proper chamber (`n = 1`, `W ≠ 0`, or `n ≥ 2`).
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP.AxiomRedTeam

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

/-- **(V) Rank one with `W ≠ 0`, on the torus of the frame**, without the axiom: every diagonal
element is `γ₁ a γ₂` with `a` diagonal in the chamber `‖t₀‖ ≤ 1` and `γ₁, γ₂` in a finite set (a
lift of the product of the reflections in `e₀ - f₀` and in a vector of `W`, which inverts `t₀`). -/
theorem cartan_check_torus_rank_one (Q : QuadraticForm F V) (hQ : IsNondeg Q) {W : Submodule F V}
    {e f : Fin 1 → V} (hF : IsHypFrame Q W e f) (hW : (Q.restrict W).Anisotropic) (hW0 : W ≠ ⊥) :
    ∃ Γ : Set ↥(GSpin Q), IsCompact Γ ∧ ∀ (g : ↥(GSpin Q)) (s : Fin 1 → Fˣ),
      IsHypFrame.IsDiag Q W e f g s → ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, ∃ (a : ↥(GSpin Q)) (t : Fin 1 → Fˣ),
        IsHypFrame.IsDiag Q W e f a t ∧
        (∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖ ∧ ‖(t i : F)‖ * ‖(t j : F)‖ ≤ 1) ∧
        (W ≠ ⊥ → ∀ i, ‖(t i : F)‖ ≤ 1) ∧ g = γ₁ * a * γ₂ := by
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hQw : Q w ≠ 0 := fun h => hw0 (congrArg Subtype.val (hW ⟨w, hwW⟩ h))
  obtain ⟨hQu, hue, huf⟩ := quadReflection_hypPair (hF.apply_e_eq_zero 0) (hF.apply_f_eq_zero 0)
    (hF.polar_ef_self 0) (one_ne_zero (α := F))
  rw [one_smul] at hQu hue huf
  rw [inv_one, one_smul] at huf
  set u := e 0 - f 0 with hu
  have hQu0 : Q u ≠ 0 := by rw [hQu]; exact neg_ne_zero.2 one_ne_zero
  have hwe : polar Q w (e 0) = 0 := ((hF.mem_iff w).1 hwW 0).1
  have hwf : polar Q w (f 0) = 0 := ((hF.mem_iff w).1 hwW 0).2
  -- the isometry `σ = s_w s_u` of determinant `1`: it exchanges `e₀`, `f₀` and preserves `W`
  let σ : V ≃ₗ[F] V := LinearEquiv.ofLinearMap (quadReflection Q w ∘ₗ quadReflection Q u)
    (quadReflection Q u ∘ₗ quadReflection Q w)
    (by ext v; simp [quadReflection_quadReflection Q hQu0, quadReflection_quadReflection Q hQw])
    (by ext v; simp [quadReflection_quadReflection Q hQu0, quadReflection_quadReflection Q hQw])
  have hσ : ∀ v, σ v = quadReflection Q w (quadReflection Q u v) := fun _ => rfl
  have hσe : σ (e 0) = f 0 := by rw [hσ, hue, quadReflection_apply_of_polar_eq_zero Q hwf]
  have hσf : σ (f 0) = e 0 := by rw [hσ, huf, quadReflection_apply_of_polar_eq_zero Q hwe]
  have hσW : ∀ x ∈ W, σ x ∈ W := fun x hx => by
    rw [hσ, quadReflection_apply_of_polar_eq_zero Q (u := u) (x := x) (by
      rw [hu, polar_sub_left, polar_comm, ((hF.mem_iff x).1 hx 0).1, polar_comm Q (f 0),
        ((hF.mem_iff x).1 hx 0).2, sub_zero])]
    exact quadReflection_mem hwW hx
  obtain ⟨γ, hγ⟩ := gspin_specP_surjective_SO Q hQ σ
    (fun v => by rw [hσ, quadReflection_isometry hQw, quadReflection_isometry hQu0])
    (by
      change LinearMap.det (quadReflection Q w ∘ₗ quadReflection Q u) = 1
      rw [LinearMap.det_comp, det_quadReflection hQw, det_quadReflection hQu0]; ring)
  refine ⟨{1, γ, γ⁻¹}, (Set.toFinite _).isCompact, fun g s hg => ?_⟩
  rcases le_or_gt ‖(s 0 : F)‖ 1 with h1 | h1
  · exact ⟨1, by simp, 1, by simp, g, s, hg, fun i j hij => absurd (Subsingleton.elim i j) hij.ne,
      fun _ i => by rw [Subsingleton.elim i 0]; exact h1, by simp⟩
  · -- `γ⁻¹ g γ` is diagonal with parameter `s₀⁻¹`
    have hinv : ∀ x y, σ x = y → specP Q γ⁻¹ y = x := fun x y h => by
      rw [map_inv, ← h, ← hγ]; exact (specP Q γ).symm_apply_apply x
    have key : ∀ x, specP Q (γ⁻¹ * g * γ) x = specP Q γ⁻¹ (specP Q g (σ x)) := fun x => by
      rw [map_mul, map_mul, hγ]; rfl
    refine ⟨γ, by simp, γ⁻¹, by simp, γ⁻¹ * g * γ, fun _ => (s 0)⁻¹, ⟨fun x hx => ?_, fun i => ?_⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij.ne, fun _ _ => ?_, by group⟩
    · rw [key, hg.1 _ (hσW x hx)]; exact hinv x _ rfl
    · rw [Subsingleton.elim i 0, key, key, hσe, hσf, (hg.2 0).1, (hg.2 0).2, map_smul, map_smul,
        hinv _ _ hσe, hinv _ _ hσf, inv_inv]
      exact ⟨rfl, rfl⟩
    · rw [Units.val_inv_eq_inv_val, norm_inv]; exact inv_le_one_of_one_le₀ h1.le

/-- **(C) The opposite chamber.**  The axiom for the frame `(f, e)` is the decomposition of
`GSpin(V)` over the opposite chamber of `(e, f)`. -/
theorem cartan_opposite_chamber (Q : QuadraticForm F V) (hQ : IsNondeg Q) {W : Submodule F V}
    {n : ℕ} {e f : Fin n → V} (hF : IsHypFrame Q W e f) (hW : (Q.restrict W).Anisotropic) :
    ∃ Γ : Set ↥(GSpin Q), IsCompact Γ ∧ ∀ g : ↥(GSpin Q), ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ,
      ∃ (a : ↥(GSpin Q)) (t : Fin n → Fˣ), IsHypFrame.IsDiag Q W e f a t ∧
        (∀ i j, i < j → ‖(t i : F)‖ ≤ ‖(t j : F)‖ ∧ 1 ≤ ‖(t i : F)‖ * ‖(t j : F)‖) ∧
        (W ≠ ⊥ → ∀ i, 1 ≤ ‖(t i : F)‖) ∧ g = γ₁ * a * γ₂ := by
  obtain ⟨Γ, hΓ, h⟩ := waldspurger2003_cartan Q hQ hF.symm hW
  refine ⟨Γ, hΓ, fun g => ?_⟩
  obtain ⟨γ₁, h₁, γ₂, h₂, a, t, ha, hch, hW', rfl⟩ := h g
  have hpos : ∀ i, 0 < ‖(t i : F)‖ := fun i => norm_pos_iff.2 (t i).ne_zero
  have hn : ∀ i, ‖(((t i)⁻¹ : Fˣ) : F)‖ = ‖(t i : F)‖⁻¹ := fun i => by
    rw [Units.val_inv_eq_inv_val, norm_inv]
  refine ⟨γ₁, h₁, γ₂, h₂, a, fun i => (t i)⁻¹, ⟨ha.1, fun i => ⟨(ha.2 i).2, ?_⟩⟩,
    fun i j hij => ?_, fun h0 i => ?_, rfl⟩
  · rw [inv_inv]; exact (ha.2 i).1
  · rw [hn, hn]
    refine ⟨inv_anti₀ (hpos j) (hch i j hij).1, ?_⟩
    rw [← mul_inv]
    exact (one_le_inv₀ (mul_pos (hpos i) (hpos j))).2 (hch i j hij).2
  · rw [hn]; exact (one_le_inv₀ (hpos i)).2 (hW' h0 i)

/-- Automation probe: the axiom in context, in the degenerate instances, does not close `False`. -/
example (Q : QuadraticForm F V) (hQ : IsNondeg Q) {W : Submodule F V} {e f : Fin 0 → V}
    (hF : IsHypFrame Q W e f) (hW : (Q.restrict W).Anisotropic) : True := by
  have h := waldspurger2003_cartan Q hQ hF hW
  fail_if_success (exfalso; simp_all; done)
  fail_if_success (exfalso; aesop; done)
  fail_if_success (exfalso; grind)
  trivial

example (Q : QuadraticForm F V) (hQ : IsNondeg Q) {e f : Fin 1 → V}
    (hF : IsHypFrame Q ⊥ e f) : True := by
  have h := waldspurger2003_cartan Q hQ hF (fun w _ => Subsingleton.elim _ _)
  fail_if_success (exfalso; simp_all; done)
  fail_if_success (exfalso; aesop; done)
  fail_if_success (exfalso; grind)
  trivial

end GSpinGGP.AxiomRedTeam
