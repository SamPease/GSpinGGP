/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LogNormBase
import GSpinGGP.TraceFormula.WeakCartan

/-!
# `GSpin(W) ∩ g₀ K g₀⁻¹` for `g₀` in the chamber

* `exists_mul_scalar_mem_of_conj_mem`: for `K ⊆ G₀(F)` compact there is a compact
  `E ⊆ GSpin(W)(F)` such that `g₀⁻¹ w g₀ ∈ K A_G`, for the `G₀`-component `g₀` of a point of the
  cone and `w ∈ GSpin(W)`, implies `w ∈ E F^×`.

This is the second inequality of Thesis Prop. 8.1.1(iii) (BP, Prop. 6.4.1(iii)), stated modulo
`A_G`. If neither `W` nor `V` is a hyperbolic plane, `A_G` consists of scalars and this is
`logNormSO_le_conj_of_chamber`. If `W` is a hyperbolic plane, `A_G` contains `GSpin(W)`; there `w`
acts on `V₀` with trace `1 + t + t⁻¹`, `t` the coordinate of `w`, and a bound on the trace bounds
`t` and `t⁻¹`.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F]

/-- In a hyperbolic plane, `‖P(w)‖` is bounded in terms of the trace of `P(w)`. -/
theorem exists_glMaxNorm_specP_le_of_isHypPlane [PAdicField F] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] {Q : QuadraticForm F E} (hQ : IsHypPlane Q) (R : ℝ) :
    ∃ M : ℝ, ∀ w : GSpin Q, ‖LinearMap.trace F E (specP Q w : E →ₗ[F] E)‖ ≤ R →
      glMaxNorm (specP Q w) ≤ M := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_of_isHypPlane hQ
  have hli := linearIndependent_hyperbolicPair hf hf' hp
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hQ.1])
  have hb0 : b 0 = f := by simp [b]
  have hb1 : b 1 = f' := by simp [b]
  -- the coordinates of a vector
  let c : Fin 2 → E →L[F] F := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hc : ∀ i v, ‖b.repr v i‖ ≤ ‖c i‖ * ‖v‖ := fun i v => (c i).le_opNorm v
  set B := ‖c 0‖ * ‖f‖ + ‖c 1‖ * ‖f'‖
  have key : ∀ (φ : E ≃ₗ[F] E) (s s' : F) (S : ℝ), 0 ≤ S → ‖s‖ ≤ S → ‖s'‖ ≤ S → φ f = s • f →
      φ f' = s' • f' → ∀ v, ‖φ v‖ ≤ (1 + S * B) * ‖v‖ := by
    intro φ s s' S hS hs hs' h1 h2 v
    have h3 : φ v = (b.repr v 0 * s) • f + (b.repr v 1 * s') • f' := by
      conv_lhs => rw [← b.sum_repr v]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, hb0, hb1, h1, h2, smul_smul, smul_smul]
    have h4 : ∀ (i : Fin 2) (r : F) (e : E), ‖r‖ ≤ S →
        ‖(b.repr v i * r) • e‖ ≤ ‖c i‖ * ‖v‖ * S * ‖e‖ := fun i r e hr => by
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hc i v) hr (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add (h4 0 s f hs) (h4 1 s' f' hs')).trans ?_)
    have := norm_nonneg v
    calc _ = S * B * ‖v‖ := by simp only [B]; ring
      _ ≤ _ := by nlinarith
  have hB : 0 ≤ B := by positivity
  refine ⟨1 + (max R 0 + 1) * B, fun w hw => ?_⟩
  obtain ⟨t, h1, h2⟩ := exists_smul_of_isometry_det_one hQ.1 hf hf' hp _
    (specP_isometry w) (det_specP w)
  replace h1 : specP Q w f = ((t⁻¹ : Fˣ) : F) • f := h1
  replace h2 : specP Q w f' = (t : F) • f' := h2
  have htr : LinearMap.trace F E (specP Q w : E →ₗ[F] E) = ((t⁻¹ : Fˣ) : F) + t := by
    rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace_fin_two, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, hb0, hb1]
    change b.repr (specP Q w f) 0 + b.repr (specP Q w f') 1 = _
    rw [h1, h2, map_smul, map_smul, ← hb0, ← hb1]
    simp
  rw [htr] at hw
  -- `|t|, |t⁻¹| ≤ R + 1`
  have hS : ‖(t : F)‖ ≤ max R 0 + 1 ∧ ‖((t⁻¹ : Fˣ) : F)‖ ≤ max R 0 + 1 := by
    have h3 : ‖(t : F)‖ * ‖((t⁻¹ : Fˣ) : F)‖ = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
    have h4 : ‖(t : F)‖ ≤ ‖((t⁻¹ : Fˣ) : F) + t‖ + ‖((t⁻¹ : Fˣ) : F)‖ := by
      simpa using norm_sub_le (((t⁻¹ : Fˣ) : F) + t) ((t⁻¹ : Fˣ) : F)
    have h5 : ‖((t⁻¹ : Fˣ) : F)‖ ≤ ‖((t⁻¹ : Fˣ) : F) + t‖ + ‖(t : F)‖ := by
      simpa using norm_sub_le (((t⁻¹ : Fˣ) : F) + t) (t : F)
    have h6 := le_max_left R 0
    have h7 := le_max_right R 0
    have h8 := norm_nonneg (t : F)
    have h9 := norm_nonneg ((t⁻¹ : Fˣ) : F)
    rcases le_total ‖(t : F)‖ 1 with h | h
    · exact ⟨by linarith, by linarith⟩
    · have : ‖((t⁻¹ : Fˣ) : F)‖ ≤ 1 := by nlinarith
      exact ⟨by linarith, by linarith⟩
  have hS0 : 0 ≤ max R 0 + 1 := by positivity
  refine glMaxNorm_le_of_bound _ (le_add_of_nonneg_right (mul_nonneg hS0 hB))
    (key _ _ _ _ hS0 hS.2 hS.1 h1 h2) (key _ (t : F) ((t⁻¹ : Fˣ) : F) _ hS0 hS.1 hS.2 ?_ ?_)
  · refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [map_smul, h1, smul_smul, Units.mul_inv, one_smul]
  · refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [map_smul, h2, smul_smul, Units.inv_mul, one_smul]

namespace GGPData

open WeakCartan

variable [PAdicField F] {d : GGPData F}

/-- `σ_{SO}(P̄(diag w)) ≤ 1 + log M` if `‖P(w)^{±1}‖ ≤ M`. -/
private theorem logNormSO_diag_le {w : GSpin d.QW} {M : ℝ} (h : glMaxNorm (specP d.QW w) ≤ M) :
    d.logNormSO (d.Pbar (d.diag w)) ≤ 1 + Real.log M := by
  have h1 := one_le_glMaxNorm (specP d.QW w)
  have e : d.logNormSO (d.Pbar (d.diag w)) = 1 + Real.log (glMaxNorm (specP d.QW w)) := by
    unfold logNormSO
    rw [show ((d.Pbar (d.diag w)).2 : d.V ≃ₗ[F] d.V) =
      (specP d.QW w).prodCongr (LinearEquiv.refl F d.Z) from LinearEquiv.ext fun v => ?_,
      glMaxNorm_prodCongr_refl]
    · exact congrArg (fun r => 1 + Real.log r) (max_self _)
    · exact congr($(d.specP_incl_eq_prodMap w) v)
  rw [e]
  exact add_le_add le_rfl (Real.log_le_log (by linarith) h)

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l)

private theorem specP_snd_eq_one_of_baseToG_mem_AG (hV : ¬ IsHypPlane d.QV) {z : ↥d.base.G}
    (hz : d.baseToG z ∈ d.AG) : specP d.Q0 (d.base.snd z) = 1 := by
  have h : d.extV0 (specP d.Q0 (d.base.snd z)) = 1 :=
    (d.specP_inclV0 _).symm.trans (congrArg Subtype.val (d.Pbar_snd_eq_one_of_mem_AG hV hz))
  refine LinearEquiv.ext fun v => ?_
  have h1 := congrArg (fun φ : d.V ≃ₗ[F] d.V => d.pi0 (φ (d.iota0 v))) h
  simpa only [extV0_iota0, pi0_iota0, FunLike.coe_one_eq_id, id_eq] using h1

private theorem Pbar_eq_one_of_baseToG_mem_AG (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {z : ↥d.base.G} (hz : d.baseToG z ∈ d.AG) : d.base.Pbar z = 1 := by
  have h1 : specP d.QW (d.base.fst z) = 1 :=
    congrArg Subtype.val (d.Pbar_fst_eq_one_of_mem_AG hW hz)
  exact Prod.ext (Subtype.ext h1) (Subtype.ext (specP_snd_eq_one_of_baseToG_mem_AG hV hz))

/-- The trace of an endomorphism is bounded by its norm. -/
private theorem exists_norm_trace_le (E : Type*) [NormedAddCommGroup E] [NormedSpace F E]
    [FiniteDimensional F E] : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : E ≃ₗ[F] E,
      ‖LinearMap.trace F E (φ : E →ₗ[F] E)‖ ≤ C * glMaxNorm φ := by
  let T := LinearMap.toContinuousLinearMap
    ((LinearMap.trace F E).comp (ContinuousLinearMap.coeLM F : (E →L[F] E) →ₗ[F] E →ₗ[F] E))
  exact ⟨‖T‖, norm_nonneg _, fun φ => (T.le_opNorm (LinearMap.toContinuousLinearMap
    (φ : E →ₗ[F] E))).trans (mul_le_mul_of_nonneg_left (norm_le_glMaxNorm φ) (norm_nonneg _))⟩

/-- The components of `P̄(g₀)` for a point `a g₀` of the cone. -/
private theorem exists_Pbar_base_eq_of_mem_cone {x a : ↥d.G} {g₀ : ↥d.base.G} {τ : Fin d.r → Fˣ}
    (hx : x ∈ d.cone hb hf) (ha₁ : (d.Pbar a).1 = 1)
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) (hxa : x = a * d.baseToG g₀) :
    ∃ s t : List Fˣ, InChamber n l 1 s ∧ InChamber n l 0 t ∧
      d.base.extZ ((d.base.Pbar g₀).1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) =
        (multiTorus hb hf 1 s)⁻¹ ∧
      ((d.base.Pbar g₀).2 : d.V0 ≃ₗ[F] d.V0) = (multiTorus hb hf 0 t)⁻¹ := by
  obtain ⟨s, t, τ', hs, ht, h1, h2⟩ := hx
  refine ⟨s, t, hs, ht, ?_, ?_⟩
  · rw [← h1, hxa, map_mul, Prod.fst_mul, ha₁, one_mul]
    rfl
  · have h3 : d.torusZ τ * d.extV0 (specP d.Q0 (d.base.snd g₀)) =
        d.torusZ τ' * d.extV0 (multiTorus hb hf 0 t)⁻¹ := by
      rw [← h2, hxa, ← ha₂]
      exact (congrArg (specP d.QV (d.snd a) * ·) (d.specP_inclV0 _).symm).trans
        (map_mul (specP d.QV) _ _).symm
    refine LinearEquiv.ext fun u => ?_
    have h5 := congrArg (fun φ : d.V ≃ₗ[F] d.V => d.pi0 (φ (d.iota0 u))) h3
    simp only [mul_apply_eq_comp, extV0_iota0, torusZ_iota0, pi0_iota0] at h5
    exact h5

/-- The norm of `P(w)` is bounded if `g₀⁻¹ w g₀ ∈ K A_G`. -/
private theorem exists_logNormSO_diag_le_of_conj_mem
    (hb0 : ∀ i : Fin n, (i : ℕ) = 0 → (b i).1 = 0) {K : Set ↥d.base.G} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ (w : GSpin d.QW) (g₀ : ↥d.base.G) (s t : List Fˣ), InChamber n l 1 s →
      InChamber n l 0 t →
      d.base.extZ ((d.base.Pbar g₀).1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) =
        (multiTorus hb hf 1 s)⁻¹ →
      ((d.base.Pbar g₀).2 : d.V0 ≃ₗ[F] d.V0) = (multiTorus hb hf 0 t)⁻¹ →
      ∀ k ∈ K, ∀ z, d.baseToG z ∈ d.AG → g₀⁻¹ * d.base.diag w * g₀ = k * z →
        d.base.logNormSO (d.base.Pbar (d.base.diag w)) ≤ M := by
  -- `σ_{SO}` is bounded by `B` on `K`
  obtain ⟨c, hc, hP⟩ := d.base.exists_logNormSO_Pbar_le
  obtain ⟨B₀, hB₀⟩ := d.base.isLogNorm_logNormG.bddAbove_image _ hK
  have hB : ∀ k ∈ K, d.base.logNormSO (d.base.Pbar k) ≤ c * B₀ := fun k hk =>
    (hP k).trans (mul_le_mul_of_nonneg_left (hB₀ (Set.mem_image_of_mem _ hk)) hc)
  by_cases hV : IsHypPlane d.QV
  · -- `dim W = 1`, and `SO(W) = 1`
    refine ⟨1 + Real.log 1, fun w _ _ _ _ _ _ _ _ _ _ _ _ => logNormSO_diag_le ?_⟩
    have hm : finrank F (Fin d.m → F) ≤ 1 := by
      have h2 := hV.1
      have : finrank F d.V = d.m + (2 * d.r + 1) := by simp
      rw [finrank_fin_fun]; omega
    have h1 := eq_id_of_det_eq_one_of_finrank_le_one hm (det_specP w)
    rw [show specP d.base.QW w = 1 from LinearEquiv.ext fun v => congr($h1 v), glMaxNorm_one]
  by_cases hW : IsHypPlane d.QW
  · -- the trace of `w` on `V₀` is that of the `V₀`-component of `k`
    obtain ⟨T, hT, hTr⟩ := exists_norm_trace_le (F := F) d.V0
    obtain ⟨M, hM⟩ := exists_glMaxNorm_specP_le_of_isHypPlane hW
      (T * Real.exp (c * B₀) + ‖(finrank F (Fin (2 * 0 + 1) → F) : F)‖)
    refine ⟨1 + Real.log M, fun w g₀ s t _ _ _ _ k hk z hz e => logNormSO_diag_le (hM w ?_)⟩
    have h1 : specP d.Q0 (d.base.snd k) = (specP d.Q0 (d.base.snd g₀))⁻¹ *
        specP d.Q0 (d.base.incl w) * specP d.Q0 (d.base.snd g₀) := by
      have h2 := congrArg (fun g => specP d.Q0 (d.base.snd g)) e
      simp only [map_mul, map_inv, specP_snd_eq_one_of_baseToG_mem_AG hV hz, mul_one] at h2
      exact h2.symm
    have h2 : LinearMap.trace F d.V0 (specP d.Q0 (d.base.snd k) : d.V0 →ₗ[F] d.V0) =
        LinearMap.trace F _ (specP d.QW w : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) +
          (finrank F (Fin (2 * 0 + 1) → F) : F) := by
      rw [h1]
      refine (LinearMap.trace_conj' _ (specP d.Q0 (d.base.snd g₀))⁻¹).trans ?_
      refine (congrArg _ (d.base.specP_incl_eq_prodMap w)).trans ?_
      rw [LinearMap.trace_prodMap', LinearMap.trace_id]
    have h3 : glMaxNorm (specP d.Q0 (d.base.snd k)) ≤ Real.exp (c * B₀) := by
      have h4 := hB k hk
      unfold logNormSO at h4
      have h5 : glMaxNorm (specP d.Q0 (d.base.snd k)) ≤ _ := le_max_right
        (glMaxNorm (((d.base.Pbar k).1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)))) _
      have h6 := one_le_glMaxNorm (specP d.Q0 (d.base.snd k))
      refine (Real.log_le_iff_le_exp (by linarith)).1 ((Real.log_le_log (by linarith) h5).trans ?_)
      exact (le_add_of_nonneg_left zero_le_one).trans h4
    rw [eq_sub_of_add_eq h2.symm]
    exact (norm_sub_le _ _).trans (add_le_add ((hTr _).trans
      (mul_le_mul_of_nonneg_left h3 hT)) le_rfl)
  · -- `P̄(z) = 1`
    obtain ⟨C₀, hC₀, h⟩ := d.base.logNormSO_le_conj_of_chamber hb hf rfl hb0
    refine ⟨C₀ * (c * B₀), fun w g₀ s t hs ht h1 h2 k hk z hz e => ?_⟩
    refine (h _ (d.base.diag_mem_H w) (d.base.Pbar g₀) s t hs ht h1 h2).trans
      (mul_le_mul_of_nonneg_left ?_ hC₀)
    have h3 := Pbar_eq_one_of_baseToG_mem_AG hW hV hz
    rw [← map_inv, ← map_mul, ← map_mul, e, map_mul, h3, mul_one]
    exact hB k hk

/-- **`GSpin(W) ∩ g₀ K A_G g₀⁻¹` is bounded modulo scalars**, uniformly in the points `a g₀` of the
cone (Thesis Prop. 8.1.1(iii), second inequality; BP, Prop. 6.4.1(iii)). -/
theorem exists_mul_scalar_mem_of_conj_mem (h0 : ∀ h, b ⟨0, h⟩ = d.z00) {K : Set ↥d.base.G}
    (hK : IsCompact K) :
    ∃ E : Set (GSpin d.QW), IsCompact E ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.G) (g₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ), (d.Pbar a).1 = 1 → ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ →
      x = a * d.baseToG g₀ → ∀ w : GSpin d.QW, ∀ k ∈ K, ∀ z, d.baseToG z ∈ d.AG →
        g₀⁻¹ * d.base.diag w * g₀ = k * z → ∃ c : Fˣ, scalarGSpin d.QW c * w ∈ E := by
  have hb0 : ∀ i : Fin n, (i : ℕ) = 0 → (b i).1 = 0 := fun i hi => by
    rw [show i = ⟨0, (Nat.zero_le l).trans_lt hf.lt⟩ from Fin.ext hi, h0]; rfl
  obtain ⟨M, hM⟩ := exists_logNormSO_diag_le_of_conj_mem hb hf hb0 hK
  obtain ⟨K', hK', h⟩ := d.base.exists_isCompact_lift M
  refine ⟨d.base.fst '' K', hK'.image d.base.continuous_fst,
    fun x hx a g₀ τ ha₁ ha₂ hxa w k hk z hz e => ?_⟩
  obtain ⟨s, t, hs, ht, h1, h2⟩ := exists_Pbar_base_eq_of_mem_cone hb hf hx ha₁ ha₂ hxa
  obtain ⟨_, ⟨⟨c, c'⟩, rfl⟩, hz'⟩ := h _ (hM w g₀ s t hs ht h1 h2 k hk z hz e)
  exact ⟨c, _, hz', rfl⟩

end Cone

end GGPData

end GSpinGGP
