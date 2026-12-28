/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.Cartan
import GSpinGGP.TraceFormula.LogNormH
import GSpinGGP.TraceFormula.XiDiagonal

/-!
# The restriction of `Ξ^G` to `GSpin(W)` for `r = 0`

For `r = 0` the group `H` is `GSpin(W)`, embedded diagonally in `G = GSpin(W) × GSpin(V)`,
`dim V = dim W + 1`.  The main result is

* `GGPData.exists_xiHC_diag_le_sq`: `Ξ^G(h, h) ≤ C Ξ^G(h, 1)² exp(-ε σ_{A_{G,H}\G}(h, h))` for some
  `ε > 0`: the bound of Waldspurger 2012, Lemme 4.9, for special orthogonal groups, proved here for
  general spin groups.

**Proof.**  By the Cartan decomposition (`waldspurger2003_cartan`) one may take `h` diagonal in a
maximal hyperbolic frame of `W`, with parameters `‖t_{n-1}‖ ≤ ⋯ ≤ ‖t₀‖ ≤ 1` (after exchanging
`e₀, f₀` when `W` is split).  The frame of `W` extends to a maximal frame of `V` by a frame of
`W_an ⊕ Z` (`IsHypFrame.append`), on which `h` acts trivially.  Then
`δ_{P₀}(h, h) = (∏ |tᵢ|^{dim W_an + 2i})² ∏ |tᵢ|`, while `Ξ^G(h, 1)² ≫ ∏ |tᵢ|^{dim W_an + 2i}`;
the factor `∏ |tᵢ|^{1/2}` is `exp(-κ/2 ∑ -log ‖tᵢ‖)`, and it absorbs the powers of the log-norm.

Non-archimedean, because the Cartan decomposition and the estimates of `Ξ` used are; the statement
has the same form over `ℝ` and `ℂ`.
-/

noncomputable section

open MeasureTheory Module QuadraticMap

namespace GSpinGGP

/-- A negative exponential absorbs a power. -/
private theorem exists_pow_mul_exp_le {q : ℝ} (hq : 0 < q) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X →
      (1 + X) ^ D * Real.exp (-(2 * q * X)) ≤ C * Real.exp (-(q * (1 + X))) := by
  refine ⟨D.factorial / q ^ D * Real.exp (2 * q), by positivity, fun X hX => ?_⟩
  have h := Real.pow_div_factorial_le_exp (q * (1 + X)) (by positivity) D
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have h' : (1 + X) ^ D ≤ D.factorial / q ^ D * Real.exp (q * (1 + X)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  calc (1 + X) ^ D * Real.exp (-(2 * q * X))
      ≤ D.factorial / q ^ D * Real.exp (q * (1 + X)) * Real.exp (-(2 * q * X)) := by gcongr
    _ = _ := by
      have : Real.exp (q * (1 + X)) * Real.exp (-(2 * q * X)) =
          Real.exp (2 * q) * Real.exp (-(q * (1 + X))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [mul_assoc, this, ← mul_assoc]

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace IsHypFrame

/-- Exchanging `e_{i₀}` and `f_{i₀}` inverts the parameter `t_{i₀}`. -/
theorem IsDiag.swap {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V}
    {W : Submodule K V} {n : ℕ} {e f : Fin n → V} {a : GSpin Q} {t : Fin n → Kˣ}
    (ha : IsDiag Q W e f a t) (i₀ : Fin n) :
    IsDiag Q W (Function.update e i₀ (f i₀)) (Function.update f i₀ (e i₀)) a
      (Function.update t i₀ (t i₀)⁻¹) := by
  refine ⟨ha.1, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi; simpa using (ha.2 i).symm
  · simpa [Function.update_of_ne hi] using ha.2 i

/-- **The operator norm of a diagonal element with `‖tᵢ‖ ≤ 1`**: `‖y^{±1}‖ ≤ C ∏ ‖tᵢ‖⁻¹`. -/
theorem exists_glMaxNorm_le_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace F E]
    [FiniteDimensional F E] {Q : QuadraticForm F E} {W : Submodule F E} {n : ℕ} {e f : Fin n → E}
    (hF : IsHypFrame Q W e f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : GSpin Q) (t : Fin n → Fˣ), IsDiag Q W e f a t →
      (∀ i, ‖(t i : F)‖ ≤ 1) →
      glMaxNorm (specP Q a) ≤ C * Real.exp (∑ i, -Real.log ‖(t i : F)‖) := by
  obtain ⟨C, hC, h⟩ := hF.exists_norm_le_of_mem_hypTorus
  refine ⟨max 1 (2 * C), le_max_left _ _, fun a t ha h1 => ?_⟩
  set X := ∑ i, -Real.log ‖(t i : F)‖
  have hterm : ∀ i, 0 ≤ -Real.log ‖(t i : F)‖ := fun i =>
    neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (h1 i))
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hterm i
  have hy : specP Q a ∈ hypTorus W e f := ⟨ha.1, t, ha.2⟩
  have hp : ∀ i, hypParam Q e f (specP Q a) i = t i := fun i => by
    rw [hypParam, (ha.2 i).1, polar_smul_left, hF.polar_ef_self, smul_eq_mul, mul_one]
  have h2 : ∀ i, ‖(t i : F)⁻¹‖ ≤ Real.exp X := fun i => by
    rw [norm_inv, ← Real.exp_log (inv_pos.2 (norm_pos_iff.2 (t i).ne_zero)), Real.log_inv]
    exact Real.exp_le_exp.2 (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i))
  have h3 : ∀ i, ‖(t i : F)‖ ≤ Real.exp X := fun i => (h1 i).trans (Real.one_le_exp hX)
  have hB : C * (1 + Real.exp X) ≤ max 1 (2 * C) * Real.exp X := by
    have := Real.one_le_exp hX
    calc C * (1 + Real.exp X) ≤ 2 * C * Real.exp X := by nlinarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  refine max_le ?_ (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp hX)
  · exact (h _ hy _ (Real.exp_pos X).le fun i => by rw [hp]; exact ⟨h3 i, h2 i⟩).trans hB
  · exact (h _ (inv_mem hy) _ (Real.exp_pos X).le fun i => by
      rw [hF.hypParam_inv hy, hp, inv_inv]; exact ⟨h2 i, h3 i⟩).trans hB

end IsHypFrame

namespace GGPData

variable {d : GGPData F}

section Diagonal

variable {W : Submodule F (Fin d.m → F)} {n : ℕ} {e f : Fin n → Fin d.m → F}

/-- **A maximal frame of `W` extends to a maximal frame of `V` for `r = 0`**, by a frame of
`W_an ⊕ Z` of some length `s`; diagonal elements of `GSpin(W)` are diagonal in it with parameters
`1` on the added pairs. -/
private theorem exists_frame_V (hr : d.r = 0) (hF : IsHypFrame d.QW W e f) :
    ∃ (s : ℕ) (U : Submodule F d.V) (e' f' : Fin (s + n) → d.V), IsHypFrame d.QV U e' f' ∧
      (d.QV.restrict U).Anisotropic ∧ finrank F U + 2 * s = finrank F W + 1 ∧
      ∀ a t, IsHypFrame.IsDiag d.QW W e f a t →
        IsHypFrame.IsDiag d.QV U e' f' (d.incl a) (Fin.append (1 : Fin s → Fˣ) t) := by
  have hF₀ := hF.inl d.QZ
  obtain ⟨s, W', e₁, f₁, h₁, hani⟩ := hF₀.exists_anisotropic d.nondeg_QV
  refine ⟨s, _, _, _, hF₀.append h₁, ?_, ?_, fun a t ha => ⟨?_, fun i => ?_⟩⟩
  · rintro ⟨_, w, hw, rfl⟩ h
    have h0 : w = 0 := congrArg Subtype.val (hani ⟨w, hw⟩ h)
    exact Subtype.ext (show (w : d.V) = 0 by rw [h0]; rfl)
  · have h2 := hF₀.finrank_add
    have h3 := hF.finrank_add
    rw [Module.finrank_prod, finrank_fin_fun, finrank_fin_fun] at h2
    rw [finrank_fin_fun] at h3
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (W.prod ⊤).injective_subtype W').symm, h₁.finrank_add]
    exact Nat.add_right_cancel (m := 2 * n) (h2.trans (by omega))
  all_goals
    have hfix : ∀ v ∈ W.prod (⊤ : Submodule F d.Z), specP d.QV (d.incl a) v = v := by
      rintro ⟨w, z⟩ hv
      rw [d.specP_incl_apply, ha.1 w hv.1]
  · rintro _ ⟨w, -, rfl⟩
    exact hfix _ w.2
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, Pi.one_apply, inv_one, Units.val_one, one_smul]
      exact ⟨hfix _ (e₁ i).2, hfix _ (f₁ i).2⟩
    · simp only [Fin.append_right]
      rw [d.specP_incl_apply, d.specP_incl_apply, (ha.2 i).1, (ha.2 i).2]
      simp

/-- **The bound on diagonal elements** with `‖t_{n-1}‖ ≤ ⋯ ≤ ‖t₀‖ ≤ 1`. -/
private theorem exists_xiHC_diag_le_sq_of_isDiag (hr : d.r = 0) (IW : d.IwasawaDatum)
    (hF : IsHypFrame d.QW W e f) (hW : (d.QW.restrict W).Anisotropic) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ a t, IsHypFrame.IsDiag d.QW W e f a t →
      (∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖) → (∀ i, ‖(t i : F)‖ ≤ 1) →
      IW.xiHC (d.diag a) ≤
        C * IW.xiHC (d.pair (a, 1)) ^ 2 * Real.exp (-(ε * d.logNormMod (d.diag a))) := by
  obtain ⟨s, U, e', f', hF', hU, hdim, hdiag⟩ := exists_frame_V hr hF
  obtain ⟨C₁, D, hC₁, h₁⟩ := exists_xiHC_diag_le hF hF' IW hW hU
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_xiHC_diag hF hF' IW hW hU
  obtain ⟨κ, hκ, hκF⟩ := exists_absF_eq_rpow (F := F)
  obtain ⟨C₃, hC₃, h₃⟩ := hF.exists_glMaxNorm_le_exp
  obtain ⟨C₄, hC₄, h₄⟩ := d.exists_logNorm_scalars_mul_le
  obtain ⟨C₅, hC₅, h₅⟩ := d.exists_logNormMod_le_scalars
  obtain ⟨C₆, hC₆, h₆⟩ := exists_pow_mul_exp_le (q := κ / 4) (by positivity) D
  have hL := Real.log_nonneg hC₃
  set M := (C₅ * C₄ + 1) * (1 + Real.log C₃)
  have hM : 0 < M := by positivity
  refine ⟨C₁ * (c₂⁻¹ ^ 2 * ((1 + Real.log C₃) ^ D * C₆)), κ / 4 / M, by positivity, by positivity,
    fun a t ha hmono h1 => ?_⟩
  set X := ∑ i, -Real.log ‖(t i : F)‖ with hXdef
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ =>
    neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (h1 i))
  set S := d.logNormSO (d.Pbar (d.diag a))
  -- Step 1: `σ(a) ≪ 1 + X`.
  have hS : S ≤ (1 + Real.log C₃) * (1 + X) := by
    have hle : S = 1 + Real.log (glMaxNorm (specP d.QW a)) := by
      have he : d.extZ (specP d.QW a) = specP d.QV (d.incl a) :=
        LinearEquiv.ext fun v => (d.specP_incl_apply a v.1 v.2).symm
      have := d.logNormSO_eq (d.Pbar (d.diag a))
      rw [d.Pbar_fst, d.Pbar_snd, d.fst_diag, d.snd_diag, he, max_self, ← he] at this
      refine this.trans ?_
      congr 2
      exact glMaxNorm_prodCongr_refl _
    have h7 := Real.log_le_log (zero_lt_one.trans_le (one_le_glMaxNorm _)) (h₃ a t ha h1)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h7
    rw [hle]
    nlinarith
  have hS1 : 1 ≤ S := one_le_logNormSO d _
  have hN : d.logNormMod (d.diag a) ≤ M * (1 + X) := by
    obtain ⟨z, hz, hzn⟩ := h₄ (d.diag a)
    calc d.logNormMod (d.diag a) ≤ C₅ * d.logNormG (z * d.diag a) :=
          h₅ _ (d.diag_mem_H a) z hz
      _ ≤ C₅ * (C₄ * S) := by gcongr; exact hzn
      _ ≤ (C₅ * C₄ + 1) * S := by nlinarith
      _ ≤ (C₅ * C₄ + 1) * ((1 + Real.log C₃) * (1 + X)) := by gcongr
      _ = _ := by ring
  -- Step 2: `δ_{P₀}(a, a) = A² ∏ |tᵢ|` with `A = ∏ |tᵢ|^{dim W_an + 2i}`.
  set A := ∏ i, absF (t i : F) ^ (finrank F W + 2 * (i : ℕ))
  have hA : 0 ≤ A := Finset.prod_nonneg fun i _ => pow_nonneg (absF_nonneg _) _
  have hprod : (∏ j, absF ((Fin.append (1 : Fin s → Fˣ) t j : Fˣ) : F) ^
      (finrank F U + 2 * (j : ℕ))) = A * Real.exp (-(κ * X)) := by
    have hexp : ∏ i, absF (t i : F) = Real.exp (-(κ * X)) := by
      rw [hXdef, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hκF _ (t i).ne_zero, Real.rpow_def_of_pos (norm_pos_iff.2 (t i).ne_zero)]
      congr 1; ring
    rw [Fin.prod_univ_add, ← hexp, ← Finset.prod_mul_distrib]
    simp only [Fin.append_left, Fin.append_right, Pi.one_apply, Units.val_one, absF_one, one_pow,
      Finset.prod_const_one, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_succ]
    congr 1
    rw [Fin.val_natAdd]; omega
  have hsqrt : √(A * (A * Real.exp (-(κ * X)))) = A * Real.exp (-(2 * (κ / 4) * X)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : Real.exp (-(κ * X)) = Real.exp (-(2 * (κ / 4) * X)) * Real.exp (-(2 * (κ / 4) * X)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  -- Step 3: the two bounds.
  have hlow : A ≤ c₂⁻¹ ^ 2 * IW.xiHC (d.pair (a, 1)) ^ 2 := by
    have := h₂ a t ha hmono h1
    have h8 : √A ≤ c₂⁻¹ * IW.xiHC (d.pair (a, 1)) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc₂, mul_comm]; exact this
    calc A = √A ^ 2 := (Real.sq_sqrt hA).symm
      _ ≤ (c₂⁻¹ * IW.xiHC (d.pair (a, 1))) ^ 2 := by gcongr
      _ = _ := by ring
  have hexp : Real.exp (-(κ / 4 * (1 + X))) ≤
      Real.exp (-(κ / 4 / M * d.logNormMod (d.diag a))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    nlinarith
  have hup := h₁ a t (d.incl a) _ ha (hdiag a t ha)
  rw [hprod, hsqrt] at hup
  calc IW.xiHC (d.diag a) ≤ C₁ * (A * Real.exp (-(2 * (κ / 4) * X))) * S ^ D := hup
    _ ≤ C₁ * (A * Real.exp (-(2 * (κ / 4) * X))) * ((1 + Real.log C₃) * (1 + X)) ^ D := by gcongr
    _ = C₁ * (A * ((1 + Real.log C₃) ^ D *
          ((1 + X) ^ D * Real.exp (-(2 * (κ / 4) * X))))) := by rw [mul_pow]; ring
    _ ≤ C₁ * (A * ((1 + Real.log C₃) ^ D * (C₆ * Real.exp (-(κ / 4 * (1 + X)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h₆ X hX) (by positivity)) hA) hC₁.le
    _ ≤ C₁ * (c₂⁻¹ ^ 2 * IW.xiHC (d.pair (a, 1)) ^ 2 * ((1 + Real.log C₃) ^ D *
          (C₆ * Real.exp (-(κ / 4 / M * d.logNormMod (d.diag a)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hlow (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp hC₆.le) (by positivity)) (by positivity)
          (by positivity)) hC₁.le
    _ = _ := by ring

/-- **The bound on diagonal elements in the closed chamber** of the Cartan decomposition: when
`W_an = 0` the parameter `t₀` may have norm `> 1`, and then `e₀, f₀` are exchanged. -/
private theorem exists_xiHC_diag_le_sq_of_chamber (hr : d.r = 0) (IW : d.IwasawaDatum)
    (hF : IsHypFrame d.QW W e f) (hW : (d.QW.restrict W).Anisotropic) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ a t, IsHypFrame.IsDiag d.QW W e f a t →
      (∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖ ∧ ‖(t i : F)‖ * ‖(t j : F)‖ ≤ 1) →
      IW.xiHC (d.diag a) ≤
        C * IW.xiHC (d.pair (a, 1)) ^ 2 * Real.exp (-(ε * d.logNormMod (d.diag a))) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, h₁⟩ := exists_xiHC_diag_le_sq_of_isDiag hr IW hF hW
  rcases n with _ | n
  · exact ⟨C₁, ε₁, hC₁, hε₁, fun a t ha _ => h₁ a t ha (fun i => i.elim0) fun i => i.elim0⟩
  obtain ⟨C₂, ε₂, hC₂, hε₂, h₂⟩ := exists_xiHC_diag_le_sq_of_isDiag hr IW (hF.swap 0) hW
  have hmin : ∀ {C ε' : ℝ} {a : GSpin d.QW}, 0 ≤ C → C ≤ C₁ + C₂ → min ε₁ ε₂ ≤ ε' →
      C * IW.xiHC (d.pair (a, 1)) ^ 2 * Real.exp (-(ε' * d.logNormMod (d.diag a))) ≤
        (C₁ + C₂) * IW.xiHC (d.pair (a, 1)) ^ 2 *
          Real.exp (-(min ε₁ ε₂ * d.logNormMod (d.diag a))) := fun {C ε' a} h0 hC hε => by
    have := d.isLogNorm_logNormMod.nonneg (d.diag a)
    gcongr
  refine ⟨C₁ + C₂, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun a t ha hch => ?_⟩
  rcases le_or_gt ‖(t 0 : F)‖ 1 with h0 | h0
  · refine (h₁ a t ha (fun i j hij => (hch i j hij).1) fun i => ?_).trans
      (hmin hC₁.le (by linarith) (min_le_left _ _))
    rcases eq_or_ne i 0 with rfl | hi
    · exact h0
    · exact (hch 0 i (Fin.pos_iff_ne_zero.2 hi)).1.trans h0
  · have hpos : 0 < ‖(t 0 : F)‖ := zero_lt_one.trans h0
    have hinv : ‖(((t 0)⁻¹ : Fˣ) : F)‖ ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, norm_inv]; exact inv_le_one_of_one_le₀ h0.le
    have hlt : ∀ i, i ≠ 0 → ‖(t i : F)‖ ≤ ‖(((t 0)⁻¹ : Fˣ) : F)‖ := fun i hi => by
      rw [Units.val_inv_eq_inv_val, norm_inv, ← one_div, le_div_iff₀ hpos, mul_comm]
      exact (hch 0 i (Fin.pos_iff_ne_zero.2 hi)).2
    refine (h₂ a _ (ha.swap 0) (fun i j hij => ?_) fun i => ?_).trans
      (hmin hC₂.le (by linarith) (min_le_right _ _))
    · have hj : j ≠ 0 := (Fin.zero_le i |>.trans_lt hij).ne'
      rw [Function.update_of_ne hj]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [Function.update_self]; exact hlt j hj
      · rw [Function.update_of_ne hi]; exact (hch i j hij).1
    · rcases eq_or_ne i 0 with rfl | hi
      · rw [Function.update_self]; exact hinv
      · rw [Function.update_of_ne hi]; exact (hlt i hi).trans hinv

end Diagonal

/-- **The restriction of `Ξ^G` to `H` for `r = 0`** (for special orthogonal groups: Waldspurger
2012, Lemme 4.9): there are `C, ε > 0` with
`Ξ^G(h, h) ≤ C Ξ^G(h, 1)² exp(-ε σ_{A_{G,H}\G}(h, h))` for `h ∈ GSpin(W)`. -/
theorem exists_xiHC_diag_le_sq (hr : d.r = 0) (IW : d.IwasawaDatum) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ h : GSpin d.QW,
      IW.xiHC (d.diag h) ≤
        C * IW.xiHC (d.pair (h, 1)) ^ 2 * Real.exp (-(ε * d.logNormMod (d.diag h))) := by
  obtain ⟨Fl, hFl⟩ := IsotropicFlag.exists_isFull d.QW
  obtain ⟨W, e, f, hF, hW, -⟩ := exists_hypFrame_of_isFull d.nondeg hFl
  obtain ⟨Γ, hΓ, hdec⟩ := waldspurger2003_cartan d.QW d.nondeg hF hW
  obtain ⟨C₁, ε, hC₁, hε, h₁⟩ := exists_xiHC_diag_le_sq_of_chamber hr IW hF hW
  let j : GSpin d.QW →* ↥d.G := d.pair.comp (MonoidHom.inl _ _)
  have hcd : Continuous d.diag := continuous_diag d
  have hcj : Continuous j := d.continuous_pair.comp (continuous_id.prodMk continuous_const)
  have hΓi := hΓ.inv
  obtain ⟨C₂, hC₂, h₂⟩ := IW.toIwasawaDecomp.exists_xi_mul_mul_le
    (hΓ.image hcd) (hΓ.image hcd)
  obtain ⟨C₃, hC₃, h₃⟩ := IW.toIwasawaDecomp.exists_xi_mul_mul_le
    (hΓi.image hcj) (hΓi.image hcj)
  obtain ⟨C₄, hC₄, h₄⟩ := d.isLogNorm_logNormMod.exists_mul_le_add (hΓ.image hcd)
  obtain ⟨C₅, hC₅, h₅⟩ := d.isLogNorm_logNormMod.exists_mul_le_add' (hΓ.image hcd)
  refine ⟨C₂ * (C₁ * C₃ ^ 2 * Real.exp (ε * (C₄ + C₅))), ε, by positivity, hε, fun h => ?_⟩
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, a, t, ha, hch, -, rfl⟩ := hdec h
  have hN : d.logNormMod (d.diag (γ₁ * a * γ₂)) ≤ d.logNormMod (d.diag a) + (C₄ + C₅) := by
    rw [map_mul, map_mul]
    have h6 := (h₄ (d.diag γ₁ * d.diag a) _ (Set.mem_image_of_mem _ hγ₂)).1
    have h7 := (h₅ (d.diag a) _ (Set.mem_image_of_mem _ hγ₁)).1
    linarith
  have hup : IW.xiHC (d.diag (γ₁ * a * γ₂)) ≤ C₂ * IW.xiHC (d.diag a) := by
    rw [map_mul, map_mul]
    exact h₂ _ _ (Set.mem_image_of_mem _ hγ₁) _ (Set.mem_image_of_mem _ hγ₂)
  have hlow : IW.xiHC (j a) ≤ C₃ * IW.xiHC (j (γ₁ * a * γ₂)) := by
    have := h₃ (j (γ₁ * a * γ₂)) _ (Set.mem_image_of_mem _ (Set.inv_mem_inv.2 hγ₁)) _
      (Set.mem_image_of_mem _ (Set.inv_mem_inv.2 hγ₂))
    rwa [← map_mul, ← map_mul, show γ₁⁻¹ * (γ₁ * a * γ₂) * γ₂⁻¹ = a by group] at this
  have hξ : 0 ≤ IW.xiHC (j a) := IW.toIwasawaDecomp.xi_nonneg _
  calc IW.xiHC (d.diag (γ₁ * a * γ₂)) ≤ C₂ * IW.xiHC (d.diag a) := hup
    _ ≤ C₂ * (C₁ * IW.xiHC (j a) ^ 2 * Real.exp (-(ε * d.logNormMod (d.diag a)))) := by
        gcongr; exact h₁ a t ha hch
    _ ≤ C₂ * (C₁ * (C₃ * IW.xiHC (j (γ₁ * a * γ₂))) ^ 2 * (Real.exp (ε * (C₄ + C₅)) *
          Real.exp (-(ε * d.logNormMod (d.diag (γ₁ * a * γ₂)))))) := by
        gcongr
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by
        change _ = _ * IW.xiHC (j _) ^ 2 * _
        ring

end GGPData

end GSpinGGP
