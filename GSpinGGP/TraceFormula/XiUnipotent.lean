/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FrameLast
import GSpinGGP.Foundations.TorusAverage
import GSpinGGP.GGP.GLLiftModulus
import GSpinGGP.Literature.UnipotentXi
import GSpinGGP.TraceFormula.LamFrame
import GSpinGGP.TraceFormula.XiSecondFactor

/-!
# The integral of `Ξ^G e^{εσ} (1 + |λ|)^{-δ}` over `N`

`GGPData.exists_lintegral_N_xiHC_exp_lt_top`: for every `δ > 0` there is `ε > 0` with
`∫_N Ξ^G(1, n) e^{ε σ(n)} (1 + |λ(n)|)^{-δ} dn < ∞` (Beuzart-Plessis, Astérisque 418, proof of
Lemma 6.5.1(iii), pp. 141–143).

**Proof.** `Ξ^G(1, n) ≤ C Ξ^{GSpin(V)}(n)`, and for a non-degenerate additive character of the
unipotent radical of a minimal parabolic subgroup inside the stabilizer of `Z_•` the integral
converges (`bp_unipotent_xi_integrable`).  Take a maximal frame of `V₀` which is empty or has a last
pair `(e, f)` with `z₀ = α e + β f`, `α, β ≠ 0` (`IsHypFrame.exists_anisotropic_last`).
* If `V₀` is anisotropic or a hyperbolic plane, `λ` is the restriction to `N` of such a character.
* Otherwise `λ = λ₊ + λ₋` with `λ₊` such a restriction, and a one-dimensional torus normalizing `N`
  scales `λ₊` by `t` and `λ₋` by `t⁻¹`; averaging over it (`lintegral_lt_top_of_torus`) bounds the
  integral for `λ` by that for `λ₊`.

Non-archimedean, because the axiom is stated for `p`-adic `F`.  The argument is the same over `ℝ`,
where the source has the same input, and over `ℂ`, where the input is not printed there.
-/

noncomputable section

open Module QuadraticMap MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `n ↦ a(t) n a(t)⁻¹` on `N`. -/
private def lamConj {s : ℕ} {W' : Submodule F d.V0} {e f : Fin s → d.V0}
    (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) : ↥d.N ≃ₜ* ↥d.N :=
  conjFlagUnip ⟨lamTorus hF t, lamTorus_mem hF t⟩

private theorem coe_lamConj {s : ℕ} {W' : Submodule F d.V0} {e f : Fin s → d.V0}
    (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (n : ↥d.N) :
    (lamConj hF t n : GSpin d.QV) = lamTorus hF t * n * (lamTorus hF t)⁻¹ := rfl

private theorem continuous_lamConj {s : ℕ} {W' : Submodule F d.V0} {e f : Fin s → d.V0}
    (hF : IsHypFrame d.Q0 W' e f) : Continuous fun p : Fˣ × ↥d.N => lamConj hF p.1 p.2 := by
  have h := (continuous_lamTorus hF).comp (_root_.continuous_fst (X := Fˣ) (Y := ↥d.N))
  exact ((h.mul (continuous_subtypeVal.comp _root_.continuous_snd)).mul h.inv).subtype_mk _

/-- The function `Ξ e^{εσ}` on `N` changes by bounded factors under conjugation by a compact set. -/
private theorem exists_xi_exp_conj_le (J : IwasawaDecomp (GSpin d.QV)) {ε : ℝ} (hε : 0 < ε)
    {S : Set (GSpin d.QV)} (hS : IsCompact S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a ∈ S, ∀ n : GSpin d.QV,
      ENNReal.ofReal (J.xi (a * n * a⁻¹) * Real.exp (ε * logNorm F (GSpin d.QV) (a * n * a⁻¹))) ≤
        C * ENNReal.ofReal (J.xi n * Real.exp (ε * logNorm F (GSpin d.QV) n)) := by
  have hσ : IsLogNorm (logNorm F (GSpin d.QV)) := isLogNorm_logNorm _
  obtain ⟨C, α, hC, hα, h⟩ := J.exists_xi_mul_le_exp (F := F)
  obtain ⟨M, hM0, hM⟩ := hσ.exists_le_of_isCompact hS
  refine ⟨ENNReal.ofReal ((C * Real.exp (α * M)) ^ 2 * Real.exp (ε * (2 * M))),
    ENNReal.ofReal_ne_top, fun a ha n => ?_⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx := J.xi_nonneg n
  have h1 : J.xi (a * n * a⁻¹) ≤ (C * Real.exp (α * M)) ^ 2 * J.xi n := by
    have h2 := (h (a * n) a⁻¹).1
    have h3 := (h n a).2
    rw [hσ.inv_eq] at h2
    have h4 : C * Real.exp (α * logNorm F (GSpin d.QV) a) ≤ C * Real.exp (α * M) := by
      have := hM a ha
      gcongr
    calc _ ≤ C * Real.exp (α * M) * (C * Real.exp (α * M) * J.xi n) := by
          refine h2.trans (mul_le_mul h4 (h3.trans ?_) (J.xi_nonneg _) (by positivity))
          exact mul_le_mul_of_nonneg_right h4 hx
      _ = _ := by ring
  have h5 : logNorm F (GSpin d.QV) (a * n * a⁻¹) ≤ 2 * M + logNorm F (GSpin d.QV) n := by
    have h6 := hσ.mul_le (a * n) a⁻¹
    rw [hσ.inv_eq] at h6
    linarith [hσ.mul_le a n, hM a ha]
  calc _ ≤ (C * Real.exp (α * M)) ^ 2 * J.xi n *
        Real.exp (ε * (2 * M + logNorm F (GSpin d.QV) n)) :=
        mul_le_mul h1 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 hε.le)) (Real.exp_pos _).le
          (by positivity)
    _ = _ := by rw [mul_add, Real.exp_add]; ring

/-- The statement for `Ξ^{GSpin(V)}`, `r ≥ 1`. -/
private theorem exists_lintegral_N_xi_lt_top (hr : 0 < d.r) (J : IwasawaDecomp (GSpin d.QV))
    {Fl : IsotropicFlag d.QV} (hFl : Fl.IsFull) (hJ : J.P = flagStab Fl) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∫⁻ n : ↥d.N, ENNReal.ofReal
      (J.xi (n : GSpin d.QV) * Real.exp (ε * logNorm F (GSpin d.QV) n) *
        (1 + ‖d.lam (d.inrToH n)‖) ^ (-δ)) ∂haar < ⊤ := by
  have h2 : (2 * (d.ν : F)) ≠ 0 := mul_ne_zero two_ne_zero d.ν.ne_zero
  obtain ⟨s, W, e, f, hF, hW, hz⟩ := IsHypFrame.exists_anisotropic_last (Q := d.Q0) (v := d.z00)
    d.nondeg_Q0 (by rw [d.Q0_z00]; exact d.ν.ne_zero)
  have hW' := anisotropic_joint (d := d) hW
  -- the axiom for `frameChar` of the frame of `V`
  have key : ∀ {c : Fin s → F} {w : d.V0} {c' : F} {δ' : ℝ}, (∀ i, c i ≠ 0) → w ∈ W →
      (w ≠ 0 ∧ c' = 0 ∨ W = ⊥ ∧ c' ≠ 0) → (s = 0 → c' = 0) → 0 < δ' →
      ∃ ε : ℝ, 0 < ε ∧ ∫⁻ n : ↥d.N, ENNReal.ofReal
        (J.xi (n : GSpin d.QV) * Real.exp (ε * logNorm F (GSpin d.QV) n) *
          (1 + ‖(∑ i : Fin s, if (i : ℕ) + 1 = s then c i * ell (n : GSpin d.QV) (e i) +
            (if (i : ℕ) = 0 then c' * ell (n : GSpin d.QV) (f i) else 0) else 0) +
            ((if s = 0 then ell (n : GSpin d.QV) w else 0) + lam' (n : GSpin d.QV))‖) ^ (-δ'))
          ∂haar < ⊤ := by
    intro c w c' δ' hc hw h hs hδ'
    have hinj : Function.Injective d.iota0 := Function.LeftInverse.injective d.pi0_iota0
    have hφ := (isHypFrame_up hF).isNondegAddChar_frameChar d.nondeg_QV hW'
      (c := Fin.append c fun _ : Fin d.r => 2 * (d.ν : F)) (w := d.iota0 w) (c' := c')
      (fun i => by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact hc i
        | right i => rw [Fin.append_right]; exact h2)
      ⟨w, hw, rfl⟩ (h.imp (And.imp_left fun h0 h1 => h0 (hinj (h1.trans (map_zero _).symm)))
        (And.imp_left fun h0 => by rw [h0, Submodule.map_bot]))
    let μ : Measure ↥(flagUnip d.flag) := (haar : Measure ↥d.N)
    have : μ.IsHaarMeasure := inferInstanceAs (haar : Measure ↥d.N).IsHaarMeasure
    obtain ⟨ε, hε, hint⟩ := bp_unipotent_xi_integrable d.nondeg_QV
      ((isHypFrame_up hF).isFull_flag d.nondeg_QV hW') J hFl hJ hφ (flagStab_up_le hF)
      μ hδ'
    refine ⟨ε, hε, lt_of_eq_of_lt (lintegral_congr fun n => ?_) hint.lintegral_lt_top⟩
    rw [← frameChar_joint n.2 hr e f c w hs]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · -- `V₀` anisotropic
    have hz0 : d.z00 ≠ 0 := fun h => d.ν.ne_zero (by rw [← d.Q0_z00, h, map_zero])
    obtain ⟨ε, hε, h⟩ := key (c := Fin.elim0) (w := d.z00) (c' := 0) (fun i => i.elim0)
      ((hF.mem_iff _).2 fun i => i.elim0) (Or.inl ⟨hz0, rfl⟩) (fun _ => rfl) hδ
    refine ⟨ε, hε, lt_of_eq_of_lt (lintegral_congr fun n => ?_) h⟩
    rw [lam_eq hr, Finset.univ_eq_empty, Finset.sum_empty, zero_add, ite_eq_left rfl]
  obtain ⟨i, α, β, hi, hα, hβ, hzz⟩ := hz.resolve_left hs.ne'
  have hlam : ∀ n : ↥d.N, d.lam (d.inrToH n) = (α * ell (n : GSpin d.QV) (e i) +
      lam' (n : GSpin d.QV)) + β * ell (n : GSpin d.QV) (f i) := fun n => by
    rw [lam_eq hr, hzz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hsum : ∀ (g : Fin s → F), (∑ k : Fin s, if (k : ℕ) + 1 = s then g k else 0) = g i :=
    fun g => by
      rw [Finset.sum_eq_single i, ite_eq_left hi]
      · intro k _ hk
        exact ite_eq_right fun h => hk (Fin.ext (by omega))
      · simp
  by_cases hpl : W = ⊥ ∧ s = 1
  · -- `V₀` a hyperbolic plane
    obtain ⟨ε, hε, h⟩ := key (c := fun _ => α) (w := 0) (c' := β) (fun _ => hα) (zero_mem _)
      (Or.inr ⟨hpl.1, hβ⟩) (fun h => absurd h hs.ne') hδ
    refine ⟨ε, hε, lt_of_eq_of_lt (lintegral_congr fun n => ?_) h⟩
    rw [hsum, ite_eq_left (show (i : ℕ) = 0 by omega), ite_eq_right hs.ne', hlam]
    congr 5; ring
  -- `V₀` isotropic of dimension at least `3`
  obtain ⟨w, c', hw, hw', hc'⟩ : ∃ (w : d.V0) (c' : F), w ∈ W ∧
      (w ≠ 0 ∧ c' = 0 ∨ W = ⊥ ∧ c' ≠ 0) ∧ ((i : ℕ) = 0 → c' = 0) := by
    by_cases h : W = ⊥
    · exact ⟨0, 1, zero_mem _, Or.inr ⟨h, one_ne_zero⟩, fun h0 => absurd ⟨h, by omega⟩ hpl⟩
    · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      exact ⟨w, 0, hw, Or.inl ⟨hw0, rfl⟩, fun _ => rfl⟩
  have hcx : Continuous fun n : ↥d.N => α * ell (n : GSpin d.QV) (e i) + lam' (n : GSpin d.QV) :=
    (continuous_const.mul (continuous_ell _)).add continuous_lam'
  have hcy : Continuous fun n : ↥d.N => β * ell (n : GSpin d.QV) (f i) :=
    continuous_const.mul (continuous_ell _)
  obtain ⟨δ', hδ', hav⟩ := lintegral_lt_top_of_torus (haar : Measure ↥d.N) (lamConj hF)
    (continuous_lamConj hF) hcx hcy
    (fun t n => by rw [coe_lamConj, ell_conj_e hr hF t _ hi, lam'_conj]; ring)
    (fun t n => by rw [coe_lamConj, ell_conj_f hr hF t _ hi]; ring) hδ
  obtain ⟨ε, hε, h⟩ := key (c := fun _ => α) (fun _ => hα) hw hw' (fun h => absurd h hs.ne') hδ'
  have hΘc : Continuous fun n : ↥d.N =>
      J.xi (n : GSpin d.QV) * Real.exp (ε * logNorm F (GSpin d.QV) n) :=
    (J.continuous_xi.comp continuous_subtypeVal).mul
      ((continuous_const.mul ((continuous_logNorm _).comp continuous_subtypeVal)).rexp)
  have hΘ0 : ∀ n : ↥d.N, 0 ≤ J.xi (n : GSpin d.QV) * Real.exp (ε * logNorm F (GSpin d.QV) n) :=
    fun n => mul_nonneg (J.xi_nonneg _) (Real.exp_pos _).le
  have h3 := hav _ hΘc.measurable.ennreal_ofReal (fun U hU => by
    obtain ⟨C, hC, hCU⟩ := exists_xi_exp_conj_le J hε (hU.image (continuous_lamTorus hF))
    exact ⟨C, hC, fun t ht n => hCU _ ⟨t, ht, rfl⟩ n⟩) (by
    refine lt_of_eq_of_lt (lintegral_congr fun n => ?_) h
    rw [← ENNReal.ofReal_mul (hΘ0 n), hsum, ite_eq_right hs.ne', zero_add]
    congr 5
    split_ifs with h0
    · rw [hc' h0, zero_mul, add_zero]
    · rw [add_zero])
  refine ⟨ε, hε, lt_of_eq_of_lt (lintegral_congr fun n => ?_) h3⟩
  rw [← ENNReal.ofReal_mul (hΘ0 n), hlam]

/-- **`∫_N Ξ^G(1, n) e^{ε σ(n)} (1 + |λ(n)|)^{-δ} dn < ∞`** for some `ε > 0`, for every `δ > 0`
(Beuzart-Plessis, Astérisque 418, proof of Lemma 6.5.1(iii)).

Non-archimedean, with a real counterpart: see the file header. -/
theorem exists_lintegral_N_xiHC_exp_lt_top (IW : d.IwasawaDatum) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∫⁻ n : ↥d.N, ENNReal.ofReal
      (IW.xiHC (d.inr n) * Real.exp (ε * d.logNormG (d.inr n)) *
        (1 + ‖d.lam (d.inrToH n)‖) ^ (-δ)) ∂haar < ⊤ := by
  rcases Nat.eq_zero_or_pos d.r with hr | hr
  · have : Subsingleton ↥d.N :=
      ⟨fun a b => (d.eq_one_of_mem_N_of_r_eq_zero hr a).trans
        (d.eq_one_of_mem_N_of_r_eq_zero hr b).symm⟩
    refine ⟨1, one_pos, ?_⟩
    let g : ↥d.N → ℝ≥0∞ := fun n => ENNReal.ofReal (IW.xiHC (d.inr n) *
      Real.exp (1 * d.logNormG (d.inr n)) * (1 + ‖d.lam (d.inrToH n)‖) ^ (-δ))
    refine lt_of_eq_of_lt ((lintegral_congr fun n => congrArg g (Subsingleton.elim n 1)).trans
      (lintegral_const _)) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_univ.measure_lt_top
  obtain ⟨C, hC, hle⟩ := d.exists_xiHC_inr_le IW
  obtain ⟨B, hB, hσ⟩ := exists_logNorm_le_of_affine (F := F)
    (LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) ((1, 0) : d.ambient)
  have hB0 : 0 < B := one_pos.trans_le hB
  have hσ' : ∀ v : GSpin d.QV, d.logNormG (d.inr v) ≤ B * logNorm F (GSpin d.QV) v := fun v =>
    hσ d.G (GSpin d.QV) (d.inr v) v (Prod.ext (zero_add _).symm (add_zero _).symm)
      (Prod.ext (zero_add _).symm (add_zero _).symm)
  obtain ⟨ε, hε, h⟩ := exists_lintegral_N_xi_lt_top hr IW.sndDecomp IW.fullV rfl hδ
  refine ⟨ε / B, by positivity, lt_of_le_of_lt ((lintegral_mono fun n => ?_).trans
    (lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top).le)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩
  rw [← ENNReal.ofReal_mul hC.le, ← mul_assoc, ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine mul_le_mul (hle _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (mul_nonneg hC.le (IW.sndDecomp.xi_nonneg _))
  calc _ ≤ ε / B * (B * logNorm F (GSpin d.QV) n) := by gcongr; exact hσ' _
    _ = _ := by field_simp

end GGPData

end GSpinGGP
