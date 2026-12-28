/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HModAGHFubini
import GSpinGGP.TraceFormula.XiUnipotent

/-!
# Convergence of `∫_{H/A_{G,H}} Ξ^G e^{εσ} (1 + |λ|)^{-δ}` (Thesis Lemma 8.2.1(iii))

`GGPData.lemma_6_5_1_iii` (Thesis Lemma 8.2.1(iii); Beuzart-Plessis, Astérisque 418, Lemma
6.5.1(iii)).

**Proof.** Let `G₀ = GSpin(W) × GSpin(V₀)`.  `exists_lintegral_N_xiHC_exp_le`: for every `ε₀ > 0`
and small `ε > 0`,
`∫_N Ξ^G(a n) e^{ε σ(a n)} (1 + |λ(n)|)^{-δ} dn ≤ C Ξ^{G₀}(a) e^{ε₀ σ₀(a)}` for `a ∈ GSpin(W)`,
where `σ₀` is the log-norm of `G₀` modulo `A_{G,H}`.  With this, `H/A_{G,H} = GSpin(W)/A_{G,H} ⋉ N`
(`exists_lintegral_HmodAGH`) and part (i) for `G₀` give the lemma.  For the estimate let `S` be the
log-norm of `a` in `G₀`, minimal modulo `A_{G,H}`:
* for `σ(n) ≤ b S`, `e^{ε σ(a n)}` is at most `C e^{ε₀ S} σ(a n)^{-D}`, and the integral of
  `Ξ^G(a n) σ(a n)^{-D}` is `≤ C Ξ^{G₀}(a)` (`exists_lintegral_N_xiHC_le`);
* for `σ(n) > b S`, `Ξ^G(a n) ≤ C e^{α S} Ξ^G(n)`, and the integral of
  `Ξ^G(n) e^{ε₁ σ(n)} (1 + |λ(n)|)^{-δ}` converges (`exists_lintegral_N_xiHC_exp_lt_top`); for large
  `b` the factor `e^{-ε₁ σ(n)/2}` absorbs `e^{α S}` and the inverse of `Ξ^{G₀}(a)`.

Non-archimedean, because the estimates of `Ξ` it rests on are; the statement has the same form over
`ℝ` and `ℂ`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- `σ_G(a, a) ≤ C σ_{G₀}(a, a)` on `GSpin(W)`. -/
private theorem exists_logNormG_diag_le_base :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : GSpin d.QW,
      d.logNormG (d.diag a) ≤ C * d.base.logNormG (d.base.diag a) := by
  obtain ⟨C, hC, h⟩ := exists_logNorm_le_of_affine (F := F)
    ((LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) +
      LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) ∘ₗ
        (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap) ∘ₗ
      LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.base.QV)) (0 : d.ambient)
  have key : ∀ a : GSpin d.QW, (((d.diag a : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) +
        LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) ∘ₗ
          (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap) ∘ₗ
        LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.base.QV))
          (((d.base.diag a : ↥d.base.G) : d.base.ambientˣ) : d.base.ambient) + 0 := fun a =>
    Prod.ext ((add_zero _).trans (add_zero _)).symm ((add_zero _).trans (zero_add _)).symm
  refine ⟨C, hC, fun a => h _ _ _ _ (key a) ?_⟩
  rw [← map_inv, ← map_inv]
  exact key a⁻¹

/-- `Ξ^{G₀}(a) ≥ c e^{-α σ(a)}`. -/
private theorem exists_exp_neg_le_xiHC (IW : d.IwasawaDatum) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ g, Real.exp (-(α * d.logNormG g)) ≤ C * IW.xiHC g := by
  obtain ⟨C, α, hC, hα, h⟩ := d.exists_xiHC_mul_le_exp IW
  have h1 : 0 < IW.xiHC 1 := IW.toIwasawaDecomp.xi_pos 1
  refine ⟨C / IW.xiHC 1, α, by positivity, hα, fun g => ?_⟩
  have h2 := (h g g⁻¹).1
  rw [mul_inv_cancel, d.logNormG_inv] at h2
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div,
    div_mul_eq_mul_div, one_le_div h1]
  linarith

/-- The integrand of the lemma, as a function on `H`. -/
private def lamIntegrand (IW : d.IwasawaDatum) (ε δ : ℝ) (h : ↥d.H) : ℝ :=
  IW.xiHC h * Real.exp (ε * d.logNormMod h) * (1 + ‖d.lam h‖) ^ (-δ)

variable {d} in
private theorem lamIntegrand_nonneg (IW : d.IwasawaDatum) (ε δ : ℝ) (h : ↥d.H) :
    0 ≤ lamIntegrand d IW ε δ h :=
  mul_nonneg (mul_nonneg (IW.toIwasawaDecomp.xi_nonneg _) (Real.exp_pos _).le)
    (Real.rpow_nonneg (by positivity) _)

private theorem lamIntegrand_AGHinH_mul (IW : d.IwasawaDatum) (ε δ : ℝ) {s : ↥d.H}
    (hs : s ∈ d.AGHinH) (h : ↥d.H) : lamIntegrand d IW ε δ (s * h) = lamIntegrand d IW ε δ h := by
  have h1 : d.logNormMod ((s * h : ↥d.H) : ↥d.G) = d.logNormMod h :=
    d.isLogNorm_logNormG.infLeft_mul_left (S := d.AGH) (s := (s : ↥d.G)) hs _
  have h2 : d.lam (s * h) = d.lam h := by
    rw [d.lam_mul, d.lam_eq_zero_of_mem_AGH hs, zero_add]
  rw [lamIntegrand, d.xiHC_AGHinH_mul IW hs, h1, h2]; rfl

private theorem diagToH_scalarGSpin_mem (c : Fˣ) : d.diagToH (scalarGSpin d.QW c) ∈ d.AGHinH :=
  ⟨c, rfl⟩

/-- The pointwise estimate, for real numbers: `x = Ξ^G(a n)`, `x' = Ξ^G(n)`, `m`, `σ` the log-norms
of `a n` modulo `A_{G,H}` and in `G`, `t` that of `n`, `S` that of `a`. -/
private theorem pointwise_le {ε ε₀ ε₁ α α₂ b k C₁ C₃ C₅ x x' m σ t S R : ℝ} {D : ℕ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) (hC₅ : 0 < C₅)
    (hb : ((α + 1) * C₅ + α₂) = ε₁ / 2 * b) (hk : k = C₅ + b) (hk0 : 0 < k)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hε2 : ε ≤ ε₁ / 2) (hε3 : ε ≤ ε₀ / (2 * k))
    (h₃ : ∀ y : ℝ, 0 < y → Real.exp (-(ε₀ / (2 * k) * y)) ≤ C₃ * (y ^ D)⁻¹)
    (hS : 1 ≤ S) (hx : 0 ≤ x) (hx' : 0 ≤ x') (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hm : 0 ≤ m)
    (hmσ : m ≤ σ) (hσ1 : 1 ≤ σ) (hσ : σ ≤ C₅ * S + t) (ht0 : 0 ≤ t)
    (h₁ : x ≤ C₁ * Real.exp (α * (C₅ * S)) * x') :
    x * Real.exp (ε * m) * R ≤ C₃ * Real.exp (ε₀ * S) * (x * (σ ^ D)⁻¹) +
      C₁ * Real.exp (-(α₂ * S)) * (x' * Real.exp (ε₁ * t) * R) := by
  rcases le_total t (b * S) with ht | ht
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have h7 : Real.exp (ε * m) ≤ Real.exp (ε₀ * S) * Real.exp (-(ε₀ / (2 * k) * σ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h8 : ε * m ≤ ε₀ / (2 * k) * σ := mul_le_mul hε3 hmσ hm (by positivity)
      have h9 : ε₀ / (2 * k) * σ ≤ ε₀ / 2 * S := by
        calc _ ≤ ε₀ / (2 * k) * (k * S) := by gcongr; rw [hk]; linarith
          _ = _ := by field_simp
      linarith
    calc x * Real.exp (ε * m) * R ≤ x * Real.exp (ε * m) :=
          mul_le_of_le_one_right (by positivity) hR1
      _ ≤ x * (Real.exp (ε₀ * S) * (C₃ * (σ ^ D)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (h7.trans ?_) hx
          gcongr
          exact h₃ σ (by linarith)
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have h7 : Real.exp (α * (C₅ * S)) * Real.exp (ε * m) ≤
        Real.exp (-(α₂ * S)) * Real.exp (ε₁ * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h8 : ε * m ≤ C₅ * S + ε₁ / 2 * t := by
        calc _ ≤ ε * (C₅ * S + t) := by gcongr; exact hmσ.trans hσ
          _ = ε * (C₅ * S) + ε * t := mul_add _ _ _
          _ ≤ 1 * (C₅ * S) + ε₁ / 2 * t := by gcongr
          _ = _ := by rw [one_mul]
      have h9 : ((α + 1) * C₅ + α₂) * S ≤ ε₁ / 2 * t := by
        rw [hb, mul_assoc]; gcongr
      linarith
    calc x * Real.exp (ε * m) * R ≤ C₁ * Real.exp (α * (C₅ * S)) * x' * Real.exp (ε * m) * R := by
          gcongr
      _ = C₁ * x' * R * (Real.exp (α * (C₅ * S)) * Real.exp (ε * m)) := by ring
      _ ≤ C₁ * x' * R * (Real.exp (-(α₂ * S)) * Real.exp (ε₁ * t)) := by gcongr
      _ = _ := by ring

/-- The pointwise estimate, integrated. -/
private theorem lintegral_le_of_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g h : X → ℝ} {A B P : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hg : Measurable g) (hle : ∀ n, f n ≤ A * g n + B * h n)
    (hgP : ∫⁻ n, ENNReal.ofReal (g n) ∂μ ≤ ENNReal.ofReal P)
    (hh : ∫⁻ n, ENNReal.ofReal (h n) ∂μ < ⊤) :
    ∫⁻ n, ENNReal.ofReal (f n) ∂μ ≤
      ENNReal.ofReal (A * P + B * (∫⁻ n, ENNReal.ofReal (h n) ∂μ).toReal) := by
  calc _ ≤ ∫⁻ n, (ENNReal.ofReal (A * g n) + ENNReal.ofReal (B * h n)) ∂μ :=
        lintegral_mono fun n => (ENNReal.ofReal_le_ofReal (hle n)).trans ENNReal.ofReal_add_le
    _ = ENNReal.ofReal A * ∫⁻ n, ENNReal.ofReal (g n) ∂μ +
          ENNReal.ofReal B * ∫⁻ n, ENNReal.ofReal (h n) ∂μ := by
        rw [lintegral_add_left (hg.const_mul A).ennreal_ofReal,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal P + ENNReal.ofReal B *
          ENNReal.ofReal (∫⁻ n, ENNReal.ofReal (h n) ∂μ).toReal := by
        rw [ENNReal.ofReal_toReal hh.ne]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB,
          ENNReal.ofReal_add (by positivity) (by positivity)]

/-- `λ = 0` on `GSpin(W)`. -/
private theorem lam_diagToH_mul (a : GSpin d.QW) (n : ↥d.N) :
    d.lam (d.diagToH a * d.inrToH n) = d.lam (d.inrToH n) := by
  rw [d.lam_mul, d.lam_eq_zero_of_eq_diag (a := a) rfl, zero_add]

/-- The estimate with the log-norm of `G₀` in place of the one modulo `A_{G,H}`. -/
private theorem exists_lintegral_N_le_aux (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum)
    {δ ε₀ : ℝ} (hδ : 0 < δ) (hε₀ : 0 < ε₀) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ a : GSpin d.QW,
      ∫⁻ n : ↥d.N, ENNReal.ofReal (lamIntegrand d IW ε δ (d.diagToH a * d.inrToH n)) ∂haar ≤
        ENNReal.ofReal (C * (IW₀.xiHC (d.base.diag a) *
          Real.exp (ε₀ * d.base.logNormG (d.base.diag a)))) := by
  obtain ⟨ε₁, hε₁, hI⟩ := exists_lintegral_N_xiHC_exp_lt_top IW hδ
  obtain ⟨C₁, α, hC₁, hα, h₁⟩ := d.exists_xiHC_mul_le_exp IW
  obtain ⟨C₂, α₂, hC₂, hα₂, h₂⟩ := d.base.exists_exp_neg_le_xiHC IW₀
  obtain ⟨D, C₄, hC₄, h₄⟩ := d.exists_lintegral_N_xiHC_le IW IW₀ 0
  obtain ⟨C₅, hC₅, h₅⟩ := d.exists_logNormG_diag_le_base
  have hC₅' : 0 < C₅ := one_pos.trans_le hC₅
  set I := ∫⁻ n : ↥d.N, ENNReal.ofReal (IW.xiHC (d.inr n) *
    Real.exp (ε₁ * d.logNormG (d.inr n)) * (1 + ‖d.lam (d.inrToH n)‖) ^ (-δ)) ∂haar
  -- the constants
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ ((α + 1) * C₅ + α₂) = ε₁ / 2 * b :=
    ⟨2 * ((α + 1) * C₅ + α₂) / ε₁, by positivity, by field_simp⟩
  have hk0 : 0 < C₅ + b := by positivity
  obtain ⟨C₃, hC₃, h₃⟩ := exists_exp_neg_le_inv_pow (show 0 < ε₀ / (2 * (C₅ + b)) by positivity) D
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε₁ / 2 ∧ ε ≤ ε₀ / (2 * (C₅ + b)) :=
    ⟨min 1 (min (ε₁ / 2) (ε₀ / (2 * (C₅ + b)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ε, C₃ * C₄ + C₁ * C₂ * I.toReal, hε, by positivity, fun a => ?_⟩
  have hS : 1 ≤ d.base.logNormG (d.base.diag a) := d.base.one_le_logNormG _
  have hs := h₅ a
  have hexp := h₂ (d.base.diag a)
  have hX : 0 ≤ IW₀.xiHC (d.base.diag a) := IW₀.toIwasawaDecomp.xi_nonneg _
  have h₄' := h₄ a
  rw [pow_zero, inv_one, mul_one] at h₄'
  generalize d.base.logNormG (d.base.diag a) = S at *
  generalize IW₀.xiHC (d.base.diag a) = X at *
  have hc : Continuous fun n : ↥d.N => d.diag a * d.inr n :=
    continuous_const.mul (d.continuous_inr.comp continuous_subtypeVal)
  refine (lintegral_le_of_pointwise (haar : Measure ↥d.N)
    (A := C₃ * Real.exp (ε₀ * S)) (B := C₁ * Real.exp (-(α₂ * S))) (P := C₄ * X)
    (by positivity) (by positivity) (by positivity)
    ((IW.toIwasawaDecomp.continuous_xi.comp hc).mul
      ((d.continuous_inv_logNormG_pow D).comp hc)).measurable
    (fun n => ?_) h₄' hI).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [lamIntegrand, d.lam_diagToH_mul a n]
    refine pointwise_le hε₀ hε₁ hC₁ hC₃ hC₅' hb rfl hk0 hε hε1 hε2 hε3 h₃ hS
      (IW.toIwasawaDecomp.xi_nonneg _) (IW.toIwasawaDecomp.xi_nonneg _)
      (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (d.lam (d.inrToH n))])
        (by linarith))
      (d.isLogNorm_logNormMod.nonneg _) (d.logNormModSub_le _ _) (d.one_le_logNormG _)
      ((d.logNormG_mul_le _ _).trans (by linarith)) (d.isLogNorm_logNormG.nonneg _) ?_
    refine (h₁ (d.inr n) (d.diag a)).2.trans (mul_le_mul_of_nonneg_right ?_
      (IW.toIwasawaDecomp.xi_nonneg _))
    gcongr
  · have hE : 1 ≤ Real.exp (ε₀ * S) := Real.one_le_exp (by positivity)
    have h10 : C₁ * Real.exp (-(α₂ * S)) * I.toReal ≤
        C₁ * (C₂ * X * Real.exp (ε₀ * S)) * I.toReal := by
      gcongr
      exact hexp.trans (le_mul_of_one_le_right (by positivity) hE)
    calc _ ≤ C₃ * Real.exp (ε₀ * S) * (C₄ * X) +
          C₁ * (C₂ * X * Real.exp (ε₀ * S)) * I.toReal := by linarith
      _ = _ := by ring

/-- **The integral over `N`** (Beuzart-Plessis, Astérisque 418, proof of Lemma 6.5.1(iii)): for
`δ, ε₀ > 0` there are `ε, C > 0` with
`∫_N Ξ^G(a n) e^{ε σ(a n)} (1 + |λ(n)|)^{-δ} dn ≤ C Ξ^{G₀}(a) e^{ε₀ σ₀(a)}` for `a ∈ GSpin(W)`,
`G₀ = GSpin(W) × GSpin(V₀)`, with `σ`, `σ₀` the log-norms of `G`, `G₀` modulo `A_{G,H}`.

Non-archimedean proof; the statement has the same form over `ℝ` and `ℂ`. -/
theorem exists_lintegral_N_xiHC_exp_le (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum)
    {δ ε₀ : ℝ} (hδ : 0 < δ) (hε₀ : 0 < ε₀) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ a : GSpin d.QW,
      ∫⁻ n : ↥d.N, ENNReal.ofReal (IW.xiHC (d.diagToH a * d.inrToH n : ↥d.H) *
          Real.exp (ε * d.logNormMod (d.diagToH a * d.inrToH n : ↥d.H)) *
          (1 + ‖d.lam (d.diagToH a * d.inrToH n)‖) ^ (-δ)) ∂haar ≤
        ENNReal.ofReal (C * (IW₀.xiHC (d.base.diag a) *
          Real.exp (ε₀ * d.base.logNormMod (d.base.diag a)))) := by
  obtain ⟨ε, C, hε, hC, h⟩ := d.exists_lintegral_N_le_aux IW IW₀ hδ hε₀
  refine ⟨ε, C * Real.exp ε₀, hε, by positivity, fun a => ?_⟩
  -- a representative of `a` modulo the scalars with almost minimal log-norm
  obtain ⟨⟨_, c, rfl⟩, hs⟩ := exists_lt_of_ciInf_lt
    (show infLeft d.base.logNormG d.base.AGH (d.base.diag a) <
      d.base.logNormMod (d.base.diag a) + 1 from lt_add_one _)
  have hs' : d.base.logNormG (d.base.diag (scalarGSpin d.QW c * a)) ≤
      d.base.logNormMod (d.base.diag a) + 1 := by
    rw [map_mul]; exact hs.le
  have h1 : IW₀.xiHC (d.base.diag (scalarGSpin d.QW c * a)) = IW₀.xiHC (d.base.diag a) := by
    rw [map_mul]
    exact d.base.xiHC_AGHinH_mul IW₀ (d.base.diagToH_scalarGSpin_mem c) (d.base.diagToH a)
  have h2 : ∀ n : ↥d.N, lamIntegrand d IW ε δ (d.diagToH (scalarGSpin d.QW c * a) * d.inrToH n) =
      lamIntegrand d IW ε δ (d.diagToH a * d.inrToH n) := fun n => by
    rw [map_mul, mul_assoc, d.lamIntegrand_AGHinH_mul IW ε δ (d.diagToH_scalarGSpin_mem c)]
  have h3 := h (scalarGSpin d.QW c * a)
  simp only [h2] at h3
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hx : 0 ≤ IW₀.xiHC (d.base.diag a) := IW₀.toIwasawaDecomp.xi_nonneg _
  rw [h1]
  calc _ ≤ C * (IW₀.xiHC (d.base.diag a) *
        Real.exp (ε₀ * (d.base.logNormMod (d.base.diag a) + 1))) := by gcongr
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

/-! ### Passage to `H/A_{G,H}` -/

/-- An `A_{G,H}`-invariant function on `H` is measurable if the function it defines on
`H/A_{G,H}` is. -/
private theorem measurable_of_out {Y : Type*} [MeasurableSpace Y] {f : ↥d.H → Y}
    (hf : ∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h)
    (hm : Measurable fun q : d.HmodAGH => f (Quotient.out q)) : Measurable f := by
  have h1 : f = (fun q : d.HmodAGH => f (Quotient.out q)) ∘ QuotientGroup.mk := funext fun h => by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul d.AGHinH h
    change f h = f (Quotient.out (QuotientGroup.mk h : d.HmodAGH))
    rw [hs, Subgroup.mem_center_iff.1 (d.AGHinH_le_center s.2) h]
    exact (hf s s.2 h).symm
  rw [h1]
  exact hm.comp QuotientGroup.continuous_mk.measurable

private theorem measurable_lamIntegrand_out (IW : d.IwasawaDatum) (ε δ : ℝ) :
    Measurable fun q : d.HmodAGH => lamIntegrand d IW ε δ (Quotient.out q) := by
  have h : Continuous fun q : d.HmodAGH => d.lam (Quotient.out q) :=
    continuous_comp_out_of_invariant d.AGHinH d.continuous_lam fun g s hs => by
      rw [d.lam_mul, d.lam_eq_zero_of_mem_AGH hs, add_zero]
  exact ((d.measurable_xiHC_out IW).mul ((d.measurable_logNormMod_out.const_mul _).exp)).mul
    ((h.norm.measurable.const_add 1).pow_const _)

/-- For `r = 0`, integrability over `H/A_{G,H}` as an integral over `GSpin(W)/F^×`. -/
private theorem lintegral_quot_lt_top_of_r_eq_zero (hr : d.r = 0) (IW : d.IwasawaDatum) {ε : ℝ}
    [MeasurableSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)]
    [BorelSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)]
    (hi : Integrable (fun q : d.HmodAGH => IW.xiHC (Quotient.out q : ↥d.H) *
      Real.exp (ε * d.logNormMod (Quotient.out q : ↥d.H))) haar) :
    ∫⁻ q : GSpin d.QW ⧸ (scalarGSpin d.QW).range,
      ENNReal.ofReal (IW.xiHC (d.diag (Quotient.out q)) *
        Real.exp (ε * d.logNormMod (d.diag (Quotient.out q)))) ∂haar < ⊤ := by
  obtain ⟨c, hc0, -, hc⟩ := d.exists_lintegral_HmodAGH
  let f : ↥d.H → ℝ≥0∞ := fun h => ENNReal.ofReal (IW.xiHC h * Real.exp (ε * d.logNormMod h))
  have hf : ∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h := fun s hs h => by
    have h1 : d.logNormMod ((s * h : ↥d.H) : ↥d.G) = d.logNormMod h :=
      d.isLogNorm_logNormG.infLeft_mul_left (S := d.AGH) (s := (s : ↥d.G)) hs _
    simp only [f]
    rw [d.xiHC_AGHinH_mul IW hs, h1]
  have hfm : Measurable f := d.measurable_of_out hf
    ((d.measurable_xiHC_out IW).mul
      ((d.measurable_logNormMod_out.const_mul _).exp)).ennreal_ofReal
  have h1 := hi.lintegral_lt_top
  change ∫⁻ q : d.HmodAGH, f (Quotient.out q) ∂haar < ⊤ at h1
  rw [hc f hfm hf] at h1
  have h2 : ∀ a : GSpin d.QW, ∫⁻ n : ↥d.N, f (d.diagToH a * d.inrToH n) ∂haar =
      f (d.diagToH a) * (haar : Measure ↥d.N) Set.univ := fun a => by
    rw [← lintegral_const]
    refine lintegral_congr fun n => ?_
    rw [d.eq_one_of_mem_N_of_r_eq_zero hr n, map_one, mul_one]
  have : Subsingleton ↥d.N :=
    ⟨fun a b => (d.eq_one_of_mem_N_of_r_eq_zero hr a).trans
      (d.eq_one_of_mem_N_of_r_eq_zero hr b).symm⟩
  simp only [h2] at h1
  rw [lintegral_mul_const' _ _ isCompact_univ.measure_ne_top] at h1
  exact ENNReal.lt_top_of_mul_ne_top_left (ENNReal.lt_top_of_mul_ne_top_right h1.ne hc0).ne
    (measure_univ_pos.2 (NeZero.ne _)).ne'

/-- **Thesis Lemma 8.2.1(iii)** (adapted from BP Lemma 6.5.1(iii)):
for every `δ > 0` there is `ε > 0` with
`∫_{H(F)/A_{G,H}(F)} Ξ^G(h) e^{ε σ(h)} (1 + |λ(h)|)^{-δ} dh < ∞`.  (`|·|` is the norm of `F`;
the normalized absolute value is a fixed power of it, which only rescales `δ`.)

Non-archimedean proof; the statement has the same form over `ℝ` and `ℂ`. -/
theorem lemma_6_5_1_iii (IW : d.IwasawaDatum) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun q : d.HmodAGH =>
      IW.xiHC (Quotient.out q : ↥d.H) * Real.exp (ε * d.logNormMod (Quotient.out q : ↥d.H)) *
        (1 + ‖d.lam (Quotient.out q)‖) ^ (-δ)) Measure.haar := by
  borelize (GSpin d.QW ⧸ (scalarGSpin d.QW).range)
  obtain ⟨Fl, hFl⟩ := IsotropicFlag.exists_isFull d.base.QV
  obtain ⟨IW₀, -, -⟩ := exists_iwasawaDatum_of_isFull (d := d.base) IW.fullW hFl
  obtain ⟨ε₀, hε₀, hi⟩ := d.base.lemma_6_5_1_i rfl IW₀
  have hΦ : ∫⁻ q : GSpin d.QW ⧸ (scalarGSpin d.QW).range,
      ENNReal.ofReal (IW₀.xiHC (d.base.diag (Quotient.out q)) *
        Real.exp (ε₀ * d.base.logNormMod (d.base.diag (Quotient.out q)))) ∂haar < ⊤ :=
    d.base.lintegral_quot_lt_top_of_r_eq_zero rfl IW₀ hi
  obtain ⟨ε, C, hε, hC, h⟩ := d.exists_lintegral_N_xiHC_exp_le IW IW₀ hδ hε₀
  have hm := d.measurable_lamIntegrand_out IW ε δ
  refine ⟨ε, hε, hm.aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal (f := fun q : d.HmodAGH =>
    lamIntegrand d IW ε δ (Quotient.out q)) (.of_forall fun q => lamIntegrand_nonneg IW ε δ _)).2 ?_
  obtain ⟨c, -, hc, hH⟩ := d.exists_lintegral_HmodAGH
  have hf : ∀ s ∈ d.AGHinH, ∀ k, ENNReal.ofReal (lamIntegrand d IW ε δ (s * k)) =
      ENNReal.ofReal (lamIntegrand d IW ε δ k) := fun s hs k => by
    rw [d.lamIntegrand_AGHinH_mul IW ε δ hs]
  refine (hH (fun k => ENNReal.ofReal (lamIntegrand d IW ε δ k))
    (d.measurable_of_out hf hm.ennreal_ofReal) hf).trans_lt (ENNReal.mul_lt_top hc.lt_top ?_)
  refine (lintegral_mono fun q => (h (Quotient.out q)).trans_eq
    (ENNReal.ofReal_mul hC.le)).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΦ

end GGPData

end GSpinGGP
