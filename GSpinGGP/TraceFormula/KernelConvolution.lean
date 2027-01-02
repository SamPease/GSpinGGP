/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.XiDoubling
import GSpinGGP.TraceFormula.GammaG
import GSpinGGP.TraceFormula.KernelBound
import GSpinGGP.TraceFormula.XiIntegrable

/-!
# The kernel `K^A_{f,f'}` of two Harish-Chandra Schwartz functions

`K^A_{f,f'}(g₁, g₂) = ∫_{G(F)} f(g₁⁻¹ g g₂) f'(g) dg` (`GGPData.kernelA`) for
`f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` and `f' ∈ 𝒞(G(F))`. The second function is not equivariant: the integral
is over `G(F)`, not over `A_G(F)\G(F)`.

* `IwasawaDatum.exists_integral_xi_mul_mul_le`:
  `∫_{G(F)} Ξ(x⁻¹ g y) Ξ(g) σ_G(g)^{-D} dg ≤ C Ξ(x) Ξ(y)` for some `D`.
* `exists_integral_norm_kernelA_le`: for every `n`,
  `∫_{G(F)} |f(g₁⁻¹ g g₂) f'(g)| dg ≤ C Ξ(g₁) σ(g₁)^n Ξ(g₂) σ(g₂)^{-n}`, `σ = σ_{A_G\G}`,
  uniformly in `g₁` and `g₂`; in particular `K^A` converges absolutely.
* `kernelA_mem_HCSchwartzChi`: `K^A_{f,f'}(g₁, ·) ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` for each `g₁`. At
  `g₁ = h⁻¹` this is the function `f'^∨ * L(h⁻¹) f` of the proof of Thesis Lemma 9.2.3(v)
  (Beuzart-Plessis, Astérisque 418, (7.2.3), p. 166), to which Lemma 9.2.3(iv) is applied.

**Three cases.** The two estimates are the same over `ℝ` and `ℂ`. There the membership also needs
them for the derivatives `R(u) K^A_{f,f'}(g₁, ·) = K^A_{R(u)f,f'}(g₁, ·)` and
`L(v) K^A_{f,f'}(g₁, ·) = K^A_{f,R(v)f'}(g₁, ·)`, in place of the bi-invariance used here.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **`∫_{G(F)} Ξ(x⁻¹ g y) Ξ(g) σ_G(g)^{-D} dg ≤ C Ξ(x) Ξ(y)`** for some `D`, uniformly in `x` and
`y`: the doubling principle (Waldspurger 2003, Lemme II.1.3; Beuzart-Plessis, Astérisque 418,
Prop. 1.5.1(vi)) on both sides, and the integrability of `Ξ² σ_G^{-D}` (Prop. 1.5.1(v)). -/
theorem IwasawaDatum.exists_integral_xi_mul_mul_le (IW : d.IwasawaDatum) :
    ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x y : ↥d.G,
      Integrable (fun g => IW.xiHC (x⁻¹ * g * y) * (IW.xiHC g * (d.logNormG g ^ D)⁻¹))
        (haar : Measure ↥d.G) ∧
      ∫ g, IW.xiHC (x⁻¹ * g * y) * (IW.xiHC g * (d.logNormG g ^ D)⁻¹) ∂(haar : Measure ↥d.G) ≤
        C * (IW.xiHC x * IW.xiHC y) := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have := d.isMulRightInvariant_haar_G
  obtain ⟨D, hD⟩ := IW.exists_integrable_xiHC_sq_mul_logNormG_inv_pow
  set I := IW.toIwasawaDecomp
  have hσ := d.isLogNorm_logNormG
  have hΞ : ∀ g, 0 ≤ IW.xiHC g := I.xi_nonneg
  set φ : ↥d.G → ℝ := fun g => IW.xiHC g * (d.logNormG g ^ D)⁻¹
  have hφ0 : ∀ g, 0 ≤ φ g := fun g => mul_nonneg (hΞ g) (inv_nonneg.2 (pow_nonneg (hσ.nonneg g) D))
  have hφc : Continuous φ := I.continuous_xi.mul (d.continuous_inv_logNormG_pow D)
  -- `φ` changes by a bounded factor under translation by `K`
  obtain ⟨c, hc, h1⟩ := hσ.exists_mul_mul_le_mul I.isCompact_K
  have hφK : ∀ k ∈ I.K, ∀ k' ∈ I.K, ∀ g, φ (k * g * k') ≤ c ^ D * φ g := fun k hk k' hk' g => by
    have e : IW.xiHC (k * g * k') = IW.xiHC g := by
      change I.xi _ = I.xi _
      rw [mul_assoc, I.xi_mul_left_mem_K hk, ← I.xi_inv, mul_inv_rev,
        I.xi_mul_left_mem_K (inv_mem hk'), I.xi_inv]
    have h2 : d.logNormG g ≤ c * d.logNormG (k * g * k') := by
      have := h1 (k * g * k') k⁻¹ (inv_mem hk) k'⁻¹ (inv_mem hk')
      rwa [show k⁻¹ * (k * g * k') * k'⁻¹ = g by group] at this
    change IW.xiHC _ * _ ≤ _ * (IW.xiHC _ * _)
    rw [e, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (inv_pow_le_of_le_mul (hσ.pos _) (hσ.pos g) h2 D) (hΞ g)
  have hφK' : ∀ k ∈ I.K, ∀ k' ∈ I.K, ∀ g,
      ENNReal.ofReal (φ (k * g * k')) ≤ ENNReal.ofReal (c ^ D) * ENNReal.ofReal (φ g) :=
    fun k hk k' hk' g => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hφK k hk k' hk' g)
  set J := ∫⁻ g, ENNReal.ofReal (I.xi g) * ENNReal.ofReal (φ g) ∂(haar : Measure ↥d.G)
  have hJ : J ≠ ⊤ := by
    have e : J = ∫⁻ g, ENNReal.ofReal (IW.xiHC g ^ 2 * (d.logNormG g ^ D)⁻¹) ∂haar :=
      lintegral_congr fun g => by
        rw [← ENNReal.ofReal_mul (I.xi_nonneg g), sq, mul_assoc]; rfl
    rw [e]
    exact hD.lintegral_lt_top.ne
  refine ⟨D, (ENNReal.ofReal (c ^ D) ^ 2 * J).toReal, ENNReal.toReal_nonneg, fun x y => ?_⟩
  have h0 : ∀ g, 0 ≤ IW.xiHC (x⁻¹ * g * y) * φ g := fun g => mul_nonneg (hΞ _) (hφ0 g)
  have hm : Continuous fun g => IW.xiHC (x⁻¹ * g * y) * φ g :=
    (I.continuous_xi.comp (by fun_prop)).mul hφc
  have key : ∫⁻ g, ENNReal.ofReal (IW.xiHC (x⁻¹ * g * y) * φ g) ∂(haar : Measure ↥d.G) ≤
      ENNReal.ofReal ((ENNReal.ofReal (c ^ D) ^ 2 * J).toReal * (IW.xiHC x * IW.xiHC y)) := by
    have h := I.lintegral_xi_mul_mul_le_mul hφc.measurable.ennreal_ofReal
      (fun g k hk => by simpa only [one_mul] using hφK' 1 (one_mem _) k hk g)
      (fun g k hk => by simpa only [mul_one] using hφK' k hk 1 (one_mem _) g) x⁻¹ y
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (hΞ x),
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by finiteness) hJ)]
    rw [I.xi_inv] at h
    calc _ = _ := lintegral_congr fun g => ENNReal.ofReal_mul (hΞ _)
      _ ≤ _ := h
      _ = _ := by rw [mul_right_comm]; rfl
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hΞ x) (hΞ y))) key

/-- `σ_{A_G\G}(y) ≤ 3 σ_G(g) σ_{A_G\G}(x) σ_{A_G\G}(x⁻¹ g y)`. -/
private theorem logNormModAG_le_mul (x y g : ↥d.G) : d.logNormModAG y ≤
    3 * (d.logNormG g * d.logNormModAG x * d.logNormModAG (x⁻¹ * g * y)) := by
  have hσ := d.isLogNorm_logNormModAG
  have h1 := hσ.mul_le g⁻¹ (x * (x⁻¹ * g * y))
  have h2 := hσ.mul_le x (x⁻¹ * g * y)
  rw [show g⁻¹ * (x * (x⁻¹ * g * y)) = y by group, hσ.inv_eq] at h1
  have h3 : d.logNormModAG g ≤ d.logNormG g := d.logNormModSub_le _ _
  have ha := d.isLogNorm_logNormG.one_le g
  have hb := hσ.one_le x
  have hc := hσ.one_le (x⁻¹ * g * y)
  have hab := one_le_mul_of_one_le_of_one_le ha hb
  have hbc := one_le_mul_of_one_le_of_one_le hb hc
  have e1 := le_mul_of_one_le_right (zero_le_one.trans ha) hbc
  have e2 := le_mul_of_one_le_right (zero_le_one.trans hb)
    (one_le_mul_of_one_le_of_one_le ha hc)
  have e3 := le_mul_of_one_le_right (zero_le_one.trans hc) hab
  linarith

variable {χ : CentralCharOn d} {IW : d.IwasawaDatum} {f f' : ↥d.G → ℂ}

/-- **Absolute convergence of `K^A_{f,f'}`, with a bound in both variables**: for
`f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`, `f' ∈ 𝒞(G(F))` and every `n`,
`∫_{G(F)} |f(g₁⁻¹ g g₂) f'(g)| dg ≤ C Ξ(g₁) σ(g₁)^n Ξ(g₂) σ(g₂)^{-n}` with `σ = σ_{A_G\G}`.
This contains the first assertion of Thesis Prop. 10.3.1(i) (Beuzart-Plessis, Astérisque 418,
Prop. 9.2.1(i), p. 199). Since `σ(g₁)^n` is a growth factor, it is not the estimate of the last
assertion there, where the decay is in `g₁`. -/
theorem exists_integral_norm_kernelA_le (hf : f ∈ d.HCSchwartzChi χ IW)
    (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g₁ g₂ : ↥d.G,
      Integrable (fun g => f (g₁⁻¹ * g * g₂) * f' g) (haar : Measure ↥d.G) ∧
      ∫ g, ‖f (g₁⁻¹ * g * g₂) * f' g‖ ∂(haar : Measure ↥d.G) ≤
        C * (IW.xiHC g₁ * d.logNormModAG g₁ ^ n) *
          (IW.xiHC g₂ * (d.logNormModAG g₂ ^ n)⁻¹) := by
  have hΞ : ∀ g, 0 < IW.xiHC g := IW.toIwasawaDecomp.xi_pos
  have hσ := d.isLogNorm_logNormModAG
  have hσG := d.isLogNorm_logNormG
  obtain ⟨⟨K, hKo, -, hK⟩, -, hdec⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  obtain ⟨⟨K', hK'o, -, hK'⟩, hdec'⟩ := localIsSchwartz_iff.1 hf'
  have hfc : Continuous f :=
    (isLocallyConstant_of_mul_right_invariant hKo fun g k hk => (hK k hk g).2).continuous
  have hfc' : Continuous f' :=
    (isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hK' k hk g).2).continuous
  obtain ⟨D, C₀, hC₀, h0⟩ := IW.exists_integral_xi_mul_mul_le
  obtain ⟨C₁, hC₁, h1⟩ := HasDecay.exists_norm_le hΞ hσ.pos (hdec n)
  obtain ⟨C₂, hC₂, h2⟩ := HasDecay.exists_norm_le hΞ hσG.pos (hdec' (n + D))
  refine ⟨C₁ * C₂ * 3 ^ n * C₀, by positivity, fun g₁ g₂ => ?_⟩
  obtain ⟨hint, hle⟩ := h0 g₁ g₂
  have hs₁ := hσ.pos g₁
  have hs₂ := hσ.pos g₂
  set B : ℝ := C₁ * C₂ * 3 ^ n * (d.logNormModAG g₁ ^ n * (d.logNormModAG g₂ ^ n)⁻¹) with hB
  -- the integrand is at most `B Ξ(g₁⁻¹ g g₂) Ξ(g) σ_G(g)^{-D}`
  have hpt : ∀ g, ‖f (g₁⁻¹ * g * g₂) * f' g‖ ≤
      B * (IW.xiHC (g₁⁻¹ * g * g₂) * (IW.xiHC g * (d.logNormG g ^ D)⁻¹)) := fun g => by
    have hz := hσ.pos (g₁⁻¹ * g * g₂)
    have hg := hσG.pos g
    have h3 : (d.logNormModAG (g₁⁻¹ * g * g₂) ^ n)⁻¹ ≤
        (3 * (d.logNormG g * d.logNormModAG g₁)) ^ n * (d.logNormModAG g₂ ^ n)⁻¹ :=
      inv_pow_le_of_le_mul hz hs₂ (by linarith [logNormModAG_le_mul g₁ g₂ g]) n
    rw [norm_mul]
    calc _ ≤ C₁ * (IW.xiHC (g₁⁻¹ * g * g₂) *
            ((3 * (d.logNormG g * d.logNormModAG g₁)) ^ n * (d.logNormModAG g₂ ^ n)⁻¹)) *
          (C₂ * (IW.xiHC g * (d.logNormG g ^ (n + D))⁻¹)) := by
          have := (hΞ (g₁⁻¹ * g * g₂)).le
          refine mul_le_mul ((h1 _).trans ?_) (h2 g) (norm_nonneg _) (by positivity)
          gcongr
      _ = _ := by
          rw [hB, pow_add, mul_pow, mul_pow]
          field_simp
  have hi : Integrable (fun g => f (g₁⁻¹ * g * g₂) * f' g) (haar : Measure ↥d.G) :=
    (hint.const_mul B).mono' ((hfc.comp (by fun_prop)).mul hfc').aestronglyMeasurable
      (.of_forall hpt)
  refine ⟨hi, (integral_mono hi.norm (hint.const_mul B) hpt).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [hB]
  ring

/-- **`K^A_{f,f'}(g₁, ·) ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`** for `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`, `f' ∈ 𝒞(G(F))` and
`g₁ ∈ G(F)` (Thesis Prop. 10.3.1(i), second assertion, and proof of Lemma 9.2.3(v);
Beuzart-Plessis, Astérisque 418, Prop. 9.2.1(i), p. 199). -/
theorem kernelA_mem_HCSchwartzChi (hf : f ∈ d.HCSchwartzChi χ IW)
    (hf' : LocalIsSchwartz F IW.xiHC d.logNormG f') (g₁ : ↥d.G) :
    d.kernelA f f' g₁ ∈ d.HCSchwartzChi χ IW := by
  have := d.isMulRightInvariant_haar_G
  have hΞ : ∀ g, 0 < IW.xiHC g := IW.toIwasawaDecomp.xi_pos
  obtain ⟨⟨K, hKo, hKc, hK⟩, hχ, -⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, -⟩ := localIsSchwartz_iff.1 hf'
  refine (d.mem_HCSchwartzChi_iff χ).2 ⟨⟨K ⊓ K', hKo.inter hK'o, hKc.inter_right
    (K'.isClosed_of_isOpen hK'o), fun k hk y => ⟨?_, ?_⟩⟩, fun a y => ?_, fun n => ?_⟩
  · -- left invariance comes from the right invariance of `f'`
    rw [kernelA, ← integral_mul_right_eq_self _ k⁻¹]
    refine integral_congr_ae (.of_forall fun g => ?_)
    change f (g₁⁻¹ * (g * k⁻¹) * (k * y)) * f' (g * k⁻¹) = f (g₁⁻¹ * g * y) * f' g
    rw [(hK' k⁻¹ (inv_mem (Subgroup.mem_inf.1 hk).2) g).2]
    congr 2
    group
  · refine integral_congr_ae (.of_forall fun g => congrArg (· * f' g) ?_)
    change f (g₁⁻¹ * g * (y * k)) = f (g₁⁻¹ * g * y)
    rw [← mul_assoc, (hK k hk.1 _).2]
  · rw [kernelA, kernelA, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    change f (g₁⁻¹ * g * (a * y)) * f' g = _ * (f (g₁⁻¹ * g * y) * f' g)
    rw [← mul_assoc, Subgroup.mem_center_iff.1 (d.AG_le_center a.property), mul_assoc, hχ a,
      mul_assoc]
  · obtain ⟨C, hC, h⟩ := exists_integral_norm_kernelA_le hf hf' n
    refine ⟨C * (IW.xiHC g₁ * d.logNormModAG g₁ ^ n), Set.forall_mem_range.2 fun y => ?_⟩
    have hy := pow_pos (d.isLogNorm_logNormModAG.pos y) n
    have h1 : ‖d.kernelA f f' g₁ y‖ ≤ C * (IW.xiHC g₁ * d.logNormModAG g₁ ^ n) *
        (IW.xiHC y * (d.logNormModAG y ^ n)⁻¹) :=
      (norm_integral_le_integral_norm _).trans (h g₁ y).2
    rwa [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (hΞ y), ← le_div_iff₀ hy, mul_div_assoc,
      div_eq_mul_inv (IW.xiHC y)]

end GGPData

end GSpinGGP
