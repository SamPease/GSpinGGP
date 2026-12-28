/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ConeTorus

/-!
# First estimates for `Ξ^{H\G}` (Thesis Prop. 8.4.1(i)(a), (iv))

For a compact `C₀ ⊆ G(F)` with nonempty interior, `Ξ^{H\G}(x) = vol(H(F)\H(F) x C₀)^{-1/2}`
(`GGPData.xiHG`).

* `GGPData.prop_8_4_1_i_a`: `Ξ^{H\G}(xk) ∼ Ξ^{H\G}(x)` uniformly for `k` in a compact set
  (Beuzart-Plessis, Astérisque 418, Prop. 6.7.1(i)(a)).
* `GGPData.prop_8_4_1_iv`: the integral of `Ξ^{H\G}(x)² σ_{H\G}(x)^e` over the ball
  `σ_{H\G}(x) ≤ c` is `≪ c^R` for some `R` (Prop. 6.7.1(iv) there), from the polynomial growth of
  the cone `A_G A₀⁺ A(F)` used for part (iii) (`GGPData.exists_growth_cone`).
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

open WeakCartan

/-- **Thesis Prop. 8.4.1(i)(a)** (BP Prop. 6.7.1(i)(a)): `Ξ^{H\G}(xk) ∼ Ξ^{H\G}(x)` uniformly in
`x ∈ G(F)` and `k` in a compact set. -/
theorem prop_8_4_1_i_a (C₀ : Set ↥d.G) (hC₀ : IsCompact C₀) (hC₀' : (interior C₀).Nonempty)
    {K : Set ↥d.G} (hK : IsCompact K) :
    ∃ c, 0 < c ∧ ∀ g, ∀ k ∈ K, d.xiHG C₀ (d.mkHG (g * k)) ≤ c * d.xiHG C₀ (d.mkHG g) ∧
      d.xiHG C₀ (d.mkHG g) ≤ c * d.xiHG C₀ (d.mkHG (g * k)) := by
  simp only [xiHG_mkHG]
  exact d.isInvariantQuotient_mkHG.exists_relXi_mul_le hC₀ hC₀' hK

/-- **An adapted frame of `V₀`** (Thesis §8.1): a maximal frame beginning with the vector `z₀`
of the line orthogonal to `W`. -/
theorem exists_isFrame_z00 : ∃ (n l : ℕ) (b : Module.Basis (Fin n) F d.V0)
    (_ : IsOrthoBasis d.Q0 b) (_ : IsFrame d.Q0 b (d.Q0 d.z00) l), ∀ h, b ⟨0, h⟩ = d.z00 := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := exists_isFrame
    ((isNondeg_iff_nondegenerate _).1 d.nondeg_Q0) (v₀ := d.z00)
    (by rw [d.Q0_z00]; exact d.ν.ne_zero)
  exact ⟨n, l, b, hb, hf, fun _ => h0⟩

/-- **Thesis Prop. 8.4.1(iv)** (BP Prop. 6.7.1(iv)): for `e ≥ 0` there are `A` and `R` with
`∫_{σ_{H\G}(x) ≤ c} Ξ^{H\G}(x)² σ_{H\G}(x)^e dx ≤ A c^R` for all `c ≥ 1`. -/
theorem prop_8_4_1_iv (C₀ : Set ↥d.G) (hC₀' : (interior C₀).Nonempty) {e : ℝ} (he : 0 ≤ e) :
    ∃ A R : ℝ, ∀ c : ℝ, 1 ≤ c →
      ∫⁻ q : d.HGQuot, ENNReal.ofReal ({q | d.logNormHG q ≤ c}.indicator
        (fun q => d.xiHG C₀ q ^ 2 * d.logNormHG q ^ e) q) ∂d.weilMeasureHG ≤
        ENNReal.ofReal (A * c ^ R) := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  have hb0 : ∀ i : Fin n, (i : ℕ) = 0 → (b i).1 = 0 := fun i hi => by
    rw [show i = ⟨0, (Nat.zero_le l).trans_lt hf.lt⟩ from Fin.ext hi, h0]; rfl
  obtain ⟨CS, hCS, M, N, hg⟩ := exists_growth_cone hb hf h0
  let W := d.weakCartanData hb hf hb0 CS hCS M N hg
  obtain ⟨M', N', hg'⟩ := W.hasPolynomialGrowth d.isLogNorm_logNormModAG d.mkHG_surjective
    d.isInvariantQuotient_mkHG.descends
  rw [d.logNormHG_eq_fiberInf_logNormModAG]
  obtain ⟨A, hA⟩ := d.isInvariantQuotient_mkHG.lintegral_indicator_relXi_sq_rpow_le hC₀'
    W.isCompact_CS_mul_K (d.xiHG_mkHG C₀)
    (d.isLogNorm_logNormModAG.one_le_fiberInf_of_surjective _ d.mkHG_surjective) hg' he
  exact ⟨A, _, hA⟩

end GGPData

end GSpinGGP
