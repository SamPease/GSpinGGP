/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralAverage
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.TraceFormula.XiIntegrable

/-!
# The projection `P_χ` on Harish-Chandra Schwartz functions

`P_χ f(g) = ∫_{A_G(F)} χ(a) f(a g) da` (`chiProj`, Thesis §7.1) maps `𝒞(G(F))` to
`𝒞(A_G(F)\G(F), χ⁻¹)` (`chiProj_mem_HCSchwartzChi`), and for a representation `π` with central
character `χ` on `A_G(F)` the coefficients of `π(P_χ f)`, an integral over `A_G(F)\G(F)`, are those
of `π(f)`, an integral over `G(F)`, up to the choice of measures (`exists_integral_chiProj_mul_eq`).

The estimate is `∫_{A_G(F)} σ_G(a g)^{-(n+D)} da ≪ σ_{A_G\G}(g)^{-n}` for a suitable `D`; the
integrability of `σ_G^{-D}` on `A_G(F)` is deduced from that of `Ξ² σ_G^{-D}` on `G(F)`.

**Three cases.**  Both statements are the same over `ℝ` and `ℂ`; there the first also needs the
bounds for the derivatives `R(u) L(v) P_χ f = P_χ (R(u) L(v) f)`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `σ_G^{-D}` is integrable on `A_G(F)` for some `D`. -/
theorem GGPData.exists_integrable_logNormG_inv_pow_AG (IW : d.IwasawaDatum) :
    ∃ D : ℕ, Integrable (fun a : ↥d.AG => (d.logNormG a ^ D)⁻¹) Measure.haar := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨D, hD⟩ := IW.exists_integrable_xiHC_sq_mul_logNormG_inv_pow
  exact ⟨D, integrable_inv_pow_of_integrable_central d.AG d.isClosed_AG d.AG_le_center
    (ξ := fun g => IW.xiHC g ^ 2) (fun g => pow_pos (IW.toIwasawaDecomp.xi_pos g) 2)
    (fun s hs g => congrArg (· ^ 2) (IW.toIwasawaDecomp.xi_mul_left_of_central (IW.AG_le_P0 hs)
      (Subgroup.mem_center_iff.1 (d.AG_le_center hs)) g))
    d.isLogNorm_logNormG d.continuous_logNormG hD⟩

variable (d) (χ : CentralCharOn d)

/-- **`P_χ` maps `𝒞(G(F))` to `𝒞(A_G(F)\G(F), χ⁻¹)`.** -/
theorem chiProj_mem_HCSchwartzChi (IW : d.IwasawaDatum) {f : ↥d.G → ℂ}
    (hf : LocalIsSchwartz F IW.xiHC d.logNormG f) : chiProj d χ f ∈ d.HCSchwartzChi χ IW := by
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, hdec⟩ := localIsSchwartz_iff.1 hf
  refine (d.mem_HCSchwartzChi_iff χ).2 ⟨⟨K', hK'o, hK'c, fun k hk g => ⟨?_, ?_⟩⟩,
    chiProj_isChiEquivariant d χ f, fun n => ?_⟩
  · refine integral_congr_ae (.of_forall fun a => congrArg (_ * ·) ?_)
    change f (a * (k * g)) = f (a * g)
    rw [← mul_assoc, ← Subgroup.mem_center_iff.1 (d.AG_le_center a.2) k, mul_assoc,
      (hK' k hk _).1]
  · refine integral_congr_ae (.of_forall fun a => congrArg (_ * ·) ?_)
    change f (a * (g * k)) = f (a * g)
    rw [← mul_assoc, (hK' k hk _).2]
  -- decay
  obtain ⟨D, hD⟩ := GGPData.exists_integrable_logNormG_inv_pow_AG IW
  obtain ⟨C₁, hC₁, h1⟩ := exists_integral_inv_pow_central_le d.AG d.AG_le_center
    d.isLogNorm_logNormG d.continuous_logNormG hD
  obtain ⟨C₂, h2⟩ := hdec (n + D)
  have hΞ : ∀ g, 0 < IW.xiHC g := IW.toIwasawaDecomp.xi_pos
  have hσ : ∀ g, 0 < d.logNormG g := d.isLogNorm_logNormG.pos
  have hC₂ : 0 ≤ C₂ := le_trans (mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (hΞ 1).le))
    (pow_nonneg (hσ 1).le _)) (h2 ⟨1, rfl⟩)
  have hf' (g : ↥d.G) : ‖f g‖ ≤ C₂ * IW.xiHC g * (d.logNormG g ^ (n + D))⁻¹ := by
    have h := h2 ⟨g, rfl⟩
    simp only at h
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hσ g) _)]
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (hΞ g)] at h
    exact h
  refine ⟨C₂ * C₁, Set.forall_mem_range.2 fun g => ?_⟩
  obtain ⟨hint, hle⟩ := h1 n g
  have hι : 0 < d.logNormModAG g := d.isLogNorm_logNormModAG.pos g
  have key : ‖chiProj d χ f g‖ ≤ C₂ * IW.xiHC g * (C₁ * (d.logNormModAG g ^ n)⁻¹) := by
    refine (norm_integral_le_of_norm_le (hint.const_mul (C₂ * IW.xiHC g))
      (.of_forall fun a => ?_)).trans ?_
    · rw [norm_mul, Circle.norm_coe, one_mul]
      refine (hf' _).trans (le_of_eq ?_)
      rw [show IW.xiHC (a * g) = IW.xiHC g from IW.toIwasawaDecomp.xi_mul_left_of_central
        (IW.AG_le_P0 a.2) (Subgroup.mem_center_iff.1 (d.AG_le_center a.2)) g]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg hC₂ (hΞ g).le)
  calc ‖chiProj d χ f g‖ * (IW.xiHC g)⁻¹ * d.logNormModAG g ^ n
      ≤ C₂ * IW.xiHC g * (C₁ * (d.logNormModAG g ^ n)⁻¹) * (IW.xiHC g)⁻¹ *
        d.logNormModAG g ^ n := by
        gcongr
        exact inv_nonneg.2 (hΞ g).le
    _ = C₂ * C₁ := by
        have := (hΞ g).ne'
        have := (pow_pos hι n).ne'
        field_simp

/-- `𝒞(A_G(F)\G(F), χ⁻¹)` is stable under scalars. -/
theorem const_mul_mem_HCSchwartzChi {IW : d.IwasawaDatum} {f : ↥d.G → ℂ}
    (hf : f ∈ d.HCSchwartzChi χ IW) (c : ℂ) : (fun g => c * f g) ∈ d.HCSchwartzChi χ IW := by
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, hχ, hdec⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  refine (d.mem_HCSchwartzChi_iff χ).2 ⟨⟨K', hK'o, hK'c, fun k hk g =>
    ⟨congrArg (c * ·) (hK' k hk g).1, congrArg (c * ·) (hK' k hk g).2⟩⟩, fun a g => ?_, fun n => ?_⟩
  · simp only [hχ a g]
    ring
  · obtain ⟨C, hC⟩ := hdec n
    refine ⟨‖c‖ * C, Set.forall_mem_range.2 fun g => ?_⟩
    rw [norm_mul, mul_assoc, mul_assoc, ← mul_assoc ‖f g‖]
    exact mul_le_mul_of_nonneg_left (hC ⟨g, rfl⟩) (norm_nonneg c)

/-- **Integration of `P_χ f` over `A_G(F)\G(F)` against a coefficient** of a representation `π` with
central character `χ` on `A_G(F)`: there is one `c > 0`, depending on the measure `m` only, with
`∫_{G(F)} f(g) ⟨w, π(g) v⟩ dg = c ∫_{A_G(F)\G(F)} P_χ f(g) ⟨w, π(g) v⟩ dm(g)` whenever the left side
converges absolutely. -/
theorem exists_integral_chiProj_mul_eq (m : Measure d.GmodAG) [m.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (π : UnitaryRep ↥d.G),
      HasCentralChar π d.AG (fun a => ((χ.toHom a : Circle) : ℂ)) → ∀ (f : ↥d.G → ℂ) (v w : π.H),
        Integrable (fun g => f g * ⟪w, π.ρ g v⟫_ℂ) (Measure.haar : Measure ↥d.G) →
        Integrable (fun q : d.GmodAG =>
          chiProj d χ f (Quotient.out q) * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ) m ∧
        ∫ g, f g * ⟪w, π.ρ g v⟫_ℂ ∂(Measure.haar : Measure ↥d.G) =
          c * ∫ q : d.GmodAG,
            chiProj d χ f (Quotient.out q) * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ ∂m := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨c, hc, h⟩ := exists_integral_eq_integral_central_quotient d.AG d.isClosed_AG
    d.AG_le_center m
  refine ⟨c, hc, fun π hπ f v w hf => ?_⟩
  obtain ⟨h1, h2⟩ := h hf
  have hfib (g : ↥d.G) : ∫ a : ↥d.AG, f (a * g) * ⟪w, π.ρ (a * g) v⟫_ℂ ∂Measure.haar =
      chiProj d χ f g * ⟪w, π.ρ g v⟫_ℂ := by
    rw [chiProj, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun a => ?_)
    have h3 : π.ρ (a * g) v = ((χ.toHom a : Circle) : ℂ) • π.ρ g v := by
      rw [map_mul, hπ a]; rfl
    simp only [h3, inner_smul_right]
    ring
  simp only [hfib] at h1 h2
  exact ⟨h1, h2⟩

end GSpinGGP
