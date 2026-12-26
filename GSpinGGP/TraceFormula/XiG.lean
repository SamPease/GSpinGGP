/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.HarishChandraXi
import GSpinGGP.TraceFormula.Analytic
import GSpinGGP.GGP.LeviIwasawa

/-!
# Consumer scaffolding for Harish-Chandra's `Ξ` estimates

Transfers the two literature axioms in `Literature/HarishChandraXi.lean` from Waldspurger's
special maximal compact subgroup `K_s` and lattice-basis embedding `entryMaxNorm` to an arbitrary
`IwasawaDatum` and the project's log-norm `d.logNormG`:

* `GGPData.exists_xi_le_sqrt_rho_transfer`: transferring the bound of
  `exists_iwasawaPair_xi_le_sqrt_rho` from one pair `(I, b)` to any `(J, b')` with `J.P = I.P`.
* `GGPData.IwasawaDatum.exists_xiHC_le_sqrt_rho`: BP Prop. 1.5.1(ii) / W2003 Lemme II.4.4
  for any `IW : d.IwasawaDatum` and `d.logNormG`.
* `GGPData.IwasawaDatum.exists_xiHC_le_sqrt_delta`: consequence of BP Prop. 1.5.1(ii) at
  `g = p ∈ P₀` (`Ξ^G(p) ≤ C δ₀(p)^{1/2} σ_G(p)^D`; on `M̄₀⁺` this implies the upper bound of
  W2003 Lemme II.1.1 / BP Prop. 1.5.1(i)).
* `GGPData.FlagLeviDatum.exists_integral_oppU_xiHC_le`: W2003 Prop. II.4.5 (cf. BP Prop. 1.5.1(iv))
  for any `IW : d.IwasawaDatum` with `IW.P0 ≤ L.P`, any Levi Iwasawa pair `IM'` with
  `IM'.P = IW.P0.subgroupOf L.M`, and `d.logNormG`.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **Transfer of the `Ξ ≤ C √ρ (1 + log entryMaxNorm)^D` bound** from one `(I, b)` to any
`(J, b')` with `J.P = I.P` and any basis `b'` of `d.ambient`. -/
theorem exists_xi_le_sqrt_rho_transfer {I J : IwasawaPair ↥d.G} (hP : I.P = J.P)
    {b b' : Module.Basis (Fin (Module.finrank F d.ambient)) F d.ambient}
    {C : ℝ} {D : ℕ} (hC : 0 < C)
    (hI : ∀ g : ↥d.G, I.xi g ≤ C * Real.sqrt (I.rho g) *
      (1 + Real.log (entryMaxNorm b d.G g)) ^ D) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ g : ↥d.G,
      J.xi g ≤ C' * Real.sqrt (J.rho g) * (1 + Real.log (entryMaxNorm b' d.G g)) ^ D := by
  obtain ⟨C₁, hC₁, hxi⟩ := J.exists_xi_le_mul_xi I.toIwasawaDecomp hP.symm
  obtain ⟨C₂, hC₂, hrho⟩ := I.rho_le_mul_rho J.toIwasawaDecomp hP
  obtain ⟨C₃, hC₃, hσ⟩ := logNorm_equiv_entryMaxNorm b d.G
  obtain ⟨C₄, hC₄, hσ'⟩ := logNorm_equiv_entryMaxNorm b' d.G
  refine ⟨C₁ * C * Real.sqrt C₂ * (C₃ * C₄) ^ D, by positivity, fun g => ?_⟩
  have hE : 1 + Real.log (entryMaxNorm b d.G g) ≤
      (C₃ * C₄) * (1 + Real.log (entryMaxNorm b' d.G g)) := by
    calc 1 + Real.log (entryMaxNorm b d.G g)
        ≤ C₃ * logNorm F d.G g := (hσ g).2
      _ ≤ C₃ * (C₄ * (1 + Real.log (entryMaxNorm b' d.G g))) :=
            mul_le_mul_of_nonneg_left (hσ' g).1 hC₃.le
      _ = (C₃ * C₄) * (1 + Real.log (entryMaxNorm b' d.G g)) := by ring
  have hE0 : 0 ≤ 1 + Real.log (entryMaxNorm b d.G g) := by
    linarith [Real.log_nonneg (one_le_entryMaxNorm b d.G g)]
  have hEpow : (1 + Real.log (entryMaxNorm b d.G g)) ^ D ≤
      (C₃ * C₄) ^ D * (1 + Real.log (entryMaxNorm b' d.G g)) ^ D := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hE0 hE D
  have hsqrt : Real.sqrt (I.rho g) ≤ Real.sqrt C₂ * Real.sqrt (J.rho g) := by
    rw [← Real.sqrt_mul hC₂.le]; exact Real.sqrt_le_sqrt (hrho g)
  calc J.xi g
      ≤ C₁ * I.xi g := hxi g
    _ ≤ C₁ * (C * Real.sqrt (I.rho g) * (1 + Real.log (entryMaxNorm b d.G g)) ^ D) :=
          mul_le_mul_of_nonneg_left (hI g) hC₁.le
    _ ≤ C₁ * (C * (Real.sqrt C₂ * Real.sqrt (J.rho g)) *
          ((C₃ * C₄) ^ D * (1 + Real.log (entryMaxNorm b' d.G g)) ^ D)) := by
          gcongr
    _ = C₁ * C * Real.sqrt C₂ * (C₃ * C₄) ^ D * Real.sqrt (J.rho g) *
          (1 + Real.log (entryMaxNorm b' d.G g)) ^ D := by ring

namespace IwasawaDatum

/-- **`Ξ^G(g) ≤ C δ₀(m₀(g))^{1/2} σ_G(g)^D` for all `g ∈ G(F)`** (Beuzart-Plessis Prop. 1.5.1(ii);
Waldspurger 2003 Lemme II.4.4), transferred to an arbitrary `IW : d.IwasawaDatum` and
`d.logNormG`. -/
theorem exists_xiHC_le_sqrt_rho (IW : d.IwasawaDatum) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ g : ↥d.G,
      IW.xiHC g ≤ C * Real.sqrt (IW.toIwasawaPair.rho g) * d.logNormG g ^ D := by
  obtain ⟨I, hIP, b, C, D, hC, hI⟩ :=
    exists_iwasawaPair_xi_le_sqrt_rho d IW.FW IW.FV IW.fullW IW.fullV
  obtain ⟨C', hC', htr⟩ :=
    exists_xi_le_sqrt_rho_transfer (J := IW.toIwasawaPair) hIP (b' := b) hC hI
  obtain ⟨C₃, hC₃, hσ⟩ := logNorm_equiv_entryMaxNorm b d.G
  refine ⟨C' * C₃ ^ D, D, by positivity, fun g => ?_⟩
  have hE0 : 0 ≤ 1 + Real.log (entryMaxNorm b d.G g) := by
    linarith [Real.log_nonneg (one_le_entryMaxNorm b d.G g)]
  have hEpow : (1 + Real.log (entryMaxNorm b d.G g)) ^ D ≤ C₃ ^ D * d.logNormG g ^ D := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hE0 (hσ g).2 D
  calc IW.xiHC g
      ≤ C' * Real.sqrt (IW.toIwasawaPair.rho g) * (1 + Real.log (entryMaxNorm b d.G g)) ^ D := htr g
    _ ≤ C' * Real.sqrt (IW.toIwasawaPair.rho g) * (C₃ ^ D * d.logNormG g ^ D) := by gcongr
    _ = C' * C₃ ^ D * Real.sqrt (IW.toIwasawaPair.rho g) * d.logNormG g ^ D := by ring

/-- **Consequence of Beuzart-Plessis Prop. 1.5.1(ii) at `g = p ∈ P₀`**:
`Ξ^G(p) ≤ C δ₀(p)^{1/2} σ_G(p)^D` for all `p : ↥IW.P0` (on `M̄₀⁺` this implies the upper bound of
Waldspurger 2003 Lemme II.1.1 / Beuzart-Plessis Prop. 1.5.1(i)). -/
theorem exists_xiHC_le_sqrt_delta (IW : d.IwasawaDatum) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ p : ↥IW.P0,
      IW.xiHC (p : ↥d.G) ≤
        C * Real.sqrt (IW.toIwasawaPair.delta p) * d.logNormG (p : ↥d.G) ^ D := by
  obtain ⟨C, D, hC, h⟩ := IW.exists_xiHC_le_sqrt_rho
  refine ⟨C, D, hC, fun p => ?_⟩
  have := h (p : ↥d.G)
  rwa [IW.toIwasawaPair.rho_of_mem p] at this

end IwasawaDatum

namespace FlagLeviDatum

/-- **Integral of `Ξ^G` over `L.opp.U`** (Waldspurger 2003 Prop. II.4.5; cf. Beuzart-Plessis
Prop. 1.5.1(iv)), transferred to an arbitrary `IW : d.IwasawaDatum` with `IW.P0 ≤ L.P`, an
arbitrary Levi Iwasawa pair `IM'` with `IM'.P = IW.P0.subgroupOf L.M`, and `d.logNormG`. -/
theorem exists_integral_oppU_xiHC_le (L : d.FlagLeviDatum) (IW : d.IwasawaDatum)
    (hP0 : IW.P0 ≤ L.P) (IM' : IwasawaPair ↥L.M) (hIMP : IM'.P = IW.P0.subgroupOf L.M)
    (D : ℕ) :
    ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ m : ↥L.M,
      Integrable (fun u : ↥L.opp.U =>
          IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹)
        (Measure.haar : Measure ↥L.opp.U) ∧
      (Real.sqrt (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ))⁻¹ *
        ∫ u : ↥L.opp.U,
          IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹
          ∂(Measure.haar : Measure ↥L.opp.U) ≤
        C * IM'.xi m * (d.logNormG (m : ↥d.G) ^ D)⁻¹ := by
  have : SecondCountableTopology ↥L.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨I, hIP, IM, hIM, b, hbound⟩ :=
    exists_iwasawaPair_integral_oppU_xi_le d L IW.FW IW.FV IW.fullW IW.fullV hP0
  obtain ⟨D', C, hC, hm⟩ := hbound D
  obtain ⟨C₁, hC₁, hxiG⟩ := IW.toIwasawaPair.exists_xi_le_mul_xi I.toIwasawaDecomp hIP.symm
  obtain ⟨C₂, hC₂, hxiM⟩ := IM.exists_xi_le_mul_xi IM'.toIwasawaDecomp (hIM.trans hIMP.symm)
  obtain ⟨C₃, hC₃, hσ⟩ := logNorm_equiv_entryMaxNorm b d.G
  refine ⟨D', C₁ * C₃ ^ D' * C * C₂ * C₃ ^ D, by positivity, fun m => ?_⟩
  obtain ⟨hint_I, hineq_I⟩ := hm m
  -- Pointwise domination of the integrand on `L.opp.U`.
  have hpt : ∀ u : ↥L.opp.U,
      IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹ ≤
        (C₁ * C₃ ^ D') * (I.xi ((m : ↥d.G) * (u : ↥d.G)) *
          ((1 + Real.log (entryMaxNorm b d.G ((m : ↥d.G) * (u : ↥d.G)))) ^ D')⁻¹) := by
    intro u
    set g : ↥d.G := (m : ↥d.G) * (u : ↥d.G)
    have hE1 : 1 ≤ 1 + Real.log (entryMaxNorm b d.G g) := by
      linarith [Real.log_nonneg (one_le_entryMaxNorm b d.G g)]
    have hσ1 : 1 ≤ d.logNormG g := d.one_le_logNormG g
    have hEle : (1 + Real.log (entryMaxNorm b d.G g)) ^ D' ≤ C₃ ^ D' * d.logNormG g ^ D' := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (hσ g).2 D'
    have hinv : (d.logNormG g ^ D')⁻¹ ≤
        C₃ ^ D' * ((1 + Real.log (entryMaxNorm b d.G g)) ^ D')⁻¹ := by
      have hp : 0 < (1 + Real.log (entryMaxNorm b d.G g)) ^ D' := pow_pos (by linarith) D'
      have hq : 0 < d.logNormG g ^ D' := pow_pos (by linarith) D'
      calc (d.logNormG g ^ D')⁻¹
          = (d.logNormG g ^ D')⁻¹ * ((1 + Real.log (entryMaxNorm b d.G g)) ^ D' *
              ((1 + Real.log (entryMaxNorm b d.G g)) ^ D')⁻¹) := by
            rw [mul_inv_cancel₀ hp.ne', mul_one]
        _ ≤ (d.logNormG g ^ D')⁻¹ * (C₃ ^ D' * d.logNormG g ^ D' *
              ((1 + Real.log (entryMaxNorm b d.G g)) ^ D')⁻¹) := by gcongr
        _ = C₃ ^ D' * ((1 + Real.log (entryMaxNorm b d.G g)) ^ D')⁻¹ := by field_simp
    calc IW.xiHC g * (d.logNormG g ^ D')⁻¹
        ≤ (C₁ * I.xi g) * (C₃ ^ D' * ((1 + Real.log (entryMaxNorm b d.G g)) ^ D')⁻¹) :=
          mul_le_mul (hxiG g) hinv
            (inv_nonneg.2 (pow_nonneg (zero_le_one.trans hσ1) D'))
            (mul_nonneg hC₁.le (I.xi_nonneg g))
      _ = (C₁ * C₃ ^ D') * (I.xi g * ((1 + Real.log (entryMaxNorm b d.G g)) ^ D')⁻¹) := by ring
  have hint_IW : Integrable (fun u : ↥L.opp.U =>
      IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹)
      (Measure.haar : Measure ↥L.opp.U) := by
    refine (hint_I.const_mul (C₁ * C₃ ^ D')).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
    · have hmul : Continuous fun u : ↥L.opp.U => (m : ↥d.G) * (u : ↥d.G) :=
        continuous_const.mul continuous_subtypeVal
      exact ((IW.toIwasawaPair.continuous_xi.comp hmul).mul
        (((d.continuous_logNormG.comp hmul).pow D').inv₀ fun u =>
          (pow_pos (zero_lt_one.trans_le (d.one_le_logNormG _)) D').ne')).aestronglyMeasurable
    · have hpos : 0 ≤ IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) *
          (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹ :=
        mul_nonneg (IW.toIwasawaPair.xi_nonneg _)
          (inv_nonneg.2 (pow_nonneg (zero_le_one.trans (d.one_le_logNormG _)) D'))
      rw [Real.norm_of_nonneg hpos]
      exact hpt u
  refine ⟨hint_IW, ?_⟩
  have hint_le : ∫ u : ↥L.opp.U,
        IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹
        ∂(Measure.haar : Measure ↥L.opp.U) ≤
      (C₁ * C₃ ^ D') * ∫ u : ↥L.opp.U,
        I.xi ((m : ↥d.G) * (u : ↥d.G)) *
          ((1 + Real.log (entryMaxNorm b d.G ((m : ↥d.G) * (u : ↥d.G)))) ^ D')⁻¹
        ∂(Measure.haar : Measure ↥L.opp.U) := by
    rw [← integral_const_mul]
    exact integral_mono hint_IW (hint_I.const_mul (C₁ * C₃ ^ D')) hpt
  -- Compare `((1 + log entryMaxNorm b d.G m) ^ D)⁻¹ ≤ C₃ ^ D * (d.logNormG m ^ D)⁻¹`.
  have hE_m : ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹ ≤
      C₃ ^ D * (d.logNormG (m : ↥d.G) ^ D)⁻¹ := by
    have hE1 : 1 ≤ 1 + Real.log (entryMaxNorm b d.G (m : ↥d.G)) := by
      linarith [Real.log_nonneg (one_le_entryMaxNorm b d.G (m : ↥d.G))]
    have hσ1 : 1 ≤ logNorm F d.G (m : ↥d.G) := d.one_le_logNormG (m : ↥d.G)
    have hle : d.logNormG (m : ↥d.G) ^ D ≤
        C₃ ^ D * (1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (hσ (m : ↥d.G)).1 D
    have hp : 0 < d.logNormG (m : ↥d.G) ^ D := pow_pos (zero_lt_one.trans_le hσ1) D
    have hq : 0 < (1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D := pow_pos (by linarith) D
    calc ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹
        = ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹ *
            (d.logNormG (m : ↥d.G) ^ D * (d.logNormG (m : ↥d.G) ^ D)⁻¹) := by
          rw [mul_inv_cancel₀ hp.ne', mul_one]
      _ ≤ ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹ *
            (C₃ ^ D * (1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D *
              (d.logNormG (m : ↥d.G) ^ D)⁻¹) := by gcongr
      _ = C₃ ^ D * (d.logNormG (m : ↥d.G) ^ D)⁻¹ := by field_simp
  have hδ0 : 0 ≤ (Real.sqrt (Measure.modularCharacter
      (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ))⁻¹ := by positivity
  calc (Real.sqrt (Measure.modularCharacter
          (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ))⁻¹ *
        ∫ u : ↥L.opp.U,
          IW.xiHC ((m : ↥d.G) * (u : ↥d.G)) * (d.logNormG ((m : ↥d.G) * (u : ↥d.G)) ^ D')⁻¹
          ∂(Measure.haar : Measure ↥L.opp.U)
      ≤ (C₁ * C₃ ^ D') *
          ((Real.sqrt (Measure.modularCharacter
              (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ))⁻¹ *
            ∫ u : ↥L.opp.U,
              I.xi ((m : ↥d.G) * (u : ↥d.G)) *
                ((1 + Real.log (entryMaxNorm b d.G ((m : ↥d.G) * (u : ↥d.G)))) ^ D')⁻¹
              ∂(Measure.haar : Measure ↥L.opp.U)) := by
        have := mul_le_mul_of_nonneg_left hint_le hδ0
        linarith
    _ ≤ (C₁ * C₃ ^ D') *
          (C * IM.xi m * ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹) :=
        mul_le_mul_of_nonneg_left hineq_I (by positivity)
    _ ≤ (C₁ * C₃ ^ D') *
          (C * (C₂ * IM'.xi m) * (C₃ ^ D * (d.logNormG (m : ↥d.G) ^ D)⁻¹)) := by
        have hE0 : 0 ≤ ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹ :=
          inv_nonneg.2 (pow_nonneg
            (by linarith [Real.log_nonneg (one_le_entryMaxNorm b d.G (m : ↥d.G))]) D)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (hxiM m) hC.le) hE_m hE0
            (mul_nonneg hC.le (mul_nonneg hC₂.le (IM'.xi_nonneg m))))
          (by positivity)
    _ = C₁ * C₃ ^ D' * C * C₂ * C₃ ^ D * IM'.xi m * (d.logNormG (m : ↥d.G) ^ D)⁻¹ := by ring

end FlagLeviDatum

end GGPData

end GSpinGGP
