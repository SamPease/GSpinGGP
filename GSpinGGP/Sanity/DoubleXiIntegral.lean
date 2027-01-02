/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.KernelOperator
import GSpinGGP.Sanity.SpectralPlancherel
import GSpinGGP.TraceFormula.DoubleXiIntegral

/-!
# Checks of the double `ξ`-integral of `K^A_{f,f'}`

* **The formula is not `0 = 0`, and both conjugations are needed**: for every GGP datum, `χ`, `ψ`
  and decomposition there are `f` and `f'` for which both sides are `i r` with `r > 0`
  (`exists_xiIntegral_xiIntegral_kernelA_eq_I_mul`).  Here `conj f' = -i f₀` with `P_χ f₀ = f`, so
  that `𝓛_π(π(f)) conj 𝓛_π(π(\bar{f'})) = i c |𝓛_π(π(f))|²`, `c > 0`.  Without the conjugation of
  `𝓛_π(π(\bar{f'}))`, or with `π(f')` for `π(\bar{f'})`, the sign of `i` would change.
* **The translates**: the same value for given `x`, `y` and some `f`
  (`exists_xiIntegral_xiIntegral_kernelA_translate_eq_I_mul`).
* **The iterated integral** over `H(F)/A_{G,H}(F)` is not always `0`, for the measure `measGmodAG`,
  for which a decomposition exists (`exists_integral_integral_kernelA_ne_zero`).

Not covered: a value of either side computed without the formula; the constant `1` in the formula
(only the argument of the two sides is checked); and the necessity of the two Schwartz conditions.
-/

open MeasureTheory GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace GSpinGGP.DoubleXiIntegralCheck

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {χ : CentralCharOn d} {m : Measure d.GmodAG} (ψ : NontrivialAddChar F) {IW : d.IwasawaDatum}

/-- `∫ a Φ(π) μ(π) dπ = a ∫ Φ(π) μ(π) dπ`. -/
private theorem spectralIntegral_const_mul (A : ChiPlancherel χ m) (a : ℂ)
    (Φ : UnitaryRep ↥d.G → ℂ) :
    A.spectralIntegral (fun π => a * Φ π) = a * A.spectralIntegral Φ := by
  refine (tsum_congr fun i => ?_).trans tsum_mul_left
  simp only [mul_left_comm _ a]
  exact integral_const_mul _ _

private theorem spectralIntegrable_const_mul (A : ChiPlancherel χ m)
    {Φ : UnitaryRep ↥d.G → ℂ} (h : A.SpectralIntegrable Φ) (a : ℂ) :
    A.SpectralIntegrable fun π => a * Φ π := by
  refine ⟨fun i => ?_, (h.2.mul_left ‖a‖).congr fun i => ?_⟩
  · have h1 := h.1 i
    simp only [mul_left_comm _ a]
    exact Integrable.const_mul h1 a
  · simp only [mul_left_comm _ a, norm_mul a]
    exact (integral_const_mul _ _).symm

/-- `∫ |Φ(π)|² μ(π) dπ > 0` if it converges and `∫ Φ(π) μ(π) dπ ≠ 0`. -/
private theorem exists_spectralIntegral_normSq_eq (A : ChiPlancherel χ m)
    {Φ : UnitaryRep ↥d.G → ℂ} (h : A.spectralIntegral Φ ≠ 0)
    (hi : A.SpectralIntegrable fun π => ((‖Φ π‖ ^ 2 : ℝ) : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ A.spectralIntegral (fun π => ((‖Φ π‖ ^ 2 : ℝ) : ℂ)) = r := by
  let φ (i) (ν) : ℝ := A.μ i ν * ‖Φ ((A.orbit i).rep ν)‖ ^ 2
  have hφ (i) (ν) : 0 ≤ φ i ν := mul_nonneg (A.μ_nonneg i ν) (sq_nonneg _)
  have e (i) : (fun ν => (A.μ i ν : ℂ) * ((‖Φ ((A.orbit i).rep ν)‖ ^ 2 : ℝ) : ℂ)) =
      fun ν => (φ i ν : ℂ) := funext fun ν => (Complex.ofReal_mul _ _).symm
  have h1 (i) : (A.orbit i).L.sliceIntegral (fun ν => (φ i ν : ℂ)) =
      ((A.orbit i).L.sliceIntegral (φ i) : ℝ) := by
    let : MeasurableSpace (A.orbit i).L.iaMF := borel _
    exact integral_ofReal
  have h0 (i) : 0 ≤ (A.orbit i).L.sliceIntegral (φ i) := integral_nonneg fun _ => hφ i _
  have hs : Summable fun i => (A.orbit i).L.sliceIntegral (φ i) := by
    refine hi.2.congr fun i => congrArg (A.orbit i).L.sliceIntegral (funext fun ν => ?_)
    rw [congrFun (e i) ν, Complex.norm_real, Real.norm_of_nonneg (hφ i ν)]
  have h2 : A.spectralIntegral (fun π => ((‖Φ π‖ ^ 2 : ℝ) : ℂ)) =
      ((∑' i, (A.orbit i).L.sliceIntegral (φ i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun i => by rw [e i, h1]
  refine ⟨_, (tsum_nonneg h0).lt_of_ne' fun h3 => h ?_, h2⟩
  -- if the integral is `0`, then `μ_i Φ = 0` almost everywhere on every slice
  refine (tsum_congr fun i => ?_).trans tsum_zero
  have h4 : (A.orbit i).L.sliceIntegral (φ i) = 0 :=
    congrFun ((hasSum_zero_iff_of_nonneg h0).1 (h3 ▸ hs.hasSum)) i
  have h5 : (A.orbit i).L.SliceIntegrable (φ i) := by
    have h6 := hi.1 i
    rw [e i] at h6
    exact Integrable.re h6
  refine integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg (fun _ => hφ i _) h5).1 h4).mono
    fun q hq => ?_)
  rcases mul_eq_zero.1 hq with h7 | h7
  · exact mul_eq_zero_of_left (congrArg Complex.ofReal h7) _
  · exact mul_eq_zero_of_right _ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7))

/-- **Both sides of the formula are `i r` with `r > 0`**, for some `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` and
`f' ∈ 𝒞(G(F))`. -/
theorem exists_xiIntegral_xiIntegral_kernelA_eq_I_mul [m.IsHaarMeasure] (A : ChiPlancherel χ m) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ f' : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f' ∧
      ∃ r : ℝ, 0 < r ∧
        d.xiIntegral χ ψ IW (fun h => d.xiIntegral χ ψ IW (d.kernelA f f' h⁻¹)) = Complex.I * r ∧
        A.spectralIntegral (fun π => d.LpiOp χ ψ IW π (opOfChi m π f) *
          conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g)))) = Complex.I * r := by
  obtain ⟨f, hf, -, hne⟩ := SpectralPlancherelCheck.exists_spectralIntegral_ne_zero ψ IW A
  obtain ⟨f₀, hf₀, rfl⟩ := exists_chiProj_eq d χ hf
  obtain ⟨c, hc, hop⟩ := exists_opOfSchwartz_eq (IW := IW) A
  -- `f' = i conj f₀`
  have hf' : LocalIsSchwartz F IW.xiHC d.logNormG fun g => Complex.I * conj (f₀ g) := by
    obtain ⟨⟨K, hKo, hKc, hK⟩, hdec⟩ := localIsSchwartz_iff.1 hf₀
    have h1 : LocalIsSchwartz F IW.xiHC d.logNormG fun g => conj (f₀ g) :=
      localIsSchwartz_iff.2 ⟨⟨K, hKo, hKc, fun k hk g =>
        ⟨congrArg _ (hK k hk g).1, congrArg _ (hK k hk g).2⟩⟩, fun n => by
          simpa only [HasDecay, RCLike.norm_conj] using hdec n⟩
    exact h1.smul Complex.I
  obtain ⟨-, h1, h2⟩ := A.xiIntegral_xiIntegral_kernelA_eq_spectralIntegral ψ hf hf'
  set Φ : UnitaryRep ↥d.G → ℂ := fun π => d.LpiOp χ ψ IW π (opOfChi m π (chiProj d χ f₀))
  have hbar : (fun g => conj (Complex.I * conj (f₀ g))) = fun g => -Complex.I * f₀ g :=
    funext fun g => by rw [map_mul, Complex.conj_I, Complex.conj_conj]
  have hL (i) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :
      Φ ((A.orbit i).rep ν) * conj (d.LpiOp χ ψ IW ((A.orbit i).rep ν)
        (opOfSchwartz ((A.orbit i).rep ν) fun g => conj (Complex.I * conj (f₀ g)))) =
      Complex.I * c * ((‖Φ ((A.orbit i).rep ν)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hbar, hop f₀ hf₀ _ i ν hν, LpiOp_smul, map_mul, map_mul, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  have hIc : Complex.I * c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')
  have h3 := (ChiPlancherel.spectralIntegrable_congr (Φ := fun π => Φ π * conj (d.LpiOp χ ψ IW π
    (opOfSchwartz π fun g => conj (Complex.I * conj (f₀ g)))))
    (Φ' := fun π => Complex.I * c * ((‖Φ π‖ ^ 2 : ℝ) : ℂ)) hL).1 h1
  have h4 : A.SpectralIntegrable fun π => ((‖Φ π‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [inv_mul_cancel_left₀ hIc] using spectralIntegrable_const_mul A h3 (Complex.I * c)⁻¹
  obtain ⟨r, hr, h5⟩ := exists_spectralIntegral_normSq_eq A hne h4
  have h6 := (ChiPlancherel.spectralIntegral_congr (Φ := fun π => Φ π * conj (d.LpiOp χ ψ IW π
    (opOfSchwartz π fun g => conj (Complex.I * conj (f₀ g)))))
    (Φ' := fun π => Complex.I * c * ((‖Φ π‖ ^ 2 : ℝ) : ℂ)) hL).trans
    ((spectralIntegral_const_mul A _ _).trans (congrArg (Complex.I * c * ·) h5))
  rw [mul_assoc, ← Complex.ofReal_mul] at h6
  exact ⟨_, hf, _, hf', c * r, mul_pos hc hr, h2.trans h6, h6⟩

/-- **The same for the translates**, for given `x`, `y` and some `f`, `f'`. -/
theorem exists_xiIntegral_xiIntegral_kernelA_translate_eq_I_mul [m.IsHaarMeasure]
    (A : ChiPlancherel χ m) (x y : ↥d.G) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ f' : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f' ∧
      ∃ r : ℝ, 0 < r ∧
        A.spectralIntegral (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) *
          conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g)))) = Complex.I * r := by
  obtain ⟨f, hf, f', hf', r, hr, h, -⟩ :=
    exists_xiIntegral_xiIntegral_kernelA_eq_I_mul (IW := IW) ψ A
  have h1 := translate_mem_HCSchwartzChi hf x⁻¹ y⁻¹
  refine ⟨_, h1, f', hf', r, hr, ?_⟩
  rw [← (A.xiIntegral_xiIntegral_kernelA_translate ψ h1 hf' x y).2.2, ← h]
  congr 1
  funext g
  congr 1
  funext g'
  exact integral_congr_ae (.of_forall fun u => congrArg (f · * f' u) (by group))

/-- **The iterated integral over `H(F)/A_{G,H}(F)` is nonzero** for some `f`, `f'`, for every datum,
`χ` and `ψ` and given `x`, `y`; here the measure is `measGmodAG`, and the decomposition exists. -/
theorem exists_integral_integral_kernelA_ne_zero (χ : CentralCharOn d) (IW : d.IwasawaDatum)
    (x y : ↥d.G) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ f' : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f' ∧
      ∫ q : d.HmodAGH, (∫ q' : d.HmodAGH, d.kernelA f f' ((Quotient.out q : ↥d.H)⁻¹ * x)
        ((Quotient.out q' : ↥d.H) * y) * d.xi ψ.toAddChar (Quotient.out q') ∂Measure.haar) *
        d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar ≠ 0 := by
  obtain ⟨A⟩ := PlancherelChiCheck.nonempty_chiPlancherel_measGmodAG χ
  obtain ⟨f, hf, f', hf', r, hr, h⟩ :=
    exists_xiIntegral_xiIntegral_kernelA_translate_eq_I_mul (IW := IW) ψ A x y
  refine ⟨f, hf, f', hf', ?_⟩
  have h1 := (A.integral_integral_kernelA_eq_spectralIntegral ψ hf hf' x y).2.2.trans h
  exact fun h2 => mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (h1.symm.trans h2)

end GSpinGGP.DoubleXiIntegralCheck
