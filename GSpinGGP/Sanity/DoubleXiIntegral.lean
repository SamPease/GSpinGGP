/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.KernelOperator
import GSpinGGP.Sanity.SpectralPlancherel
import GSpinGGP.TraceFormula.DoubleXiIntegral

/-!
# Checks of the double `ξ`-integral of `K^A_{f,f'}`

* **The formula is not `0 = 0`**: for every GGP datum, `χ`, `ψ` and decomposition there are `f`
  and `f'` for which both sides are `i r` with `r > 0`
  (`exists_xiIntegral_xiIntegral_kernelA_eq_I_mul`).  Here `f' = i conj f₀` with `P_χ f₀ = f`.  The
  value `i r`, and not `-i r`, says that the right side is linear in `f'`, like the left side;
  without the conjugation of `𝓛_π(π(\bar{f'}))` it would be conjugate-linear in `f'`.
* **The translates**: the same value of both sides for given `x`, `y` and some `f`, `f'`
  (`exists_xiIntegral_xiIntegral_kernelA_translate_eq_I_mul`).
* **The iterated integral** over `H(F)/A_{G,H}(F)` is not always `0`, for the measure `measGmodAG`,
  for which a decomposition exists (`exists_integral_integral_kernelA_ne_zero`).
* **The constant, and the places of `x` and `y`** (`toyD_xiIntegral_eq_and_spectralIntegral_eq`,
  `toyD_values`): on `toyD`, for the character `ω₀` of `G(F) = A_G(F)`, `f = ω₀⁻¹`, `f' = i 1_K` and
  every decomposition, the two sides are computed without the formula, and both are
  `i vol(K) ω₀(x) ω₀(y)⁻¹`.  At `(1, 1)`, `(g₀, 1)` and `(1, g₀)` with `ω₀(g₀) = i` this is `i r`,
  `-r` and `r`, where `r = vol(K)`.  The left side is computed from `K^A_{f,f'}`, the right side
  from the operators `π(f)` and `π(\bar{f'})`, the rank of `𝓛_π` (at most `1`), and the spectral
  expansion of `f(1) = 1`.

The datum `toyD` is abelian and `H(F) = A_{G,H}(F)` there, so the last check does not see the order
of noncommuting operators (for this see `gl2_exists_hasWeakOpChi_kernelA_ne`) or the integrals over
`H(F)/A_{G,H}(F)`.

Not covered: the necessity of the two Schwartz conditions.
-/

open MeasureTheory GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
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
        d.xiIntegral χ ψ IW (fun h => d.xiIntegral χ ψ IW fun h' =>
          d.kernelA f f' (h⁻¹ * x) (h' * y)) = Complex.I * r ∧
        A.spectralIntegral (fun π => d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) *
          conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g => conj (f' g)))) = Complex.I * r := by
  obtain ⟨f, hf, f', hf', r, hr, h, -⟩ :=
    exists_xiIntegral_xiIntegral_kernelA_eq_I_mul (IW := IW) ψ A
  have h1 := translate_mem_HCSchwartzChi hf x⁻¹ y⁻¹
  have h2 : d.xiIntegral χ ψ IW (fun g => d.xiIntegral χ ψ IW fun g' =>
      d.kernelA (fun u => f (x⁻¹⁻¹ * u * y⁻¹)) f' (g⁻¹ * x) (g' * y)) = Complex.I * r := by
    rw [← h]
    congr 1
    funext g
    congr 1
    funext g'
    exact integral_congr_ae (.of_forall fun u => congrArg (f · * f' u) (by group))
  exact ⟨_, h1, f', hf', r, hr, h2,
    (A.xiIntegral_xiIntegral_kernelA_translate ψ h1 hf' x y).2.2.symm.trans h2⟩

/-- **The iterated integral over `H(F)/A_{G,H}(F)` is nonzero** for some `f`, `f'`, for every datum,
`χ` and `ψ` and given `x`, `y`; here the measure is `measGmodAG`, and the decomposition exists. -/
theorem exists_integral_integral_kernelA_ne_zero (χ : CentralCharOn d) (IW : d.IwasawaDatum)
    (x y : ↥d.G) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ f' : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f' ∧
      ∫ q : d.HmodAGH, (∫ q' : d.HmodAGH, d.kernelA f f' ((Quotient.out q : ↥d.H)⁻¹ * x)
        ((Quotient.out q' : ↥d.H) * y) * d.xi ψ.toAddChar (Quotient.out q') ∂Measure.haar) *
        d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar ≠ 0 := by
  obtain ⟨A⟩ := PlancherelChiCheck.nonempty_chiPlancherel_measGmodAG χ
  obtain ⟨f, hf, f', hf', r, hr, -, h⟩ :=
    exists_xiIntegral_xiIntegral_kernelA_translate_eq_I_mul (IW := IW) ψ A x y
  refine ⟨f, hf, f', hf', ?_⟩
  have h1 := (A.integral_integral_kernelA_eq_spectralIntegral ψ hf hf' x y).2.2.2.trans h
  exact fun h2 => mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (h1.symm.trans h2)

/-! ## Both sides computed on `toyD` -/

private theorem matCoeff_of_scalar {π : UnitaryRep ↥d.G} {ω : ↥d.G →ₜ* Circle}
    (hπ : IsMultipleOf π ω) (v w : π.H) :
    d.matCoeff π v w = fun g => ⟪w, v⟫_ℂ * (((ω g)⁻¹ : Circle) : ℂ) := funext fun g => by
  have h : conj (ω g : ℂ) = (((ω g)⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj _).symm
  rw [GGPData.matCoeff, hπ g w]
  exact (inner_smul_left w v _).trans ((congrArg (· * ⟪w, v⟫_ℂ) h).trans (mul_comm _ _))

/-- If `𝓛_π(v, w) = ⟪w, v⟫` and `𝓛_π` has rank at most `1`, then `π` has dimension at most `1`, so
`𝓛_π(1)` is `0` or `1`. -/
private theorem LpiOp_id_mul_conj {π : UnitaryRep ↥d.G} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hL : ∀ v w, d.Lpi χ ψ IW π v w = ⟪w, v⟫_ℂ)
    (hrank : ∀ a b c e, d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e =
      d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b) :
    d.LpiOp χ ψ IW π (.id ℂ _) * conj (d.LpiOp χ ψ IW π (.id ℂ _)) =
      d.LpiOp χ ψ IW π (.id ℂ _) := by
  rcases subsingleton_or_nontrivial π.H with h | h
  · rw [show ContinuousLinearMap.id ℂ π.H = 0 from
      ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _, LpiOp_zero, zero_mul]
  · obtain ⟨u, hu⟩ := exists_norm_eq π.H zero_le_one
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have h1 : ContinuousLinearMap.id ℂ π.H = (innerSL ℂ u).smulRight u := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 := hrank u u (v - ⟪u, v⟫_ℂ • u) (v - ⟪u, v⟫_ℂ • u)
      have h3 : ⟪u, v - ⟪u, v⟫_ℂ • u⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, huu, mul_one, sub_self]
      rw [hL, hL, hL, hL, huu, h3, one_mul, mul_zero, inner_self_eq_zero] at h2
      exact sub_eq_zero.1 h2
    rw [h1, LpiOp_smulRight, hL, huu, map_one, mul_one]

/-- The summand of the right side at a multiple `π` of a character `ω` of `G(F) = A_G(F)`, if
`𝓛_π(1)` is `0` or `1`: for `f = ω⁻¹` and `f' = i 1_K`, `π(f)` is the scalar `m(A_G(F)\G(F))` and
`π(\bar{f'})` the scalar `-i vol(K)`. -/
private theorem LpiOp_mul_conj_LpiOp_of_scalar {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G))
    (hKc : IsCompact (K : Set ↥d.G)) {π : UnitaryRep ↥d.G} {ω : ↥d.G →ₜ* Circle}
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (hπ : IsMultipleOf π ω)
    (hd : d.AG = ⊤) [m.IsHaarMeasure] (hK : ∀ k ∈ K, (ω k : ℂ) = 1)
    (h1 : d.LpiOp χ ψ IW π (.id ℂ _) * conj (d.LpiOp χ ψ IW π (.id ℂ _)) =
      d.LpiOp χ ψ IW π (.id ℂ _)) (x y : ↥d.G) :
    d.LpiOp χ ψ IW π (π.ρ x ∘L opOfChi m π (fun g => (((ω g)⁻¹ : Circle) : ℂ)) ∘L π.ρ y⁻¹) *
        conj (d.LpiOp χ ψ IW π (opOfSchwartz π fun g =>
          conj ((K : Set ↥d.G).indicator (fun _ => Complex.I) g))) =
      Complex.I * (Measure.haar : Measure ↥d.G).real K * ω x * (((ω y)⁻¹ : Circle) : ℂ) *
        d.LpiOp χ ψ IW π (opOfChi m π fun g => (((ω g)⁻¹ : Circle) : ℂ)) := by
  have h2 := hasWeakOpChi_inv_of_scalar hπ hd m 1
  simp only [one_mul] at h2
  have h3 := hasWeakOp_indicator_of_scalar hKo hKc hπ hK (-Complex.I)
  rw [← star_indicator_I] at h3
  have h4 : π.ρ x ∘L scalarOp π (m.real Set.univ) ∘L π.ρ y⁻¹ =
      scalarOp π (ω x * (((ω y)⁻¹ : Circle) : ℂ) * m.real Set.univ) :=
    ContinuousLinearMap.ext fun v => by
      change π.ρ x ((m.real Set.univ : ℂ) • π.ρ y⁻¹ v) =
        (ω x * (((ω y)⁻¹ : Circle) : ℂ) * m.real Set.univ) • v
      rw [hπ y⁻¹ v, hπ x, smul_smul, smul_smul, map_inv]
      congr 1
      ring
  have h5 (c : ℂ) : d.LpiOp χ ψ IW π (scalarOp π c) = c * d.LpiOp χ ψ IW π (.id ℂ _) :=
    d.LpiOp_smul χ ψ IW π c _
  have h6 : opOfSchwartz π (fun g => conj ((K : Set ↥d.G).indicator (fun _ => Complex.I) g)) = _ :=
    h3.opOfSchwartz_eq
  rw [h2.opOfChi_eq, h6, h4, h5, h5, h5, map_mul, map_mul, map_neg, Complex.conj_I, neg_neg,
    Complex.conj_ofReal]
  linear_combination Complex.I * (Measure.haar : Measure ↥d.G).real K * ω x *
    (((ω y)⁻¹ : Circle) : ℂ) * m.real Set.univ * h1

section Toy

local notation "𝕋" => (toyD (F := F))
local notation "ω₀" => toyChar (F := F)

/-- A representation with central character `testChi` is a multiple of `ω₀`, as `A_G(F) = G(F)`. -/
private theorem toyD_isMultipleOf {π : UnitaryRep ↥(𝕋).G}
    (hπ : HasCentralChar π (𝕋).AG fun a => (((testChi (𝕋)).toHom a : Circle) : ℂ)) :
    IsMultipleOf π ω₀ := fun g v => congrArg (fun T : π.H →L[ℂ] π.H => T v)
    (hπ ⟨g, toyD_AG_eq_top (F := F) ▸ Subgroup.mem_top g⟩)

private theorem toyD_xiIntegral_const_mul (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum)
    (c : ℂ) : (𝕋).xiIntegral (testChi (𝕋)) ψ IW (fun g => c * (((ω₀ g)⁻¹ : Circle) : ℂ)) = c :=
  (xiIntegral_smul (ψ := ψ) c _).trans ((congrArg (c * ·) ((toyD_xiIntegral _ ψ IW
    (HCSchwartzChi_subset_weakSchwartzChi _ _ IW (toyChar_inv_mem IW))).trans (by simp))).trans
      (mul_one c))

/-- `𝓛_π(v, w) = ⟪w, v⟫` if `π` is a multiple of `ω₀`. -/
private theorem toyD_Lpi_eq {π : UnitaryRep ↥(𝕋).G} (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) (hπ : IsMultipleOf π ω₀) (v w : π.H) :
    (𝕋).Lpi (testChi (𝕋)) ψ IW π v w = ⟪w, v⟫_ℂ := by
  rw [GGPData.Lpi, matCoeff_of_scalar hπ]
  exact toyD_xiIntegral_const_mul ψ IW _

/-- `𝓛_{π_ν}(1)` is `0` or `1`: the representations `π_ν` of the slice of an orbit, multiples of
`ω₀`, have dimension at most `1`, because `𝓛_{π_ν}` has rank at most `1`. -/
private theorem toyD_LpiOp_id_mul (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum)
    {X : (𝕋).OrbitDatum} {ν : X.L.aMDual} (hν : ν ∈ X.L.chiSlice) (hχ : HasCentralChar
      ((𝕋).parInd X.D) (𝕋).AG fun a => (((testChi (𝕋)).toHom a : Circle) : ℂ)) :
    (𝕋).LpiOp (testChi (𝕋)) ψ IW (X.rep ν) (.id ℂ _) *
        conj ((𝕋).LpiOp (testChi (𝕋)) ψ IW (X.rep ν) (.id ℂ _)) =
      (𝕋).LpiOp (testChi (𝕋)) ψ IW (X.rep ν) (.id ℂ _) := by
  have hπ : IsMultipleOf (X.rep ν) ω₀ := toyD_isMultipleOf
    (ParIndData.hasCentralChar_of_mem_chiSlice (hL := X.hL) hχ hν)
  have hsm (v : (X.rep ν).H) : v ∈ localSmoothVectors F (X.rep ν) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    obtain ⟨IW⟩ := (𝕋).exists_iwasawaDatum
    obtain ⟨⟨K, hKo, -, hK⟩, -⟩ := ((𝕋).mem_HCSchwartzChi_iff _).1 (toyChar_inv_mem IW)
    refine (mem_smoothVectors_iff _).2 ⟨K, hKo, fun k hk => (hπ k v).trans ?_⟩
    have h1 : (ω₀ k : ℂ) = 1 := by simpa using (hK k hk 1).1
    rw [h1, one_smul]
  exact LpiOp_id_mul_conj ψ IW (toyD_Lpi_eq ψ IW hπ) fun a b c e =>
    X.D.Lpi_mul_Lpi_of_isSquareIntegrable X.L X.hL X.isSquareIntegrable ψ IW hχ hν (hsm a) (hsm b)
      (hsm c) (hsm e)

/-- **Both sides of the formula, computed without it**, on `toyD` with the character `ω₀` of
`G(F) = A_G(F)`, for every decomposition: for `f = ω₀⁻¹` and `f' = i 1_K` they are
`i vol(K) ω₀(x) ω₀(y)⁻¹`. -/
theorem toyD_xiIntegral_eq_and_spectralIntegral_eq (ψ : NontrivialAddChar F)
    (IW : (𝕋).IwasawaDatum) {m : Measure (𝕋).GmodAG} [m.IsHaarMeasure]
    (A : ChiPlancherel (testChi (𝕋)) m) :
    ∃ f ∈ (𝕋).HCSchwartzChi (testChi (𝕋)) IW, ∃ f' : ↥(𝕋).G → ℂ,
      LocalIsSchwartz F IW.xiHC (𝕋).logNormG f' ∧ ∃ r : ℝ, 0 < r ∧ ∀ x y : ↥(𝕋).G,
        (𝕋).xiIntegral (testChi (𝕋)) ψ IW (fun h => (𝕋).xiIntegral (testChi (𝕋)) ψ IW fun h' =>
          (𝕋).kernelA f f' (h⁻¹ * x) (h' * y)) =
            Complex.I * r * ω₀ x * (((ω₀ y)⁻¹ : Circle) : ℂ) ∧
        A.spectralIntegral (fun π => (𝕋).LpiOp (testChi (𝕋)) ψ IW π
          (π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹) *
            conj ((𝕋).LpiOp (testChi (𝕋)) ψ IW π (opOfSchwartz π fun g => conj (f' g)))) =
          Complex.I * r * ω₀ x * (((ω₀ y)⁻¹ : Circle) : ℂ) := by
  have hf := toyChar_inv_mem IW
  obtain ⟨⟨K, hKo, hKc, hK⟩, -⟩ := ((𝕋).mem_HCSchwartzChi_iff _).1 hf
  have hK1 (k) (hk : k ∈ K) : (ω₀ k : ℂ) = 1 := by simpa using (hK k hk 1).1
  set V : ℝ := (Measure.haar : Measure ↥(𝕋).G).real K with hVdef
  have hV : 0 < V :=
    ENNReal.toReal_pos (hKo.measure_pos _ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne
  refine ⟨_, hf, _, localIsSchwartz_indicator IW hKo hKc, V, hV, fun x y => ⟨?_, ?_⟩⟩
  · -- `K^A_{f,f'}(h⁻¹ x, h' y) = i V ω₀(x) ω₀(y)⁻¹ ω₀(h)⁻¹ ω₀(h')⁻¹`
    have h1 (h h' : ↥(𝕋).G) : (𝕋).kernelA (fun g => (((ω₀ g)⁻¹ : Circle) : ℂ))
        ((K : Set ↥(𝕋).G).indicator fun _ => Complex.I) (h⁻¹ * x) (h' * y) =
        Complex.I * V * ω₀ x * (((ω₀ y)⁻¹ : Circle) : ℂ) * (((ω₀ h)⁻¹ : Circle) : ℂ) *
          (((ω₀ h')⁻¹ : Circle) : ℂ) := by
      rw [kernelA_inv_char hKo hK1, map_mul, map_mul, map_inv, mul_inv, Circle.coe_mul,
        Circle.coe_mul]
      ring
    simp only [h1, toyD_xiIntegral_const_mul]
  · -- on a multiple `π` of `ω₀`: `π(f) = M` and `π(\bar{f'}) = -i V`
    have h1 (i) (ν) (hν : ν ∈ (A.orbit i).L.chiSlice) :=
      LpiOp_mul_conj_LpiOp_of_scalar hKo hKc (π := (A.orbit i).rep ν) (ω := ω₀) ψ IW
        (toyD_isMultipleOf (ParIndData.hasCentralChar_of_mem_chiSlice (hL := (A.orbit i).hL)
          (A.hasCentralChar i) hν))
        toyD_AG_eq_top (m := m) hK1 (toyD_LpiOp_id_mul ψ IW hν (A.hasCentralChar i)) x y
    -- what remains is the spectral expansion of `f(1) = 1`
    refine (ChiPlancherel.spectralIntegral_congr (Φ' := fun π => Complex.I * V * ω₀ x *
      (((ω₀ y)⁻¹ : Circle) : ℂ) * (𝕋).LpiOp (testChi (𝕋)) ψ IW π
        (opOfChi m π fun g => (((ω₀ g)⁻¹ : Circle) : ℂ))) h1).trans
      ((spectralIntegral_const_mul A _ _).trans ?_)
    rw [← (A.xiIntegral_eq_spectralIntegral ψ hf).2, toyD_xiIntegral _ ψ IW
      (HCSchwartzChi_subset_weakSchwartzChi _ _ IW hf), map_one, inv_one, Circle.coe_one, mul_one]

/-- The values at `(1, 1)`, `(g₀, 1)` and `(1, g₀)`, where `ω₀(g₀) = i`, are `i r`, `-r` and `r`. -/
theorem toyD_values (r : ℝ) :
    Complex.I * r * ω₀ 1 * (((ω₀ 1)⁻¹ : Circle) : ℂ) = Complex.I * r ∧
      Complex.I * r * ω₀ toyElt * (((ω₀ 1)⁻¹ : Circle) : ℂ) = -r ∧
      Complex.I * r * ω₀ 1 * (((ω₀ toyElt)⁻¹ : Circle) : ℂ) = r := by
  have h : (ω₀ toyElt : ℂ) = Complex.I := toyChar_toyElt
  rw [Circle.coe_inv_eq_conj (ω₀ toyElt), h, map_one, inv_one, Circle.coe_one, Complex.conj_I]
  exact ⟨by ring, by linear_combination (r : ℂ) * Complex.I_mul_I,
    by linear_combination -(r : ℂ) * Complex.I_mul_I⟩

end Toy

end GSpinGGP.DoubleXiIntegralCheck
