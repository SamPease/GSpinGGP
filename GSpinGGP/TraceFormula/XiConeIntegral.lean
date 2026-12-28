/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.XiDoubling
import GSpinGGP.TraceFormula.ConeVolume

/-!
# Integrals of `Ξ^G` over `H/A_{G,H}` on the cone

For `x = a g₀` in the cone of the weak Cartan decomposition, `a ∈ A(F)`, `g₀ ∈ G₀(F)`:

* `exists_lintegralH_conj_cone_le`: `∫_{H/A_{G,H}} Ξ^G(x⁻¹hx) σ(x⁻¹hx)^{-D} dh
  ≤ C Ξ^{G₀}(g₀)² δ_P(a)`;
* `exists_lintegralH_mul_cone_le`: `∫_{H/A_{G,H}} Ξ^G(hx) σ(hx)^{-D} dh
  ≤ C Ξ^{G₀}(g₀) δ_P(a)^{1/2}`.

These are the estimates in the proof of BP, Prop. 6.7.1(v), (vi), Astérisque 418, pp. 151–153. One
integrates first over `N`, which gives `Ξ^{G₀}` (`exists_lintegral_N_xiHC_baseToG_le`), then over
`H₀/A_{G,H}` (`IwasawaDecomp.exists_lintegral_xi_quotient_mul_le` and `lemma_6_5_1_i` for the datum
`(W, V₀)`).

The decomposition `H/A_{G,H} = GSpin(W)/F^× ⋉ N` of the Haar measure is taken as the hypothesis
`HasLIntegralHmodAGH`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure QuadraticMap Topology
open scoped ENNReal Topology Pointwise

namespace GSpinGGP

/-- The scalars are a normal subgroup of `GSpin(Q)`. -/
instance normal_scalarGSpin_range {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V) : (scalarGSpin Q).range.Normal :=
  Subgroup.normal_of_le_center (by rintro _ ⟨c, rfl⟩; exact scalarGSpin_mem_center Q c)

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Haar measure on `H/A_{G,H}`**: `∫_{H/A_{G,H}} f = c ∫_{GSpin(W)/F^×} ∫_N f(a n) dn da` for
measurable `A_{G,H}`-invariant `f ≥ 0`, with one `c ∈ (0, ∞)` (Thesis §8.2). -/
def HasLIntegralHmodAGH (d : GGPData F) : Prop :=
  ∀ [MeasurableSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)]
    [BorelSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)],
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : ↥d.H → ℝ≥0∞, Measurable f →
      (∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h) →
      ∫⁻ q : d.HmodAGH, f (Quotient.out q) ∂haar =
        c * ∫⁻ q : GSpin d.QW ⧸ (scalarGSpin d.QW).range, ∫⁻ n : ↥d.N,
          f (d.diagToH (Quotient.out q) * d.inrToH n) ∂haar ∂haar

/-- `∫_{H/A_{G,H}} f`, for an `A_{G,H}`-invariant function `f` on `H`. -/
def lintegralH (d : GGPData F) (f : ↥d.H → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q : d.HmodAGH, f (Quotient.out q) ∂haar

section Invariance

variable {d : GGPData F} {f : ↥d.H → ℝ≥0∞} (hf : ∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h)
include hf

private theorem out_mk_eq (h : ↥d.H) : f (Quotient.out (QuotientGroup.mk h : d.HmodAGH)) = f h :=
  comp_out_mk_of_invariant d.AGHinH (fun g s hs => by
    rw [Subgroup.mem_center_iff.1 (d.AGHinH_le_center hs) g, hf s hs]) h

/-- `∫_{H/A_{G,H}} f(h h₁) dh = ∫_{H/A_{G,H}} f(h) dh`. -/
theorem lintegralH_mul_right (h₁ : ↥d.H) : d.lintegralH (fun h => f (h * h₁)) = d.lintegralH f := by
  have := d.isMulRightInvariant_haar_HmodAGH
  refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_mul_right_eq_self
    (fun q : d.HmodAGH => f (Quotient.out q)) (QuotientGroup.mk h₁))
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [← QuotientGroup.mk_mul, out_mk_eq hf]
    exact out_mk_eq (f := fun h => f (h * h₁)) (fun s hs h => by rw [mul_assoc, hf s hs]) h

/-- `∫_{H/A_{G,H}} f(h₁ h) dh = ∫_{H/A_{G,H}} f(h) dh`. -/
theorem lintegralH_mul_left (h₁ : ↥d.H) : d.lintegralH (fun h => f (h₁ * h)) = d.lintegralH f := by
  refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_mul_left_eq_self
    (fun q : d.HmodAGH => f (Quotient.out q)) (QuotientGroup.mk h₁))
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [← QuotientGroup.mk_mul, out_mk_eq hf]
    refine out_mk_eq (f := fun h => f (h₁ * h)) (fun s hs h => ?_) h
    rw [← mul_assoc, Subgroup.mem_center_iff.1 (d.AGHinH_le_center hs) h₁, mul_assoc, hf s hs]

/-- `∫_{H/A_{G,H}} f(h⁻¹) dh = ∫_{H/A_{G,H}} f(h) dh`. -/
theorem lintegralH_inv : d.lintegralH (fun h => f h⁻¹) = d.lintegralH f := by
  have := d.isMulRightInvariant_haar_HmodAGH
  have : MeasurableMul₂ d.HmodAGH := ContinuousMul.measurableMul₂
  have : (haar : Measure d.HmodAGH).IsInvInvariant := isInvInvariant_of_isMulRightInvariant _
  refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_inv_eq_self
    (fun q : d.HmodAGH => f (Quotient.out q)))
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [← QuotientGroup.mk_inv, out_mk_eq hf]
    refine out_mk_eq (f := fun h => f h⁻¹) (fun s hs h => ?_) h
    rw [mul_inv_rev, Subgroup.mem_center_iff.1 (d.AGHinH_le_center (inv_mem hs)) h⁻¹,
      hf _ (inv_mem hs)]

end Invariance

/-- For `r = 0`, `H = GSpin(W)` and integration over `H/A_{G,H}` is integration over
`GSpin(W)/F^×`, up to a constant. -/
private theorem HasLIntegralHmodAGH.exists_lintegralH_eq {d : GGPData F}
    (h : d.HasLIntegralHmodAGH) (hr : d.r = 0)
    [MeasurableSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)]
    [BorelSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range)] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : ↥d.H → ℝ≥0∞, Measurable f →
      (∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h) → d.lintegralH f =
        c * ∫⁻ q : GSpin d.QW ⧸ (scalarGSpin d.QW).range, f (d.diagToH (Quotient.out q)) ∂haar := by
  obtain ⟨c, hc, hct, h⟩ := h
  have hκ : (haar : Measure ↥d.N) Set.univ ≠ 0 := (measure_univ_pos.2 (NeZero.ne _)).ne'
  have hκt : (haar : Measure ↥d.N) Set.univ ≠ ⊤ := by
    have : Subsingleton ↥d.N := ⟨fun x y => (d.eq_one_of_mem_N_of_r_eq_zero hr x).trans
      (d.eq_one_of_mem_N_of_r_eq_zero hr y).symm⟩
    exact (Set.subsingleton_univ.isCompact).measure_ne_top
  refine ⟨c * haar (Set.univ : Set ↥d.N), mul_ne_zero hc hκ, ENNReal.mul_ne_top hct hκt,
    fun f hf hfs => (h f hf hfs).trans ?_⟩
  rw [mul_assoc, ← lintegral_const_mul' _ _ hκt]
  congr 1
  refine lintegral_congr fun q => ?_
  have e : ∀ n : ↥d.N, f (d.diagToH (Quotient.out q) * d.inrToH n) =
      f (d.diagToH (Quotient.out q)) := fun n => by
    rw [d.eq_one_of_mem_N_of_r_eq_zero hr n, map_one, mul_one]
  rw [lintegral_congr e, lintegral_const, mul_comm]

variable {d : GGPData F}

/-- **Integration over `H/A_{G,H}` is bounded by integration over `H₀/A_{G,H}`**: if
`∫_N f(w n) dn ≤ f₀(w)` for `w ∈ GSpin(W)`, then `∫_{H/A_{G,H}} f ≤ c ∫_{H₀/A_{G,H}} f₀`. -/
theorem HasLIntegralHmodAGH.exists_lintegralH_le (h : d.HasLIntegralHmodAGH)
    (h₀ : d.base.HasLIntegralHmodAGH) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (f : ↥d.H → ℝ≥0∞) (f₀ : ↥d.base.H → ℝ≥0∞), Measurable f →
      Measurable f₀ → (∀ s ∈ d.AGHinH, ∀ h, f (s * h) = f h) →
      (∀ s ∈ d.base.AGHinH, ∀ h, f₀ (s * h) = f₀ h) →
      (∀ w : GSpin d.QW, ∫⁻ n : ↥d.N, f (d.diagToH w * d.inrToH n) ∂haar ≤
        f₀ (d.base.diagToH w)) → d.lintegralH f ≤ c * d.base.lintegralH f₀ := by
  let _ : MeasurableSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range) := borel _
  have hB : BorelSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range) := ⟨rfl⟩
  obtain ⟨c, -, hc, h⟩ := h
  obtain ⟨c₀, hc₀, hc₀t, h₀⟩ := @HasLIntegralHmodAGH.exists_lintegralH_eq _ _ _ d.base h₀ rfl _ hB
  refine ⟨c * c₀⁻¹, ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.2 hc₀),
    fun f f₀ hf hf₀ hfs hf₀s hle => ?_⟩
  refine (h f hf hfs).trans_le ?_
  rw [h₀ f₀ hf₀ hf₀s, mul_assoc, ← mul_assoc c₀⁻¹, ENNReal.inv_mul_cancel hc₀ hc₀t, one_mul]
  exact mul_le_mul' le_rfl (lintegral_mono fun q => hle _)

/-- **Integrals of translates of `Ξ` over `H/A_{G,H}`, for `r = 0`** (BP, p. 152):
`∫ Ξ(h g) dh ≤ c Ξ(g)` and `∫ Ξ(g⁻¹ h g) dh ≤ c Ξ(g)²`, uniformly in the `g` such that every
`k ∈ W` lies in `H p` with `g⁻¹ p g ∈ D`. -/
theorem exists_lintegralH_xi_le (hr : d.r = 0) (IW : d.IwasawaDatum) {W D : Set ↥d.G}
    (hW : W ∈ 𝓝 1) (hD : IsCompact D) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ↥d.G, (∀ k ∈ W, ∃ h ∈ d.H, g⁻¹ * (h⁻¹ * k) * g ∈ D) →
      d.lintegralH (fun h => ENNReal.ofReal (IW.xiHC (h * g))) ≤
        ENNReal.ofReal (c * IW.xiHC g) ∧
      d.lintegralH (fun h => ENNReal.ofReal (IW.xiHC (g⁻¹ * h * g))) ≤
        ENNReal.ofReal (c * IW.xiHC g ^ 2) := by
  have := d.isMulRightInvariant_haar_HmodAGH
  let I := IW.toIwasawaDecomp
  have hS : ∀ s ∈ d.AGHinH, (s : ↥d.G) ∈ I.P ∧ (s : ↥d.G) ∈ Subgroup.center ↥d.G := fun s hs =>
    ⟨IW.AG_le_P0 (d.AGH_le_AG hs), d.AGH_le_center hs⟩
  obtain ⟨C, hC, hdb⟩ := I.exists_lintegral_xi_quotient_mul_le (H := d.H)
    (haar : Measure d.HmodAGH) hS hW hD
  -- `B = ∫ Ξ(h) dh < ∞`
  set B := d.lintegralH fun h => ENNReal.ofReal (IW.xiHC h) with hBd
  have hB : B ≠ ⊤ := by
    obtain ⟨ε, hε, hint⟩ := d.lemma_6_5_1_i hr IW
    refine ((lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_).trans_lt
      hint.lintegral_lt_top).ne
    exact le_mul_of_one_le_right (I.xi_nonneg _) (Real.one_le_exp (mul_nonneg hε.le
      (d.isLogNorm_logNormMod.nonneg _)))
  set c : ℝ := (C * B).toReal + (C * C * B).toReal + 1
  have h1 := ENNReal.toReal_nonneg (a := C * B)
  have h2 := ENNReal.toReal_nonneg (a := C * C * B)
  have hc₁ : C * B ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC hB)]
    exact ENNReal.ofReal_le_ofReal (by simp only [c]; linarith)
  have hc₂ : C * C * B ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hC) hB)]
    exact ENNReal.ofReal_le_ofReal (by simp only [c]; linarith)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun g hg => ?_⟩
  have h₂ : d.lintegralH (fun h => ENNReal.ofReal (IW.xiHC (h * g))) ≤
      C * ENNReal.ofReal (IW.xiHC g) * B := by
    have h := hdb 1 g hg
    simp only [one_mul] at h
    exact h
  -- `∫ Ξ(g⁻¹ h) dh = ∫ Ξ(h g) dh`, as `Ξ(y⁻¹) = Ξ(y)`
  have h₃ : d.lintegralH (fun h => ENNReal.ofReal (IW.xiHC (g⁻¹ * h))) =
      d.lintegralH (fun h => ENNReal.ofReal (IW.xiHC (h * g))) := by
    rw [← lintegralH_inv (f := fun h : ↥d.H => ENNReal.ofReal (IW.xiHC (h * g))) fun s hs h => by
      obtain ⟨hP, hs'⟩ := hS s hs
      rw [Subgroup.coe_mul, mul_assoc]
      exact congrArg _ (I.xi_mul_left_of_central hP (Subgroup.mem_center_iff.1 hs') _)]
    congr 1
    refine funext fun h => congrArg _ (Eq.trans (congrArg _ ?_) (I.xi_inv _))
    rw [mul_inv_rev, Subgroup.coe_inv, inv_inv]
  constructor
  · calc _ ≤ C * ENNReal.ofReal (IW.xiHC g) * B := h₂
      _ = C * B * ENNReal.ofReal (IW.xiHC g) := by ring
      _ ≤ _ := by rw [ENNReal.ofReal_mul hc.le]; gcongr
  · calc _ ≤ C * ENNReal.ofReal (IW.xiHC g) *
          d.lintegralH (fun h => ENNReal.ofReal (IW.xiHC (g⁻¹ * h))) := hdb g⁻¹ g hg
      _ ≤ C * ENNReal.ofReal (IW.xiHC g) * (C * ENNReal.ofReal (IW.xiHC g) * B) := by
          rw [h₃]; gcongr
      _ = C * C * B * ENNReal.ofReal (IW.xiHC g) ^ 2 := by ring
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow (show 0 ≤ IW.xiHC g from I.xi_nonneg _)]
          gcongr

/-- **Substitution `n ↦ x⁻¹ n x` on `N`**, `x ∈ M(F)`: the factor is `δ_P(x)`. -/
theorem lintegral_N_conj (x : ↥d.flagLeviZ.M) {f : ↥d.G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ n : ↥d.N, f ((x : ↥d.G)⁻¹ * d.inr n * x) ∂haar =
      modularCharacter (⟨x, d.flagLeviZ.isLevi.le x.2⟩ : ↥d.flagLeviZ.P) *
        ∫⁻ n : ↥d.N, f (d.inr n) ∂haar := by
  have : LocallyCompactSpace ↥d.flagLeviZ.U := (d.isClosed_whittU _ _).locallyCompactSpace
  obtain ⟨κ, hκ, h⟩ := d.exists_lintegral_equivU
  have hfU : Measurable fun u : ↥d.flagLeviZ.U => f u := hf.comp measurable_subtype_coe
  have hc : Measurable fun u : ↥d.flagLeviZ.U => f ((x : ↥d.G)⁻¹ * u * x) :=
    hf.comp ((continuous_const.mul continuous_subtypeVal).mul continuous_const).measurable
  refine (h _ hc).trans (Eq.trans ?_ (congrArg (_ * ·) (h _ hfU).symm))
  rw [mul_left_comm]
  congr 1
  have h1 := mulEquivHaarChar_smul_map (haar : Measure ↥d.flagLeviZ.U) (d.flagLeviZ.conjU x)
  rw [d.flagLeviZ.mulEquivHaarChar_conjU x] at h1
  conv_lhs => rw [← h1]
  rw [lintegral_smul_measure, lintegral_map hc
    (show Measurable (d.flagLeviZ.conjU x) from (d.flagLeviZ.conjU x).continuous.measurable)]
  refine congrArg _ (lintegral_congr fun u => congrArg f ?_)
  change (x : ↥d.G)⁻¹ * (x * u * (x : ↥d.G)⁻¹) * x = u
  group

/-- The integrand `Ξ^G(y) σ_{A_G\G}(y)^{-D}`. -/
abbrev IwasawaDatum.weight (IW : d.IwasawaDatum) (D : ℕ) (y : ↥d.G) : ℝ :=
  IW.xiHC y * (d.logNormModAG y ^ D)⁻¹

theorem IwasawaDatum.weight_nonneg (IW : d.IwasawaDatum) (D : ℕ) (y : ↥d.G) : 0 ≤ IW.weight D y :=
  mul_nonneg (IW.toIwasawaDecomp.xi_nonneg _)
    (inv_nonneg.2 (pow_nonneg (d.isLogNorm_logNormModAG.nonneg _) _))

theorem IwasawaDatum.weight_mul_left (IW : d.IwasawaDatum) (D : ℕ) {z : ↥d.G} (hz : z ∈ d.AG)
    (y : ↥d.G) : IW.weight D (z * y) = IW.weight D y := by
  have h1 : IW.xiHC (z * y) = IW.xiHC y := IW.toIwasawaDecomp.xi_mul_left_of_central
    (IW.AG_le_P0 hz) (Subgroup.mem_center_iff.1 (d.AG_le_center hz)) y
  rw [weight, h1, show d.logNormModAG (z * y) = d.logNormModAG y from
    d.logNormModSub_mul_left _ hz y]

/-- `σ_{A_G\G}` is measurable. -/
theorem measurable_logNormModAG (d : GGPData F) : Measurable d.logNormModAG := by
  have h := measurable_infLeft_out d.AG d.AG_le_center d.isLogNorm_logNormG d.continuous_logNormG
  refine (congrArg Measurable (funext fun g => ?_)).mp
    (h.comp (QuotientGroup.continuous_mk (N := d.AG)).measurable)
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul d.AG g
  change d.logNormModAG (Quotient.out (QuotientGroup.mk g : ↥d.G ⧸ d.AG)) = _
  rw [hz, Subgroup.mem_center_iff.1 (d.AG_le_center z.2) g]
  exact d.logNormModSub_mul_left _ z.2 g

theorem IwasawaDatum.measurable_weight (IW : d.IwasawaDatum) (D : ℕ) : Measurable (IW.weight D) :=
  IW.toIwasawaDecomp.continuous_xi.measurable.mul (d.measurable_logNormModAG.pow_const D).inv

/-- `δ_P(a g₀) = δ_P(a)`. -/
private theorem modularCharacter_mul_baseToG (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G) :
    modularCharacter (⟨a * d.baseToG g₀, d.flagLeviZ.isLevi.le (mul_mem a.2 (d.baseToG_mem g₀))⟩ :
      ↥d.flagLeviZ.P) = modularCharacter (⟨a, d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) := by
  rw [show (⟨a * d.baseToG g₀, _⟩ : ↥d.flagLeviZ.P) = ⟨a, d.flagLeviZ.isLevi.le a.2⟩ *
    ⟨d.baseToG g₀, d.flagLeviZ.isLevi.le (d.baseToG_mem g₀)⟩ from rfl, map_mul,
    d.modularCharacter_flagLeviZ_baseToG, mul_one]

/-- The inner integral: `∫_N Ξ(a' y₀ x⁻¹ n x) σ^{-D} dn ≤ C δ_P(a) δ_P(a')^{-1/2} Ξ^{G₀}(y₀)` for
`x = a g₀`, `a, a' ∈ A(F)` and `g₀, y₀ ∈ G₀(F)`. -/
private theorem exists_lintegral_N_weight_le (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ (a a' : ↥d.flagLeviZ.M) (g₀ y₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ), (d.Pbar (a' : ↥d.G)).1 = 1 →
      ((d.Pbar (a' : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ →
      ∫⁻ n : ↥d.N, ENNReal.ofReal (IW.weight D (a' * d.baseToG y₀ *
        ((a * d.baseToG g₀)⁻¹ * d.inr n * (a * d.baseToG g₀)))) ∂haar ≤
      ENNReal.ofReal (C * (modularCharacter (⟨a, d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) *
        (Real.sqrt (modularCharacter (⟨a', d.flagLeviZ.isLevi.le a'.2⟩ : ↥d.flagLeviZ.P)))⁻¹) *
          IW₀.xiHC y₀) := by
  obtain ⟨D, C, hC, h⟩ := d.exists_lintegral_N_xiHC_baseToG_le IW IW₀ 0
  refine ⟨D, C, hC, fun a a' g₀ y₀ τ ha₁ ha₂ => ?_⟩
  have hm : Measurable fun y : ↥d.G => ENNReal.ofReal (IW.weight D (a' * d.baseToG y₀ * y)) :=
    ((IW.measurable_weight D).comp (continuous_const.mul continuous_id).measurable).ennreal_ofReal
  refine (lintegral_N_conj ⟨_, mul_mem a.2 (d.baseToG_mem g₀)⟩ hm).trans_le ?_
  rw [modularCharacter_mul_baseToG]
  refine (mul_le_mul' le_rfl (h a' τ y₀ ha₁ ha₂)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [pow_zero, inv_one]
  ring

/-- A left `A_G`-invariant function of `u h v`, as a function of `h ∈ H`. -/
theorem invariant_AGHinH {α : Type*} {d : GGPData F} {φ : ↥d.G → α}
    (hφ : ∀ z ∈ d.AG, ∀ y, φ (z * y) = φ y) (u v : ↥d.G) :
    ∀ s ∈ d.AGHinH, ∀ h : ↥d.H, φ (u * (s * h : ↥d.H) * v) = φ (u * h * v) := fun s hs h => by
  have hz : (s : ↥d.G) ∈ d.AG := d.AGH_le_AG hs
  rw [Subgroup.coe_mul, ← mul_assoc u, Subgroup.mem_center_iff.1 (d.AG_le_center hz) u,
    mul_assoc (s : ↥d.G), mul_assoc (s : ↥d.G)]
  exact hφ _ hz _

private theorem mul_ofReal_mul_le {c L : ℝ≥0∞} (hc : c ≠ ⊤) {K M : ℝ} (hK : 0 ≤ K)
    (h : L ≤ ENNReal.ofReal M) :
    c * (ENNReal.ofReal K * L) ≤ ENNReal.ofReal ((c.toReal + 1) * (K * M)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK]
  refine mul_le_mul' ?_ (mul_le_mul' le_rfl h)
  conv_lhs => rw [← ENNReal.ofReal_toReal hc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **From `H₀` to `H`**: a bound for `∫_{H₀/A_{G,H}} Ξ^{G₀}(u₀ h g₀) dh` gives one for
`∫_{H/A_{G,H}} Ξ^G(u h x) σ(u h x)^{-D} dh`, if `x = a g₀` and `u w x = a' u₀ w g₀` for
`w ∈ GSpin(W)`. -/
theorem exists_lintegralH_weight_le (h : d.HasLIntegralHmodAGH)
    (h₀ : d.base.HasLIntegralHmodAGH) (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ (a a' : ↥d.flagLeviZ.M) (u : ↥d.G) (g₀ u₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ) (M : ℝ), (d.Pbar (a' : ↥d.G)).1 = 1 →
      ((d.Pbar (a' : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ →
      (∀ w, u * d.diag w * (a * d.baseToG g₀) = a' * d.baseToG (u₀ * d.base.diag w * g₀)) →
      d.base.lintegralH (fun h => ENNReal.ofReal (IW₀.xiHC (u₀ * h * g₀))) ≤ ENNReal.ofReal M →
      d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (u * h * (a * d.baseToG g₀)))) ≤
        ENNReal.ofReal (C *
          (modularCharacter (⟨a, d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) * (Real.sqrt
            (modularCharacter (⟨a', d.flagLeviZ.isLevi.le a'.2⟩ : ↥d.flagLeviZ.P)))⁻¹) * M) := by
  obtain ⟨D, C₁, hC₁, h₁⟩ := exists_lintegral_N_weight_le IW IW₀
  obtain ⟨c, hc, h₃⟩ := h.exists_lintegralH_le h₀
  refine ⟨D, (c.toReal + 1) * C₁, by positivity, fun a a' u g₀ u₀ τ M ha₁ ha₂ hu hL => ?_⟩
  set K : ℝ := C₁ * (modularCharacter (⟨a, d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) *
    (Real.sqrt (modularCharacter (⟨a', d.flagLeviZ.isLevi.le a'.2⟩ : ↥d.flagLeviZ.P)))⁻¹) with hKd
  have hK : 0 ≤ K := by positivity
  have hxi : ∀ z ∈ d.base.AG, ∀ y, IW₀.xiHC (z * y) = IW₀.xiHC y := fun z hz y =>
    IW₀.toIwasawaDecomp.xi_mul_left_of_central (IW₀.AG_le_P0 hz)
      (Subgroup.mem_center_iff.1 (d.base.AG_le_center hz)) y
  have key := h₃ (fun h => ENNReal.ofReal (IW.weight D (u * h * (a * d.baseToG g₀))))
    (fun h => ENNReal.ofReal K * ENNReal.ofReal (IW₀.xiHC (u₀ * h * g₀)))
    ((IW.measurable_weight D).comp ((continuous_const.mul continuous_subtypeVal).mul
      continuous_const).measurable).ennreal_ofReal
    ((IW₀.toIwasawaDecomp.continuous_xi.comp ((continuous_const.mul continuous_subtypeVal).mul
      continuous_const)).measurable.ennreal_ofReal.const_mul _)
    (fun s hs h => congrArg ENNReal.ofReal
      (invariant_AGHinH (fun _ hz => IW.weight_mul_left D hz) _ _ s hs h))
    (fun s hs h => congrArg (fun t => ENNReal.ofReal K * ENNReal.ofReal t)
      (invariant_AGHinH hxi _ _ s hs h)) fun w => ?_
  · refine key.trans ?_
    have e : d.base.lintegralH (fun h => ENNReal.ofReal K *
        ENNReal.ofReal (IW₀.xiHC (u₀ * h * g₀))) = ENNReal.ofReal K *
          d.base.lintegralH (fun h => ENNReal.ofReal (IW₀.xiHC (u₀ * h * g₀))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [e]
    refine (mul_ofReal_mul_le hc hK hL).trans_eq (congrArg _ ?_)
    rw [hKd]; ring
  · rw [← ENNReal.ofReal_mul hK]
    refine le_trans (le_of_eq (lintegral_congr fun n => ?_)) (h₁ a a' g₀ _ τ ha₁ ha₂)
    refine congrArg (fun y => ENNReal.ofReal (IW.weight D y)) ?_
    change u * (d.diag w * d.inr n) * (a * d.baseToG g₀) = _
    refine Eq.trans ?_ (congrArg (· * ((a * d.baseToG g₀)⁻¹ * d.inr n * (a * d.baseToG g₀))) (hu w))
    group

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

include h0 in
/-- **Integrals over `H₀/A_{G,H}` for the `G₀`-component of a point of the cone**
(BP, p. 152): `∫ Ξ^{G₀}(h g₀) dh ≤ C Ξ^{G₀}(g₀)` and `∫ Ξ^{G₀}(g₀⁻¹ h g₀) dh ≤ C Ξ^{G₀}(g₀)²`. -/
theorem exists_lintegralH_xi_base_le (IW₀ : d.base.IwasawaDatum) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ),
      (d.Pbar a).1 = 1 → ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      d.base.lintegralH (fun h => ENNReal.ofReal (IW₀.xiHC (h * g₀))) ≤
        ENNReal.ofReal (C * IW₀.xiHC g₀) ∧
      d.base.lintegralH (fun h => ENNReal.ofReal (IW₀.xiHC (g₀⁻¹ * h * g₀))) ≤
        ENNReal.ofReal (C * IW₀.xiHC g₀ ^ 2) := by
  have : SecondCountableTopology ↥d.base.G := secondCountableTopology_G_localField d.base
  obtain ⟨V₁, hV₁, D₁, hD₁, -, h₁⟩ := exists_conj_mem_of_mem_cone hb hf h0
  have hW := Subgroup.inter_mul_inter_mem_nhds_one d.base.isClosed_H_in_G
    (d.base.isClosed_whittB _ _) (isOpen_baseH_mul_baseP hb hf h0) hV₁
  obtain ⟨C, hC, h⟩ := d.base.exists_lintegralH_xi_le rfl IW₀ hW hD₁
  refine ⟨C, hC, fun x hx a g₀ τ ha₁ ha₂ hxa => h g₀ ?_⟩
  rintro _ ⟨h, ⟨hh, -⟩, p, ⟨hp, hpV⟩, rfl⟩
  refine ⟨h, hh, ?_⟩
  change g₀⁻¹ * (h⁻¹ * (h * p)) * g₀ ∈ D₁
  rw [inv_mul_cancel_left]
  exact h₁ x hx a g₀ τ ha₁ ha₂ hxa p hp hpV

include h0 in
/-- **`∫_{H/A_{G,H}} Ξ^G(x⁻¹hx) σ(x⁻¹hx)^{-D} dh ≤ C Ξ^{G₀}(g₀)² δ_P(a)`** for `x = a g₀` in the
cone (BP, proof of Prop. 6.7.1(v), pp. 151–152). -/
theorem exists_lintegralH_conj_cone_le (h : d.HasLIntegralHmodAGH)
    (h₀ : d.base.HasLIntegralHmodAGH) (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ), (d.Pbar (a : ↥d.G)).1 = 1 →
      ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (x⁻¹ * h * x))) ≤
        ENNReal.ofReal (C * (IW₀.xiHC g₀ * Real.sqrt
          (modularCharacter (⟨a, d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P))) ^ 2) := by
  obtain ⟨D, C₁, hC₁, h₁⟩ := exists_lintegralH_weight_le h h₀ IW IW₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lintegralH_xi_base_le hb hf h0 IW₀
  refine ⟨D, C₁ * C₂, by positivity, fun x hx a g₀ τ ha₁ ha₂ hxa => ?_⟩
  have h₃ := h₁ a 1 x⁻¹ g₀ g₀⁻¹ 1 (C₂ * IW₀.xiHC g₀ ^ 2)
    (by rw [Subgroup.coe_one, map_one]; rfl)
    (by rw [Subgroup.coe_one, map_one, d.torusZ_one]; rfl) (fun w => ?_)
    (h₂ x hx a g₀ τ ha₁ ha₂ hxa).2
  · subst hxa
    refine h₃.trans_eq (congrArg _ ?_)
    rw [show (⟨((1 : ↥d.flagLeviZ.M) : ↥d.G), d.flagLeviZ.isLevi.le (1 : ↥d.flagLeviZ.M).2⟩ :
      ↥d.flagLeviZ.P) = 1 from rfl, map_one, mul_pow, Real.sq_sqrt NNReal.zero_le_coe,
      NNReal.coe_one, Real.sqrt_one]
    ring
  · have e := (commute_baseToG ha₁ ha₂ (d.base.diag w)).eq
    rw [d.baseToG_diag] at e
    rw [hxa, map_mul, map_mul, map_inv, d.baseToG_diag, Subgroup.coe_one, one_mul, mul_inv_rev]
    calc _ = (d.baseToG g₀)⁻¹ * (a : ↥d.G)⁻¹ * (d.diag w * a) * d.baseToG g₀ := by group
      _ = _ := by rw [← e]; group

include h0 in
/-- **`∫_{H/A_{G,H}} Ξ^G(hx) σ(hx)^{-D} dh ≤ C Ξ^{G₀}(g₀) δ_P(a)^{1/2}`** for `x = a g₀` in the
cone (BP, proof of Prop. 6.7.1(vi), p. 153). -/
theorem exists_lintegralH_mul_cone_le (h : d.HasLIntegralHmodAGH)
    (h₀ : d.base.HasLIntegralHmodAGH) (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.flagLeviZ.M) (g₀ : ↥d.base.G)
      (τ : Fin d.r → Fˣ), (d.Pbar (a : ↥d.G)).1 = 1 →
      ((d.Pbar (a : ↥d.G)).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
      d.lintegralH (fun h => ENNReal.ofReal (IW.weight D (h * x))) ≤
        ENNReal.ofReal (C * (IW₀.xiHC g₀ * Real.sqrt
          (modularCharacter (⟨a, d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P)))) := by
  obtain ⟨D, C₁, hC₁, h₁⟩ := exists_lintegralH_weight_le h h₀ IW IW₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lintegralH_xi_base_le hb hf h0 IW₀
  refine ⟨D, C₁ * C₂, by positivity, fun x hx a g₀ τ ha₁ ha₂ hxa => ?_⟩
  have hξ : 0 ≤ IW₀.xiHC g₀ := IW₀.toIwasawaDecomp.xi_nonneg _
  have h₃ := h₁ a a 1 g₀ 1 τ (C₂ * IW₀.xiHC g₀) ha₁ ha₂ (fun w => ?_)
    (by simpa only [one_mul] using (h₂ x hx a g₀ τ ha₁ ha₂ hxa).1)
  · subst hxa
    simp only [one_mul] at h₃
    refine h₃.trans_eq (congrArg _ ?_)
    have hδ : (0 : ℝ) < modularCharacter (⟨a, d.flagLeviZ.isLevi.le a.2⟩ : ↥d.flagLeviZ.P) :=
      modularCharacterFun_pos _
    rw [← div_eq_mul_inv, Real.div_sqrt]
    ring
  · have e := (commute_baseToG ha₁ ha₂ (d.base.diag w)).eq
    rw [d.baseToG_diag] at e
    rw [one_mul, one_mul, map_mul, d.baseToG_diag, ← mul_assoc, ← mul_assoc, e]

end Cone

end GGPData

end GSpinGGP
