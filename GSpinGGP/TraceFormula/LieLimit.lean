/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieGermBound
import GSpinGGP.TraceFormula.LieTorusRank
import GSpinGGP.TraceFormula.LuoTransfer

/-!
# The limit `s → 0⁺` of `m^Lie_{geom,s}`: reduction steps (Thesis §12.1, BP §11.2)

Steps of the proof of Thesis Prop 12.1.1(i) (BP Astérisque 418, Prop 11.2.1, pp. 244–246) on the
Lie algebra `𝔤⁰(F)`, for quasi-characters with support compact modulo conjugation.

* Linearity: quasi-characters on `𝔤(F)` form a vector space (`IsLieQuasiCharacter.add`,
  `IsLieQuasiCharacter.const_mul`); germs, the integrands, the torus integrals and
  `m^Lie_{geom,s}` (`s > 0`) are linear (`germLie0_add`, `torusIntegralLie_add`,
  `mGeomLieS_add`, `mGeomLieS_sub`); `m^Lie_{geom,s}` only sees `𝔤⁰_reg(F)`
  (`mGeomLieS_congr_regularSet`).
* Thesis (12.1.15) (BP (11.2.19)): `lim_{s→0⁺} m^Lie_{geom,s}((M_{t²} − 1)^k θ) = 0` for
  `k > dim W` (`tendsto_mGeomLieS_iterate_lieScale_sub`); only the scalars `λ = t²` are treated.
* Thesis (12.1.14) (BP (11.2.18)) from the case of quasi-characters supported near `0`
  (`exists_tendsto_mGeomLieS_of_eqOn_zero_nhds`).
* Thesis (12.1.17) (BP (11.2.21)) from (12.1.14) and BP Prop 4.6.1(i)
  (`exists_tendsto_mGeomLieS_of_germLie0_eq_zero`).

The inputs that are not proved here appear as explicit hypotheses.
-/

open Filter Topology MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section General

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]
variable {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}

/-- Local expansions add. -/
theorem hasGermExpansionLie_add {ψ : NontrivialAddChar F} {b : LinearMap.BilinForm F A}
    {θ₁ θ₂ : ↥𝔤 → ℂ} {X : A} {e₁ e₂ : NilOrbit (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) → ℂ}
    (h₁ : HasGermExpansionLie G 𝔤 b ψ θ₁ X e₁) (h₂ : HasGermExpansionLie G 𝔤 b ψ θ₂ X e₂) :
    HasGermExpansionLie G 𝔤 b ψ (θ₁ + θ₂) X (e₁ + e₂) := by
  obtain ⟨hfin₁, ω₁, hω₁, hexp₁⟩ := h₁
  obtain ⟨hfin₂, ω₂, hω₂, hexp₂⟩ := h₂
  refine ⟨(hfin₁.union hfin₂).subset (Function.support_add _ _), ω₁ ∩ ω₂, inter_mem hω₁ hω₂,
    fun Y hY hYc hYr Z hZ => ?_⟩
  rw [Pi.add_apply, hexp₁ Y hY.1 hYc hYr Z hZ, hexp₂ Y hY.2 hYc hYr Z hZ,
    ← finsum_add_distrib]
  · exact finsum_congr fun O => by simp [add_mul]
  · exact hfin₁.subset fun O hO h0 => hO (by simp [h0])
  · exact hfin₂.subset fun O hO h0 => hO (by simp [h0])

/-- Quasi-characters on `𝔤(F)` form a vector space: sums. -/
theorem IsLieQuasiCharacter.add {ψ : NontrivialAddChar F} {b : LinearMap.BilinForm F A}
    {θ₁ θ₂ : ↥𝔤 → ℂ} (h₁ : IsLieQuasiCharacter G 𝔤 b ψ θ₁)
    (h₂ : IsLieQuasiCharacter G 𝔤 b ψ θ₂) : IsLieQuasiCharacter G 𝔤 b ψ (θ₁ + θ₂) := by
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hX => ?_⟩
  · simp only [Pi.add_apply, h₁.1 g hg Y Z hY hZ, h₂.1 g hg Y Z hY hZ]
  · obtain ⟨e₁, he₁⟩ := h₁.2 X hX
    obtain ⟨e₂, he₂⟩ := h₂.2 X hX
    exact ⟨_, hasGermExpansionLie_add he₁ he₂⟩

/-- Quasi-characters on `𝔤(F)` form a vector space: scalar multiples. -/
theorem IsLieQuasiCharacter.const_mul {ψ : NontrivialAddChar F} {b : LinearMap.BilinForm F A}
    {θ : ↥𝔤 → ℂ} (h : IsLieQuasiCharacter G 𝔤 b ψ θ) (a : ℂ) :
    IsLieQuasiCharacter G 𝔤 b ψ (fun Z => a * θ Z) := by
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hX => ?_⟩
  · simp only [h.1 g hg Y Z hY hZ]
  · obtain ⟨e, he⟩ := h.2 X hX
    exact ⟨_, hasGermExpansionLie_const_mul he a⟩

/-- Quasi-characters on `𝔤(F)` form a vector space: differences. -/
theorem IsLieQuasiCharacter.sub {ψ : NontrivialAddChar F} {b : LinearMap.BilinForm F A}
    {θ₁ θ₂ : ↥𝔤 → ℂ} (h₁ : IsLieQuasiCharacter G 𝔤 b ψ θ₁)
    (h₂ : IsLieQuasiCharacter G 𝔤 b ψ θ₂) : IsLieQuasiCharacter G 𝔤 b ψ (θ₁ - θ₂) := by
  have : θ₁ - θ₂ = θ₁ + fun Z => (-1 : ℂ) * θ₂ Z := funext fun Z => by simp [sub_eq_add_neg]
  rw [this]
  exact h₁.add (h₂.const_mul _)

/-- `M_c` is additive. -/
theorem lieScale_sub (c : F) (θ₁ θ₂ : ↥𝔤 → ℂ) :
    lieScale c (θ₁ - θ₂) = lieScale c θ₁ - lieScale c θ₂ := by
  funext X; simp [mul_sub]

/-- `M_c` is additive. -/
theorem lieScale_add (c : F) (θ₁ θ₂ : ↥𝔤 → ℂ) :
    lieScale c (θ₁ + θ₂) = lieScale c θ₁ + lieScale c θ₂ := by
  funext X; simp [mul_add]

/-- `(M_c − 1)^k` is additive. -/
theorem iterate_lieScale_sub_sub (c : F) (k : ℕ) (θ₁ θ₂ : ↥𝔤 → ℂ) :
    (fun φ => GSpinGGP.lieScale c φ - φ)^[k] (θ₁ - θ₂) =
      (fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁ -
        (fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, lieScale_sub]
    abel

end General

/-- If `r > 0` and `s^k I(s) → 0` as `s → 0⁺`, then `(r^s − 1)^k I(s) → 0`, since
`(r^s − 1)/s → log r` (used for Thesis (12.1.15)). -/
theorem tendsto_rpow_sub_one_pow_mul_of_tendsto {r : ℝ} (hr : 0 < r) {k : ℕ} {I : ℝ → ℂ}
    (hI : Tendsto (fun s : ℝ => ((s ^ (k : ℝ) : ℝ) : ℂ) * I s) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ => (((r ^ s - 1 : ℝ) : ℂ)) ^ k * I s) (𝓝[>] 0) (𝓝 0) := by
  have hd := (Real.hasStrictDerivAt_const_rpow hr 0).hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add, Real.rpow_zero, smul_eq_mul] at hd
  have hd' : Tendsto (fun s : ℝ => (((s⁻¹ * (r ^ s - 1) : ℝ) : ℂ)) ^ k) (𝓝[>] 0)
      (𝓝 ((((1 * Real.log r : ℝ) : ℂ)) ^ k)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hd).pow k
  have := hd'.mul hI
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [Real.rpow_natCast, ← mul_assoc]
  congr 1
  push_cast
  rw [← mul_pow, mul_comm _ (s : ℂ), ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- `c_{θ₁+θ₂,O}(D) = c_{θ₁,O}(D) + c_{θ₂,O}(D)` for quasi-characters on `𝔤⁰(F)`. -/
theorem germLie0_add (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) {θ₁ θ₂ : ↥d.lieZero → ℂ}
    (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂) {D : d.ambient} (hD : D ∈ d.lieZero)
    (hss : IsSS F D) (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)) :
    d.germLie0 ψ (θ₁ + θ₂) D O = d.germLie0 ψ θ₁ D O + d.germLie0 ψ θ₂ D O := by
  by_cases hO : O ∈ NilReg _ _
  · obtain ⟨e₁, he₁⟩ := h₁.2 ⟨D, hD⟩ hss
    obtain ⟨e₂, he₂⟩ := h₂.2 ⟨D, hD⟩ hss
    rw [d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hss he₁ hO,
      d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hss he₂ hO,
      d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hss (hasGermExpansionLie_add he₁ he₂) hO]
    rfl
  · simp [d.germLie0_of_not_mem_nilReg ψ hO]

/-- `c_{aθ,O}(D) = a c_{θ,O}(D)` for a quasi-character on `𝔤⁰(F)`. -/
theorem germLie0_const_mul (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) {θ : ↥d.lieZero → ℂ}
    (h : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (a : ℂ) {D : d.ambient}
    (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)) :
    d.germLie0 ψ (fun Z => a * θ Z) D O = a * d.germLie0 ψ θ D O := by
  by_cases hO : O ∈ NilReg _ _
  · obtain ⟨e, he⟩ := h.2 ⟨D, hD⟩ hss
    rw [d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hss he hO,
      d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hss (hasGermExpansionLie_const_mul he a) hO]
  · simp [d.germLie0_of_not_mem_nilReg ψ hO]

theorem HasCompactSupportModConjLie.add {θ₁ θ₂ : ↥d.lieZero → ℂ}
    (h₁ : d.HasCompactSupportModConjLie θ₁) (h₂ : d.HasCompactSupportModConjLie θ₂) :
    d.HasCompactSupportModConjLie (θ₁ + θ₂) := by
  obtain ⟨C₁, hC₁, hs₁⟩ := h₁
  obtain ⟨C₂, hC₂, hs₂⟩ := h₂
  refine ⟨C₁ ∪ C₂, hC₁.union hC₂, fun X hX h0 => ?_⟩
  by_cases h : θ₁ X = 0
  · have h2 : θ₂ X ≠ 0 := by simpa [h] using h0
    obtain ⟨g, Y, hY, rfl⟩ := hs₂ X hX h2
    exact ⟨g, Y, Or.inr hY, rfl⟩
  · obtain ⟨g, Y, hY, rfl⟩ := hs₁ X hX h
    exact ⟨g, Y, Or.inl hY, rfl⟩

theorem HasCompactSupportModConjLie.const_mul {θ : ↥d.lieZero → ℂ}
    (h : d.HasCompactSupportModConjLie θ) (a : ℂ) :
    d.HasCompactSupportModConjLie (fun Z => a * θ Z) := by
  obtain ⟨C, hC, hs⟩ := h
  exact ⟨C, hC, fun X hX h0 => hs X hX (right_ne_zero_of_mul h0)⟩

theorem HasCompactSupportModConjLie.sub {θ₁ θ₂ : ↥d.lieZero → ℂ}
    (h₁ : d.HasCompactSupportModConjLie θ₁) (h₂ : d.HasCompactSupportModConjLie θ₂) :
    d.HasCompactSupportModConjLie (θ₁ - θ₂) := by
  have : θ₁ - θ₂ = θ₁ + fun Z => (-1 : ℂ) * θ₂ Z := funext fun Z => by simp [sub_eq_add_neg]
  rw [this]
  exact h₁.add d (h₂.const_mul d _)

/-- The integrand of `m^Lie_{geom,s}` is additive in `θ`. -/
theorem gammaIntegrandLie_add (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂) (T : d.GammaTorus) (s : ℝ)
    (X : CliffordAlgebra d.QW) :
    d.gammaIntegrandLie ψ (θ₁ + θ₂) T.1 s X =
      d.gammaIntegrandLie ψ θ₁ T.1 s X + d.gammaIntegrandLie ψ θ₂ T.1 s X := by
  unfold gammaIntegrandLie
  split_ifs with h
  · rw [d.germLie0_add ψ hW hV h₁ h₂ (d.diagLie_mem_lieZero h.1.1)
      (d.isSS_diagLie (d.isSS_of_isGammaEltLie T h))]
    ring
  · simp

/-- The integrand of `m^Lie_{geom,s}` is homogeneous in `θ`. -/
theorem gammaIntegrandLie_const_mul (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ : ↥d.lieZero → ℂ} (h : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (a : ℂ)
    (T : d.GammaTorus) (s : ℝ) (X : CliffordAlgebra d.QW) :
    d.gammaIntegrandLie ψ (fun Z => a * θ Z) T.1 s X = a * d.gammaIntegrandLie ψ θ T.1 s X := by
  unfold gammaIntegrandLie
  split_ifs with h'
  · rw [d.germLie0_const_mul ψ hW hV h a (d.diagLie_mem_lieZero h'.1.1)
      (d.isSS_diagLie (d.isSS_of_isGammaEltLie T h'))]
    ring
  · simp

theorem integrable_gammaIntegrandLie_of_gammaTorus (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (hc : d.HasCompactSupportModConjLie θ)
    (T : d.GammaTorus) {s : ℝ} (hs : 0 < s) :
    Integrable (fun X : ↥(d.lieTorus T.1) => d.gammaIntegrandLie ψ θ T.1 s X)
      (d.measLieTorus T.1) := by
  obtain ⟨T, x, hx, rfl⟩ := T
  exact d.integrable_gammaIntegrandLie ψ hW hV hθ hc hx hs

/-- `∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}` is additive on quasi-characters with support compact
modulo conjugation, `s > 0` (`integrable_gammaIntegrandLie`). -/
theorem torusIntegralLie_add (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    (T : d.GammaTorus) {s : ℝ} (hs : 0 < s) :
    d.torusIntegralLie ψ (θ₁ + θ₂) T.1 s =
      d.torusIntegralLie ψ θ₁ T.1 s + d.torusIntegralLie ψ θ₂ T.1 s := by
  unfold torusIntegralLie
  simp_rw [d.gammaIntegrandLie_add ψ hW hV h₁ h₂ T s]
  exact integral_add (d.integrable_gammaIntegrandLie_of_gammaTorus ψ hW hV h₁ hc₁ T hs)
    (d.integrable_gammaIntegrandLie_of_gammaTorus ψ hW hV h₂ hc₂ T hs)

theorem torusIntegralLie_const_mul (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ : ↥d.lieZero → ℂ} (h : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (a : ℂ)
    (T : d.GammaTorus) (s : ℝ) :
    d.torusIntegralLie ψ (fun Z => a * θ Z) T.1 s = a * d.torusIntegralLie ψ θ T.1 s := by
  unfold torusIntegralLie
  simp_rw [d.gammaIntegrandLie_const_mul ψ hW hV h a T s]
  exact integral_const_mul a _

theorem torusIntegralLie_sub (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    (T : d.GammaTorus) {s : ℝ} (hs : 0 < s) :
    d.torusIntegralLie ψ (θ₁ - θ₂) T.1 s =
      d.torusIntegralLie ψ θ₁ T.1 s - d.torusIntegralLie ψ θ₂ T.1 s := by
  have : θ₁ - θ₂ = θ₁ + fun Z => (-1 : ℂ) * θ₂ Z := funext fun Z => by simp [sub_eq_add_neg]
  rw [this, d.torusIntegralLie_add ψ hW hV h₁ (h₂.const_mul _) hc₁ (hc₂.const_mul d _) T hs,
    d.torusIntegralLie_const_mul ψ hW hV h₂ _ T s]
  ring

/-- `(M_c − 1)^k θ` is a quasi-character with support compact modulo conjugation if `θ` is,
`c ∈ F^×`. -/
theorem isLieQuasiCharacter_iterate_lieScale_sub {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (hc : d.HasCompactSupportModConjLie θ)
    {c : F} (hc0 : c ≠ 0) (k : ℕ) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ
        ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ) ∧
      d.HasCompactSupportModConjLie ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ) := by
  induction k with
  | zero => exact ⟨hθ, hc⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(d.isLieQuasiCharacter_lieScale ψ ih.1 hc0).sub ih.1,
      (ih.2.lieScale d hc0).sub d ih.2⟩

/-- **The finite difference on one torus** (proof of Thesis (12.1.15); BP (11.2.19), p. 245):
`∫_{𝔱⁰} D^{1/2} c_{(M_{t²} − 1)^k θ, O_X} Δ^{s−1/2} = (|t²|^{2s dim 𝔱⁰} − 1)^k
∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}` for `θ` a quasi-character with support compact modulo
conjugation and `s > 0` (`torusIntegralLie_lieScale_sq_eq`, `torusIntegralLie_sub`). -/
theorem torusIntegralLie_iterate_lieScale_sub (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (T : d.GammaTorus) {t : F} (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (hc : d.HasCompactSupportModConjLie θ)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    d.torusIntegralLie ψ ((fun φ => GSpinGGP.lieScale (t ^ 2) φ - φ)^[k] θ) T.1 s =
      ((absF (t ^ 2) ^ (2 * s * (Module.finrank F ↥(d.lieTorus T.1) : ℝ)) - 1 : ℝ) : ℂ) ^ k *
        d.torusIntegralLie ψ θ T.1 s := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := d.isLieQuasiCharacter_iterate_lieScale_sub ψ hθ hc (pow_ne_zero 2 ht) k
    rw [Function.iterate_succ_apply', d.torusIntegralLie_sub ψ hW hV
      (d.isLieQuasiCharacter_lieScale ψ h1 (pow_ne_zero 2 ht)) h1
      (h2.lieScale d (pow_ne_zero 2 ht)) h2 T hs,
      d.torusIntegralLie_lieScale_sq_eq ψ hW hV T ht h1 s, ih]
    push_cast
    ring

/-- **Thesis (12.1.15)** (BP (11.2.19), p. 245): for `θ` a quasi-character on `𝔤⁰(F)` with
support compact modulo conjugation, `t ∈ F^×` and `k > dim W`,
`lim_{s→0⁺} m^Lie_{geom,s}((M_{t²} − 1)^k θ) = 0` (`torusIntegralLie_iterate_lieScale_sub`, and
`(|t²|^{2s dim 𝔱⁰} − 1)^k = O(s^k)` against `tendsto_rpow_mul_torusIntegralLie`). -/
theorem tendsto_mGeomLieS_iterate_lieScale_sub (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {t : F} (ht : t ≠ 0) {k : ℕ} (hk : d.m < k) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (hc : d.HasCompactSupportModConjLie θ) :
    Tendsto (fun s => d.mGeomLieS ψ ((fun φ => GSpinGGP.lieScale (t ^ 2) φ - φ)^[k] θ) s)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  have : Finite (GammaClass d) := finite_gammaClass d
  have := Fintype.ofFinite (GammaClass d)
  have hterm : ∀ c : GammaClass d, Tendsto (fun s : ℝ => ((weylCard d c : ℂ))⁻¹ *
      d.torusIntegralLie ψ ((fun φ => GSpinGGP.lieScale (t ^ 2) φ - φ)^[k] θ) (Quot.out c).1 s)
      (𝓝[>] 0) (𝓝 0) := by
    intro c
    obtain ⟨x, hx, hxT⟩ := (Quot.out c).2
    have hr : 0 < absF (t ^ 2) ^ (2 * (Module.finrank F ↥(d.lieTorus (Quot.out c).1) : ℝ)) :=
      Real.rpow_pos_of_pos (absF_pos (pow_ne_zero 2 ht)) _
    have hI := d.tendsto_rpow_mul_torusIntegralLie ψ hW hV (e := (k : ℝ)) (by exact_mod_cast hk)
      hx hθ hc
    rw [hxT] at hI
    have := (tendsto_rpow_sub_one_pow_mul_of_tendsto hr hI).const_mul ((weylCard d c : ℂ))⁻¹
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [d.torusIntegralLie_iterate_lieScale_sub ψ hW hV _ ht hθ hc k hs,
      ← Real.rpow_mul (absF_nonneg _)]
    congr 5
    ring_nf
  have hsum := tendsto_finsetSum (Finset.univ : Finset (GammaClass d)) fun c _ => hterm c
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun s => ?_
  rw [mGeomLieS, tsum_fintype]

/-- `m^Lie_{geom,s}` is additive on quasi-characters with support compact modulo conjugation,
`s > 0`: differences. -/
theorem mGeomLieS_sub (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    {s : ℝ} (hs : 0 < s) :
    d.mGeomLieS ψ (θ₁ - θ₂) s = d.mGeomLieS ψ θ₁ s - d.mGeomLieS ψ θ₂ s := by
  have : Finite (GammaClass d) := finite_gammaClass d
  have := Fintype.ofFinite (GammaClass d)
  simp only [mGeomLieS, tsum_fintype, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_congr rfl fun c _ => by
    rw [d.torusIntegralLie_sub ψ hW hV h₁ h₂ hc₁ hc₂ (Quot.out c) hs]

/-- If `m^Lie_{geom,s}(θ₁)` and `m^Lie_{geom,s}(θ₂)` have limits as `s → 0⁺`, so does
`m^Lie_{geom,s}(θ₁ − θ₂)` (`mGeomLieS_sub`). -/
theorem exists_tendsto_mGeomLieS_sub (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    (hL₁ : ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ₁) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hL₂ : ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ₂) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∃ L : ℂ, Tendsto (d.mGeomLieS ψ (θ₁ - θ₂)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨L₁, hL₁⟩ := hL₁
  obtain ⟨L₂, hL₂⟩ := hL₂
  refine ⟨L₁ - L₂, (hL₁.sub hL₂).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (d.mGeomLieS_sub ψ hW hV h₁ h₂ hc₁ hc₂ hs).symm

/-- **Thesis (12.1.14)** (BP (11.2.18), p. 244), granted the case of quasi-characters supported
in a small neighbourhood (Thesis (12.1.12)–(12.1.13), BP (11.2.16)–(11.2.17)): let `ω` be a
`G(F)`-invariant neighbourhood of `0` in `𝔤⁰(F)` such that `lim_{s→0⁺} m^Lie_{geom,s}(θ')` exists
for every quasi-character `θ'` vanishing on the regular elements off `ω` and near `0` (`hsmall`).
Then the limit exists for every quasi-character `θ` with support compact modulo conjugation that
vanishes near `0`.  Here quasi-characters are taken for every nontrivial character `ψ'`
of `F` (as on the group, `QC`), the functional being that for `ψ`.  Since `hsmall` only asks
for vanishing on the regular elements off `ω`, it is meant to be applied with `ω` closed (hence
open and closed), so that such `θ'` are supported in `ω`.

For `t ∈ F^×` small, `M_{t^{2i}}θ`, `i ≥ 1`, satisfies the hypotheses of `hsmall`; writing
`(M_{t²} − 1)^{j+1}θ = (M_{t²} − 1)^j M_{t²}θ − (M_{t²} − 1)^j θ`, the limit for
`(M_{t²} − 1)^j θ` follows from that for `(M_{t²} − 1)^{j+1}θ`, down from `j = dim W + 1`
(`tendsto_mGeomLieS_iterate_lieScale_sub`). -/
theorem exists_tendsto_mGeomLieS_of_eqOn_zero_nhds (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {ω : Set ↥d.lieZero} (hω0 : ω ∈ 𝓝 (0 : ↥d.lieZero))
    (hωinv : ∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω)
    (hsmall : ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        d.HasCompactSupportModConjLie θ' →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        (∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L))
    {θ : ↥d.lieZero → ℂ}
    (hθ : ∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ)
    (hc : d.HasCompactSupportModConjLie θ)
    (h0 : ∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ X = 0) :
    ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have : IsTopologicalAddGroup ↥d.lieZero := isTopologicalAddGroup_lieSubalgebra d.lieZero
  have : IsModuleTopology F ↥d.lieZero := isModuleTopology_lieSubalgebra d.lieZero
  have : ContinuousSMul F ↥d.lieZero := IsModuleTopology.toContinuousSMul F _
  obtain ⟨C, hC, hsupp⟩ := hc
  obtain ⟨U, hU, hU0⟩ := h0
  -- `c • C ⊆ ω` for `c` small
  have hev : ∀ᶠ c : F in 𝓝 0, Set.MapsTo (c • ·) C ω :=
    ((hC.isVonNBounded F) hω0).eventually_nhds_zero (mem_of_mem_nhds hω0)
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨t, ht0, htε⟩ := NormedField.exists_norm_lt F (lt_min hε one_pos)
  have ht : t ≠ 0 := norm_pos_iff.mp ht0
  set c : F := t ^ 2 with hcdef
  have hc0 : c ≠ 0 := pow_ne_zero 2 ht
  -- `φ i = M_{c^i} θ`, `i ≥ 1`, satisfies the hypotheses of `hsmall`
  have hφ : ∀ i : ℕ, 1 ≤ i →
      (∀ ψ' : NontrivialAddChar F,
        IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' (GSpinGGP.lieScale (c ^ i) θ)) ∧
      d.HasCompactSupportModConjLie (GSpinGGP.lieScale (c ^ i) θ) ∧
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ (GSpinGGP.lieScale (c ^ i) θ)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    intro i hi
    have hci : c ^ i ≠ 0 := pow_ne_zero i hc0
    have hq := fun ψ' => d.isLieQuasiCharacter_lieScale ψ' (hθ ψ') hci
    have hcs := HasCompactSupportModConjLie.lieScale d ⟨C, hC, hsupp⟩ hci
    refine ⟨hq, hcs, hsmall _ hq hcs (fun X hX hXr => ?_) ?_⟩
    · by_contra hne
      have hne' : θ ((c ^ i)⁻¹ • X) ≠ 0 := by
        rw [lieScale_apply] at hne
        exact right_ne_zero_of_mul hne
      have hXr' : IsRegularSS d.lieZero (((c ^ i)⁻¹ • X : ↥d.lieZero) : d.ambient) :=
        (isRegularSS_smul_iff (inv_ne_zero hci) _).mpr hXr
      obtain ⟨g, Y, hY, hXY⟩ := hsupp _ hXr' hne'
      have hnorm : ‖c ^ i‖ < ε := by
        rw [norm_pow, hcdef, norm_pow, ← pow_mul]
        calc ‖t‖ ^ (2 * i) ≤ ‖t‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg _) (htε.trans_le (min_le_right _ _)).le
                (by omega)
          _ < ε := by rw [pow_one]; exact htε.trans_le (min_le_left _ _)
      have hYω : c ^ i • Y ∈ ω := hεC (by simpa using hnorm) hY
      have hXeq : X = d.adLie0 g (c ^ i • Y) := by
        apply Subtype.ext
        have := congrArg (fun Z : ↥d.lieZero => c ^ i • (Z : d.ambient)) hXY
        simp only [SetLike.val_smul, smul_smul, mul_inv_cancel₀ hci, one_smul, coe_adLie0] at this
        rw [this, coe_adLie0, SetLike.val_smul, mul_smul_comm, smul_mul_assoc]
      exact hX (hXeq ▸ hωinv g _ hYω)
    · refine ⟨(fun X : ↥d.lieZero => (c ^ i)⁻¹ • X) ⁻¹' U, ?_, fun X hX hXr => ?_⟩
      · have hcont : Continuous fun X : ↥d.lieZero => (c ^ i)⁻¹ • X := continuous_const_smul _
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
      · rw [lieScale_apply, hU0 _ hX ((isRegularSS_smul_iff (inv_ne_zero hci) _).mpr hXr),
          mul_zero]
  set f := fun φ : ↥d.lieZero → ℂ => GSpinGGP.lieScale c φ - φ with hf
  have hiter := fun (φ : ↥d.lieZero → ℂ) hφq hφc k =>
    d.isLieQuasiCharacter_iterate_lieScale_sub ψ (θ := φ) hφq hφc hc0 k
  -- `(M_c − 1)^k M_{c^i} θ` has a limit, `i ≥ 1`
  have hR : ∀ k i : ℕ, 1 ≤ i →
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ (f^[k] (GSpinGGP.lieScale (c ^ i) θ))) (𝓝[>] (0 : ℝ))
        (𝓝 L) := by
    intro k
    induction k with
    | zero => exact fun i hi => (hφ i hi).2.2
    | succ k ih =>
      intro i hi
      have heq : f^[k + 1] (GSpinGGP.lieScale (c ^ i) θ) =
          f^[k] (GSpinGGP.lieScale (c ^ (i + 1)) θ) - f^[k] (GSpinGGP.lieScale (c ^ i) θ) := by
        rw [Function.iterate_succ_apply, hf, iterate_lieScale_sub_sub, lieScale_lieScale,
          ← pow_succ']
      rw [heq]
      obtain ⟨q1, c1, -⟩ := hφ (i + 1) (by omega)
      obtain ⟨q2, c2, -⟩ := hφ i hi
      exact d.exists_tendsto_mGeomLieS_sub ψ hW hV (hiter _ (q1 ψ) c1 k).1 (hiter _ (q2 ψ) c2 k).1
        (hiter _ (q1 ψ) c1 k).2 (hiter _ (q2 ψ) c2 k).2 (ih (i + 1) (by omega)) (ih i hi)
  -- `(M_c − 1)^j θ` has a limit for `j = dim W + 1 - n`, by induction on `n`
  have hQ : ∀ n : ℕ, n ≤ d.m + 1 →
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ (f^[d.m + 1 - n] θ)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, d.tendsto_mGeomLieS_iterate_lieScale_sub ψ hW hV ht
        (by omega) (hθ ψ) ⟨C, hC, hsupp⟩⟩
    | succ n ih =>
      intro hn
      set j := d.m + 1 - (n + 1)
      have hj : d.m + 1 - n = j + 1 := by omega
      have heq : f^[j] θ = f^[j] (GSpinGGP.lieScale (c ^ 1) θ) - f^[j + 1] θ := by
        rw [Function.iterate_succ_apply, hf, iterate_lieScale_sub_sub, pow_one]
        abel
      rw [heq]
      obtain ⟨q1, c1, -⟩ := hφ 1 le_rfl
      have h2 := hiter θ (hθ ψ) ⟨C, hC, hsupp⟩ (j + 1)
      refine d.exists_tendsto_mGeomLieS_sub ψ hW hV (hiter _ (q1 ψ) c1 j).1 h2.1
        (hiter _ (q1 ψ) c1 j).2
        h2.2 (hR j 1 le_rfl) ?_
      rw [← hj]
      exact ih (by omega)
  simpa using hQ (d.m + 1) le_rfl

/-- `m^Lie_{geom,s}` is additive on quasi-characters with support compact modulo conjugation,
`s > 0`. -/
theorem mGeomLieS_add (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ₁ θ₂ : ↥d.lieZero → ℂ} (h₁ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₁)
    (h₂ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ₂)
    (hc₁ : d.HasCompactSupportModConjLie θ₁) (hc₂ : d.HasCompactSupportModConjLie θ₂)
    {s : ℝ} (hs : 0 < s) :
    d.mGeomLieS ψ (θ₁ + θ₂) s = d.mGeomLieS ψ θ₁ s + d.mGeomLieS ψ θ₂ s := by
  have : Finite (GammaClass d) := finite_gammaClass d
  have := Fintype.ofFinite (GammaClass d)
  simp only [mGeomLieS, tsum_fintype, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun c _ => by
    rw [d.torusIntegralLie_add ψ hW hV h₁ h₂ hc₁ hc₂ (Quot.out c) hs]

/-- `m^Lie_{geom,s}(θ)` depends only on `θ|_{𝔤⁰_reg(F)}` (`gammaIntegrandLie_congr_regularSet`). -/
theorem mGeomLieS_congr_regularSet {θ θ' : ↥d.lieZero → ℂ}
    (he : ∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) → θ X = θ' X) (s : ℝ) :
    d.mGeomLieS ψ θ s = d.mGeomLieS ψ θ' s := by
  unfold mGeomLieS torusIntegralLie
  refine tsum_congr fun c => ?_
  congr 2
  funext X
  exact d.gammaIntegrandLie_congr_regularSet ψ he _ s X fun hX =>
    d.isSS_diagLie (d.isSS_of_isGammaEltLie (Quot.out c) hX)

/-- **Thesis (12.1.17)** (BP (11.2.21), p. 245), granted Thesis (12.1.14) (`hvan`, see
`exists_tendsto_mGeomLieS_of_eqOn_zero_nhds`) and BP Prop 4.6.1(i), p. 97–98 (`hdecomp`, stated for
`G(F)` acting on `𝔤⁰(F)`; quasi-characters are compared on `𝔤⁰_reg(F)`, and `0 ∉ Supp(θ₂)` is
vanishing on the regular elements of a neighbourhood of `0`): if `θ` is a quasi-character on
`𝔤⁰(F)` with support compact modulo conjugation and `c_{θ,O}(0) = 0` for every
`O ∈ Nil_reg(𝔤⁰)`, then `lim_{s→0⁺} m^Lie_{geom,s}(θ)` exists.  As in
`exists_tendsto_mGeomLieS_of_eqOn_zero_nhds`, quasi-characters are taken for every nontrivial
character `ψ'` of `F`; germs and the functional are those for `ψ`.  In particular `hdecomp` asks
that `θ₁`, `θ₂` be quasi-characters for every `ψ'`; BP's statement gives this because the notion
of quasi-character does not depend on the choice of `ψ`.

With `λ = t²`, `|t| < 1`, and `k = dim W + 1`: `θ = (M_{t²} − 1)^k θ₁ + θ₂` on `𝔤⁰_reg(F)`; the
first term contributes `0` in the limit (`tendsto_mGeomLieS_iterate_lieScale_sub`), the second
has a limit by `hvan`. -/
theorem exists_tendsto_mGeomLieS_of_germLie0_eq_zero (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV)
    (hdecomp : ∀ c : F, c ≠ 0 → absF c ≠ 1 → ∀ k : ℕ, 1 ≤ k → ∀ θ' : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
      d.HasCompactSupportModConjLie θ' →
      (∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
        d.germLie0 ψ θ' 0 O = 0) →
      ∃ θ₁ θ₂ : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₁) ∧
        d.HasCompactSupportModConjLie θ₁ ∧
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₂) ∧
        d.HasCompactSupportModConjLie θ₂ ∧
        (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
          θ' X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
        ∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ₂ X = 0)
    (hvan : ∀ θ' : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
      d.HasCompactSupportModConjLie θ' →
      (∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
      ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ') (𝓝[>] (0 : ℝ)) (𝓝 L))
    {θ : ↥d.lieZero → ℂ}
    (hθ : ∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ)
    (hc : d.HasCompactSupportModConjLie θ)
    (h0 : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
      d.germLie0 ψ θ 0 O = 0) :
    ∃ L : ℂ, Tendsto (d.mGeomLieS ψ θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨t, ht0, ht1⟩ := NormedField.exists_norm_lt F one_pos
  have ht : t ≠ 0 := norm_pos_iff.mp ht0
  have habs : absF (t ^ 2) ≠ 1 := (absF_lt_one_of_norm_lt_one (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht1 two_ne_zero)).ne
  obtain ⟨θ₁, θ₂, q1, c1, q2, c2, heq, U, hU, hU0⟩ :=
    hdecomp (t ^ 2) (pow_ne_zero 2 ht) habs (d.m + 1) (by omega) θ hθ hc h0
  have hit := d.isLieQuasiCharacter_iterate_lieScale_sub ψ (q1 ψ) c1 (pow_ne_zero 2 ht) (d.m + 1)
  obtain ⟨L₂, hL₂⟩ := hvan θ₂ q2 c2 ⟨U, hU, hU0⟩
  refine ⟨0 + L₂, ((d.tendsto_mGeomLieS_iterate_lieScale_sub ψ hW hV ht (k := d.m + 1)
    (by omega) (q1 ψ) c1).add hL₂).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [← d.mGeomLieS_add ψ hW hV hit.1 (q2 ψ) hit.2 c2 hs]
  exact d.mGeomLieS_congr_regularSet ψ (fun X hX => (heq X hX).symm) s

end GGPData

end GSpinGGP
