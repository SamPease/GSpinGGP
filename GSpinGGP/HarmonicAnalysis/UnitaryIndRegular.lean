/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CompactApprox
import GSpinGGP.Foundations.RegularSubgroup
import GSpinGGP.HarmonicAnalysis.SmoothInd
import GSpinGGP.HarmonicAnalysis.UnitaryInd

/-!
# Induction preserves weak containment in the regular representation

Let `G = P K` be an Iwasawa decomposition of a unimodular group and `σ` a unitary representation of
`P` weakly contained in `λ_P`.  Then the normalized induced representation `Ind_P^G(σ)` is weakly
contained in `λ_G` (`weaklyContainedIn_unitaryInd`).  `G` is any second countable locally compact
Hausdorff group, so the real and the `p`-adic cases are covered alike.

## Method

* `compactInd F` is the induced function `x ↦ ∫_P δ_P(p)^{1/2} σ(p)⁻¹ F(p x) dp` of
  `F ∈ C_c(G, H_σ)`.  Pairing it with an induced function `f` gives `∫_G ⟨f(x), F(x)⟩ dx` up to a
  constant.
* For `F = ψ v` with `ψ ∈ C_c(G)` and `v ∈ H_σ`, the diagonal coefficient of `compactInd F` is an
  integral over `P` of `⟨σ(p) v, v⟩`, to which `IsCoeffLimit.integral_subgroup` applies.
* The functions `compactInd (ψ v)` span a dense subspace, and weak containment can be tested on such
  a set of vectors (`weaklyContainedIn_of_dense_span`).
* Testing `compactInd (φ • w)` at `1` for a real bump `φ` shows that `unitaryInd I σ` is nontrivial
  whenever `σ` is (`nontrivial_unitaryInd`), and gives the converse of
  `unitaryInd_rho_eq_smul_of_mem_center` (`rho_eq_smul_of_unitaryInd_rho_eq_smul_of_mem_center`,
  `unitaryInd_rho_eq_smul_iff_of_mem_center`).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped CompactlySupported InnerProductSpace NNReal ENNReal Pointwise

namespace GSpinGGP

universe u

namespace UnitaryInd

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P)

/-! ## 1. Induced functions of compactly supported functions -/

/-- The integrand `δ_P(p)^{1/2} σ(p)⁻¹ F(p x)` of `compactInd`. -/
private def compactIndAux (F : G → σ.H) (x : G) (p : ↥I.P) : σ.H :=
  ((Real.sqrt (I.delta p) : ℝ) : ℂ) • σ.ρ p⁻¹ (F ((p : G) * x))

/-- The induced function `x ↦ ∫_P δ_P(p)^{1/2} σ(p)⁻¹ F(p x) dp` of `F ∈ C_c(G, H_σ)`. -/
private def compactInd (F : G → σ.H) (x : G) : σ.H :=
  ∫ p : ↥I.P, compactIndAux I σ F x p ∂Measure.haar

variable {I σ} {F : G → σ.H}

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_compactIndAux (hF : Continuous F) :
    Continuous fun y : G × ↥I.P => compactIndAux I σ F y.1 y.2 :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (I.continuous_delta.comp continuous_snd))).smul
    (σ.continuous_rho_comp continuous_snd.inv
      (hF.comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)))

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_compactIndAux_right (hF : Continuous F) (x : G) :
    Continuous (compactIndAux I σ F x) := by
  have h := (continuous_compactIndAux (I := I) (σ := σ) hF).comp (Continuous.prodMk_right x)
  exact h

/-- The `p ∈ P` with `p x ∈ S` for some `x ∈ C`. -/
private def suppSet (I : IwasawaDecomp G) (S C : Set G) : Set ↥I.P := Subtype.val ⁻¹' (S * C⁻¹)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem isCompact_suppSet {S C : Set G} (hS : IsCompact S) (hC : IsCompact C) :
    IsCompact (suppSet I S C) :=
  I.isClosed_P.isClosedEmbedding_subtypeVal.isCompact_preimage (hS.mul hC.inv)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem compactIndAux_eq_zero {S C : Set G} (hFS : ∀ x ∉ S, F x = 0) {x : G} (hx : x ∈ C)
    {p : ↥I.P} (hp : p ∉ suppSet I S C) : compactIndAux I σ F x p = 0 := by
  have : F ((p : G) * x) = 0 := hFS _ fun h => hp ⟨_, h, _, Set.inv_mem_inv.2 hx, by simp⟩
  rw [compactIndAux, this, map_zero, smul_zero]

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem hasCompactSupport_compactIndAux (hFs : HasCompactSupport F) (x : G) :
    HasCompactSupport (compactIndAux I σ F x) :=
  HasCompactSupport.intro (isCompact_suppSet hFs.isCompact (isCompact_singleton (x := x)))
    fun _ hp => compactIndAux_eq_zero (S := tsupport F)
      (fun _ h => image_eq_zero_of_notMem_tsupport h) rfl hp

omit [T2Space G] [SecondCountableTopology G] in
private theorem integrable_compactIndAux (hF : Continuous F) (hFs : HasCompactSupport F) (x : G) :
    Integrable (compactIndAux I σ F x) Measure.haar :=
  (continuous_compactIndAux_right hF x).integrable_of_hasCompactSupport
    (hasCompactSupport_compactIndAux hFs x)

omit [T2Space G] [SecondCountableTopology G] in
private theorem integral_smul_apply_mul_right {φ : ↥I.P → σ.H} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) (a : ℂ) (A : σ.H →L[ℂ] σ.H) (q : ↥I.P) :
    ∫ p, a • A (φ (p * q)) ∂Measure.haar = (a * (I.delta q : ℂ)) • A (∫ p, φ p ∂Measure.haar) := by
  have hi : Integrable (fun p => φ (p * q)) (Measure.haar : Measure ↥I.P) :=
    (hφ.comp (continuous_mul_const q)).integrable_of_hasCompactSupport
      (hφs.comp_homeomorph (Homeomorph.mulRight q))
  rw [integral_smul, ContinuousLinearMap.integral_comp_comm A hi,
    TauCeti.integral_mul_right_eq_modularCharacter_smul hφ hφs, mul_smul]
  congr 1
  rw [Complex.coe_smul]
  exact A.map_smul_of_tower (Measure.modularCharacter q) _

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem compactIndAux_mul_left (q p : ↥I.P) (x : G) :
    compactIndAux I σ F ((q : G) * x) p =
      ((Real.sqrt (I.delta q) : ℝ) : ℂ)⁻¹ • σ.ρ q (compactIndAux I σ F x (p * q)) := by
  have h2 : σ.ρ q (σ.ρ (p * q)⁻¹ (F ((p : G) * ((q : G) * x)))) =
      σ.ρ p⁻¹ (F ((p : G) * ((q : G) * x))) := by
    change (σ.ρ q * σ.ρ (p * q)⁻¹) _ = _
    rw [← map_mul, mul_inv_rev, mul_inv_cancel_left]
  have h3 : ((Real.sqrt (I.delta q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (I.delta_pos q)).ne'
  rw [compactIndAux, compactIndAux, map_smul, Subgroup.coe_mul, mul_assoc, h2, smul_smul,
    I.delta_mul, Real.sqrt_mul (I.delta_pos p).le, Complex.ofReal_mul, mul_comm (_ : ℂ),
    mul_assoc, mul_inv_cancel₀ h3, mul_one]

omit [T2Space G] [SecondCountableTopology G] in
/-- `compactInd F` is equivariant: translate the variable of integration on the right. -/
private theorem compactInd_mul_left (hF : Continuous F) (hFs : HasCompactSupport F) (q : ↥I.P)
    (x : G) : compactInd I σ F ((q : G) * x) =
      ((Real.sqrt (I.delta q) : ℝ) : ℂ) • σ.ρ q (compactInd I σ F x) := by
  have hc := continuous_compactIndAux_right (I := I) hF x
  have hd : ((Real.sqrt (I.delta q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (I.delta_pos q)).ne'
  have h3 : compactInd I σ F ((q : G) * x) = ∫ p : ↥I.P, ((Real.sqrt (I.delta q) : ℝ) : ℂ)⁻¹ •
      σ.ρ q (compactIndAux I σ F x (p * q)) ∂Measure.haar :=
    integral_congr_ae (.of_forall fun p => compactIndAux_mul_left q p x)
  rw [h3, integral_smul_apply_mul_right hc (hasCompactSupport_compactIndAux hFs x), ← compactInd]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ hd, ← Complex.ofReal_mul, Real.mul_self_sqrt (I.delta_pos q).le]

omit [T2Space G] [SecondCountableTopology G] in
private theorem compactInd_mem (hF : Continuous F) (hFs : HasCompactSupport F) :
    compactInd I σ F ∈ contSpace I σ := by
  refine ⟨compactInd_mul_left hF hFs, ?_⟩
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨C, hC, hx₀⟩ := exists_compact_mem_nhds x₀
  exact (continuousOn_integral_of_compact_support (f := compactIndAux I σ F)
    (isCompact_suppSet hFs.isCompact hC) (continuous_compactIndAux hF).continuousOn
    fun x p hx hp => compactIndAux_eq_zero (fun _ h => image_eq_zero_of_notMem_tsupport h) hx hp
    ).continuousAt hx₀

/-- `compactInd F` as an element of the pre-Hilbert space of `Ind_P^G(σ)`. -/
private def compactIndPre (F : G → σ.H) (hF : Continuous F) (hFs : HasCompactSupport F) : Pre I σ :=
  mkPre I σ (compactInd I σ F) (compactInd_mem hF hFs)

variable (I σ) in
omit [SecondCountableTopology G] in
/-- On functions supported in a compact set `S`, `F ↦ compactInd F` is bounded for the uniform
norm. -/
private theorem exists_norm_compactIndPre_le {S : Set G} (hS : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : G → σ.H) (hF : Continuous F) (hFs : HasCompactSupport F) (r : ℝ),
      0 ≤ r → (∀ x ∉ S, F x = 0) → (∀ x, ‖F x‖ ≤ r) → ‖compactIndPre F hF hFs‖ ≤ B * r := by
  have hT := isCompact_suppSet (I := I) hS I.isCompact_K
  obtain ⟨A, hA⟩ := hT.exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp I.continuous_delta).continuousOn
  set m : ℝ := (Measure.haar : Measure ↥I.P).real (suppSet I S I.K)
  set M : ℝ := Real.sqrt ((Measure.haar : Measure ↥I.K).real Set.univ)
  have hm : 0 ≤ m := measureReal_nonneg
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨|A| * m * M + 1, by positivity, fun F hF hFs r hr hFS hFr => ?_⟩
  refine (norm_le_of_forall_mem_K I σ (δ := |A| * r * m) (by positivity) fun k => ?_).trans
    (by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg A) hm) hM])
  change ‖∫ p, compactIndAux I σ F k p ∂Measure.haar‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun p hp => compactIndAux_eq_zero hFS k.2 hp]
  refine norm_setIntegral_le_of_norm_le_const hT.measure_lt_top fun p hp => ?_
  rw [compactIndAux, norm_smul, Complex.norm_real, show ‖σ.ρ p⁻¹ (F ((p : G) * k))‖ = _ from
    σ.isUnitary.norm_map _ _]
  exact mul_le_mul ((hA p hp).trans (le_abs_self A)) (hFr _) (norm_nonneg _) (abs_nonneg A)

/-! ## 2. The pairing with induced functions and the coefficients of `compactInd (ψ v)` -/

variable (I σ) in
/-- **The pairing**: `∫_G ⟨f(x), F(x)⟩ dx = c ⟨f, compactInd F⟩` for induced functions `f` and
`F ∈ C_c(G, H_σ)`, with one constant `c > 0`. -/
private theorem exists_integral_inner_eq :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : Pre I σ) (F : G → σ.H) (hF : Continuous F) (hFs : HasCompactSupport F),
      ∫ x, ⟪toFun I σ f x, F x⟫_ℂ ∂(Measure.haar : Measure G) =
        c * ⟪f, compactIndPre F hF hFs⟫_ℂ := by
  obtain ⟨c, hc, h⟩ := integral_eq_mul_integral_compact_integral I.P I.K I.isClosed_P I.mul_eq
  refine ⟨c, hc, fun f F hF hFs => ?_⟩
  rw [h _ ((continuous_toFun I σ f).inner hF) (hFs.mono fun x hx h0 => hx (by
      change ⟪toFun I σ f x, F x⟫_ℂ = 0
      rw [h0, inner_zero_right])),
    inner_def, preInner]
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  change _ = ⟪toFun I σ f k, ∫ p, compactIndAux I σ F k p ∂Measure.haar⟫_ℂ
  rw [← integral_inner (integrable_compactIndAux hF hFs k)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [compactIndAux]
  rw [apply_mul_of_mem I σ (toFun_mem I σ f), inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  congr 1
  have := σ.isUnitary p⁻¹ (σ.ρ p (toFun I σ f k)) (F ((p : G) * k))
  rw [← this]
  congr 1
  change (σ.ρ p⁻¹ * σ.ρ p) _ = _
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

variable (I σ) in
omit [T2Space G] [SecondCountableTopology G] in
private theorem inner_compactInd_smul {ψ : G → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (v : σ.H) (y : G) :
    ⟪compactInd I σ (fun x => ψ x • v) y, v⟫_ℂ =
      ∫ p : ↥I.P, star (ψ ((p : G) * y)) *
        (((Real.sqrt (I.delta p) : ℝ) : ℂ) * ⟪σ.ρ p⁻¹ v, v⟫_ℂ) ∂Measure.haar := by
  rw [← inner_conj_symm, compactInd,
    ← integral_inner (integrable_compactIndAux (F := fun x => ψ x • v)
      (hψ.smul continuous_const) hψs.smul_right y), ← integral_conj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [inner_conj_symm, compactIndAux, map_smul, inner_smul_left, Complex.conj_ofReal]
  rw [Complex.star_def]
  ring

section Unimodular

variable [(Measure.haar : Measure G).IsMulRightInvariant]

omit [T2Space G] in
/-- `∫_G conj ψ(p x g) ψ(x) dx = Θ_g(p⁻¹)` for `φ(x) = ψ(x⁻¹)`. -/
private theorem integral_star_mul_eq_twoSidedCoeff (ψ : G → ℂ) (p g : G) :
    ∫ x, star (ψ (p * (x * g))) * ψ x ∂(Measure.haar : Measure G) =
      twoSidedCoeff (fun x => ψ x⁻¹) g p⁻¹ := by
  have : (Measure.haar : Measure G).IsInvInvariant :=
    Measure.isInvInvariant_of_isMulRightInvariant _
  rw [← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_inv_rev, inv_inv]

/-- The coefficient of `compactInd (ψ v)` as an integral over `P`. -/
private theorem exists_coeff_compactInd_eq (v : σ.H) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : G → ℂ) (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) (g : G),
      ⟪rightTransLin I σ g (compactIndPre (fun x => ψ x • v) (by fun_prop) hψs.smul_right),
        compactIndPre (I := I) (σ := σ) (fun x => ψ x • v) (by fun_prop) hψs.smul_right⟫_ℂ =
      c * ∫ p : ↥I.P, (subgroupWeight I.P p : ℂ) * twoSidedCoeff (fun x => ψ x⁻¹) g p *
        ⟪σ.ρ p v, v⟫_ℂ ∂Measure.haar := by
  obtain ⟨c, hc, h⟩ := exists_integral_inner_eq I σ
  refine ⟨c⁻¹, inv_pos.2 hc, fun ψ hψ hψs g => ?_⟩
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hc', ← h]
  have hψi : Continuous fun x => ψ x⁻¹ := hψ.comp continuous_inv
  have hψis : HasCompactSupport fun x => ψ x⁻¹ := hψs.comp_homeomorph (Homeomorph.inv G)
  have hθ : Continuous fun p : ↥I.P => ⟪σ.ρ p v, v⟫_ℂ := (σ.strongCont v).inner continuous_const
  have hθi : Continuous fun p : ↥I.P => ⟪σ.ρ p⁻¹ v, v⟫_ℂ := hθ.comp continuous_inv
  have hd : Continuous fun p : ↥I.P => ((Real.sqrt (I.delta p) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp I.continuous_delta)
  calc ∫ x, ⟪toFun I σ (rightTransLin I σ g (compactIndPre (fun x => ψ x • v) _ _)) x,
        ψ x • v⟫_ℂ ∂Measure.haar
      = ∫ x, ∫ p : ↥I.P, star (ψ ((p : G) * (x * g))) *
          (((Real.sqrt (I.delta p) : ℝ) : ℂ) * ⟪σ.ρ p⁻¹ v, v⟫_ℂ) * ψ x
            ∂Measure.haar ∂Measure.haar := by
        -- unfold the induced function in the first variable
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [inner_smul_right, integral_mul_const]
        rw [← inner_compactInd_smul I σ hψ hψs v, mul_comm]
        rfl
    _ = ∫ p : ↥I.P, ∫ x, star (ψ ((p : G) * (x * g))) *
          (((Real.sqrt (I.delta p) : ℝ) : ℂ) * ⟪σ.ρ p⁻¹ v, v⟫_ℂ) * ψ x
            ∂Measure.haar ∂Measure.haar := by
        -- Fubini: the integrand has compact support in `(x, p)`
        refine integral_integral_swap_of_hasCompactSupport
          (((hψ.comp ((continuous_subtypeVal.comp continuous_snd).mul
            (continuous_fst.mul continuous_const))).star.mul
            ((hd.mul hθi).comp continuous_snd)).mul (hψ.comp continuous_fst))
          (HasCompactSupport.intro (hψs.isCompact.prod (isCompact_suppSet (I := I) hψs.isCompact
            (hψs.isCompact.mul (isCompact_singleton (x := g))))) ?_)
        rintro ⟨x, p⟩ hxp
        contrapose! hxp
        have h1 := subset_tsupport _ (right_ne_zero_of_mul hxp)
        have h2 : ψ ((p : G) * (x * g)) ≠ 0 := fun h0 => hxp (by simp [h0])
        exact ⟨h1, _, subset_tsupport _ h2, _, Set.inv_mem_inv.2 ⟨x, h1, g, rfl, rfl⟩,
          by simp [mul_assoc]⟩
    _ = ∫ p : ↥I.P, ((Real.sqrt (I.delta p) : ℝ) : ℂ) *
          (twoSidedCoeff (fun x => ψ x⁻¹) g (p⁻¹ : ↥I.P) * ⟪σ.ρ p⁻¹ v, v⟫_ℂ) ∂Measure.haar := by
        -- the inner integral is a two-sided coefficient, as `G` is unimodular
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [InvMemClass.coe_inv]
        rw [← integral_star_mul_eq_twoSidedCoeff, ← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only; ring
    _ = ∫ p : ↥I.P, (I.delta p : ℝ) • (((Real.sqrt (I.delta p⁻¹) : ℝ) : ℂ) *
          (twoSidedCoeff (fun x => ψ x⁻¹) g p * ⟪σ.ρ p v, v⟫_ℂ)) ∂Measure.haar := by
        -- replace `p` by `p⁻¹`, which multiplies the Haar measure by `δ_P(p)`
        have h1 := TauCeti.integral_inv_eq_integral_modularCharacter_smul
          (μ := (Measure.haar : Measure ↥I.P))
          (f := fun p : ↥I.P => ((Real.sqrt (I.delta p⁻¹) : ℝ) : ℂ) *
            (twoSidedCoeff (fun x => ψ x⁻¹) g p * ⟪σ.ρ p v, v⟫_ℂ))
          ((hd.comp continuous_inv).mul ((continuous_twoSidedCoeff hψi hψis continuous_const
            continuous_subtypeVal).mul hθ))
          (HasCompactSupport.intro
            (isCompact_twoSidedSupport I.isClosed_P hψis (isCompact_singleton (x := g)))
            fun p hp => by rw [twoSidedCoeff_eq_zero rfl hp, zero_mul, mul_zero])
        simp only [inv_inv] at h1
        exact h1
    _ = _ := by
        -- `δ_P(p) δ_P(p⁻¹)^{1/2} = δ_P(p)^{1/2}` is the weight of `P` in `G`
        refine integral_congr_ae (.of_forall fun p => ?_)
        have h1 : subgroupWeight I.P p = Real.sqrt (I.delta p) := by
          have h3 : Measure.modularCharacter (p : G) = 1 := DFunLike.congr_fun
            (Measure.modularCharacter_eq_one_of_isMulRightInvariant (Measure.haar : Measure G)) _
          rw [subgroupWeight, h3, NNReal.coe_one, div_one]
          rfl
        have h2 : I.delta p * Real.sqrt (I.delta p⁻¹) = Real.sqrt (I.delta p) := by
          rw [I.delta_inv, Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
        simp only [Complex.real_smul]
        rw [h1, ← h2]
        push_cast
        ring

/-- **The coefficients of `compactInd (ψ v)`** are limits of sums of coefficients of `λ_G`. -/
private theorem isCoeffLimit_compactIndPre (hσ : WeaklyContainedIn σ (leftRegular ↥I.P)) (v : σ.H)
    {ψ : G → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    IsCoeffLimit (leftRegular G) fun g => ⟪(unitaryInd I σ).ρ g
      (compactIndPre (fun x => ψ x • v) (by fun_prop) hψs.smul_right : Hil I σ),
      (compactIndPre (fun x => ψ x • v) (by fun_prop) hψs.smul_right : Hil I σ)⟫_ℂ := by
  obtain ⟨c, hc, h⟩ := exists_coeff_compactInd_eq (I := I) v
  have h1 := (IsCoeffLimit.integral_subgroup I.P I.isClosed_P (hσ v)
    ((σ.strongCont v).inner continuous_const) (hψ.comp continuous_inv)
    (hψs.comp_homeomorph (Homeomorph.inv G))).smul hc.le
  convert h1 using 1
  funext g
  change ⟪rho I σ g _, _⟫_ℂ = _
  rw [rho_coe, UniformSpace.Completion.inner_coe, h ψ hψ hψs g, Pi.smul_apply, Complex.real_smul]
  rfl

end Unimodular

/-! ## 3. Linearity -/

variable (I σ) in
/-- `F ↦ compactInd F` as a linear map from `C_c(G, H_σ)` to the space of `Ind_P^G(σ)`. -/
private def compactIndHil : C_c(G, σ.H) →ₗ[ℂ] Hil I σ :=
  ((UniformSpace.Completion.toComplL : Pre I σ →L[ℂ] Hil I σ) : Pre I σ →ₗ[ℂ] Hil I σ) ∘ₗ
  { toFun := fun F => compactIndPre F F.continuous F.hasCompactSupport
    map_add' := fun F F' => Subtype.ext <| funext fun x => by
      change ∫ p, compactIndAux I σ (⇑F + ⇑F') x p ∂_ =
        (∫ p, compactIndAux I σ F x p ∂_) + ∫ p, compactIndAux I σ F' x p ∂_
      rw [← integral_add (integrable_compactIndAux (F := F) F.continuous F.hasCompactSupport x)
        (integrable_compactIndAux (F := F') F'.continuous F'.hasCompactSupport x)]
      simp only [compactIndAux, Pi.add_apply, map_add, smul_add]
    map_smul' := fun a F => Subtype.ext <| funext fun x => by
      change ∫ p, compactIndAux I σ (a • ⇑F) x p ∂_ = a • ∫ p, compactIndAux I σ F x p ∂_
      rw [← integral_smul]
      simp only [compactIndAux, Pi.smul_apply, map_smul, smul_comm a] }

omit [SecondCountableTopology G] in
private theorem compactIndHil_apply (F : C_c(G, σ.H)) :
    compactIndHil I σ F = (compactIndPre (I := I) F F.continuous F.hasCompactSupport : Hil I σ) :=
  rfl

/-- The function `x ↦ ψ(x) v`, bilinear in `ψ` and `v`. -/
private def ccSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    C_c(G, ℂ) →ₗ[ℂ] E →ₗ[ℂ] C_c(G, E) :=
  LinearMap.mk₂ ℂ
    (fun ψ v => ⟨⟨fun x => ψ x • v, ψ.continuous.smul continuous_const⟩,
      ψ.hasCompactSupport.smul_right⟩)
    (fun _ _ _ => CompactlySupportedContinuousMap.ext fun _ => add_smul _ _ _)
    (fun _ _ _ => CompactlySupportedContinuousMap.ext fun _ => mul_smul _ _ _)
    (fun _ _ _ => CompactlySupportedContinuousMap.ext fun _ => smul_add _ _ _)
    (fun _ _ _ => CompactlySupportedContinuousMap.ext fun _ => smul_comm _ _ _)

/-! ## 4. Density -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **Reproduction**: `compactInd (β f) = f` on `K` for a right `K`-invariant `β` with
`∫_P β(p) δ_P(p) dp = 1`. -/
private theorem compactInd_smul_toFun {β : G → ℝ} (hβK : ∀ g, ∀ k ∈ I.K, β (g * k) = β g)
    (hβ : ∫ p : ↥I.P, β p * I.delta p ∂Measure.haar = 1) (f : Pre I σ) (k : ↥I.K) :
    compactInd I σ (fun x => (β x : ℂ) • toFun I σ f x) k = toFun I σ f k := by
  have h : ∀ p : ↥I.P, compactIndAux I σ (fun x => (β x : ℂ) • toFun I σ f x) k p =
      ((β p * I.delta p : ℝ) : ℂ) • toFun I σ f k := fun p => by
    have h2 : σ.ρ p⁻¹ (σ.ρ p (toFun I σ f k)) = toFun I σ f k := by
      change (σ.ρ p⁻¹ * σ.ρ p) _ = _
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [compactIndAux, apply_mul_of_mem I σ (toFun_mem I σ f), hβK _ _ k.2, map_smul, map_smul,
      h2, smul_smul, smul_smul, mul_right_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (I.delta_pos p).le, ← Complex.ofReal_mul, mul_comm]
  rw [compactInd, integral_congr_ae (.of_forall h), integral_smul_const, integral_complex_ofReal,
    hβ, Complex.ofReal_one, one_smul]

omit [SecondCountableTopology G] in
/-- Every continuous induced function is a limit of finite sums `compactInd (∑ i, ψ i (v i))`. -/
private theorem exists_norm_compactIndHil_sum_sub_lt (f : Pre I σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → C_c(G, ℂ)) (v : Fin n → σ.H),
      ‖(f : Hil I σ) - compactIndHil I σ (∑ i, ccSmul (ψ i) (v i))‖ < ε := by
  obtain ⟨β, hβc, hβs, hβ0, hβK, hβ⟩ := I.exists_rightK_cutoff
  obtain ⟨B, hB, hBle⟩ := exists_norm_compactIndPre_le I σ hβs.isCompact
  obtain ⟨A, hA⟩ := hβc.bounded_above_of_compact_support hβs
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 1)
  set δ : ℝ := ε / (B * A + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨n, α, v, hα, happ⟩ := exists_approx_of_dense hβc hβs hβ0 (continuous_toFun I σ f)
    (dense_univ (X := σ.H)) hδ
  have hαs : ∀ i, HasCompactSupport (α i) := fun i =>
    .of_support_subset_isCompact hβs ((subset_tsupport _).trans (hα i).2.1)
  let ψ : Fin n → C_c(G, ℂ) := fun i => ⟨⟨α i, (hα i).1⟩, hαs i⟩
  let F : C_c(G, σ.H) := ⟨⟨fun x => (β x : ℂ) • toFun I σ f x,
    (Complex.continuous_ofReal.comp hβc).smul (continuous_toFun I σ f)⟩,
    (hβs.comp_left Complex.ofReal_zero).smul_right⟩
  have hF : compactIndHil I σ F = (f : Hil I σ) := by
    rw [compactIndHil_apply, ← sub_eq_zero, ← UniformSpace.Completion.coe_sub, ← norm_eq_zero,
      UniformSpace.Completion.norm_coe]
    refine le_antisymm ((norm_le_of_forall_mem_K I σ le_rfl fun k => ?_).trans_eq (zero_mul _))
      (norm_nonneg _)
    rw [toFun_sub, Pi.sub_apply]
    exact (norm_eq_zero.2 (sub_eq_zero.2 (compactInd_smul_toFun hβK hβ f k))).le
  refine ⟨n, ψ, v, ?_⟩
  set F' : C_c(G, σ.H) := ∑ i, ccSmul (ψ i) (v i)
  have hF' : ∀ x, (F' - F) x = (∑ i, α i x • v i) - (β x : ℂ) • toFun I σ f x := fun x => by
    change F' x - F x = _
    congr 1
    rw [CompactlySupportedContinuousMap.sum_apply]
    rfl
  rw [← hF, norm_sub_rev, ← map_sub, compactIndHil_apply, UniformSpace.Completion.norm_coe]
  refine (hBle _ _ _ (A * δ) (by positivity) (fun x hx => ?_) fun x => ?_).trans_lt ?_
  · have h := happ x
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul] at h
    rw [hF', image_eq_zero_of_notMem_tsupport hx]
    exact norm_le_zero_iff.1 h
  · rw [hF']
    exact (happ x).trans (by gcongr; exact (le_abs_self _).trans (hA x))
  · calc B * (A * δ) = B * A * ε / (B * A + 1) := by simp only [δ]; ring
      _ < ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith

end UnitaryInd

open UnitaryInd in
/-- **Induction preserves weak containment in the regular representation**: if `G = P K` is
unimodular and `σ` is weakly contained in `λ_P`, then `Ind_P^G(σ)` is weakly contained in `λ_G`. -/
theorem weaklyContainedIn_unitaryInd {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaDecomp G) {σ : UnitaryRep ↥I.P} (hσ : WeaklyContainedIn σ (leftRegular ↥I.P)) :
    WeaklyContainedIn (unitaryInd I σ) (leftRegular G) := by
  -- the vectors `compactInd (ψ v)` span a dense subspace
  refine weaklyContainedIn_of_dense_span (π := unitaryInd I σ)
    (S := Set.range fun p : C_c(G, ℂ) × σ.H => compactIndHil I σ (ccSmul p.1 p.2)) ?_ ?_
  · refine dense_closure.1 ((UniformSpace.Completion.denseRange_coe (X := Pre I σ)).mono ?_)
    rintro _ ⟨f, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, ψ, v, h⟩ := exists_norm_compactIndHil_sum_sub_lt f hε
    refine ⟨_, ?_, (dist_eq_norm (E := Hil I σ) _ _).trans_lt h⟩
    rw [map_sum]
    exact Submodule.sum_mem (M := (unitaryInd I σ).H) _ fun i _ =>
      Submodule.subset_span (M := (unitaryInd I σ).H) ⟨(ψ i, v i), rfl⟩
  · rintro _ ⟨⟨ψ, v⟩, rfl⟩
    exact isCoeffLimit_compactIndPre hσ v ψ.continuous ψ.hasCompactSupport

/-! ## 5. Nontriviality and central action on `unitaryInd` -/

namespace UnitaryInd

section CentralConverse

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {I : IwasawaDecomp G} {σ : UnitaryRep ↥I.P}

omit [T2Space G] [SecondCountableTopology G] in
/-- For every nonzero `w ∈ H_σ`, some continuous compactly supported real bump `φ` gives
`compactInd I σ (φ • w) 1 ≠ 0`. -/
private theorem exists_compactInd_apply_one_ne_zero {w : σ.H} (hw : w ≠ 0) :
    ∃ φ : C(G, ℝ), HasCompactSupport φ ∧
      compactInd I σ (fun x => (φ x : ℂ) • w) 1 ≠ 0 := by
  let g : ↥I.P → ℝ := fun p => RCLike.re ⟪σ.ρ p⁻¹ w, w⟫_ℂ
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp ((σ.strongCont w).comp continuous_inv |>.inner continuous_const)
  have hg1 : 0 < g 1 := by
    have h1 : ⟪σ.ρ (1 : ↥I.P)⁻¹ w, w⟫_ℂ = ⟪w, w⟫_ℂ := by rw [inv_one, map_one]; rfl
    change 0 < RCLike.re ⟪σ.ρ (1 : ↥I.P)⁻¹ w, w⟫_ℂ
    rw [h1, inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.2 hw)
  obtain ⟨U, hUo, hUeq⟩ :=
    isOpen_induced_iff.1 (isOpen_lt (continuous_const (y := (0 : ℝ))) hg_cont)
  have h1U : (1 : G) ∈ U := by
    have : (1 : ↥I.P) ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ hg1
    exact this
  obtain ⟨φ, hφ1, hφ0, hφs, hφIcc⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hUo.isClosed_compl
    (Set.disjoint_singleton_left.2 (Set.notMem_compl_iff.2 h1U))
  refine ⟨φ, hφs, fun hzero => ?_⟩
  have hφc : Continuous fun x : G => (φ x : ℂ) := Complex.continuous_ofReal.comp φ.continuous
  have hφcs : HasCompactSupport fun x : G => (φ x : ℂ) := hφs.comp_left Complex.ofReal_zero
  have hinner := inner_compactInd_smul I σ hφc hφcs w 1
  rw [hzero, inner_zero_left] at hinner
  have hφP_cont : Continuous fun p : ↥I.P => φ p := φ.continuous.comp continuous_subtypeVal
  have hφP_supp : HasCompactSupport fun p : ↥I.P => φ p :=
    hφs.comp_isClosedEmbedding I.isClosed_P.isClosedEmbedding_subtypeVal
  have hint_c : Integrable (fun p : ↥I.P => star ((φ ((p : G) * 1) : ℂ)) *
      (((Real.sqrt (I.delta p) : ℝ) : ℂ) * ⟪σ.ρ p⁻¹ w, w⟫_ℂ)) Measure.haar := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hφc.comp (continuous_subtypeVal.mul continuous_const)).star).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp I.continuous_delta)).mul
          ((σ.strongCont w).comp continuous_inv |>.inner continuous_const))
    · have hsupp : HasCompactSupport fun p : ↥I.P => star ((φ ((p : G) * 1) : ℂ)) := by
        have h1 : (fun p : ↥I.P => star ((φ ((p : G) * 1) : ℂ))) =
            Complex.ofReal ∘ fun p : ↥I.P => φ p := funext fun p => by simp
        exact h1 ▸ hφP_supp.comp_left Complex.ofReal_zero
      exact hsupp.mul_right
  have hre : ∫ p : ↥I.P, φ p * Real.sqrt (I.delta p) * g p ∂Measure.haar = 0 := by
    have h1 := congrArg (RCLike.re (K := ℂ)) hinner.symm
    rw [map_zero, ← integral_re hint_c] at h1
    refine (integral_congr_ae (.of_forall fun p => ?_)).symm.trans h1
    simp only [mul_one, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.re_ofReal_mul, g]
  have hpos : 0 < ∫ p : ↥I.P, φ p * Real.sqrt (I.delta p) * g p ∂Measure.haar := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : ↥I.P))
      ((hφP_cont.mul (Real.continuous_sqrt.comp I.continuous_delta)).mul hg_cont)
      (hφP_supp.mul_right.mul_right) (fun p => ?_) ?_
    · by_cases hp : (p : G) ∈ U
      · have hgp : 0 < g p := by
          have : p ∈ Subtype.val ⁻¹' U := hp
          rwa [hUeq] at this
        exact mul_nonneg (mul_nonneg (hφIcc p).1 (Real.sqrt_nonneg _)) hgp.le
      · have h0 : φ p = 0 := hφ0 hp
        simp [h0]
    · have h1 : φ 1 = 1 := hφ1 rfl
      have hd1 : I.delta 1 = 1 := I.delta_eq_one_of_central (1 : ↥I.P) fun _ => by simp
      simp only [Subgroup.coe_one, h1, hd1, Real.sqrt_one, mul_one, one_mul]
      exact hg1.ne'
  linarith

end CentralConverse

end UnitaryInd

open UnitaryInd in
/-- **Unitary induction of a nonzero representation is nonzero.** -/
theorem nontrivial_unitaryInd {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P) [Nontrivial σ.H] :
    Nontrivial (unitaryInd I σ).H := by
  obtain ⟨w, hw⟩ := exists_ne (0 : σ.H)
  obtain ⟨φ, hφs, hne⟩ := exists_compactInd_apply_one_ne_zero (I := I) (σ := σ) hw
  let f : Pre I σ := compactIndPre (fun x => (φ x : ℂ) • w)
    ((Complex.continuous_ofReal.comp φ.continuous).smul continuous_const)
    ((hφs.comp_left Complex.ofReal_zero).smul_right)
  refine ⟨⟨(f : Hil I σ), 0, fun h => hne ?_⟩⟩
  have hf0 : f = 0 := eq_zero_of_norm_eq_zero I σ <| by
    rw [← UniformSpace.Completion.norm_coe]
    exact (congrArg norm h).trans norm_zero
  exact congrFun (congrArg (toFun I σ) hf0) 1

open UnitaryInd in
/-- **Converse of `unitaryInd_rho_eq_smul_of_mem_center`**: if a central element `a ∈ P` acts by a
scalar `z` on `Ind_P^G(σ)`, then it acts by `z` on `σ`. -/
theorem rho_eq_smul_of_unitaryInd_rho_eq_smul_of_mem_center {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P) {a : G} (ha : a ∈ Subgroup.center G)
    (haP : a ∈ I.P) {z : ℂ} (h : (unitaryInd I σ).ρ a = z • 1) :
    σ.ρ ⟨a, haP⟩ = z • 1 := by
  ext v
  by_contra hne
  let T : σ.H →L[ℂ] σ.H := σ.ρ ⟨a, haP⟩ - z • 1
  have hw : T v ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨φ, hφs, hφne⟩ := exists_compactInd_apply_one_ne_zero (I := I) (σ := σ) hw
  let F : G → σ.H := fun x => (φ x : ℂ) • v
  have hFc : Continuous F := (Complex.continuous_ofReal.comp φ.continuous).smul continuous_const
  have hFs : HasCompactSupport F := (hφs.comp_left Complex.ofReal_zero).smul_right
  let f : Pre I σ := compactIndPre F hFc hFs
  have hcoe : ((rightTransLin I σ a f - z • f : Pre I σ) : Hil I σ) = 0 := by
    rw [UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul, ← rho_coe]
    exact sub_eq_zero.2 (DFunLike.congr_fun h (f : Hil I σ))
  have hpre : rightTransLin I σ a f - z • f = 0 := eq_zero_of_norm_eq_zero I σ <| by
    rw [← UniformSpace.Completion.norm_coe, hcoe, norm_zero]
  have hT0 : T (compactInd I σ F 1) = 0 := by
    have h1 : toFun I σ (rightTransLin I σ a f - z • f) 1 = 0 :=
      congrFun (congrArg (toFun I σ) hpre) 1
    rw [toFun_sub, Pi.sub_apply, toFun_rightTransLin, toFun_smul, Pi.smul_apply,
      toFun_mul_of_mem_center I σ f 1 ha haP] at h1
    exact h1
  have hT_eq : T (compactInd I σ F 1) = compactInd I σ (fun x => (φ x : ℂ) • T v) 1 := by
    rw [compactInd, ← T.integral_comp_comm (integrable_compactIndAux hFc hFs 1), compactInd]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have hcomm : (⟨a, haP⟩ : ↥I.P) * p⁻¹ = p⁻¹ * ⟨a, haP⟩ :=
      Subtype.ext (Subgroup.mem_center_iff.1 ha p⁻¹).symm
    have hTp : T (σ.ρ p⁻¹ v) = σ.ρ p⁻¹ (T v) := by
      change σ.ρ ⟨a, haP⟩ (σ.ρ p⁻¹ v) - z • σ.ρ p⁻¹ v = σ.ρ p⁻¹ (σ.ρ ⟨a, haP⟩ v - z • v)
      rw [map_sub, map_smul]
      congr 1
      change (σ.ρ ⟨a, haP⟩ * σ.ρ p⁻¹) v = (σ.ρ p⁻¹ * σ.ρ ⟨a, haP⟩) v
      rw [← map_mul, ← map_mul, hcomm]
    simp only [compactIndAux, F, map_smul, hTp]
  exact hφne (hT_eq.symm.trans hT0)

/-- **Equivalence for central scalars on `Ind_P^G(σ)`** (`unitaryInd_rho_eq_smul_of_mem_center`
and its converse). -/
theorem unitaryInd_rho_eq_smul_iff_of_mem_center {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P) {a : G} (ha : a ∈ Subgroup.center G)
    (haP : a ∈ I.P) (z : ℂ) :
    (unitaryInd I σ).ρ a = z • 1 ↔ σ.ρ ⟨a, haP⟩ = z • 1 :=
  ⟨rho_eq_smul_of_unitaryInd_rho_eq_smul_of_mem_center I σ ha haP,
    unitaryInd_rho_eq_smul_of_mem_center I σ ha haP⟩

end GSpinGGP
