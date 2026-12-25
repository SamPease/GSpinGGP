/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Matrix coefficients of tempered representations are bounded by `Ξ`

Let `G` be a unimodular, second countable, locally compact Hausdorff group with an Iwasawa pair
`G = P K` (`K` compact open), `Ξ` its Harish-Chandra function, and `π` a unitary representation
weakly contained in the left regular representation `λ` of `G`.  Then `|⟨π(g) v, w⟩| ≤ C Ξ(g)` for
smooth `v`, `w`.  This is the inequality (3.1.2.3) of the Thesis and
(2.2.3) of Beuzart-Plessis, *A local trace formula for the GGP conjecture for unitary groups*
(Astérisque 418, p. 43), where it defines temperedness; in this project a tempered
representation is an irreducible one with `π ≺ λ` (`IsTempered`), and the inequality
is a theorem.  The centre of `G` may be
noncompact, and `π` need not be irreducible, so the result applies to parabolically induced
representations and to Levi subgroups.

## Main results

* `WeaklyContainedIn.integral_norm_coeff_le`: for every vector `v`,
  `∫_K ∫_K |⟨π(k₁ g k₂) v, v⟩| dk₂ dk₁ ≤ vol(K)² ‖v‖² Ξ(g)`.
* `IwasawaPair.exists_norm_coeff_le`: for `K'` open there is `C` with
  `|⟨π(g) v, w⟩| ≤ C ‖v‖ ‖w‖ Ξ(g)` for all `K'`-fixed `v`, `w`.  The constant depends only on `K'`
  and the Iwasawa pair, not on `π`.
* `IwasawaPair.exists_norm_coeff_le_of_mem_smoothVectors`: the bound for smooth vectors.

## Method

This is Herz's majoration principle.  For `f ∈ C_c(G)` put `φ(x) = f(x⁻¹)` and
`N(x) = (∫_P |φ(p x)|² dp)^{1/2}`, so that `N(p x) = δ_P(p)^{1/2} N(x)`.  The integration formula
for `G = P K` and the Cauchy–Schwarz inequality on `P` give
`|⟨λ(k₁ g k₂) f, f⟩| ≤ c ∫_K N(k g k₂) N(k k₁⁻¹) dk`.  Integrating over `k₁, k₂ ∈ K` turns the right
side into `c vol(K) Ξ(g) (∫_K N)² ≤ vol(K)² Ξ(g) ‖f‖²`.  Because of the average over `K × K`, `f`
need not be invariant under any subgroup.  The estimate passes to every `π ≺ λ` by uniform
approximation on the compact set `K g K ∪ {1}`.  For `v` fixed by `K'`, the average over
`(K ∩ K') × (K ∩ K')` recovers `|⟨π(g) v, v⟩|`, and polarization gives two vectors.

The integration formula is the literature axiom `integral_eq_mul_integral_compact_integral`.
-/

open MeasureTheory Topology Filter
open scoped InnerProductSpace Pointwise

noncomputable section

namespace GSpinGGP

universe u

/-! ## 1. Two inequalities -/

/-- Cauchy–Schwarz for real functions. -/
private theorem integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (μ := μ)
    (.of_forall hf0) (.of_forall hg0) (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using this

/-- A quadratic bound on a subspace polarizes: if `|⟨T x, x⟩| ≤ M ‖x‖²` for `x ∈ S`, then
`|⟨T x, y⟩| ≤ 2 M ‖x‖ ‖y‖` for `x, y ∈ S`. -/
private theorem norm_inner_map_le_of_norm_inner_map_self_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (S : Submodule ℂ E) {M : ℝ}
    (h : ∀ x ∈ S, ‖⟪T x, x⟫_ℂ‖ ≤ M * ‖x‖ ^ 2) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖⟪T x, y⟫_ℂ‖ ≤ 2 * M * (‖x‖ * ‖y‖) := by
  -- the additive form, by the polarization identity and the parallelogram law
  have key : ∀ x ∈ S, ∀ y ∈ S, ‖⟪T x, y⟫_ℂ‖ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x hx y hy
    have hIy := S.smul_mem Complex.I hy
    have e := inner_map_polarization' (T : E →ₗ[ℂ] E) x y
    simp only [ContinuousLinearMap.coe_coe] at e
    have p1 := parallelogram_law_with_norm ℂ x y
    have p2 := parallelogram_law_with_norm ℂ x (Complex.I • y)
    rw [norm_smul, Complex.norm_I, one_mul] at p2
    have n1 := h _ (S.add_mem hx hy)
    have n2 := h _ (S.sub_mem hx hy)
    have n3 := h _ (S.add_mem hx hIy)
    have n4 := h _ (S.sub_mem hx hIy)
    rw [e, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ M * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 +
          (‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2)) := by linarith
      _ = _ := by rw [p1, p2]; ring
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  -- rescale `x` and `y` to the same norm
  have hp : 0 < ‖x‖ * ‖y‖ := by positivity
  have := key _ (S.smul_mem (‖y‖ : ℂ) hx) _ (S.smul_mem (‖x‖ : ℂ) hy)
  simp only [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_smul, Complex.conj_ofReal,
    Complex.norm_real, norm_norm] at this
  refine le_of_mul_le_mul_left ?_ hp
  linarith

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-! ## 2. Diagonal coefficients of the regular representation -/

/-- The diagonal coefficient `y ↦ ⟨λ(y) f, f⟩ = ∫_G conj f(y⁻¹ x) f(x) dx` in the regular
representation. -/
private def regCoeff (f : G → ℂ) (y : G) : ℂ := ∫ x, star (f (y⁻¹ * x)) * f x ∂Measure.haar

/-- `regCoeff f` is the diagonal coefficient of the class of `f` in `L²(G)`. -/
private theorem inner_leftRegular_toLp {f : G → ℂ} (hf : MemLp f 2 (Measure.haar : Measure G))
    (y : G) :
    ⟪(Measure.haar : Measure G).leftRegular ℂ ℂ 2 y (hf.toLp f), hf.toLp f⟫_ℂ = regCoeff f y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.coeFn_leftRegular (Measure.haar : Measure G) (𝕜 := ℂ) (E := ℂ) 2 y
    (hf.toLp f), (measurePreserving_mul_left Measure.haar y⁻¹).quasiMeasurePreserving.ae_eq_comp
    hf.coeFn_toLp, hf.coeFn_toLp] with x h1 h2 h3
  rw [h1, show (hf.toLp f : G → ℂ) (y⁻¹ * x) = _ from h2, h3, RCLike.inner_apply, mul_comm]
  rfl

/-- `⟨f, f⟩ = ‖f‖²`. -/
private theorem regCoeff_one (f : G → ℂ) :
    regCoeff f 1 = ((∫ x, ‖f x‖ ^ 2 ∂Measure.haar : ℝ) : ℂ) := by
  rw [regCoeff, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inv_one, one_mul]
  exact_mod_cast RCLike.conj_mul (f x)

private theorem continuous_regCoeff {f : G → ℂ} (hf : MemLp f 2 (Measure.haar : Measure G)) :
    Continuous (regCoeff f) :=
  (((Measure.haar : Measure G).continuous_leftRegular_apply 2 (by norm_num)
    (hf.toLp f)).inner continuous_const).congr (inner_leftRegular_toLp hf)

/-! ## 3. Herz's majoration for `C_c(G)` -/

namespace IwasawaPair

variable (I : IwasawaPair G) {φ : G → ℂ}

/-- The `L²`-norm of `p ↦ φ(p x)` on `P`, for a left Haar measure. -/
private def fibreNorm (φ : G → ℂ) (x : G) : ℝ :=
  √(∫ p : ↥I.P, ‖φ (p * x)‖ ^ 2 ∂Measure.haar)

private theorem fibreNorm_nonneg (x : G) : 0 ≤ I.fibreNorm φ x := Real.sqrt_nonneg _

private theorem sq_fibreNorm (x : G) :
    I.fibreNorm φ x ^ 2 = ∫ p : ↥I.P, ‖φ (p * x)‖ ^ 2 ∂Measure.haar :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem hasCompactSupport_fibre (hφs : HasCompactSupport φ) (x : G) :
    HasCompactSupport fun p : ↥I.P => φ (p * x) :=
  (hφs.comp_homeomorph (Homeomorph.mulRight x)).comp_isClosedEmbedding
    I.isClosed_P.isClosedEmbedding_subtypeVal

/-- `N(q x) = δ_P(q)^{1/2} N(x)` for `q ∈ P`. -/
private theorem fibreNorm_mul_left (hφ : Continuous φ) (hφs : HasCompactSupport φ) (q : ↥I.P)
    (x : G) : I.fibreNorm φ (q * x) = √(I.delta q) * I.fibreNorm φ x := by
  have h := TauCeti.integral_mul_right_eq_modularCharacter_smul
    (μ := (Measure.haar : Measure ↥I.P)) (f := fun p : ↥I.P => ‖φ (p * x)‖ ^ 2) (by fun_prop)
    ((I.hasCompactSupport_fibre hφs x).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)) q
  unfold fibreNorm
  rw [← Real.sqrt_mul (I.delta_pos q).le]
  simpa only [Subgroup.coe_mul, mul_assoc, smul_eq_mul, delta] using congrArg Real.sqrt h

/-- `N(x y) = ρ(x)^{1/2} N(k(x) y)`. -/
private theorem fibreNorm_mul (hφ : Continuous φ) (hφs : HasCompactSupport φ) (x y : G) :
    I.fibreNorm φ (x * y) = √(I.rho x) * I.fibreNorm φ (I.iwK x * y) := by
  conv_lhs => rw [← I.iwP_mul_iwK x, mul_assoc]
  exact I.fibreNorm_mul_left hφ hφs _ _

/-- `N` is continuous. -/
private theorem continuous_fibreNorm (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    Continuous (I.fibreNorm φ) := by
  refine Real.continuous_sqrt.comp (continuous_iff_continuousAt.2 fun x₀ => ?_)
  obtain ⟨U, hU, hx₀⟩ := exists_compact_mem_nhds x₀
  -- for `x ∈ U` the integrand is supported in the compact set `supp φ · U⁻¹`
  have hS : IsCompact ((↑) ⁻¹' (tsupport φ * U⁻¹) : Set ↥I.P) :=
    I.isClosed_P.isClosedEmbedding_subtypeVal.isCompact_preimage (hφs.isCompact.mul hU.inv)
  have hc : Continuous (Function.uncurry fun (x : G) (p : ↥I.P) => ‖φ (p * x)‖ ^ 2) := by
    unfold Function.uncurry
    fun_prop
  have h : ContinuousOn (fun x : G => ∫ p : ↥I.P, ‖φ (p * x)‖ ^ 2 ∂Measure.haar) U :=
    continuousOn_integral_of_compact_support hS hc.continuousOn fun x p hx hp => by
      have : φ (p * x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hp ⟨_, h, x⁻¹, Set.inv_mem_inv.2 hx, mul_inv_cancel_right _ _⟩
      simp [this]
  exact h.continuousAt hx₀

/-- Cauchy–Schwarz on `P`. -/
private theorem norm_integral_fibre_le (hφ : Continuous φ) (hφs : HasCompactSupport φ) (x y : G) :
    ‖∫ p : ↥I.P, star (φ (p * x)) * φ (p * y) ∂Measure.haar‖ ≤
      I.fibreNorm φ x * I.fibreNorm φ y := by
  have hm : ∀ z, MemLp (fun p : ↥I.P => ‖φ (p * z)‖) 2 Measure.haar := fun z =>
    (Continuous.memLp_of_hasCompactSupport (by fun_prop) (I.hasCompactSupport_fibre hφs z)).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, norm_star]
  exact integral_mul_le_sqrt_mul_sqrt (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (hm x) (hm y)

/-- `∫_K N(κ k) dk = ∫_K N(k) dk` for `κ ∈ K`. -/
private theorem integral_fibreNorm_mul_left (κ : ↥I.K) :
    ∫ k : ↥I.K, I.fibreNorm φ (κ * k) ∂Measure.haar = ∫ k : ↥I.K, I.fibreNorm φ k ∂Measure.haar :=
  integral_mul_left_eq_self (μ := (Measure.haar : Measure ↥I.K))
    (fun k : ↥I.K => I.fibreNorm φ k) κ

variable [SecondCountableTopology G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- `K` is second countable (needed for Fubini on `K × K`). -/
local instance : SecondCountableTopology ↥I.K :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- `∫_K N(κ k⁻¹) dk = ∫_K N(k) dk` for `κ ∈ K`. -/
private theorem integral_fibreNorm_mul_inv (κ : ↥I.K) :
    ∫ k : ↥I.K, I.fibreNorm φ (κ * (k : G)⁻¹) ∂Measure.haar =
      ∫ k : ↥I.K, I.fibreNorm φ k ∂Measure.haar := by
  have := Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure
    (Measure.haar : Measure ↥I.K)
  have := Measure.isInvInvariant_of_isMulRightInvariant (Measure.haar : Measure ↥I.K)
  rw [← I.integral_fibreNorm_mul_left κ]
  exact integral_inv_eq_self (fun k : ↥I.K => I.fibreNorm φ (κ * k)) Measure.haar

omit [LocallyCompactSpace G] in
/-- Continuous functions on the compact group `K × K` are integrable. -/
private theorem integrable_K_prod_K {F : ↥I.K × ↥I.K → ℝ} (hF : Continuous F) :
    Integrable F ((Measure.haar : Measure ↥I.K).prod Measure.haar) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [LocallyCompactSpace G] in
/-- If `f(y) ≤ ∫_K F(x, y) dx` then `∫_K f ≤ ∫_K ∫_K F(x, y) dy dx`. -/
private theorem integral_K_le_of_le_integral {f : ↥I.K → ℝ} {F : ↥I.K → ↥I.K → ℝ}
    (hF : Continuous F.uncurry) (hf : ∀ y, 0 ≤ f y) (h : ∀ y, f y ≤ ∫ x, F x y ∂Measure.haar) :
    ∫ y, f y ∂Measure.haar ≤ ∫ x, ∫ y, F x y ∂Measure.haar ∂Measure.haar := by
  rw [integral_integral_swap_of_hasCompactSupport hF (.of_compactSpace _)]
  exact integral_mono_of_nonneg (.of_forall hf) (I.integrable_K_prod_K hF).integral_prod_right
    (.of_forall h)

/-- If `a(k₁, k₂) ≤ c ∫_K N(k g k₂) N(k k₁⁻¹) dk`, then
`∫_K ∫_K a ≤ c vol(K) Ξ(g) (∫_K N)²`. -/
private theorem integral_integral_le_of_le_fibreNorm (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) (g : G) {c : ℝ} {a : ↥I.K → ↥I.K → ℝ} (ha : ∀ k₁ k₂, 0 ≤ a k₁ k₂)
    (h : ∀ k₁ k₂, a k₁ k₂ ≤ c * ∫ k : ↥I.K,
      I.fibreNorm φ (k * g * k₂) * I.fibreNorm φ (k * (k₁ : G)⁻¹) ∂Measure.haar) :
    ∫ k₁, ∫ k₂, a k₁ k₂ ∂Measure.haar ∂Measure.haar ≤
      c * ((Measure.haar : Measure ↥I.K).real Set.univ * I.xi g *
        (∫ k : ↥I.K, I.fibreNorm φ k ∂Measure.haar) ^ 2) := by
  have hN := I.continuous_fibreNorm hφ hφs
  have hρ : Continuous fun k : ↥I.K => √(I.rho (k * g)) := I.continuous_sqrt_rho_mul g
  set A := ∫ k : ↥I.K, I.fibreNorm φ k ∂Measure.haar with hA
  -- the integral over `k₂`
  have h₂ : ∀ k₁, ∫ k₂, a k₁ k₂ ∂Measure.haar ≤
      ∫ k : ↥I.K, c * (√(I.rho (k * g)) * A * I.fibreNorm φ (k * (k₁ : G)⁻¹)) ∂Measure.haar := by
    intro k₁
    refine (I.integral_K_le_of_le_integral (F := fun k k₂ => c * (I.fibreNorm φ (k * g * k₂) *
      I.fibreNorm φ (k * (k₁ : G)⁻¹))) (by fun_prop) (ha k₁) fun k₂ => ?_).trans_eq ?_
    · rw [integral_const_mul]
      exact h k₁ k₂
    · refine integral_congr_ae (.of_forall fun k => ?_)
      simp only [I.fibreNorm_mul hφ hφs (k * g)]
      rw [integral_const_mul, integral_mul_const, integral_const_mul,
        I.integral_fibreNorm_mul_left]
  -- the integral over `k₁`
  refine (I.integral_K_le_of_le_integral
    (F := fun k k₁ => c * (√(I.rho (k * g)) * A * I.fibreNorm φ (k * (k₁ : G)⁻¹)))
    (by have := hρ.comp (continuous_fst (Y := ↥I.K)); simp only [Function.comp_def] at this
        fun_prop)
    (fun k₁ => integral_nonneg (ha k₁)) h₂).trans_eq ?_
  simp_rw [integral_const_mul, I.integral_fibreNorm_mul_inv, ← hA]
  rw [integral_mul_const, integral_mul_const]
  have := I.haar_K_toReal_pos.ne'
  unfold xi Measure.real
  field_simp

omit [SecondCountableTopology G] in
/-- `(∫_K N)² ≤ vol(K) ∫_K N²`. -/
private theorem sq_integral_fibreNorm_le (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    (∫ k : ↥I.K, I.fibreNorm φ k ∂Measure.haar) ^ 2 ≤
      (Measure.haar : Measure ↥I.K).real Set.univ *
        ∫ k : ↥I.K, I.fibreNorm φ k ^ 2 ∂Measure.haar := by
  have hN := I.continuous_fibreNorm hφ hφs
  have h := integral_mul_le_sqrt_mul_sqrt (μ := (Measure.haar : Measure ↥I.K))
    (f := fun _ => 1) (g := fun k => I.fibreNorm φ k) (fun _ => zero_le_one)
    (fun k => I.fibreNorm_nonneg _) (memLp_const _)
    (Continuous.memLp_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at h
  rw [← Real.sqrt_mul measureReal_nonneg] at h
  exact (Real.le_sqrt (integral_nonneg fun _ => I.fibreNorm_nonneg _)
    (mul_nonneg measureReal_nonneg (integral_nonneg fun _ => sq_nonneg _))).1 h

/-- **Herz's majoration for `f ∈ C_c(G)`**, averaged over `K × K`:
`∫_K ∫_K |⟨λ(k₁ g k₂) f, f⟩| dk₂ dk₁ ≤ vol(K)² ‖f‖² Ξ(g)`. -/
private theorem herz_majoration [T2Space G]
    [(Measure.haar : Measure G).IsMulRightInvariant] {f : G → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (g : G) :
    ∫ k₁ : ↥I.K, ∫ k₂ : ↥I.K, ‖regCoeff f (k₁ * g * k₂)‖ ∂Measure.haar ∂Measure.haar ≤
      (Measure.haar : Measure ↥I.K).real Set.univ ^ 2 *
        ((∫ x, ‖f x‖ ^ 2 ∂Measure.haar) * I.xi g) := by
  have := Measure.isInvInvariant_of_isMulRightInvariant (Measure.haar : Measure G)
  obtain ⟨c, hc, hform⟩ := integral_eq_mul_integral_compact_integral I.P I.K I.isClosed_P I.mul_eq
  -- pass to `φ(x) = f(x⁻¹)`, so that `G = P K` can be used
  set φ : G → ℂ := fun x => f x⁻¹ with hφdef
  have hφ : Continuous φ := hf.comp continuous_inv
  have hφs : HasCompactSupport φ := hfs.comp_homeomorph (Homeomorph.inv G)
  have hN := I.continuous_fibreNorm hφ hφs
  have hcoeff : ∀ k₁ k₂ : ↥I.K, ‖regCoeff f (k₁ * g * k₂)‖ ≤
      c * ∫ k : ↥I.K, I.fibreNorm φ (k * g * k₂) * I.fibreNorm φ (k * (k₁ : G)⁻¹)
        ∂Measure.haar := by
    intro k₁ k₂
    have e : regCoeff f (k₁ * g * k₂) =
        ∫ x, star (φ (x * (g * k₂))) * φ (x * (k₁ : G)⁻¹) ∂Measure.haar := by
      rw [regCoeff, ← integral_inv_eq_self, ← integral_mul_right_eq_self _ (k₁ : G)⁻¹]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hφdef]
      congr 3
      group
    rw [e, hform (fun x => star (φ (x * (g * k₂))) * φ (x * (k₁ : G)⁻¹)) (by fun_prop)
        (hφs.comp_homeomorph (Homeomorph.mulRight (k₁ : G)⁻¹)).mul_left,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (.of_forall fun k => ?_)) hc.le
    simp only [mul_assoc]
    exact I.norm_integral_fibre_le hφ hφs _ _
  -- the `L²`-norm in the coordinates of `G = P K`
  have hnorm : c * ∫ k : ↥I.K, I.fibreNorm φ k ^ 2 ∂Measure.haar =
      ∫ x, ‖f x‖ ^ 2 ∂Measure.haar := by
    have h := hform (fun x => ((‖φ x‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)
      (hφs.comp_left (g := fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) (by simp))
    simp only [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
    simp only [I.sq_fibreNorm]
    rw [← h]
    exact integral_inv_eq_self (fun x => ‖f x‖ ^ 2) Measure.haar
  refine (I.integral_integral_le_of_le_fibreNorm hφ hφs g (fun _ _ => norm_nonneg _)
    hcoeff).trans ?_
  rw [← hnorm]
  have h := I.sq_integral_fibreNorm_le hφ hφs
  have := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg hc.le
    (measureReal_nonneg (μ := (Measure.haar : Measure ↥I.K)) (s := Set.univ))) (I.xi_nonneg g))
  linarith

end IwasawaPair

/-! ## 4. Representations weakly contained in the regular representation -/

variable [T2Space G]

/-- If `π ≺ λ`, the diagonal coefficients of `π` are approximated, uniformly on compact sets, by
sums of diagonal coefficients of functions in `C_c(G)`. -/
private theorem exists_regCoeff_approx {π : UnitaryRep G}
    (hπ : WeaklyContainedIn π (leftRegular G)) (v : π.H) {S : Set G} (hS : IsCompact S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, Continuous (f i)) ∧ (∀ i, HasCompactSupport (f i)) ∧
      ∀ y ∈ S, ‖⟪π.ρ y v, v⟫_ℂ - ∑ i, regCoeff (f i) y‖ < ε := by
  obtain ⟨n, w, hw⟩ := hπ v S hS (ε / 2) (half_pos hε)
  -- approximate each `w i` in `L²(G)`
  have happ : ∀ i, ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      ∀ y, ‖⟪(leftRegular G).ρ y (w i), w i⟫_ℂ - regCoeff f y‖ ≤ ε / (2 * (n + 1)) := by
    intro i
    let W : Lp ℂ 2 (Measure.haar : Measure G) := w i
    set δ : ℝ := min 1 (ε / (2 * (n + 1)) / (2 * ‖W‖ + 1))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨f, hfs, hfW, hf, hfm⟩ := (Lp.memLp W).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num) (ε := ENNReal.ofReal δ) (by simpa using hδ)
    refine ⟨f, hf, hfs, fun y => ?_⟩
    have hdist : ‖W - hfm.toLp f‖ ≤ δ := by
      rw [show W - hfm.toLp f = ((Lp.memLp W).sub hfm).toLp _ by
        rw [MemLp.toLp_sub (Lp.memLp W) hfm, Lp.toLp_coeFn], Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hδ.le hfW
    rw [← inner_leftRegular_toLp hfm]
    calc _ ≤ ‖W - hfm.toLp f‖ * (2 * ‖W‖ + ‖W - hfm.toLp f‖) :=
          norm_inner_map_sub_le ((Measure.haar : Measure G).leftRegular ℂ ℂ 2 y)
            (Measure.norm_leftRegular_apply _ _ y) W _
      _ ≤ δ * (2 * ‖W‖ + 1) := by gcongr; exact hdist.trans (min_le_left _ _)
      _ ≤ ε / (2 * (n + 1)) / (2 * ‖W‖ + 1) * (2 * ‖W‖ + 1) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  choose f hf hfs hfw using happ
  refine ⟨n, f, hf, hfs, fun y hy => ?_⟩
  have h2 : ‖∑ i, ⟪(leftRegular G).ρ y (w i), w i⟫_ℂ - ∑ i, regCoeff (f i) y‖ ≤
      n * (ε / (2 * (n + 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hfw i y).trans_eq ?_)
    simp
  have h3 : (n : ℝ) * (ε / (2 * (n + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hw y hy, norm_sub_le_norm_sub_add_norm_sub ⟪π.ρ y v, v⟫_ℂ
    (∑ i, ⟪(leftRegular G).ρ y (w i), w i⟫_ℂ) (∑ i, regCoeff (f i) y)]

variable [SecondCountableTopology G]

/-- **Herz's majoration, averaged over `K × K`**: if `π` is weakly contained in the regular
representation, then `∫_K ∫_K |⟨π(k₁ g k₂) v, v⟩| dk₂ dk₁ ≤ vol(K)² ‖v‖² Ξ(g)` for every
vector `v`. -/
theorem WeaklyContainedIn.integral_norm_coeff_le [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaPair G) {π : UnitaryRep G} (hπ : WeaklyContainedIn π (leftRegular G)) (v : π.H)
    (g : G) :
    ∫ k₁ : ↥I.K, ∫ k₂ : ↥I.K, ‖⟪π.ρ (k₁ * g * k₂) v, v⟫_ℂ‖ ∂Measure.haar ∂Measure.haar ≤
      (Measure.haar : Measure ↥I.K).real Set.univ ^ 2 * (‖v‖ ^ 2 * I.xi g) := by
  set V := (Measure.haar : Measure ↥I.K).real Set.univ with hV
  have hV0 : 0 < V := I.haar_K_toReal_pos
  have hΞ := I.xi_pos g
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- approximate the coefficient on the compact set `K g K ∪ {1}`
  set ε := η / (V ^ 2 * (I.xi g + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hS : IsCompact (insert 1 (Set.range fun k : ↥I.K × ↥I.K => (k.1 * g * k.2 : G))) :=
    (isCompact_range (by fun_prop)).insert 1
  obtain ⟨n, f, hf, hfs, happ⟩ := exists_regCoeff_approx hπ v hS hε
  have hreg : ∀ i, Continuous (regCoeff (f i)) := fun i =>
    continuous_regCoeff ((hf i).memLp_of_hasCompactSupport (hfs i))
  -- the value at `1` controls the norms
  have hone : ∑ i, ∫ x, ‖f i x‖ ^ 2 ∂Measure.haar ≤ ‖v‖ ^ 2 + ε := by
    have h := happ 1 (Set.mem_insert _ _)
    simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, regCoeff_one,
      inner_self_eq_norm_sq_to_K] at h
    rw [← Complex.ofReal_sum] at h
    have h' : ‖((‖v‖ ^ 2 - ∑ i, ∫ x, ‖f i x‖ ^ 2 ∂Measure.haar : ℝ) : ℂ)‖ < ε := by
      push_cast at h ⊢; exact h
    rw [Complex.norm_real, Real.norm_eq_abs] at h'
    linarith [(abs_lt.1 h').1]
  -- integrate the pointwise estimate
  have hπc : Continuous fun k : ↥I.K × ↥I.K => ‖⟪π.ρ (k.1 * g * k.2) v, v⟫_ℂ‖ :=
    (((π.strongCont v).comp (by fun_prop : Continuous fun k : ↥I.K × ↥I.K =>
      (k.1 * g * k.2 : G))).inner continuous_const).norm
  have hfc : ∀ i, Continuous fun k : ↥I.K × ↥I.K => ‖regCoeff (f i) (k.1 * g * k.2)‖ := fun i =>
    ((hreg i).comp (by fun_prop)).norm
  calc _ = ∫ k : ↥I.K × ↥I.K, ‖⟪π.ρ (k.1 * g * k.2) v, v⟫_ℂ‖
          ∂((Measure.haar : Measure ↥I.K).prod Measure.haar) :=
        (integral_prod _ (I.integrable_K_prod_K hπc)).symm
    _ ≤ ∫ k : ↥I.K × ↥I.K, (∑ i, ‖regCoeff (f i) (k.1 * g * k.2)‖ + ε)
          ∂((Measure.haar : Measure ↥I.K).prod Measure.haar) := by
        refine integral_mono (I.integrable_K_prod_K hπc) (I.integrable_K_prod_K (by fun_prop))
          fun k => ?_
        have h := happ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
        have h' := norm_sub_norm_le ⟪π.ρ (k.1 * g * k.2) v, v⟫_ℂ
          (∑ i, regCoeff (f i) (k.1 * g * k.2))
        have h'' := norm_sum_le Finset.univ fun i => regCoeff (f i) (k.1 * g * k.2 : G)
        dsimp only at h ⊢
        linarith
    _ = ∑ i, ∫ k₁ : ↥I.K, ∫ k₂ : ↥I.K, ‖regCoeff (f i) (k₁ * g * k₂)‖
          ∂Measure.haar ∂Measure.haar + V ^ 2 * ε := by
        rw [integral_add (I.integrable_K_prod_K (by fun_prop)) (integrable_const _),
          integral_finsetSum _ fun i _ => I.integrable_K_prod_K (hfc i), integral_const,
          ← Set.univ_prod_univ, measureReal_prod_prod]
        simp only [fun i => integral_prod _ (I.integrable_K_prod_K (hfc i)), smul_eq_mul, sq, hV]
    _ ≤ ∑ i, V ^ 2 * ((∫ x, ‖f i x‖ ^ 2 ∂Measure.haar) * I.xi g) + V ^ 2 * ε := by
        gcongr with i
        exact I.herz_majoration (hf i) (hfs i) g
    _ = V ^ 2 * ((∑ i, ∫ x, ‖f i x‖ ^ 2 ∂Measure.haar) * I.xi g + ε) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ V ^ 2 * ((‖v‖ ^ 2 + ε) * I.xi g + ε) := by gcongr
    _ = V ^ 2 * (‖v‖ ^ 2 * I.xi g) + η := by rw [hεdef]; field_simp; ring

namespace IwasawaPair

/-- **Coefficients of `K'`-fixed vectors are bounded by `Ξ`** (Thesis (3.1.2.3); BP (2.2.3), p. 43),
uniformly in the representation: for `K'` open there is a constant `C` with
`|⟨π(g) v, w⟩| ≤ C ‖v‖ ‖w‖ Ξ(g)` for all `π` weakly contained in the regular representation, all
`v, w ∈ π^{K'}` and all `g`. -/
theorem exists_norm_coeff_le [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaPair G) {K' : Subgroup G} (hK' : IsOpen (K' : Set G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : UnitaryRep G, WeaklyContainedIn π (leftRegular G) →
      ∀ v ∈ fixedSpace π K', ∀ w ∈ fixedSpace π K', ∀ g : G,
        ‖⟪π.ρ g v, w⟫_ℂ‖ ≤ C * ‖v‖ * ‖w‖ * I.xi g := by
  set V := (Measure.haar : Measure ↥I.K).real Set.univ
  -- `L = K' ∩ K` has positive volume `m` in `K`
  set L : Set ↥I.K := (↑) ⁻¹' (K' : Set G)
  have hL : IsOpen L := hK'.preimage continuous_subtypeVal
  set m := (Measure.haar : Measure ↥I.K).real L
  have hm : 0 < m := ENNReal.toReal_pos (hL.measure_pos _ ⟨1, K'.one_mem⟩).ne' (measure_ne_top _ _)
  refine ⟨2 * (V ^ 2 / m ^ 2), by positivity, fun π hπ v hv w hw g => ?_⟩
  -- the diagonal case: the integrand over `K × K` is constant on `L × L`
  have hdiag : ∀ x ∈ fixedSpace π K', ‖⟪π.ρ g x, x⟫_ℂ‖ ≤ V ^ 2 / m ^ 2 * I.xi g * ‖x‖ ^ 2 := by
    intro x hx
    have hconst : ∀ k₁ ∈ L, ∀ k₂ ∈ L, ⟪π.ρ (k₁ * g * k₂) x, x⟫_ℂ = ⟪π.ρ g x, x⟫_ℂ := by
      intro k₁ hk₁ k₂ hk₂
      have h : ⟪π.ρ k₁ (π.ρ g x), π.ρ k₁ x⟫_ℂ = _ := π.isUnitary.inner_map_map (k₁ : G) _ _
      rw [hx k₁ hk₁] at h
      rw [map_mul, map_mul]
      change ⟪π.ρ k₁ (π.ρ g (π.ρ k₂ x)), x⟫_ℂ = _
      rw [hx k₂ hk₂, h]
    have hc : Continuous fun k : ↥I.K × ↥I.K => ‖⟪π.ρ (k.1 * g * k.2) x, x⟫_ℂ‖ :=
      (((π.strongCont x).comp (by fun_prop : Continuous fun k : ↥I.K × ↥I.K =>
        (k.1 * g * k.2 : G))).inner continuous_const).norm
    have hi : Integrable _ ((Measure.haar : Measure ↥I.K).prod Measure.haar) :=
      I.integrable_K_prod_K hc
    have h := hπ.integral_norm_coeff_le I x g
    rw [← integral_prod _ hi] at h
    have h' := (setIntegral_le_integral (s := L ×ˢ L) hi
      (.of_forall fun _ => norm_nonneg _)).trans h
    rw [setIntegral_congr_fun (hL.measurableSet.prod hL.measurableSet)
      (g := fun _ => ‖⟪π.ρ g x, x⟫_ℂ‖) fun k hk => congrArg norm (hconst _ hk.1 _ hk.2),
      setIntegral_const, measureReal_prod_prod, smul_eq_mul] at h'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  refine (norm_inner_map_le_of_norm_inner_map_self_le _ _ hdiag hv hw).trans_eq ?_
  ring

/-- **Coefficients of smooth vectors are bounded by `Ξ`** (Thesis (3.1.2.3); BP (2.2.3), p. 43): if
`π` is weakly contained in the regular representation and `v`, `w` are smooth, then
`|⟨π(g) v, w⟩| ≤ C Ξ(g)`. -/
theorem exists_norm_coeff_le_of_mem_smoothVectors [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaPair G) {π : UnitaryRep G} (hπ : WeaklyContainedIn π (leftRegular G)) {v w : π.H}
    (hv : v ∈ smoothVectors π) (hw : w ∈ smoothVectors π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ‖⟪π.ρ g v, w⟫_ℂ‖ ≤ C * I.xi g := by
  obtain ⟨U₁, hU₁, h₁⟩ := (mem_smoothVectors_iff π).1 hv
  obtain ⟨U₂, hU₂, h₂⟩ := (mem_smoothVectors_iff π).1 hw
  obtain ⟨C, hC, h⟩ := I.exists_norm_coeff_le (K' := U₁ ⊓ U₂) (hU₁.inter hU₂)
  exact ⟨C * ‖v‖ * ‖w‖, by positivity, h π hπ v (fun k hk => h₁ k hk.1) w fun k hk => h₂ k hk.2⟩

end IwasawaPair

end GSpinGGP
