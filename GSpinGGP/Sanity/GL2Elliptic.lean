/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralizerQuotientCompact
import GSpinGGP.Sanity.AxiomRedTeam.BPRegNilVanish
import GSpinGGP.Sanity.GL2IsMx
import GSpinGGP.TraceFormula.WeakCartan

/-!
# An elliptic regular element of `GSpin₃ ≅ GL₂`

For the datum `gl2Data` (`W = 0`, `V` split of dimension `3`) and `e ∈ F^×` not a square, the
product `j = z₀ · w`, `w = z₋₁ − e ½ z₁`, of two orthogonal vectors satisfies `j² = e`; it
generates the quadratic extension `F(√e)` in `C⁺(V) ≅ M₂(F)`, so `inr j` is an elliptic regular
element (`gl2Ell_mem_ellRegSet`).  Hence `G_ell,reg(F)` is nonempty for a group with a proper
parabolic subgroup (`gl2_ellRegSet_nonempty`).

`σ = P(j)` is `−1` on the anisotropic plane `⟨z₀, w⟩` and `1` on its orthogonal line.  A skew map
commuting with `σ` is a multiple of one map (`gl2_skew_apply`), so `𝔤_j` is abelian.  An isometry
commuting with `σ` preserves the form on the plane and on the line (`gl2_plane_apply`), so it is
bounded, and the centralizer of `j` is compact modulo scalars (`GGPData.exists_isCompact_lift`).

Nothing here uses an axiom or `sorry`.
-/

noncomputable section

open Module GSpinGGP.Sanity CliffordAlgebra

set_option linter.style.numericProjections false

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (gl2Data (F := F))

local notation "𝐟" => (gl2Basis (F := F))

private theorem gl2_Q_w (e : Fˣ) : (𝔾).QV (𝐟 0 - (e : F) • 𝐟 2) = -(e : F) := by
  rw [gl2_QV_eq]; simp

/-- **The element `j = z₀ w`**, `w = z₋₁ − e ½ z₁`, of `GSpin(V)`; `j² = e` (`gl2Ell_sq`). -/
def gl2Ell (e : Fˣ) : GSpin (𝔾).QV :=
  gspinPair (𝔾).QV gl2_Q_one (w := 𝐟 0 - (e : F) • 𝐟 2) (by rw [gl2_Q_w]; simp)

theorem gl2Ell_sq (e : Fˣ) :
    ((gl2Ell e : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
      ((gl2Ell e : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) =
        algebraMap F _ (e : F) := by
  have h1 : (𝔾).QV (𝐟 1) = 1 := by rw [gl2_QV_eq]; simp
  have hp : QuadraticMap.polar (𝔾).QV ((𝐟 0) - (e : F) • 𝐟 2) (𝐟 1) = 0 := by
    rw [gl2_polar]; simp
  have hs := ι_mul_ι_add_swap (Q := (𝔾).QV) ((𝐟 0) - (e : F) • 𝐟 2) (𝐟 1)
  rw [hp, RingHom.map_zero] at hs
  change ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 0 - (e : F) • 𝐟 2) *
    (ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 0 - (e : F) • 𝐟 2)) = _
  set a := ι (𝔾).QV (𝐟 1)
  set b := ι (𝔾).QV (𝐟 0 - (e : F) • 𝐟 2)
  have ha : a * a = 1 := by rw [ι_sq_scalar, h1, map_one]
  have hb : b * b = -algebraMap F _ (e : F) := by rw [ι_sq_scalar, gl2_Q_w, map_neg]
  calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
    _ = -(a * a) * (b * b) := by rw [eq_neg_of_add_eq_zero_left hs]; simp only [mul_neg,
        neg_mul, mul_assoc]
    _ = _ := by rw [ha, hb]; simp

open Polynomial in
theorem gl2Ell_isSS {e : Fˣ} (he : ¬ IsSquare (e : F)) :
    IsSS F ((((𝔾).inr (gl2Ell e) : ↥(𝔾).G) : (𝔾).ambientˣ) : (𝔾).ambient) := by
  have he1 : (1 : F) - e ≠ 0 := fun h => he ⟨1, by rw [one_mul]; exact (sub_eq_zero.1 h).symm⟩
  have hsep : (X ^ 2 - C (e : F)).Separable :=
    separable_X_pow_sub_C (n := 2) (e : F) (by simp) e.ne_zero
  have hcop : IsCoprime (X - C (1 : F)) (X ^ 2 - C (e : F)) := by
    refine ⟨-C ((1 - (e : F))⁻¹) * (X + 1), C ((1 - (e : F))⁻¹), ?_⟩
    have : C ((1 - (e : F))⁻¹) * (1 - C (e : F)) = 1 := by
      rw [← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ he1]
    rw [C_1]
    linear_combination this
  refine isSS_of_aeval_eq_zero (p := (X - C 1) * (X ^ 2 - C (e : F)))
    (separable_X_sub_C.mul hsep hcop).squarefree ?_
  rw [gl2_inr_val]
  simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, map_one]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_mul, Prod.snd_sub, Prod.algebraMap_apply, pow_two, gl2Ell_sq,
      sub_self, mul_zero, Prod.snd_zero]

/-- `σ = P(j)` in the coordinates of `𝐟`. -/
theorem gl2Ell_repr (e : Fˣ) (x : (𝔾).V) (i : Fin 3) :
    𝐟.repr (specP (𝔾).QV (gl2Ell e) x) i =
      ![(e : F)⁻¹ * 𝐟.repr x 2, -𝐟.repr x 1, (e : F) * 𝐟.repr x 0] i := by
  have h1 : (𝔾).QV (𝐟 1) = 1 := by rw [gl2_QV_eq]; simp
  have he := e.ne_zero
  change 𝐟.repr ((specP (𝔾).QV (gl2Ell e) : (𝔾).V →ₗ[F] (𝔾).V) x) i = _
  rw [gl2Ell, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply, quadReflection_apply,
    h1, gl2_Q_w, gl2_polar, gl2_polar]
  fin_cases i <;> simp <;> field_simp <;> ring

/-! ## The Lie centralizer is abelian -/

/-- The basis `z₀`, `w = z₋₁ − e ½ z₁`, `v = z₋₁ + e ½ z₁` recovers `𝐟`. -/
private theorem gl2_ext_of_eq (e : Fˣ) {M₁ M₂ : Module.End F (𝔾).V} (h1 : M₁ (𝐟 1) = M₂ (𝐟 1))
    (hw : M₁ (𝐟 0 - (e : F) • 𝐟 2) = M₂ (𝐟 0 - (e : F) • 𝐟 2))
    (hv : M₁ (𝐟 0 + (e : F) • 𝐟 2) = M₂ (𝐟 0 + (e : F) • 𝐟 2)) : M₁ = M₂ := by
  have he := e.ne_zero
  have e0 : 𝐟 0 = (2 : F)⁻¹ • ((𝐟 0 - (e : F) • 𝐟 2) + (𝐟 0 + (e : F) • 𝐟 2)) := by
    rw [sub_add_add_cancel, ← two_smul F, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have e2 : 𝐟 2 = (2 * (e : F))⁻¹ • ((𝐟 0 + (e : F) • 𝐟 2) - (𝐟 0 - (e : F) • 𝐟 2)) := by
    rw [add_sub_sub_cancel, ← two_smul F, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero he), one_smul]
  refine 𝐟.ext fun i => ?_
  fin_cases i
  · change M₁ (𝐟 0) = M₂ (𝐟 0)
    rw [e0, map_smul, map_smul, map_add M₁ (_ - _) (_ + _), map_add M₂ (_ - _) (_ + _), hw, hv]
  · exact h1
  · change M₁ (𝐟 2) = M₂ (𝐟 2)
    rw [e2, map_smul, map_smul, map_sub M₁ (_ + _) (_ - _), map_sub M₂ (_ + _) (_ - _), hw,
      hv]

/-- **A skew map commuting with `σ = P(j)`** is `τ M₀`, with `M₀ z₀ = w`, `M₀ w = e z₀`,
`M₀ v = 0`. -/
private theorem gl2_skew_apply (e : Fˣ) {M : Module.End F (𝔾).V}
    (hM : M ∈ soCent (𝔾).QV (specP (𝔾).QV (gl2Ell e) : Module.End F (𝔾).V)) :
    ∃ τ : F, M (𝐟 1) = τ • (𝐟 0 - (e : F) • 𝐟 2) ∧
      M (𝐟 0 - (e : F) • 𝐟 2) = (τ * e) • 𝐟 1 ∧ M (𝐟 0 + (e : F) • 𝐟 2) = 0 := by
  obtain ⟨hskew, hcomm⟩ := mem_soCent.mp hM
  have he := e.ne_zero
  have hpol : ∀ u w, QuadraticMap.polar (𝔾).QV (M u) w = -QuadraticMap.polar (𝔾).QV u (M w) := by
    intro u w
    have h := hskew u w
    simp only [QuadraticMap.associated_apply] at h
    have h2 : (⅟2 : F) ≠ 0 := by simp
    have := mul_left_cancel₀ h2 (h.trans (neg_mul_eq_mul_neg _ _))
    simpa [QuadraticMap.polar] using this
  have hσ : ∀ x i, 𝐟.repr (M (specP (𝔾).QV (gl2Ell e) x)) i =
      ![(e : F)⁻¹ * 𝐟.repr (M x) 2, -𝐟.repr (M x) 1, (e : F) * 𝐟.repr (M x) 0] i := fun x i => by
    rw [← gl2Ell_repr]
    exact congrArg (fun v => 𝐟.repr v i) (LinearMap.congr_fun hcomm x)
  have s1 : specP (𝔾).QV (gl2Ell e) (𝐟 1) = -𝐟 1 := by
    refine 𝐟.ext_elem fun i => ?_
    rw [gl2Ell_repr]; fin_cases i <;> simp
  have sw : specP (𝔾).QV (gl2Ell e) (𝐟 0 - (e : F) • 𝐟 2) = -(𝐟 0 - (e : F) • 𝐟 2) := by
    refine 𝐟.ext_elem fun i => ?_
    rw [gl2Ell_repr]; fin_cases i <;> simp
  have sv : specP (𝔾).QV (gl2Ell e) (𝐟 0 + (e : F) • 𝐟 2) = 𝐟 0 + (e : F) • 𝐟 2 := by
    refine 𝐟.ext_elem fun i => ?_
    rw [gl2Ell_repr]; fin_cases i <;> simp
  have a1 := hσ (𝐟 1) 0
  have aw := hσ (𝐟 0 - (e : F) • 𝐟 2) 0
  have av := hσ (𝐟 0 + (e : F) • 𝐟 2) 0
  have av1 := hσ (𝐟 0 + (e : F) • 𝐟 2) 1
  rw [s1, map_neg M] at a1
  rw [sw, map_neg M] at aw
  rw [sv] at av av1
  have p11 := hpol (𝐟 1) (𝐟 1)
  have pww := hpol (𝐟 0 - (e : F) • 𝐟 2) (𝐟 0 - (e : F) • 𝐟 2)
  have pvv := hpol (𝐟 0 + (e : F) • 𝐟 2) (𝐟 0 + (e : F) • 𝐟 2)
  have p1w := hpol (𝐟 1) (𝐟 0 - (e : F) • 𝐟 2)
  simp only [gl2_polar] at p11 pww pvv p1w
  set m1 := M (𝐟 1)
  set mw := M (𝐟 0 - (e : F) • 𝐟 2)
  set mv := M (𝐟 0 + (e : F) • 𝐟 2)
  simp at a1 aw av av1 p11 pww pvv p1w
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  field_simp at a1 aw av
  have r11 : 𝐟.repr m1 1 = 0 := by
    have : (4 : F) * 𝐟.repr m1 1 = 0 := by linear_combination p11
    simpa using this
  have rv1 : 𝐟.repr mv 1 = 0 := by
    have : (2 : F) * 𝐟.repr mv 1 = 0 := by linear_combination av1
    simpa using this
  have rw0 : 𝐟.repr mw 0 = 0 := by
    have : (4 * (e : F)) * 𝐟.repr mw 0 = 0 := by linear_combination (-1 : F) * pww - 2 * aw
    simpa using this
  have rv0 : 𝐟.repr mv 0 = 0 := by
    have : (4 * (e : F)) * 𝐟.repr mv 0 = 0 := by linear_combination pvv + 2 * av
    simpa using this
  refine ⟨𝐟.repr m1 0, 𝐟.ext_elem fun i => ?_, 𝐟.ext_elem fun i => ?_, 𝐟.ext_elem fun i => ?_⟩
  · fin_cases i
    · simp
    · simp [r11]
    · simp; linear_combination (-1 : F) * a1
  · fin_cases i
    · simp [rw0]
    · simp; linear_combination (1/2 : F) * p1w + (1/2 : F) * a1
    · simp; rw [rw0] at aw; linear_combination (-1 : F) * aw
  · fin_cases i
    · simp [rv0]
    · simp [rv1]
    · simp; rw [rv0] at av; linear_combination (-1 : F) * av

/-- `inr j` is regular semisimple. -/
theorem gl2Ell_mem_regularSet {e : Fˣ} (he : ¬ IsSquare (e : F)) :
    (𝔾).inr (gl2Ell e) ∈ regularSet (𝔾).G (𝔾).lie := by
  refine ⟨gl2Ell_isSS he, ?_⟩
  rw [isLieAbelian_iff_forall_commute]
  intro X₁ h₁ X₂ h₂
  rw [mem_lieCentralizer_prod (𝔤₁ := gspin (𝔾).QW) (𝔤₂ := gspin (𝔾).QV) (fun _ => Iff.rfl),
    gl2_inr_val] at h₁ h₂
  obtain ⟨hX₁, hx₁⟩ := mem_lieCentralizer.mp h₁.2
  obtain ⟨hX₂, hx₂⟩ := mem_lieCentralizer.mp h₂.2
  obtain ⟨τ₁, a₁, b₁, c₁⟩ := gl2_skew_apply e
    (mem_soCent.2 ⟨bform_adV hX₁, ((commute_iff_adV (𝔾).nondeg_QV _ hX₁).mp hx₁).symm⟩)
  obtain ⟨τ₂, a₂, b₂, c₂⟩ := gl2_skew_apply e
    (mem_soCent.2 ⟨bform_adV hX₂, ((commute_iff_adV (𝔾).nondeg_QV _ hX₂).mp hx₂).symm⟩)
  refine Prod.ext (toyData_cliffW_comm (K := F) X₁.1 X₂.1).eq
    (commute_of_adV_commute (𝔾).nondeg_QV hX₁ hX₂ (gl2_ext_of_eq e ?_ ?_ ?_))
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, a₁, a₂, map_smul, map_smul, b₁, b₂, smul_smul,
      smul_smul]
    congr 1; ring
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, b₁, b₂, map_smul, map_smul, a₁, a₂, smul_smul,
      smul_smul]
    congr 1; ring
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, c₁, c₂, map_zero, map_zero]

/-! ## The centralizer is compact modulo scalars -/

/-- An isometry commuting with `σ = P(j)` preserves `x₁² − e ((x₀ − e⁻¹ x₂)/2)²`, the form on the
plane, and `((x₀ + e⁻¹ x₂)/2)²`: these are combinations of `Q(x)` and `⟨x, σ x⟩`. -/
private theorem gl2_plane_apply (e : Fˣ) {g : GSpin (𝔾).QV} (hg : Commute g (gl2Ell e))
    (x : (𝔾).V) :
    let y := specP (𝔾).QV g x
    𝐟.repr y 1 ^ 2 - (e : F) * ((𝐟.repr y 0 - (e : F)⁻¹ * 𝐟.repr y 2) / 2) ^ 2 =
        𝐟.repr x 1 ^ 2 - (e : F) * ((𝐟.repr x 0 - (e : F)⁻¹ * 𝐟.repr x 2) / 2) ^ 2 ∧
      ((𝐟.repr y 0 + (e : F)⁻¹ * 𝐟.repr y 2) / 2) ^ 2 =
        ((𝐟.repr x 0 + (e : F)⁻¹ * 𝐟.repr x 2) / 2) ^ 2 := by
  intro y
  have he := e.ne_zero
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hQ : (𝔾).QV y = (𝔾).QV x := specP_isometry g x
  have hσ : specP (𝔾).QV (gl2Ell e) y = specP (𝔾).QV g (specP (𝔾).QV (gl2Ell e) x) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← hg.eq, map_mul, mul_apply_eq_comp]
  have hp : QuadraticMap.polar (𝔾).QV y (specP (𝔾).QV (gl2Ell e) y) =
      QuadraticMap.polar (𝔾).QV x (specP (𝔾).QV (gl2Ell e) x) := by
    rw [hσ]
    simp only [QuadraticMap.polar, y, ← map_add, specP_isometry]
  rw [gl2_QV_eq, gl2_QV_eq] at hQ
  simp only [gl2_polar, gl2Ell_repr] at hp
  simp at hp
  field_simp at hp ⊢
  constructor
  · linear_combination (2 * (e : F)) * hQ - hp
  · linear_combination (2 * (e : F)) * hQ + hp

/-- **`P(Z(j))` is bounded**, as `a² − e b²` is anisotropic. -/
private theorem gl2_exists_bound {e : Fˣ} (he : ¬ IsSquare (e : F)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g : GSpin (𝔾).QV, Commute g (gl2Ell e) → ∀ x : (𝔾).V,
      ‖specP (𝔾).QV g x‖ ≤ B * ‖x‖ := by
  have := FiniteDimensional.proper F (F × F)
  have he0 := e.ne_zero
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  -- the form `a² − e b²`
  let N : QuadraticForm F (F × F) :=
    QuadraticMap.sq.comp (LinearMap.fst F F F) -
      (e : F) • QuadraticMap.sq.comp (LinearMap.snd F F F)
  have hN : ∀ p, N p = p.1 ^ 2 - e * p.2 ^ 2 := fun p => by simp [N, pow_two]
  have hNa : N.Anisotropic := by
    rintro ⟨a, b⟩ h
    rw [hN] at h
    have hb : b = 0 := by
      by_contra hb
      refine he ⟨a / b, ?_⟩
      field_simp
      linear_combination -h
    subst hb
    have ha : a = 0 := by simpa using h
    rw [ha]; rfl
  obtain ⟨c, hc, hcle⟩ := hNa.exists_pos_mul_norm_sq_le
    (by
        rw [show (N : F × F → F) = fun p => p.1 ^ 2 - (e : F) * p.2 ^ 2 from funext hN]
        fun_prop)
  -- coordinates on the plane and on the line
  let T : (𝔾).V →ₗ[F] F × F := (𝐟.coord 1).prod ((2 : F)⁻¹ • (𝐟.coord 0 - (e : F)⁻¹ • 𝐟.coord 2))
  let R : (𝔾).V →ₗ[F] F := (2 : F)⁻¹ • (𝐟.coord 0 + (e : F)⁻¹ • 𝐟.coord 2)
  have hT : ∀ x, T x = (𝐟.repr x 1, (𝐟.repr x 0 - (e : F)⁻¹ * 𝐟.repr x 2) / 2) := fun x => by
    simp [T, div_eq_inv_mul]
  have hR : ∀ x, R x = (𝐟.repr x 0 + (e : F)⁻¹ * 𝐟.repr x 2) / 2 := fun x => by
    simp [R, div_eq_inv_mul, mul_add]
  have hker : LinearMap.ker (T.prod R) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have hTx : T x = 0 := congrArg Prod.fst hx
    have hRx : R x = 0 := congrArg Prod.snd hx
    rw [hT, Prod.mk_eq_zero] at hTx
    rw [hR] at hRx
    obtain ⟨x1, x02⟩ := hTx
    have x0 : 𝐟.repr x 0 = 0 := by linear_combination x02 + hRx
    have x2 : 𝐟.repr x 2 = 0 := by
      have : (e : F)⁻¹ * 𝐟.repr x 2 = 0 := by linear_combination hRx - x02
      simpa using this
    refine 𝐟.ext_elem fun i => ?_
    fin_cases i <;> simp [x0, x1, x2]
  obtain ⟨K, -, hK⟩ := (T.prod R).exists_antilipschitzWith hker
  set A := ‖LinearMap.toContinuousLinearMap (T.prod R)‖
  have hA : ∀ x, ‖(T.prod R) x‖ ≤ A * ‖x‖ :=
    (LinearMap.toContinuousLinearMap (T.prod R)).le_opNorm
  set D : ℝ := 1 + (1 + ‖(e : F)‖) / c
  have hD0 : 0 ≤ (1 + ‖(e : F)‖) / c := by positivity
  have hD : 1 ≤ D := le_add_of_nonneg_right hD0
  have hD' : 0 ≤ D := zero_le_one.trans hD
  refine ⟨max 1 (K * (D * A)), le_max_left _ _, fun g hg x => ?_⟩
  obtain ⟨hq, hr⟩ := gl2_plane_apply e hg x
  set y := specP (𝔾).QV g x
  have hq' : N (T y) = N (T x) := by rw [hN, hN, hT, hT]; exact hq
  have hr' : ‖R y‖ = ‖R x‖ := by
    have h : ‖R y‖ ^ 2 = ‖R x‖ ^ 2 := by rw [← norm_pow, ← norm_pow, hR, hR]; exact congrArg _ hr
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hNle : ‖N (T x)‖ ≤ (1 + ‖(e : F)‖) * ‖T x‖ ^ 2 := by
    rw [hN]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_pow, add_mul, one_mul]
    gcongr
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hTle : ‖T y‖ ≤ D * ‖T x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h1 : c * ‖T y‖ ^ 2 ≤ (1 + ‖(e : F)‖) * ‖T x‖ ^ 2 := (hcle _).trans (hq' ▸ hNle)
    calc ‖T y‖ ^ 2 ≤ (1 + ‖(e : F)‖) / c * ‖T x‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]; exact h1
      _ ≤ D ^ 2 * ‖T x‖ ^ 2 := by
          gcongr
          exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hD two_ne_zero)
      _ = (D * ‖T x‖) ^ 2 := (mul_pow _ _ _).symm
  have hL : ‖(T.prod R) y‖ ≤ D * ‖(T.prod R) x‖ := by
    refine max_le (hTle.trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left (norm_fst_le ((T.prod R) x)) hD'
    · change ‖R y‖ ≤ _
      rw [hr']
      exact (norm_snd_le ((T.prod R) x)).trans (le_mul_of_one_le_left (norm_nonneg _) hD)
  have hy : ‖y‖ ≤ K * ‖(T.prod R) y‖ := by
    have h := hK.le_mul_dist y 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at h
  calc ‖y‖ ≤ K * (D * (A * ‖x‖)) := hy.trans (by gcongr; exact hL.trans (by gcongr; exact hA x))
    _ = K * (D * A) * ‖x‖ := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **`inr j` is elliptic regular** for `e` not a square. -/
theorem gl2Ell_mem_ellRegSet {e : Fˣ} (he : ¬ IsSquare (e : F)) :
    (𝔾).inr (gl2Ell e) ∈ (𝔾).ellRegSet := by
  refine ⟨gl2Ell_mem_regularSet he, ?_⟩
  obtain ⟨B, hB, hBg⟩ := gl2_exists_bound he
  obtain ⟨K, hK, hKg⟩ := (𝔾).exists_isCompact_lift (1 + Real.log B)
  refine isCompact_image_mk_centralizer_of_forall_eq_mul _ _ hK fun s hs => ?_
  have hs' : Commute ((𝔾).snd s) (gl2Ell e) := by
    have h := hs.map (𝔾).snd
    rwa [snd_inr] at h
  have hle : (𝔾).logNormSO ((𝔾).Pbar s) ≤ 1 + Real.log B := by
    refine add_le_add_right (Real.log_le_log (lt_max_of_lt_left
      (zero_lt_one.trans_le (one_le_glMaxNorm _))) (max_le ?_ ?_)) _
    · have h0 : ∀ v : Fin (𝔾).m → F, v = 0 := fun v => funext fun i => i.elim0
      exact glMaxNorm_le_of_bound _ hB (fun v => by rw [h0 v, map_zero]; simp)
        fun v => by rw [h0 v, map_zero]; simp
    · refine glMaxNorm_le_of_bound _ hB (hBg _ hs') fun v => ?_
      have := hBg _ hs'.inv_left v
      rwa [map_inv] at this
  obtain ⟨z, hz, hzs⟩ := hKg s hle
  have hzc := (𝔾).AG_le_center ((𝔾).scalars_le_AG hz)
  refine ⟨z * s, hzs, z⁻¹, (𝔾).AG.inv_mem ((𝔾).scalars_le_AG hz), fun r => ?_, ?_⟩
  · exact (show Commute z r from (Subgroup.mem_center_iff.1 hzc r).symm).inv_left
  · rw [← Subgroup.mem_center_iff.1 hzc s, mul_inv_cancel_right]

/-- **`G_ell,reg(F)` is nonempty for `GSpin₃ ≅ GL₂`.** -/
theorem gl2_ellRegSet_nonempty : ((𝔾).ellRegSet).Nonempty := by
  obtain ⟨e, he0, he⟩ := AxiomRedTeam.exists_not_isSquare_padic (F := F)
  exact ⟨_, gl2Ell_mem_ellRegSet (e := Units.mk0 e he0) he⟩

end GSpinGGP.GGPData
