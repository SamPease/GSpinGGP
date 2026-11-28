/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsometryGradingBound
import GSpinGGP.TraceFormula.RegularCentralizer
import GSpinGGP.GGP.LatticeK
import GSpinGGP.GGP.WtSpan
import GSpinGGP.GGP.MovedAniso

/-!
# The minimal Levi subgroup `M(x)` of a regular semisimple element

For `x ∈ G_reg(F)`, `G = GSpin(W) × GSpin(V)`, the split gradings of `P(x_W)` and `P(x_V)`
(`exists_isIsometryGrading`) give a reduced Levi datum `L` with `x ∈ L.M` and `G_x(F)` compact
modulo `A_M(F)` (`exists_isMx_aux`; Beuzart-Plessis, Astérisque 418, §5.2; Waldspurger, Compos.
Math. 146 (2010), §2.3).  This is `ReducedLeviDatum.exists_isMx` (`TraceFormula/ThetaFBP.lean`).

* `x ∈ M`: `P(x)` preserves the weight spaces of the gradings.
* Reduced: the weight-`0` spaces carry no `P(x)`-stable isotropic line, and `P(x)` has
  determinant `1` on them (determinant duality of the other weight spaces), so they are not
  hyperbolic planes (`not_isHypPlane_wtSpan_zero`).
* Compactness: for `g ∈ G_x(F)` there is `a ∈ A_M(F) ∩ G_x(F)` (the square of a cocharacter lift,
  `exists_wtScalar_normalize`) with `P(a g)` normalized on one vector of each positive weight
  space; then `P(a g)` is bounded (`exists_norm_le_of_isIsometryGrading`), and the bounded part of
  `G(F)` is compact modulo the central scalars (`exists_isCompact_lift`).
-/

noncomputable section

open Module Submodule Set Filter Topology

namespace GSpinGGP

section Diag

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {ι : Type*} {b : Basis ι F V} {wt : ι → ℤ}

/-- An element acting on each basis vector `bⱼ` by `t(wtⱼ)` acts on the weight space `V_w` by
`t(w)`. -/
theorem apply_of_mem_wtSpan_of_diag {f : V →ₗ[F] V} {t : ℤ → F}
    (hf : ∀ j, f (b j) = t (wt j) • b j) {w : ℤ} {v : V} (hv : v ∈ wtSpan b wt w) :
    f v = t w • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, hj, rfl⟩ := hv
    rw [hf, show wt j = w from hj]
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
  | smul c x _ h => rw [map_smul, h, smul_comm]

omit [AddCommGroup V] [Module F V] in
/-- A homogeneous vector lies in its weight space. -/
theorem mem_wtSpan_of_isHomog {V : Type*} [AddCommGroup V] [Module F V] {b : Basis ι F V}
    {x : V} {w : ℤ} (hx : IsHomog b wt x w) : x ∈ wtSpan b wt w :=
  b.mem_span_image.2 fun i hi => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hi) (hx i h)

/-- `∑ᵢ f(wtᵢ) = 0` for an odd `f` when the weights `w` and `−w` have the same multiplicity. -/
theorem sum_odd_wt_eq_zero {ι : Type*} [Fintype ι] {wt : ι → ℤ}
    (hcard : ∀ w, Fintype.card {i // wt i = -w} = Fintype.card {i // wt i = w}) (f : ℤ → ℤ)
    (hf : ∀ w, f (-w) = -f w) : ∑ i, f (wt i) = 0 := by
  classical
  have hcard' : ∀ w, (Finset.univ.filter fun i => wt i = -w).card =
      (Finset.univ.filter fun i => wt i = w).card := fun w => by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, hcard]
  have hf0 : f 0 = 0 := by have := hf 0; rw [neg_zero] at this; omega
  rw [Finset.sum_comp]
  refine Finset.sum_involution (fun w _ => -w) (fun w _ => ?_) (fun w _ hne => ?_)
    (fun w hw => ?_) (fun w _ => neg_neg w)
  · rw [hcard', hf, smul_neg, add_neg_cancel]
  · intro h
    have : w = 0 := by omega
    subst this
    exact hne (by rw [hf0, smul_zero])
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw
    have hpos : 0 < (Finset.univ.filter fun i => wt i = -w).card := by
      rw [hcard']
      exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩

end Diag

/-! ## The weight-`0` space is not a hyperbolic plane -/

section Reduced

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι K V} {wt : ι → ℤ}

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- **Determinant of a weight-preserving map**: the product of the determinants of its diagonal
blocks (`Matrix.BlockTriangular.det`). -/
theorem det_eq_prod_toSquareBlock {A : V →ₗ[K] V} (hA : ∀ j, A (b j) ∈ wtSpan b wt (wt j)) :
    LinearMap.det A = ∏ a ∈ Finset.univ.image wt,
      ((LinearMap.toMatrix b b A).toSquareBlock wt a).det := by
  rw [← LinearMap.det_toMatrix b]
  refine Matrix.BlockTriangular.det fun i j hij => ?_
  rw [LinearMap.toMatrix_apply]
  exact isHomog_of_mem_wtSpan (hA j) i (ne_of_gt hij)

omit [Invertible (2 : K)] in
/-- A product over a set symmetric under `a ↦ −a` of factors with `f(a) f(−a) = 1` for `a ≠ 0` is
`f(0)`. -/
theorem prod_eq_of_mul_neg {S : Finset ℤ} (hS : ∀ a ∈ S, -a ∈ S) (h0 : 0 ∈ S) (f : ℤ → K)
    (hf : ∀ a ∈ S, a ≠ 0 → f a * f (-a) = 1) : ∏ a ∈ S, f a = f 0 := by
  rw [← Finset.mul_prod_erase S f h0]
  suffices h : ∏ a ∈ S.erase 0, f a = 1 by rw [h, mul_one]
  refine Finset.prod_involution (fun a _ => -a) (fun a ha => ?_) (fun a ha _ => ?_)
    (fun a ha => ?_) (fun a _ => neg_neg a)
  · exact hf a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  · have := Finset.ne_of_mem_erase ha; omega
  · exact Finset.mem_erase.2 ⟨by have := Finset.ne_of_mem_erase ha; omega,
      hS a (Finset.mem_of_mem_erase ha)⟩

/-- **The weight-`0` space of a split grading of `P(x₀)` is not a hyperbolic plane.**  On a
hyperbolic plane `V₀` with hyperbolic pair `f, f'`, an isometry fixing no isotropic line swaps
the lines `K f`, `K f'` and agrees with the reflection `r` in `f − β f'`; then the weight-`0`
blocks of `P(x₀)` and of `r` agree, while `det P(x₀) = 1` is the determinant of the weight-`0`
block (the other blocks pair to `1`, `det_toSquareBlockProp_neg_mul`) and `det r = −1` is the
determinant of its weight-`0` block (`r` is the identity on the other weight spaces). -/
theorem not_isHypPlane_wtSpan_zero (hQ : IsNondeg Q) (x0 : GSpin Q) {n : ℕ}
    (hg : IsIsometryGrading Q (specP Q x0 : Module.End K V) ⊤ b wt n) :
    ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype) := by
  intro hH
  set V0 := wtSpan b wt 0 with hV0def
  set s : V →ₗ[K] V := (specP Q x0 : V →ₗ[K] V) with hsdef
  have hwg : IsWtGrading Q b wt n := ⟨hg.orth, hg.sum_wt, hg.wt_le, hg.exists_wt_eq⟩
  have hfs := hwg.isFlagSplitting_flag hQ
  have hx0M : x0 ∈ flagLevi (Q := Q) b wt := mem_flagLevi_iff.2 fun j =>
    isHomog_of_mem_wtSpan (hg.invt (wt j) (Submodule.subset_span ⟨j, rfl, rfl⟩))
  -- a hyperbolic pair in `V₀`
  obtain ⟨h2, hnd, hw1⟩ := hH
  obtain ⟨U, hUi, hU1⟩ := exists_wittIndex (Q.comp V0.subtype)
  rw [hw1] at hU1
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U)
    (fun h => by rw [h, finrank_bot] at hU1; exact one_ne_zero hU1.symm)
  obtain ⟨u', hu'0, hpu⟩ := exists_hyperbolicPair_of_isotropic hnd hu0 (hUi u huU)
  set f : V := (u : V)
  set f' : V := (u' : V)
  have hfV : f ∈ V0 := u.2
  have hf'V : f' ∈ V0 := u'.2
  have hf : Q f = 0 := hUi u huU
  have hf' : Q f' = 0 := hu'0
  have hp : QuadraticMap.polar Q f f' = 1 := hpu
  have hdec : ∀ {v : V}, v ∈ V0 → v = QuadraticMap.polar Q f' v • f + QuadraticMap.polar Q f v • f' :=
    fun hv => eq_of_mem_hypPlane h2 hfV hf'V hf hf' hp hv
  have hff : QuadraticMap.polar Q f f = 0 := by rw [QuadraticMap.polar_self, hf, smul_zero]
  have hf'f' : QuadraticMap.polar Q f' f' = 0 := by rw [QuadraticMap.polar_self, hf', smul_zero]
  have hf'f : QuadraticMap.polar Q f' f = 1 := by rw [QuadraticMap.polar_comm, hp]
  have hQP : ∀ v, Q (s v) = Q v := specP_isometry x0
  have hpolP : ∀ v w, QuadraticMap.polar Q (s v) (s w) = QuadraticMap.polar Q v w := fun v w => by
    simp only [QuadraticMap.polar, ← map_add, hQP]
  have hQab : ∀ a c : K, Q (a • f + c • f') = a * c := fun a c => by
    rw [QuadraticMap.map_add Q (a • f) (c • f'), QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hf, hf', hp]
    simp
  set α := QuadraticMap.polar Q f' (s f)
  set β := QuadraticMap.polar Q f (s f)
  set γ := QuadraticMap.polar Q f' (s f')
  set δ := QuadraticMap.polar Q f (s f')
  have hsV0 : ∀ v ∈ V0, s v ∈ V0 := fun v hv => hg.invt 0 hv
  have hPf : s f = α • f + β • f' := hdec (hsV0 f hfV)
  have hPf' : s f' = γ • f + δ • f' := hdec (hsV0 f' hf'V)
  have hαβ : α * β = 0 := by rw [← hQab, ← hPf, hQP, hf]
  have hγδ : γ * δ = 0 := by rw [← hQab, ← hPf', hQP, hf']
  have hpol : α * δ + β * γ = 1 := by
    have h := hpolP f f'
    rw [hPf, hPf', hp] at h
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hff, hf'f', hp, hf'f,
      smul_eq_mul] at h
    linear_combination h
  -- `β ≠ 0`: otherwise `K f` is a stable isotropic line
  have hβ : β ≠ 0 := by
    intro hβ
    have hline := hg.aniso (K ∙ f) ?_ ?_ ?_
    · have h0 := Submodule.span_singleton_eq_bot.1 hline
      rw [h0, QuadraticMap.polar_zero_left] at hp
      exact zero_ne_one hp
    · rw [Module.End.mem_invtSubmodule, Submodule.span_singleton_le_iff_mem,
        Submodule.mem_comap]
      rw [hPf, hβ, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
    · rw [Submodule.span_singleton_le_iff_mem]; exact hfV
    · intro v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [QuadraticMap.map_smul, hf, smul_zero]
  have hα : α = 0 := (mul_eq_zero.1 hαβ).resolve_right hβ
  have hβγ : β * γ = 1 := by rw [hα, zero_mul, zero_add] at hpol; exact hpol
  have hδ : δ = 0 := (mul_eq_zero.1 hγδ).resolve_left (right_ne_zero_of_mul_eq_one hβγ)
  have hγ' : γ = β⁻¹ := eq_inv_of_mul_eq_one_right hβγ
  -- `P(x₀)` agrees with the reflection `r` on `V₀`
  set r := f - β • f' with hrdef
  have hQr : Q r = -β := by
    have : r = (1 : K) • f + (-β) • f' := by rw [hrdef, one_smul, neg_smul, sub_eq_add_neg]
    rw [this, hQab]; ring
  have hQr0 : Q r ≠ 0 := by rw [hQr]; exact neg_ne_zero.2 hβ
  have hrf : QuadraticMap.polar Q r f = -β := by
    rw [hrdef, QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, hff, hf'f]; simp
  have hrf' : QuadraticMap.polar Q r f' = 1 := by
    rw [hrdef, QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, hp, hf'f']; simp
  have hsf : quadReflection Q r f = β • f' := by
    rw [quadReflection_apply, hrf, hQr, hrdef, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hβ),
      one_smul]
    abel
  have hsf' : quadReflection Q r f' = β⁻¹ • f := by
    rw [quadReflection_apply, hrf', hQr, hrdef, one_smul, smul_sub, smul_smul,
      inv_neg, neg_mul, inv_mul_cancel₀ hβ]
    module
  have hsr : ∀ v ∈ V0, s v = quadReflection Q r v := by
    intro v hv
    rw [hdec hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hPf, hPf', hsf, hsf',
      hα, hδ, hγ', zero_smul, zero_add, zero_smul, add_zero]
  -- `r` is the identity on the other weight spaces
  have hrV0 : r ∈ V0 := V0.sub_mem hfV (V0.smul_mem _ hf'V)
  have hrfix : ∀ j, wt j ≠ 0 → quadReflection Q r (b j) = b j := by
    intro j hj
    refine quadReflection_apply_of_polar_eq_zero Q ?_
    rw [polar_eq_two_mul_bform, bform_comm, bform_basis_eq_zero_of_mem_span hg.orth
      (by simpa using hj) hrV0, mul_zero]
  have hbV0 : ∀ j, wt j = 0 → b j ∈ V0 := fun j hj => Submodule.subset_span ⟨j, hj, rfl⟩
  have hrw : ∀ j, quadReflection Q r (b j) ∈ wtSpan b wt (wt j) := by
    intro j
    by_cases hj : wt j = 0
    · rw [← hsr _ (hbV0 j hj), hj]; exact hsV0 _ (hbV0 j hj)
    · rw [hrfix j hj]; exact Submodule.subset_span ⟨j, rfl, rfl⟩
  have hsw : ∀ j, s (b j) ∈ wtSpan b wt (wt j) := fun j =>
    hg.invt (wt j) (Submodule.subset_span ⟨j, rfl, rfl⟩)
  -- the determinants
  have himg : ∀ a ∈ Finset.univ.image wt, -a ∈ Finset.univ.image wt := by
    intro a ha
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ha
    have hc := hfs.card_wt_neg hQ a
    have : 0 < Fintype.card {i // wt i = -a} := by
      rw [hc]; exact Fintype.card_pos_iff.2 ⟨⟨j, hj⟩⟩
    obtain ⟨⟨k, hk⟩⟩ := Fintype.card_pos_iff.1 this
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  have h0 : 0 ∈ Finset.univ.image wt := by
    by_contra h
    have : V0 = ⊥ := by
      rw [hV0def, wtSpan, Submodule.span_eq_bot]
      rintro _ ⟨j, hj, rfl⟩
      exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩) h
    rw [this, finrank_bot] at h2
    exact absurd h2 (by norm_num)
  have hdets : LinearMap.det s = ((LinearMap.toMatrix b b s).toSquareBlock wt 0).det := by
    rw [det_eq_prod_toSquareBlock hsw]
    refine prod_eq_of_mul_neg himg h0 _ fun a _ _ => ?_
    have := det_toSquareBlockProp_neg_mul hQ hfs hx0M a
    rw [mul_comm]; exact this
  have hdetr : LinearMap.det (quadReflection Q r) =
      ((LinearMap.toMatrix b b (quadReflection Q r)).toSquareBlock wt 0).det := by
    rw [det_eq_prod_toSquareBlock hrw, ← Finset.mul_prod_erase _ _ h0]
    suffices h : ∏ a ∈ (Finset.univ.image wt).erase 0,
        ((LinearMap.toMatrix b b (quadReflection Q r)).toSquareBlock wt a).det = 1 by
      rw [h, mul_one]
    refine Finset.prod_eq_one fun a ha => ?_
    have ha0 := Finset.ne_of_mem_erase ha
    have : (LinearMap.toMatrix b b (quadReflection Q r)).toSquareBlock wt a = 1 := by
      ext i j
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, LinearMap.toMatrix_apply]
      rw [hrfix j (by rw [j.2]; exact ha0), b.repr_self, Matrix.one_apply]
      rw [Finsupp.single_apply]
      by_cases h : i = j
      · subst h; simp
      · rw [ite_eq_right (fun h' => h (Subtype.ext h'.symm)), ite_eq_right h]
    rw [this, Matrix.det_one]
  have hblock : (LinearMap.toMatrix b b s).toSquareBlock wt 0 =
      (LinearMap.toMatrix b b (quadReflection Q r)).toSquareBlock wt 0 := by
    ext i j
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, LinearMap.toMatrix_apply]
    rw [hsr _ (hbV0 j j.2)]
  have h1 : LinearMap.det s = 1 := det_specP x0
  rw [hdets, hblock, ← hdetr, det_quadReflection hQr0] at h1
  have : (2 : K) = 0 := by linear_combination -h1
  exact two_ne_zero' K this

end Reduced

section Normalize

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
variable {Q : QuadraticForm F V}
variable {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ} {n : ℕ}

/-- **Normalizing an element of the centralizer by the split centre**: for a split grading of
`P(x₀)`, there is `R` such that every `y` commuting with `x₀` and preserving the weight spaces has
`a ∈ wtScalar` commuting with `x₀` with `glMaxNorm (P(a y)) ≤ R`.  Here `a = T²`, `T` a lift of
the cocharacter `ϖ^{m(w)}` on `V_w` (`m` odd), chosen so that `P(a y) e_w` has norm in
`[‖ϖ‖², 1)` for a fixed vector `e_w` of each positive weight space
(`exists_norm_le_of_isIsometryGrading`); `T x₀ T⁻¹ = ±x₀`, so `T²` commutes with `x₀`. -/
theorem exists_wtScalar_normalize (hQ : IsNondeg Q) (x0 : GSpin Q)
    (hg : IsIsometryGrading Q (specP Q x0 : Module.End F V) ⊤ b wt n) :
    ∃ R : ℝ, ∀ y : GSpin Q, Commute y x0 →
      (∀ w, ∀ v ∈ wtSpan b wt w, specP Q y v ∈ wtSpan b wt w) →
      ∃ a ∈ wtScalar Q b wt, Commute a x0 ∧ glMaxNorm (specP Q (a * y)) ≤ R := by
  classical
  have hwg : IsWtGrading Q b wt n := ⟨hg.orth, hg.sum_wt, hg.wt_le, hg.exists_wt_eq⟩
  have hcard := fun w => (hwg.isFlagSplitting_flag hQ).card_wt_neg hQ w
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one F
  have hϖne : ϖ ≠ 0 := norm_pos_iff.1 hϖ0
  set ρ : ℝ := ‖ϖ‖ ^ 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρdef]; nlinarith
  let e : ℤ → V := fun w => if h : ∃ i, wt i = w then b h.choose else 0
  have he' : ∀ w : ℤ, 0 < w → w ≤ n → e w ∈ wtSpan b wt w ∧ e w ≠ 0 := by
    intro w h1 h2
    have hex : ∃ i, wt i = w := hg.exists_wt_eq w h1 h2
    simp only [e, dite_eq_left hex]
    exact ⟨Submodule.subset_span ⟨hex.choose, hex.choose_spec, rfl⟩, b.ne_zero _⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_isIsometryGrading hQ hg e (fun w h1 h2 => (he' w h1 h2).1)
    hρ0
  obtain ⟨K, hK0, hK⟩ := exists_norm_inv_le (Q := Q) hQ
  refine ⟨max 1 (max C (K * C)), fun y hyx hyP => ?_⟩
  -- the scaling exponents
  have hm : ∀ w : ℤ, ∃ m : ℤ, 0 < w → w ≤ n → ρ ^ m * ‖specP Q y (e w)‖ ∈ Ico ρ 1 := by
    intro w
    by_cases hw : 0 < w ∧ w ≤ n
    · have hr : 0 < ‖specP Q y (e w)‖ :=
        norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (he' w hw.1 hw.2).2)
      obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hr (one_lt_inv_iff₀.2 ⟨hρ0, hρ1⟩)
      refine ⟨k + 1, fun _ _ => ⟨?_, ?_⟩⟩
      · rw [inv_zpow'] at hk1
        calc ρ = ρ ^ (k + 1) * ρ ^ (-k) := by
              rw [← zpow_add₀ hρ0.ne']; simp
          _ ≤ ρ ^ (k + 1) * ‖specP Q y (e w)‖ := by gcongr
      · rw [inv_zpow'] at hk2
        calc ρ ^ (k + 1) * ‖specP Q y (e w)‖ < ρ ^ (k + 1) * ρ ^ (-(k + 1)) := by gcongr
          _ = 1 := by rw [← zpow_add₀ hρ0.ne']; simp
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose M hM using hm
  let mf : ℤ → ℤ := fun w => if 0 < w then M w else if w < 0 then -M (-w) else 0
  have hmf : ∀ w, mf (-w) = -mf w := by
    intro w
    rcases lt_trichotomy w 0 with h | h | h
    · simp only [mf, ite_eq_right (show ¬ 0 < w by omega), ite_eq_left h, ite_eq_left (show 0 < -w by omega)]
      ring
    · subst h; simp [mf]
    · simp only [mf, ite_eq_left h, ite_eq_right (show ¬ 0 < -w by omega), ite_eq_left (show -w < 0 by omega),
        neg_neg]
  have horth' : ∀ i j, mf (wt i) + mf (wt j) ≠ 0 → bform Q (b i) (b j) = 0 := fun i j h =>
    hg.orth i j fun h' => h (by rw [show wt j = -wt i by omega, hmf]; ring)
  have hsum' : ∑ j, mf (wt j) = 0 := sum_odd_wt_eq_zero hcard mf hmf
  obtain ⟨T, hT⟩ := exists_cochar_lift_of_orth hQ horth' hsum' hϖne
  have hTw : ∀ w, ∀ v ∈ wtSpan b wt w, specP Q T v = ϖ ^ mf w • v := fun w v hv =>
    apply_of_mem_wtSpan_of_diag (f := (specP Q T : V →ₗ[F] V)) (t := fun w => ϖ ^ mf w) hT hv
  have haw : ∀ w, ∀ v ∈ wtSpan b wt w, specP Q (T * T) v = (ϖ ^ mf w * ϖ ^ mf w) • v := by
    intro w v hv
    rw [map_mul, mul_apply_eq_comp, hTw w v hv, map_smul, hTw w v hv, smul_smul]
  have haS : T * T ∈ wtScalar Q b wt :=
    ⟨fun w => ϖ ^ mf w * ϖ ^ mf w, by simp [mf], fun j =>
      haw _ _ (Submodule.subset_span ⟨j, rfl, rfl⟩)⟩
  -- `T²` commutes with `x₀`
  have hx0w : ∀ w, ∀ v ∈ wtSpan b wt w, specP Q x0 v ∈ wtSpan b wt w := fun w v hv => hg.invt w hv
  have hTs : Commute (specP Q T) (specP Q x0) := by
    refine LinearEquiv.toLinearMap_injective (b.ext fun j => ?_)
    have hbj : b j ∈ wtSpan b wt (wt j) := Submodule.subset_span ⟨j, rfl, rfl⟩
    change specP Q T (specP Q x0 (b j)) = specP Q x0 (specP Q T (b j))
    rw [hTw _ _ (hx0w _ _ hbj), hTw _ _ hbj, map_smul]
  obtain ⟨c, hc2, hcT⟩ := CentralizerSign.exists_conj_eq_smul hQ hTs
  have hax : Commute (T * T) x0 := by
    have h1 : T * x0 = scalarGSpin Q c * x0 * T := by
      rw [← hcT]; group
    have h2 : scalarGSpin Q c * scalarGSpin Q c = 1 := by
      rw [← map_mul, ← sq, hc2, map_one]
    change T * T * x0 = x0 * (T * T)
    calc T * T * x0 = T * (scalarGSpin Q c * x0 * T) := by rw [mul_assoc, h1]
      _ = scalarGSpin Q c * (T * x0) * T := by
          rw [← mul_assoc, ← mul_assoc, ← (scalarGSpin_commute Q c T).eq]; group
      _ = x0 * (T * T) := by
          rw [h1, ← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc]
  refine ⟨T * T, haS, hax, ?_⟩
  -- the bound
  set h := specP Q (T * T * y) with hhdef
  have hcomm : ∀ v, h (specP Q x0 v) = specP Q x0 (h v) := fun v => by
    have := congrArg (fun g => specP Q g v) ((hax.mul_left hyx).eq)
    simp only [map_mul, mul_apply_eq_comp] at this
    simp only [hhdef, map_mul, mul_apply_eq_comp]
    exact this
  have hpres : ∀ w, ∀ v ∈ wtSpan b wt w, h v ∈ wtSpan b wt w := fun w v hv => by
    rw [hhdef, map_mul, mul_apply_eq_comp, haw w _ (hyP w v hv)]
    exact Submodule.smul_mem _ _ (hyP w v hv)
  have hnorm : ∀ w : ℤ, 0 < w → w ≤ n → ρ ≤ ‖h (e w)‖ ∧ ‖h (e w)‖ ≤ 1 := by
    intro w h1 h2
    have hv := hyP w _ (he' w h1 h2).1
    have hmw : mf w = M w := ite_eq_left h1
    rw [hhdef, map_mul, mul_apply_eq_comp, haw w _ hv, norm_smul, norm_mul, norm_zpow, hmw,
      ← mul_zpow, ← sq]
    exact ⟨(hM w h1 h2).1, (hM w h1 h2).2.le⟩
  have h1 : ‖LinearMap.toContinuousLinearMap (h : V →ₗ[F] V)‖ ≤ C :=
    hC (LinearMap.toContinuousLinearMap (h : V →ₗ[F] V)) (specP_isometry _) hcomm hpres hnorm
  have h2 := hK h (specP_isometry _)
  unfold glMaxNorm
  refine max_le_max le_rfl (max_le_max h1 ?_)
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hK0)

omit [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V] [Fintype ι] in
/-- An element of `flagLevi b wt` preserves the weight spaces. -/
theorem specP_mem_wtSpan_of_mem_flagLevi {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {b : Basis ι F V} {y : GSpin Q} (hy : y ∈ flagLevi (Q := Q) b wt)
    (w : ℤ) {v : V} (hv : v ∈ wtSpan b wt w) : specP Q y v ∈ wtSpan b wt w := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, hj, rfl⟩ := hv
    rw [← show wt j = w from hj]
    exact mem_wtSpan_of_isHomog (mem_flagLevi_iff.1 hy j)
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

end Normalize

/-! ## The datum `M(x)` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

theorem scalars_le_AMF (L : d.ReducedLeviDatum) : d.scalars ≤ L.AMF := by
  rintro _ ⟨⟨c₁, c₂⟩, rfl⟩
  refine ⟨(scalarGSpin d.QW c₁, scalarGSpin d.QV c₂), ⟨?_, ?_⟩, rfl⟩
  · exact ⟨1, rfl, fun j => by simp [specP_scalarGSpin_eq_one]⟩
  · exact ⟨1, rfl, fun j => by simp [specP_scalarGSpin_eq_one]⟩

/-- **Compactness of `A_M(F)\G_x(F)` from a bound**: if every `g ∈ G_x(F)` can be moved by
`A_M(F) ∩ G_x(F)` into a bounded part of `G(F)` (for `σ_{SO}` of `P̄`), the quotient is compact:
bounded parts of `G(F)` are compact modulo the central scalars (`exists_isCompact_lift`), which
lie in `A_M(F) ∩ G_x(F)`. -/
theorem ReducedLeviDatum.compactSpace_of_bound (L : d.ReducedLeviDatum) (x : d.G) (R : ℝ)
    (h : ∀ g ∈ d.centG x, ∃ a ∈ L.AMF, a ∈ d.centG x ∧ d.logNormSO (d.Pbar (a * g)) ≤ R) :
    CompactSpace (CosetSpace ((L.AMF.subgroupOf (d.centG x)).subtype)) := by
  obtain ⟨K, hK, hlift⟩ := d.exists_isCompact_lift R
  set ι := (L.AMF.subgroupOf (d.centG x)).subtype
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set ↥(d.centG x)) :=
    (d.isClosedEmbedding_centG x).isCompact_preimage hK
  have himg : CosetSpace.mk ι '' (Subtype.val ⁻¹' K) = univ := by
    refine eq_univ_of_forall fun q => ?_
    induction q using CosetSpace.ind with | h g => ?_
    obtain ⟨a, haA, hax, ha⟩ := h g g.2
    obtain ⟨z, hz, hzk⟩ := hlift _ ha
    have hzc : z ∈ d.centG x := Subgroup.mem_centralizer_singleton_iff.2
      ((Subgroup.mem_center_iff.1 (d.AG_le_center (d.scalars_le_AG hz))) x).symm
    have hza : z * a ∈ d.centG x := mul_mem hzc hax
    refine ⟨⟨z * a, hza⟩ * g, by simpa [mul_assoc] using hzk, ?_⟩
    rw [CosetSpace.mk_eq_mk_iff, CosetSpace.rel_iff]
    refine ⟨⟨(⟨z * a, hza⟩ : ↥(d.centG x))⁻¹, Subgroup.mem_subgroupOf.2
      (inv_mem (mul_mem (scalars_le_AMF L hz) haA))⟩, ?_⟩
    simp [ι]
  exact ⟨by rw [← himg]; exact hK'.image (CosetSpace.continuous_mk ι)⟩

/-- **Existence of `M(x)`** (Beuzart-Plessis §5.2; Waldspurger 2010 §2.3), in terms of `A_M(F)`
and `G_x(F)`: see the module docstring.  `ReducedLeviDatum.exists_isMx` restates it. -/
theorem exists_isMx_aux {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie) :
    ∃ L : d.ReducedLeviDatum, x ∈ L.M ∧
      CompactSpace (CosetSpace ((L.AMF.subgroupOf (d.centG x)).subtype)) := by
  classical
  obtain ⟨hss, hab⟩ := hx
  have hssW := isSS_algHom (AlgHom.fst F _ _) hss
  have hssV := isSS_algHom (AlgHom.snd F _ _) hss
  have hsemW := isSemisimple_specP_of_isSS d.QW (d.fst x) hssW
  have hsemV := isSemisimple_specP_of_isSS d.QV (d.snd x) hssV
  obtain ⟨ιW, _, bW, wtW, nW, hgW⟩ := exists_isIsometryGrading d.nondeg
    (s := (specP d.QW (d.fst x) : Module.End F (Fin d.m → F))) (specP_isometry _) hsemW
  obtain ⟨ιV, _, bV, wtV, nV, hgV⟩ := exists_isIsometryGrading d.nondeg_QV
    (s := (specP d.QV (d.snd x) : Module.End F d.V)) (specP_isometry _) hsemV
  have hW : IsWtGrading d.QW bW wtW nW := ⟨hgW.orth, hgW.sum_wt, hgW.wt_le, hgW.exists_wt_eq⟩
  have hV : IsWtGrading d.QV bV wtV nV := ⟨hgV.orth, hgV.sum_wt, hgV.wt_le, hgV.exists_wt_eq⟩
  set L := ReducedLeviDatum.ofGrading bW wtW hW bV wtV hV
    (not_isHypPlane_wtSpan_zero d.nondeg _ hgW) (not_isHypPlane_wtSpan_zero d.nondeg_QV _ hgV)
  have hxM : x ∈ L.M :=
    ⟨mem_flagLevi_iff.2 fun j => isHomog_of_mem_wtSpan (hgW.invt (wtW j)
        (Submodule.subset_span ⟨j, rfl, rfl⟩)),
      mem_flagLevi_iff.2 fun j => isHomog_of_mem_wtSpan (hgV.invt (wtV j)
        (Submodule.subset_span ⟨j, rfl, rfl⟩))⟩
  refine ⟨L, hxM, ?_⟩
  obtain ⟨RW, hRW⟩ := exists_wtScalar_normalize d.nondeg (d.fst x) hgW
  obtain ⟨RV, hRV⟩ := exists_wtScalar_normalize d.nondeg_QV (d.snd x) hgV
  refine L.compactSpace_of_bound x (1 + Real.log (max RW RV)) fun g hg => ?_
  have hgM := centG_le_M L.toFlagLeviDatum ⟨hss, hab⟩ hxM hg
  have hgx := Subgroup.mem_centralizer_singleton_iff.1 hg
  obtain ⟨aW, haW, haWx, hboundW⟩ := hRW (d.fst g) (hgx.map d.fst)
    fun w v hv => specP_mem_wtSpan_of_mem_flagLevi hgM.1 w hv
  obtain ⟨aV, haV, haVx, hboundV⟩ := hRV (d.snd g) (hgx.map d.snd)
    fun w v hv => specP_mem_wtSpan_of_mem_flagLevi hgM.2 w hv
  refine ⟨d.pair (aW, aV), ⟨(aW, aV), ⟨haW, haV⟩, rfl⟩, ?_, ?_⟩
  · have hc : Commute (aW, aV) (d.fst x, d.snd x) := Prod.ext haWx.eq haVx.eq
    have := hc.map d.pair
    rw [d.pair_fst_snd] at this
    exact Subgroup.mem_centralizer_singleton_iff.2 this
  · have e1 : ((d.Pbar (d.pair (aW, aV) * g)).1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) =
        specP d.QW (aW * d.fst g) := by rw [Pbar_fst, map_mul, fst_pair]
    have e2 : ((d.Pbar (d.pair (aW, aV) * g)).2 : d.V ≃ₗ[F] d.V) =
        specP d.QV (aV * d.snd g) := by rw [Pbar_snd, map_mul, snd_pair]
    unfold logNormSO
    rw [e1, e2]
    have h1 := one_le_glMaxNorm (specP d.QW (aW * d.fst g))
    have h2 := one_le_glMaxNorm (specP d.QV (aV * d.snd g))
    gcongr

end GGPData

end GSpinGGP
