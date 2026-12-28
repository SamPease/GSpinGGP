/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLiftTopology
import GSpinGGP.GGP.NondegChar
import GSpinGGP.TraceFormula.XiIntegrableH

/-!
# The character `λ` of `N` in a frame of `V`

Let `(e, f)` be a hyperbolic frame of `V₀` with `s` pairs.  The frame
`E = (ι₀ e₀, …, ι₀ e_{s-1}, z₁, …, z_r)` of `V` (up to scalars), with duals
`(ι₀ f₀, …, ι₀ f_{s-1}, z₋₁, …, z₋ᵣ)`, has a flag whose stabilizer lies in that of `Z_•`.  For
`n ∈ N` put `ℓ_n(x) = b(z₋₁, n ι₀(x))`, `x ∈ V₀`, and `λ'(n) = ∑_{1 ≤ i < r} b(z_{-i-1}, n z_i)`.

* `lam_eq`: `λ(n) = ℓ_n(z₀) + λ'(n)`.
* `frameChar_joint`: the restriction to `N` of the additive character `frameChar` of the frame `E`.
* `lamTorus`: the one-parameter torus `a(t)` of `GSpin(V)` acting by `t^{i-s}` on `E_i`;
  `ell_conj_e`, `ell_conj_f`, `lam'_conj`: conjugation by `a(t)` multiplies `ℓ(e_{s-1})` and `λ'` by
  `t`, and `ℓ(f_{s-1})` by `t⁻¹`.

Algebra; the binder `[PAdicField F]` is that of the imported frame lemmas, and the arguments are the
same over the three fields.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

open WeakCartan

variable {s : ℕ} {W' : Submodule F d.V0} {e f : Fin s → d.V0}

/-- The frame `(ι₀ e, z₁, …, z_r)` of `V`, up to scalars, from a frame of `V₀`. -/
theorem isHypFrame_up (hF : IsHypFrame d.Q0 W' e f) :
    IsHypFrame d.QV (W'.map d.iota0Isom.toLinearMap) (jointF e) (jointE f) :=
  (isHypFrame_joint hF.symm).symm

theorem jointF_natAdd (e : Fin s → d.V0) (j : Fin d.r) :
    jointF e (Fin.natAdd s j) = (2 * (d.ν : F))⁻¹ • d.zV ((j : ℤ) + 1) := by
  rw [jointF, Fin.append_right, Function.comp_apply, zbD]
  congr 2
  have := j.2
  rw [Fin.val_rev]; omega

theorem jointE_natAdd (f : Fin s → d.V0) (j : Fin d.r) :
    jointE f (Fin.natAdd s j) = d.zV (-(j : ℤ) - 1) := by
  rw [jointE, Fin.append_right, Function.comp_apply, zb]
  congr 1
  have := j.2
  rw [Fin.val_rev]; omega

theorem jointF_castAdd (e : Fin s → d.V0) (i : Fin s) :
    jointF e (Fin.castAdd d.r i) = d.iota0 (e i) := by
  rw [jointF, Fin.append_left, Function.comp_apply]

theorem jointE_castAdd (f : Fin s → d.V0) (i : Fin s) :
    jointE f (Fin.castAdd d.r i) = d.iota0 (f i) := by
  rw [jointE, Fin.append_left, Function.comp_apply]

/-- The flag of the frame refines `Z_•`. -/
theorem flagStab_up_le (hF : IsHypFrame d.Q0 W' e f) :
    flagStab ((isHypFrame_up hF).flag d.nondeg_QV) ≤ flagStab d.flag := by
  intro g hg
  rw [IsHypFrame.mem_flagStab_flag_iff] at hg
  have h2 : (2 * (d.ν : F)) ≠ 0 := mul_ne_zero two_ne_zero d.ν.ne_zero
  refine mem_flagStab_iff.2 fun i v hv => ?_
  have hi : (i : ℕ) < d.r + 1 := i.2
  refine Submodule.span_induction (p := fun v _ => specP d.QV g v ∈ d.flag.sub i) ?_
    (by rw [map_zero]; exact zero_mem _) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv
  rintro _ ⟨j, rfl⟩
  have hj := j.2
  have hz : ∀ k : Fin d.r, d.zV ((k : ℤ) + 1) = (2 * (d.ν : F)) • jointF e (Fin.natAdd s k) :=
    fun k => by rw [jointF_natAdd, smul_smul, mul_inv_cancel₀ h2, one_smul]
  have hzj := hz ⟨d.r - 1 - j, by omega⟩
  rw [show (((⟨d.r - 1 - j, by omega⟩ : Fin d.r) : ℕ) : ℤ) + 1 = (d.r : ℤ) - (j : ℕ) by
    simp only; omega] at hzj
  change specP d.QV g (d.zV ((d.r : ℤ) - (j : ℕ))) ∈ _
  rw [hzj, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.span_le.2 ?_ (hg _))
  rintro _ ⟨l, hl, rfl⟩
  have hl' : s + (d.r - 1 - j) ≤ (l : ℕ) := Fin.le_def.1 (Set.mem_ofPred_eq ▸ hl)
  induction l using Fin.addCases with
  | left l => have := l.2; simp only [Fin.val_castAdd] at hl'; omega
  | right l =>
    simp only [Fin.val_natAdd] at hl'
    have hl2 := l.2
    rw [jointF_natAdd]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d.r - 1 - l, by omega⟩, ?_⟩)
    simp only
    congr 1; omega

/-! ### `λ` on `N` -/

/-- `ℓ_n(x) = b(z₋₁, n ι₀(x))`, `x ∈ V₀`. -/
def ell (n : GSpin d.QV) : d.V0 →ₗ[F] F :=
  bform d.QV (d.zV (-1)) ∘ₗ (specP d.QV n : d.V →ₗ[F] d.V) ∘ₗ d.iota0

/-- `λ'(n) = ∑_{1 ≤ i < r} b(z_{-i-1}, n z_i)`. -/
def lam' (n : GSpin d.QV) : F :=
  ∑ j : Fin d.r, if (j : ℕ) + 1 < d.r then
    bform d.QV (d.zV (-(j : ℤ) - 2)) (specP d.QV n (d.zV ((j : ℤ) + 1))) else 0

/-- `λ(n) = ℓ_n(z₀) + λ'(n)`, for `r ≥ 1`. -/
theorem lam_eq (hr : 0 < d.r) (n : ↥d.N) : d.lam (d.inrToH n) = ell (n : GSpin d.QV) d.z00 +
    lam' (n : GSpin d.QV) := by
  have h0 : d.nPart (d.inrToH n : ↥d.G) = n := by
    change (d.incl 1)⁻¹ * (n : GSpin d.QV) = n
    rw [map_one, inv_one, one_mul]
  let g : ℕ → F := fun i => bform d.QV (d.zV (-(i : ℤ) - 1)) (specP d.QV n (d.zV i))
  have h1 : d.lam (d.inrToH n) = ∑ i ∈ Finset.range d.r, g i := by
    rw [lam, h0]; exact Fin.sum_univ_eq_sum_range g d.r
  have h2 : lam' (n : GSpin d.QV) =
      ∑ j ∈ Finset.range d.r, if j + 1 < d.r then g (j + 1) else 0 := by
    rw [lam', ← Fin.sum_univ_eq_sum_range (fun j => if j + 1 < d.r then g (j + 1) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g]
    push_cast
    rw [show -(j : ℤ) - 2 = -((j : ℤ) + 1) - 1 by ring]
  have h3 : g 0 = ell (n : GSpin d.QV) d.z00 := by
    change bform d.QV (d.zV (-((0 : ℕ) : ℤ) - 1)) (specP d.QV n (d.zV ((0 : ℕ) : ℤ))) =
      bform d.QV (d.zV (-1)) (specP d.QV n (d.iota0 d.z00))
    have h : d.iota0 d.z00 = d.zV 0 := by
      rw [iota0_apply]; simp [z00, zV, zvec]
    rw [h]; rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hr
  rw [zero_add] at hk
  rw [h1, h2, ← h3, hk, Finset.sum_range_succ', Finset.sum_range_succ, ite_eq_right (lt_irrefl _),
    add_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => (ite_eq_left (by
    have := Finset.mem_range.1 hj; omega)).symm

private theorem continuous_bform_specP (v w : d.V) :
    Continuous fun n : ↥d.N => bform d.QV v (specP d.QV (n : GSpin d.QV) w) :=
  (IsModuleTopology.continuous_of_linearMap (bform d.QV v)).comp
    (continuous_specP_apply continuous_subtypeVal w)

theorem continuous_ell (x : d.V0) : Continuous fun n : ↥d.N => ell (n : GSpin d.QV) x :=
  continuous_bform_specP _ _

theorem continuous_lam' : Continuous fun n : ↥d.N => lam' (n : GSpin d.QV) := by
  refine continuous_finsetSum _ fun j _ => ?_
  split_ifs
  exacts [continuous_bform_specP _ _, continuous_const]

/-! ### `frameChar` on `N` -/

section FrameChar

variable {n : GSpin d.QV} (hn : n ∈ d.N)
include hn

/-- `(n - 1) ι₀(x) ⊥ ι₀(V₀)`. -/
theorem bform_iota0_sub (x y : d.V0) :
    bform d.QV (d.iota0 y) (((specP d.QV n : d.V →ₗ[F] d.V) - 1 : Module.End F d.V)
      (d.iota0 x)) = 0 := by
  rw [bform_comm]
  exact LinearMap.BilinForm.mem_orthogonal_iff.1 (d.iota0_mem_orthogonal_top y) _
    (hn.2.2.1 _ (d.iota0_mem_orthogonal_top x))

omit hn in
theorem bform_neg_one_sub (hr : 0 < d.r) (x : d.V0) :
    bform d.QV (d.zV (-1)) (((specP d.QV n : d.V →ₗ[F] d.V) - 1 : Module.End F d.V)
      (d.iota0 x)) = ell n x := by
  change bform d.QV (d.zV (-1)) (specP d.QV n (d.iota0 x) - d.iota0 x) = _
  rw [map_sub, bform_comm d.QV (d.zV (-1)) (d.iota0 x), d.bform_iota0_zV (by simp)
    (by rw [abs_neg, abs_one]; exact_mod_cast hr), sub_zero]
  rfl

/-- **`frameChar` of the frame `(ι₀ e, z₁, …, z_r)` on `N`.** -/
theorem frameChar_joint (hr : 0 < d.r) (e f : Fin s → d.V0) (c : Fin s → F) (w : d.V0) {c' : F}
    (hc' : s = 0 → c' = 0) :
    frameChar d.QV (jointF e) (jointE f) (Fin.append c fun _ : Fin d.r => 2 * (d.ν : F))
      (d.iota0 w) c' ((specP d.QV n : d.V →ₗ[F] d.V) - 1) =
    (∑ i : Fin s, if (i : ℕ) + 1 = s then
      c i * ell n (e i) + (if (i : ℕ) = 0 then c' * ell n (f i) else 0) else 0) +
      ((if s = 0 then ell n w else 0) + lam' n) := by
  set A : Module.End F d.V := (specP d.QV n : d.V →ₗ[F] d.V) - 1
  have h2 : (2 * (d.ν : F)) ≠ 0 := mul_ne_zero two_ne_zero d.ν.ne_zero
  rw [frameChar_apply, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_left, jointF_castAdd, jointE_castAdd, Fin.val_castAdd,
      bform_iota0_sub hn, zero_add]
    have hi := i.2
    rcases eq_or_ne ((i : ℕ) + 1) s with h | h
    · have hs : IsHypFrame.succVec (jointE f) (Fin.castAdd d.r i) = d.zV (-1) := by
        rw [IsHypFrame.succVec, dite_eq_left (by simp only [Fin.val_castAdd]; omega)]
        rw [show (⟨(Fin.castAdd d.r i : ℕ) + 1, by simp only [Fin.val_castAdd]; omega⟩ :
          Fin (s + d.r)) = Fin.natAdd s ⟨0, hr⟩ from Fin.ext (by simpa using h), jointE_natAdd]
        rfl
      rw [ite_eq_left h, hs, bform_neg_one_sub hr, bform_neg_one_sub hr]
    · have hs : IsHypFrame.succVec (jointE f) (Fin.castAdd d.r i) =
          d.iota0 (f ⟨i + 1, by omega⟩) := by
        rw [IsHypFrame.succVec, dite_eq_left (by simp only [Fin.val_castAdd]; omega)]
        exact jointE_castAdd f ⟨i + 1, by omega⟩
      rw [ite_eq_right h, hs, bform_iota0_sub hn, bform_iota0_sub hn]
      simp
  · have h3 : ∀ j : Fin d.r, 2 * (d.ν : F) * bform d.QV
        (IsHypFrame.succVec (jointE f) (Fin.natAdd s j)) (A (jointF e (Fin.natAdd s j))) =
        if (j : ℕ) + 1 < d.r then
          bform d.QV (d.zV (-(j : ℤ) - 2)) (specP d.QV n (d.zV ((j : ℤ) + 1))) else 0 := by
      intro j
      rw [IsHypFrame.succVec]
      split_ifs with h h' h'
      · rw [show (⟨(Fin.natAdd s j : ℕ) + 1, h⟩ : Fin (s + d.r)) = Fin.natAdd s ⟨j + 1, h'⟩ from
          Fin.ext (by simp [add_assoc]), jointE_natAdd, jointF_natAdd, map_smul, map_smul,
          smul_eq_mul, mul_inv_cancel_left₀ h2]
        change bform d.QV _ (specP d.QV n _ - _) = _
        have h4 : bform d.QV (d.zV (-(((⟨j + 1, h'⟩ : Fin d.r) : ℕ) : ℤ) - 1))
            (d.zV ((j : ℤ) + 1)) = 0 := by
          rw [bform_QV_zV, bform_splitOddForm_zvec _ _ (abs_le.2 ⟨by push_cast; omega, by
            push_cast; omega⟩) (abs_le.2 ⟨by omega, by omega⟩),
            ite_eq_right (by push_cast; omega)]
        rw [map_sub, show (1 : Module.End F d.V) (d.zV ((j : ℤ) + 1)) = d.zV ((j : ℤ) + 1) from rfl,
          h4, sub_zero]
        push_cast
        rw [show -((j : ℤ) + 1) - 1 = -(j : ℤ) - 2 by ring]
      · simp only [Fin.val_natAdd] at h; omega
      · simp only [Fin.val_natAdd] at h; omega
      · simp
    simp only [Fin.append_right, h3, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    split_ifs with hs
    · subst hs
      rw [hc' rfl, Finset.sum_eq_single ⟨0, hr⟩]
      · rw [ite_eq_left (by simp), jointE_natAdd, zero_mul, add_zero]
        exact bform_neg_one_sub hr w
      · intro j _ hj
        exact ite_eq_right fun h0 => hj (Fin.ext (by simpa using h0))
      · simp
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by simp only [Fin.val_natAdd]; omega)

end FrameChar

/-! ### The torus -/

/-- The diagonal matrix with entries `t^{i-s}`. -/
private def lamDiag (s n : ℕ) (t : Fˣ) : GL (Fin n) F where
  val := Matrix.diagonal fun i => ((t ^ ((i : ℤ) - s) : Fˣ) : F)
  inv := Matrix.diagonal fun i => ((t ^ ((s : ℤ) - i) : Fˣ) : F)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← Units.val_mul, ← zpow_add]; simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← Units.val_mul, ← zpow_add]; simp

/-- The torus `a(t)` acting by `t^{i-s}` on the `i`-th vector of the frame of `V`. -/
def lamTorus (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) : GSpin d.QV :=
  glLift d.nondeg_QV (isHypFrame_up hF) (lamDiag s _ t)

theorem continuous_lamTorus (hF : IsHypFrame d.Q0 W' e f) : Continuous (lamTorus hF) := by
  refine (isClosedEmbedding_glLift d.nondeg_QV (isHypFrame_up hF)).continuous.comp ?_
  have h : ∀ k : Fin (s + d.r) → ℤ, Continuous fun t : Fˣ =>
      Matrix.diagonal fun i => ((t ^ k i : Fˣ) : F) := fun k =>
    (continuous_pi fun i => Units.continuous_val.comp (continuous_zpow _)).matrix_diagonal
  exact Units.continuous_iff.2 ⟨h _, h _⟩

theorem specP_lamTorus_e (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (i : Fin (s + d.r)) :
    specP d.QV (lamTorus hF t) (jointF e i) = ((t ^ ((i : ℤ) - s) : Fˣ) : F) • jointF e i := by
  rw [lamTorus, specP_glLift_e]
  change ∑ j, Matrix.diagonal (fun i : Fin (s + d.r) => ((t ^ ((i : ℤ) - s) : Fˣ) : F)) j i •
    jointF e j = _
  simp [Matrix.diagonal_apply, ite_smul]

theorem specP_lamTorus_f (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (i : Fin (s + d.r)) :
    specP d.QV (lamTorus hF t) (jointE f i) = ((t ^ ((s : ℤ) - i) : Fˣ) : F) • jointE f i := by
  rw [lamTorus, specP_glLift_f]
  change ∑ j, Matrix.diagonal (fun i : Fin (s + d.r) => ((t ^ ((s : ℤ) - i) : Fˣ) : F)) i j •
    jointE f j = _
  simp [Matrix.diagonal_apply, ite_smul]

theorem lamTorus_mem (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) :
    lamTorus hF t ∈ flagStab d.flag := by
  refine flagStab_up_le hF ((IsHypFrame.mem_flagStab_flag_iff _ _).2 fun i => ?_)
  rw [specP_lamTorus_e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩)

private theorem specP_inv_of_smul {g : GSpin d.QV} {x : d.V} {c c' : Fˣ} (hc : c' * c = 1)
    (h : specP d.QV g x = (c : F) • x) : specP d.QV g⁻¹ x = (c' : F) • x := by
  have h1 : specP d.QV g⁻¹ (specP d.QV g x) = x := by
    rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
  rw [h, map_smul] at h1
  conv_rhs => rw [← h1, smul_smul, ← Units.val_mul, hc, Units.val_one, one_smul]

theorem specP_lamTorus_inv_e (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (i : Fin (s + d.r)) :
    specP d.QV (lamTorus hF t)⁻¹ (jointF e i) =
      ((t ^ ((s : ℤ) - i) : Fˣ) : F) • jointF e i :=
  specP_inv_of_smul (by rw [← zpow_add]; simp) (specP_lamTorus_e hF t i)

theorem specP_lamTorus_inv_f (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (i : Fin (s + d.r)) :
    specP d.QV (lamTorus hF t)⁻¹ (jointE f i) =
      ((t ^ ((i : ℤ) - s) : Fˣ) : F) • jointE f i :=
  specP_inv_of_smul (by rw [← zpow_add]; simp) (specP_lamTorus_f hF t i)

/-- `b(f_i, a n a⁻¹ e_j) = t^{i-j} b(f_i, n e_j)`, and similarly for `f_j` in place of `e_j`. -/
theorem bform_lamTorus_conj (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (n : GSpin d.QV) {k : ℤ}
    (i : Fin (s + d.r)) {x : d.V} (hx : specP d.QV (lamTorus hF t)⁻¹ x = ((t ^ k : Fˣ) : F) • x) :
    bform d.QV (jointE f i) (specP d.QV (lamTorus hF t * n * (lamTorus hF t)⁻¹) x) =
      ((t ^ ((i : ℤ) - s + k) : Fˣ) : F) * bform d.QV (jointE f i) (specP d.QV n x) := by
  have h1 : specP d.QV (lamTorus hF t)⁻¹ (jointE f i) =
      ((t ^ ((i : ℤ) - s) : Fˣ) : F) • jointE f i := specP_lamTorus_inv_f hF t i
  rw [← bform_specP (lamTorus hF t)⁻¹, ← specP_mul_apply,
    show (lamTorus hF t)⁻¹ * (lamTorus hF t * n * (lamTorus hF t)⁻¹) =
      n * (lamTorus hF t)⁻¹ by group, specP_mul_apply, hx, h1, map_smul, map_smul,
    map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, ← Units.val_mul, ← zpow_add,
    add_comm k]

theorem ell_conj_e (hr : 0 < d.r) (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (n : GSpin d.QV)
    {i : Fin s} (hi : (i : ℕ) + 1 = s) :
    ell (lamTorus hF t * n * (lamTorus hF t)⁻¹) (e i) = t * ell n (e i) := by
  have h := bform_lamTorus_conj hF t n (Fin.natAdd s ⟨0, hr⟩)
    (specP_lamTorus_inv_e hF t (Fin.castAdd d.r i))
  rw [jointE_natAdd, jointF_castAdd] at h
  refine h.trans ?_
  rw [show ((Fin.natAdd s (⟨0, hr⟩ : Fin d.r) : ℕ) : ℤ) - s +
    ((s : ℤ) - (Fin.castAdd d.r i : ℕ)) = 1 by simp; omega, zpow_one]
  rfl

theorem ell_conj_f (hr : 0 < d.r) (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (n : GSpin d.QV)
    {i : Fin s} (hi : (i : ℕ) + 1 = s) :
    ell (lamTorus hF t * n * (lamTorus hF t)⁻¹) (f i) = (t : F)⁻¹ * ell n (f i) := by
  have h := bform_lamTorus_conj hF t n (Fin.natAdd s ⟨0, hr⟩) (k := (Fin.castAdd d.r i : ℕ) - s)
    (x := jointE f (Fin.castAdd d.r i)) (by
      exact specP_lamTorus_inv_f hF t _)
  rw [jointE_natAdd, jointE_castAdd] at h
  refine h.trans ?_
  rw [show ((Fin.natAdd s (⟨0, hr⟩ : Fin d.r) : ℕ) : ℤ) - s +
    ((Fin.castAdd d.r i : ℕ) - (s : ℤ)) = -1 by simp; omega, zpow_neg_one, Units.val_inv_eq_inv_val]
  rfl

theorem lam'_conj (hF : IsHypFrame d.Q0 W' e f) (t : Fˣ) (n : GSpin d.QV) :
    lam' (lamTorus hF t * n * (lamTorus hF t)⁻¹) = t * lam' n := by
  have h2 : (2 * (d.ν : F)) ≠ 0 := mul_ne_zero two_ne_zero d.ν.ne_zero
  rw [lam', lam', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · have hz : d.zV ((j : ℤ) + 1) = (2 * (d.ν : F)) • jointF e (Fin.natAdd s j) := by
      rw [jointF_natAdd, smul_smul, mul_inv_cancel₀ h2, one_smul]
    have h := bform_lamTorus_conj hF t n (Fin.natAdd s ⟨j + 1, hj⟩)
      (x := d.zV ((j : ℤ) + 1)) (k := (s : ℤ) - (Fin.natAdd s j : ℕ)) (by
        rw [hz, map_smul, specP_lamTorus_inv_e, smul_comm])
    rw [jointE_natAdd, show ((Fin.natAdd s (⟨j + 1, hj⟩ : Fin d.r) : ℕ) : ℤ) - s +
      ((s : ℤ) - (Fin.natAdd s j : ℕ)) = 1 by simp only [Fin.val_natAdd]; push_cast; ring,
      zpow_one, show -(((⟨j + 1, hj⟩ : Fin d.r) : ℕ) : ℤ) - 1 = -(j : ℤ) - 2 by
        simp only; push_cast; ring] at h
    exact h
  · rw [mul_zero]

end GGPData

end GSpinGGP
