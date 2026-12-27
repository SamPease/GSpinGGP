/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin
import GSpinGGP.Foundations.HypFrame
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The lift `GL(Z') → GSpin(V)` attached to a hyperbolic frame

Let `(V, Q)` be a nondegenerate quadratic space over a field `K` in which `2` is invertible, and
let `Z'`, `Z''` be totally isotropic subspaces in duality, given by a hyperbolic frame
`eᵢ ∈ Z'`, `fᵢ ∈ Z''` with orthogonal complement `W` (`IsHypFrame Q W e f`).  This file builds the
homomorphism `glLift : GL(Z') → GSpin(V)`, written in the basis `e`, acting by `g` on `Z'`, by the
contragredient on `Z''` and trivially on `W` (M. Asgari, *Local L-functions for split spinor
groups*, Canad. J. Math. 54 (2002), §2).

The action on `V` determines the lift only up to a character of `GL(Z')`.  The normalization used
here is `s ∈ 1 + Z' C(V)` in the Clifford algebra `C(V)` (`IsGLLift.exists_eq`), so that `x s = x`
for every `x` with `x Z' = 0` (`IsGLLift.mul_eq`).  It implies `s̄ s = det g`, where `s̄` is the
reversal of `s` (`reverse_glLift_mul_self`), that is `N(glLift g) = det g`.  The
equation `N(s) = det g` alone determines `s` only up to a sign, and leaves the twists of the lift
by the quadratic characters of `det`.

## Main definitions and results

* `dyadGSpin`: for isotropic `z, w` with `1 + polar(z, w) ≠ 0`, the element `1 + z w` of
  `GSpin(V)`; it lifts `1 + a bᵀ ∈ GL(Z')` when `z = Σ aᵢ eᵢ` and `w = Σ bⱼ fⱼ`.
* `IsGLLift hF g s`: `s` is the normalized lift of `g`; it exists (`exists_isGLLift`) and is
  unique (`IsGLLift.unique`).
* `glLift hQ hF : GL (Fin n) K →* GSpin Q`, its action (`specP_glLift_e`, `specP_glLift_f`,
  `specP_glLift_of_mem`), the norm (`reverse_glLift_mul_self`), injectivity
  (`glLift_injective`), and `glLift_eq_iff`.
* `IsGLLift.eq_one_of_isNilpotent`: a normalized lift times a scalar `c` is unipotent in `C(V)` only
  for `c = 1`.

Everything here holds over any field with `2` invertible, so in the non-archimedean, real and
complex cases alike.
-/

noncomputable section

open CliffordAlgebra QuadraticMap Matrix

namespace GSpinGGP

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-! ## 1. The elements `1 + z w` -/

section Dyad

/-- `(z w)² = polar(z, w) z w` for `z` isotropic. -/
theorem ι_mul_ι_mul_self {z w : V} (hz : Q z = 0) :
    ι Q z * ι Q w * (ι Q z * ι Q w) = polar Q z w • (ι Q z * ι Q w) := by
  have h : ι Q w * ι Q z = algebraMap K _ (polar Q z w) - ι Q z * ι Q w := by
    rw [ι_mul_ι_comm, polar_comm]
  rw [mul_assoc, ← mul_assoc (ι Q w), h, sub_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ι_sq_scalar, hz, map_zero, zero_mul, zero_mul, sub_zero, ← Algebra.commutes, mul_assoc,
    Algebra.smul_def]

/-- The unit `1 + z w` of `C(V)`, for `z` isotropic with `1 + polar(z, w) ≠ 0`; its inverse is
`1 − (1 + polar(z, w))⁻¹ z w`. -/
def dyadUnit {z w : V} (hz : Q z = 0) (hp : 1 + polar Q z w ≠ 0) : (CliffordAlgebra Q)ˣ where
  val := 1 + ι Q z * ι Q w
  inv := 1 - (1 + polar Q z w)⁻¹ • (ι Q z * ι Q w)
  val_inv := by
    have h : (1 : K) - (1 + polar Q z w)⁻¹ - (1 + polar Q z w)⁻¹ * polar Q z w = 0 := by
      field_simp; ring
    calc _ = (1 : CliffordAlgebra Q) +
          ((1 : K) - (1 + polar Q z w)⁻¹ - (1 + polar Q z w)⁻¹ * polar Q z w) •
            (ι Q z * ι Q w) := by
          rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, mul_smul_comm,
            ι_mul_ι_mul_self hz]
          module
      _ = 1 := by rw [h, zero_smul, add_zero]
  inv_val := by
    have h : (1 : K) - (1 + polar Q z w)⁻¹ - (1 + polar Q z w)⁻¹ * polar Q z w = 0 := by
      field_simp; ring
    calc _ = (1 : CliffordAlgebra Q) +
          ((1 : K) - (1 + polar Q z w)⁻¹ - (1 + polar Q z w)⁻¹ * polar Q z w) •
            (ι Q z * ι Q w) := by
          rw [mul_add, sub_mul, sub_mul, one_mul, mul_one, one_mul, smul_mul_assoc,
            ι_mul_ι_mul_self hz]
          module
      _ = 1 := by rw [h, zero_smul, add_zero]

/-- `(1 + z w) v = (v + polar(w, v) z − (1 + polar(z, w))⁻¹ polar(z, v) w) (1 + z w)`. -/
theorem dyadUnit_mul_ι {z w : V} (hz : Q z = 0) (hw : Q w = 0) (hp : 1 + polar Q z w ≠ 0)
    (v : V) : (dyadUnit hz hp : CliffordAlgebra Q) * ι Q v =
      ι Q (v + polar Q w v • z - ((1 + polar Q z w)⁻¹ * polar Q z v) • w) * dyadUnit hz hp := by
  have hzz : ι Q z * ι Q z = 0 := by rw [ι_sq_scalar, hz, map_zero]
  have hww : ι Q w * ι Q w = 0 := by rw [ι_sq_scalar, hw, map_zero]
  have hwz : ι Q w * ι Q z = polar Q z w • (1 : CliffordAlgebra Q) - ι Q z * ι Q w := by
    rw [ι_mul_ι_comm, polar_comm, Algebra.algebraMap_eq_smul_one]
  have hwv : ι Q w * ι Q v = polar Q w v • (1 : CliffordAlgebra Q) - ι Q v * ι Q w := by
    rw [ι_mul_ι_comm, Algebra.algebraMap_eq_smul_one]
  have hzv : ι Q z * ι Q v = polar Q z v • (1 : CliffordAlgebra Q) - ι Q v * ι Q z := by
    rw [ι_mul_ι_comm, Algebra.algebraMap_eq_smul_one]
  have hwzw : ι Q w * (ι Q z * ι Q w) = polar Q z w • ι Q w := by
    rw [← mul_assoc, hwz, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hww, mul_zero, sub_zero]
  have hc : (1 + polar Q z w)⁻¹ * polar Q z v +
      (1 + polar Q z w)⁻¹ * polar Q z v * polar Q z w = polar Q z v := by
    field_simp
  change (1 + ι Q z * ι Q w) * ι Q v = _ * (1 + ι Q z * ι Q w)
  calc (1 + ι Q z * ι Q w) * ι Q v
      = ι Q v + polar Q w v • ι Q z - polar Q z v • ι Q w + ι Q v * (ι Q z * ι Q w) := by
        rw [add_mul, one_mul, mul_assoc, hwv, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, hzv,
          sub_mul, smul_mul_assoc, one_mul, mul_assoc]
        abel
    _ = ι Q v + polar Q w v • ι Q z - ((1 + polar Q z w)⁻¹ * polar Q z v +
          (1 + polar Q z w)⁻¹ * polar Q z v * polar Q z w) • ι Q w +
            ι Q v * (ι Q z * ι Q w) := by rw [hc]
    _ = _ := by
        rw [map_sub, map_add, map_smul, map_smul, mul_add, mul_one, sub_mul, add_mul,
          smul_mul_assoc, smul_mul_assoc, hwzw, ← mul_assoc (ι Q z), hzz, zero_mul]
        module

/-- The inverse of `1 + z w` is `1 + z' w` with `z' = −(1 + polar(z, w))⁻¹ z`. -/
private theorem coe_inv_dyadUnit {z w : V} (hz : Q z = 0) (hp : 1 + polar Q z w ≠ 0)
    (hz' : Q (-(1 + polar Q z w)⁻¹ • z) = 0)
    (hp' : 1 + polar Q (-(1 + polar Q z w)⁻¹ • z) w ≠ 0) :
    (dyadUnit hz hp)⁻¹ = dyadUnit hz' hp' := by
  apply Units.ext
  change 1 - (1 + polar Q z w)⁻¹ • (ι Q z * ι Q w) = 1 + ι Q (_ • z) * ι Q w
  rw [map_smul, smul_mul_assoc, neg_smul, sub_eq_add_neg]

/-- **The element `1 + z w ∈ GSpin(V)`**, for `z, w` isotropic with `1 + polar(z, w) ≠ 0`.
Unified: any field with `2` invertible. -/
def dyadGSpin {z w : V} (hz : Q z = 0) (hw : Q w = 0) (hp : 1 + polar Q z w ≠ 0) : GSpin Q :=
  ⟨dyadUnit hz hp, by
    have key : ∀ {z : V} (hz : Q z = 0) (hp : 1 + polar Q z w ≠ 0) (v : V),
        (dyadUnit hz hp : CliffordAlgebra Q) * ι Q v *
          ((dyadUnit hz hp)⁻¹ : (CliffordAlgebra Q)ˣ) ∈ LinearMap.range (ι Q) := by
      intro z hz hp v
      rw [dyadUnit_mul_ι hz hw hp, mul_assoc, Units.mul_inv, mul_one]
      exact ⟨_, rfl⟩
    refine ⟨?_, key hz hp, fun v => ?_⟩
    · exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (by
        rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
        exact ι_mul_ι_mem_evenOdd_zero Q _ _)
    · have hz' : Q (-(1 + polar Q z w)⁻¹ • z) = 0 := by rw [QuadraticMap.map_smul, hz, smul_zero]
      have hp' : 1 + polar Q (-(1 + polar Q z w)⁻¹ • z) w ≠ 0 := by
        rw [polar_smul_left, smul_eq_mul,
          show 1 + -(1 + polar Q z w)⁻¹ * polar Q z w = (1 + polar Q z w)⁻¹ by field_simp; ring]
        exact inv_ne_zero hp
      have := key hz' hp' v
      rwa [← coe_inv_dyadUnit hz hp hz' hp', inv_inv] at this⟩

@[simp] theorem coe_dyadGSpin {z w : V} (hz : Q z = 0) (hw : Q w = 0)
    (hp : 1 + polar Q z w ≠ 0) :
    ((dyadGSpin hz hw hp : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 + ι Q z * ι Q w := rfl

/-- The reversal of `s = 1 + z w` satisfies `s̄ s = 1 + polar(z, w)`. -/
theorem reverse_dyadGSpin_mul_self {z w : V} (hz : Q z = 0) (hw : Q w = 0)
    (hp : 1 + polar Q z w ≠ 0) :
    reverse ((dyadGSpin hz hw hp : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((dyadGSpin hz hw hp : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      algebraMap K _ (1 + polar Q z w) := by
  have h0 : ι Q w * ι Q z * (ι Q z * ι Q w) = 0 := by
    rw [mul_assoc, ← mul_assoc (ι Q z), ι_sq_scalar, hz, map_zero, zero_mul, mul_zero]
  rw [coe_dyadGSpin, map_add, reverse.map_one, reverse.map_mul, reverse_ι, reverse_ι, add_mul,
    one_mul, mul_add, h0, mul_one, add_zero, map_add, map_one, add_assoc, ι_mul_ι_add_swap]

variable [Invertible (2 : K)]

/-- `P(1 + z w) v = v + polar(w, v) z − (1 + polar(z, w))⁻¹ polar(z, v) w`. -/
theorem specP_dyadGSpin {z w : V} (hz : Q z = 0) (hw : Q w = 0) (hp : 1 + polar Q z w ≠ 0)
    (v : V) : specP Q (dyadGSpin hz hw hp) v =
      v + polar Q w v • z - ((1 + polar Q z w)⁻¹ * polar Q z v) • w := by
  apply ι_injective Q
  rw [ι_specP]
  change (dyadUnit hz hp : CliffordAlgebra Q) * ι Q v * _ = _
  rw [dyadUnit_mul_ι hz hw hp, mul_assoc]
  exact (congrArg _ (Units.mul_inv _)).trans (mul_one _)

end Dyad

/-! ## 2. Normalized lifts -/

variable [Invertible (2 : K)]
variable {W : Submodule K V} {n : ℕ} {e f : Fin n → V}

namespace IsHypFrame

/-- The vectors `eᵢ` of a hyperbolic frame are isotropic. -/
theorem map_e_eq_zero (hF : IsHypFrame Q W e f) (i : Fin n) : Q (e i) = 0 := by
  have h := hF.polar_ee i i
  rw [polar_self, two_nsmul, ← two_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)

omit [Invertible (2 : K)] in
/-- Exchanging `e` and `f` in a hyperbolic frame. -/
theorem symm (hF : IsHypFrame Q W e f) : IsHypFrame Q W f e where
  polar_ee := hF.polar_ff
  polar_ff := hF.polar_ee
  polar_ef i j := by rw [hF.polar_fe]; simp only [eq_comm]
  mem_iff v := (hF.mem_iff v).trans (forall_congr' fun _ => and_comm)

/-- `Σ aᵢ eᵢ` is isotropic. -/
theorem map_sum_e_eq_zero (hF : IsHypFrame Q W e f) (a : Fin n → K) :
    Q (∑ i, a i • e i) = 0 := by
  have h : polar Q (∑ i, a i • e i) (∑ i, a i • e i) = 0 := by
    rw [← polarBilin_apply_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hF.polar_sum_e a 0 i
    simp only [Pi.zero_apply, zero_smul, add_zero] at this
    rw [map_smul, polarBilin_apply_apply, this, smul_zero]
  rw [polar_self, two_nsmul, ← two_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)

/-- **The right annihilated vectors of `Z'` are not all zero**: there is `x ≠ 0` in `C(V)` with
`x eᵢ = 0` for all `i` (the product of the `eᵢ` over a suitable subset). -/
theorem exists_ne_zero_mul_ι_eq_zero (hF : IsHypFrame Q W e f) :
    ∃ x : CliffordAlgebra Q, x ≠ 0 ∧ ∀ i, x * ι Q (e i) = 0 := by
  classical
  suffices h : ∀ S : Finset (Fin n), ∃ x : CliffordAlgebra Q, x ≠ 0 ∧
      ∀ i ∈ S, x * ι Q (e i) = 0 by
    obtain ⟨x, hx, h⟩ := h Finset.univ
    exact ⟨x, hx, fun i => h i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a S _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    by_cases hxa : x * ι Q (e a) = 0
    · exact ⟨x, hx, fun i hi => (Finset.mem_insert.1 hi).elim (fun hia => hia ▸ hxa) (h i)⟩
    · refine ⟨x * ι Q (e a), hxa, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [mul_assoc, ι_sq_scalar, hF.map_e_eq_zero, map_zero, mul_zero]
      · rw [mul_assoc, ι_mul_ι_comm, hF.polar_ee, map_zero, zero_sub, mul_neg, ← mul_assoc,
          h i hi, zero_mul, neg_zero]

/-- **The contragredient action on `Z''`**: if `P(s)` acts by the matrix `g` on `Z'` and preserves
`Z''`, then `P(s) fⱼ = Σ (g⁻¹)ⱼᵢ fᵢ`. -/
theorem specP_f_eq (hF : IsHypFrame Q W e f) {g : Matrix (Fin n) (Fin n) K} {s : GSpin Q}
    (he : ∀ j, specP Q s (e j) = ∑ i, g i j • e i)
    (hf : ∀ j, specP Q s (f j) ∈ Submodule.span K (Set.range f)) (hg : IsUnit g.det)
    (j : Fin n) : specP Q s (f j) = ∑ i, g⁻¹ j i • f i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hf j)
  suffices hcg : c ᵥ* g = Pi.single j 1 by
    have : c = g⁻¹ j := by
      calc c = c ᵥ* g ᵥ* g⁻¹ := by
            rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g hg, Matrix.vecMul_one]
        _ = g⁻¹ j := by rw [hcg, Matrix.single_one_vecMul]; rfl
    rw [← hc, this]
  ext k
  -- pair `P(s) fⱼ` with `P(s) eₖ`
  have hpol : polar Q (specP Q s (f j)) (specP Q s (e k)) = polar Q (f j) (e k) := by
    simp only [QuadraticMap.polar, ← map_add, specP_isometry]
  rw [hF.polar_fe, he, ← hc, ← polarBilin_apply_apply, map_sum] at hpol
  have hcoef : ∀ i, polar Q (∑ l, c l • f l) (e i) = c i := fun i => by
    simpa using hF.polar_sum_e 0 c i
  simp only [map_smul, polarBilin_apply_apply, hcoef, smul_eq_mul] at hpol
  rw [Matrix.vecMul, dotProduct, Pi.single_apply, ← hpol]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end IsHypFrame

/-- **Normalized lifts.**  `s ∈ GSpin(V)` is the normalized lift of the matrix `g` in the frame
`e, f` with complement `W`: `P(s)` acts by `g` on the `eᵢ`, preserves the span of the `fᵢ` and
fixes `W`, and `s` lies in `1 + Σ eᵢ C(V)`. -/
structure IsGLLift (Q : QuadraticForm K V) (W : Submodule K V) (e f : Fin n → V)
    (g : Matrix (Fin n) (Fin n) K) (s : GSpin Q) : Prop where
  apply_e : ∀ j, specP Q s (e j) = ∑ i, g i j • e i
  apply_f : ∀ j, specP Q s (f j) ∈ Submodule.span K (Set.range f)
  apply_of_mem : ∀ w ∈ W, specP Q s w = w
  exists_eq : ∃ c : Fin n → CliffordAlgebra Q,
    ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 + ∑ i, ι Q (e i) * c i

namespace IsGLLift

variable {g g' : Matrix (Fin n) (Fin n) K} {s s' : GSpin Q}

protected theorem one : IsGLLift Q W e f 1 1 where
  apply_e j := by simp [Matrix.one_apply]
  apply_f j := by simpa using Submodule.subset_span (Set.mem_range_self j)
  apply_of_mem _ _ := by simp
  exists_eq := ⟨0, by simp⟩

protected theorem mul (h : IsGLLift Q W e f g s) (h' : IsGLLift Q W e f g' s') :
    IsGLLift Q W e f (g * g') (s * s') where
  apply_e j := by
    simp only [specP_mul_apply, h'.apply_e, map_sum, map_smul, h.apply_e, Finset.smul_sum,
      smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  apply_f j := by
    rw [specP_mul_apply]
    have hle : Submodule.span K (Set.range f) ≤
        (Submodule.span K (Set.range f)).comap (specP Q s : V →ₗ[K] V) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 h.apply_f)
    exact hle (h'.apply_f j)
  apply_of_mem w hw := by rw [specP_mul_apply, h'.apply_of_mem w hw, h.apply_of_mem w hw]
  exists_eq := by
    obtain ⟨c, hc⟩ := h.exists_eq
    obtain ⟨c', hc'⟩ := h'.exists_eq
    refine ⟨fun i => c i * ((s' : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) + c' i, ?_⟩
    simp only [Subgroup.coe_mul, Units.val_mul, mul_add, Finset.sum_add_distrib, ← mul_assoc,
      ← Finset.sum_mul]
    rw [hc, add_mul, one_mul, add_left_comm, ← hc', add_comm]

/-- A normalized lift acts trivially by right multiplication on the `x` with `x Z' = 0`. -/
theorem mul_eq (h : IsGLLift Q W e f g s) {x : CliffordAlgebra Q}
    (hx : ∀ i, x * ι Q (e i) = 0) :
    x * ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = x := by
  obtain ⟨c, hc⟩ := h.exists_eq
  rw [hc, mul_add, mul_one, Finset.mul_sum, Finset.sum_eq_zero, add_zero]
  exact fun i _ => by rw [← mul_assoc, hx, zero_mul]

/-- A normalized lift times a scalar `c` is unipotent in `C(V)` only for `c = 1`: on the nonzero
space of `x` with `x Z' = 0` right multiplication by `s c` is the scalar `c`. -/
theorem eq_one_of_isNilpotent (hF : IsHypFrame Q W e f) (h : IsGLLift Q W e f g s) {c : Kˣ}
    (hn : IsNilpotent (((s * scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) -
      (1 : CliffordAlgebra Q))) : c = 1 := by
  obtain ⟨x, hx0, hx⟩ := hF.exists_ne_zero_mul_ι_eq_zero
  obtain ⟨k, hk⟩ := hn
  have hstep : x * ((((s * scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) - 1) = ((c : K) - 1) • x := by
    change x * (_ * algebraMap K _ (c : K) - 1) = _
    rw [mul_sub, ← mul_assoc, h.mul_eq hx, mul_one, ← Algebra.commutes, ← Algebra.smul_def,
      sub_smul, one_smul]
  have hpow : ∀ m : ℕ, x * ((((s * scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) - 1) ^ m = ((c : K) - 1) ^ m • x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, hstep, smul_smul, pow_succ]
  have h0 := hpow k
  rw [hk, mul_zero] at h0
  have h2 := eq_zero_of_pow_eq_zero ((smul_eq_zero.1 h0.symm).resolve_right hx0)
  exact Units.ext (sub_eq_zero.1 h2)

/-- **Uniqueness of the normalized lift.** -/
protected theorem unique [FiniteDimensional K V] (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f)
    (hg : IsUnit g.det) (h : IsGLLift Q W e f g s) (h' : IsGLLift Q W e f g s') : s = s' := by
  have hP : specP Q s = specP Q s' := by
    refine LinearEquiv.toLinearMap_injective (hF.linearMap_ext (fun w hw => ?_) (fun i => ?_)
      fun i => ?_)
    · exact (h.apply_of_mem w hw).trans (h'.apply_of_mem w hw).symm
    · exact (h.apply_e i).trans (h'.apply_e i).symm
    · exact (hF.specP_f_eq h.apply_e h.apply_f hg i).trans
        (hF.specP_f_eq h'.apply_e h'.apply_f hg i).symm
  obtain ⟨c, rfl⟩ := exists_eq_mul_scalarGSpin_of_specP_eq hQ hP
  obtain ⟨x, hx0, hx⟩ := hF.exists_ne_zero_mul_ι_eq_zero
  have h1 := h.mul_eq hx
  change x * (_ * algebraMap K _ (c : K)) = x at h1
  rw [← mul_assoc, h'.mul_eq hx, ← Algebra.commutes, ← Algebra.smul_def] at h1
  have h2 : ((c : K) - 1) • x = 0 := by rw [sub_smul, one_smul, h1, sub_self]
  have h3 : c = 1 := Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hx0))
  rw [h3, map_one, mul_one]

end IsGLLift

/-- **The normalized lift of `1 + a bᵀ`** is `1 + z w` with `z = Σ aᵢ eᵢ`, `w = Σ bⱼ fⱼ`. -/
theorem isGLLift_dyadGSpin (hF : IsHypFrame Q W e f) (a b : Fin n → K)
    (hp : 1 + polar Q (∑ i, a i • e i) (∑ j, b j • f j) ≠ 0) :
    IsGLLift Q W e f (1 + vecMulVec a b)
      (dyadGSpin (hF.map_sum_e_eq_zero a) (hF.symm.map_sum_e_eq_zero b) hp) where
  apply_e j := by
    have h1 : polar Q (∑ j, b j • f j) (e j) = b j := by simpa using hF.polar_sum_e 0 b j
    have h2 : polar Q (∑ i, a i • e i) (e j) = 0 := by simpa using hF.polar_sum_e a 0 j
    rw [specP_dyadGSpin, h1, h2, mul_zero, zero_smul, sub_zero]
    simp [Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul, mul_comm]
  apply_f j := by
    have h1 : polar Q (∑ j, b j • f j) (f j) = 0 := by simpa using hF.polar_sum_f 0 b j
    rw [specP_dyadGSpin, h1, zero_smul, add_zero]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  apply_of_mem w hw := by
    have h1 : polar Q (∑ j, b j • f j) w = 0 := by
      rw [polar_comm, ← polarBilin_apply_apply, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, polarBilin_apply_apply, ((hF.mem_iff w).1 hw i).2, smul_zero]
    have h2 : polar Q (∑ i, a i • e i) w = 0 := by
      rw [polar_comm, ← polarBilin_apply_apply, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, polarBilin_apply_apply, ((hF.mem_iff w).1 hw i).1, smul_zero]
    rw [specP_dyadGSpin, h1, h2, mul_zero, zero_smul, zero_smul, add_zero, sub_zero]
  exists_eq := ⟨fun i => a i • ι Q (∑ j, b j • f j), by
    rw [coe_dyadGSpin, map_sum (ι Q) (fun i => a i • e i), Finset.sum_mul]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm]⟩

omit [Invertible (2 : K)] in
/-- `polar(Σ aᵢ eᵢ, Σ bⱼ fⱼ) = Σ aᵢ bᵢ`. -/
theorem IsHypFrame.polar_sum_sum (hF : IsHypFrame Q W e f) (a b : Fin n → K) :
    polar Q (∑ i, a i • e i) (∑ j, b j • f j) = b ⬝ᵥ a := by
  rw [← polarBilin_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : polar Q (∑ i, a i • e i) (f j) = a j := by simpa using hF.polar_sum_f a 0 j
  rw [map_smul, polarBilin_apply_apply, h, smul_eq_mul]

omit [Invertible (2 : K)] in
theorem det_one_add_vecMulVec (a b : Fin n → K) :
    (1 + vecMulVec a b).det = 1 + b ⬝ᵥ a := by
  rw [vecMulVec_eq (Fin 1), Matrix.det_one_add_replicateCol_mul_replicateRow]

/-- **Existence of the normalized lift**, with its norm: every invertible `g` has a normalized
lift `s`, and `s̄ s = det g`.  Both properties are multiplicative and hold for the matrices
`1 + a bᵀ`, among them the transvections and the diagonal matrices with one entry `≠ 1`. -/
theorem exists_isGLLift (hF : IsHypFrame Q W e f) {g : Matrix (Fin n) (Fin n) K}
    (hg : g.det ≠ 0) : ∃ s : GSpin Q, IsGLLift Q W e f g s ∧
      reverse ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap K _ g.det := by
  -- the statement for `1 + a bᵀ`
  have dyad : ∀ a b : Fin n → K, (1 + vecMulVec a b).det ≠ 0 → ∃ s : GSpin Q,
      IsGLLift Q W e f (1 + vecMulVec a b) s ∧
        reverse ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
            algebraMap K _ (1 + vecMulVec a b).det := by
    intro a b h
    rw [det_one_add_vecMulVec, ← hF.polar_sum_sum] at h ⊢
    exact ⟨_, isGLLift_dyadGSpin hF a b h, reverse_dyadGSpin_mul_self _ _ h⟩
  -- the statement is multiplicative
  have mul : ∀ A B : Matrix (Fin n) (Fin n) K, (∃ s : GSpin Q, IsGLLift Q W e f A s ∧
      reverse ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap K _ A.det) →
      (∃ s : GSpin Q, IsGLLift Q W e f B s ∧
        reverse ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap K _ B.det) →
      ∃ s : GSpin Q, IsGLLift Q W e f (A * B) s ∧
        reverse ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap K _ (A * B).det := by
    rintro A B ⟨s, hs, hsN⟩ ⟨t, ht, htN⟩
    refine ⟨s * t, hs.mul ht, ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, reverse.map_mul, mul_assoc, ← mul_assoc (reverse _) _
      ((t : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q), hsN, Algebra.left_comm, htN, det_mul,
      map_mul]
  refine diagonal_transvection_induction_of_det_ne_zero _ g hg (fun D hD => ?_) (fun t => ?_)
    fun A B _ _ => mul A B
  · -- a diagonal matrix is a product of diagonal matrices with one entry `≠ 1`
    rw [det_diagonal] at hD
    have hD' : ∀ i, D i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
    have key : ∀ S : Finset (Fin n), ∃ s : GSpin Q,
        IsGLLift Q W e f (diagonal fun i => if i ∈ S then D i else 1) s ∧
          reverse ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
              algebraMap K _ (diagonal fun i => if i ∈ S then D i else 1).det := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨1, ?_, by simp⟩
        simpa using IsGLLift.one (Q := Q) (W := W) (e := e) (f := f)
      | insert a S ha ih =>
        have hsplit : (diagonal fun i => if i ∈ insert a S then D i else 1) =
            (1 + vecMulVec (Pi.single a (D a - 1)) (Pi.single a 1)) *
              diagonal fun i => if i ∈ S then D i else 1 := by
          rw [show (1 + vecMulVec (Pi.single a (D a - 1)) (Pi.single a 1) :
              Matrix (Fin n) (Fin n) K) = diagonal fun i => if i = a then D a else 1 by
            ext i j
            by_cases hij : i = j
            · subst hij
              by_cases hia : i = a <;> simp [vecMulVec_apply, hia]
            · by_cases hia : i = a
              · subst hia; simp [vecMulVec_apply, hij, Ne.symm hij]
              · simp [vecMulVec_apply, Pi.single_apply, hia, hij], diagonal_mul_diagonal]
          congr 1; ext i
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
        rw [hsplit]
        exact mul _ _ (dyad _ _ (by
          rw [det_one_add_vecMulVec, single_one_dotProduct, Pi.single_eq_same,
            add_sub_cancel]
          exact hD' a)) ih
    simpa using key Finset.univ
  · -- a transvection `1 + c Eᵢⱼ`, `i ≠ j`
    have ht : t.toMatrix = 1 + vecMulVec (Pi.single t.i t.c) (Pi.single t.j 1) := by
      rw [TransvectionStruct.toMatrix, transvection]
      congr 1; ext i j
      by_cases hi : t.i = i <;> by_cases hj : t.j = j <;>
        simp [vecMulVec_apply, hi, hj]
    rw [ht]
    refine dyad _ _ ?_
    rw [← ht, TransvectionStruct.det]
    exact one_ne_zero

/-! ## 3. The homomorphism -/

section Hom

variable [FiniteDimensional K V] (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f)

/-- **The lift `GL(Z') → GSpin(V)`** in the frame `e, f`: `g` goes to its normalized lift, which
acts by `g` on `Z' = ⟨eᵢ⟩`, by the contragredient on `Z'' = ⟨fᵢ⟩` and trivially on the complement
`W`, and satisfies `N(glLift g) = det g` (`reverse_glLift_mul_self`).
Unified: any field with `2` invertible. -/
def glLift : GL (Fin n) K →* GSpin Q :=
  have hdet : ∀ g : GL (Fin n) K, (g : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    fun g => (isUnits_det_units g).ne_zero
  { toFun := fun g => (exists_isGLLift hF (hdet g)).choose
    map_one' := (exists_isGLLift hF (hdet 1)).choose_spec.1.unique hQ hF (hdet 1).isUnit
      IsGLLift.one
    map_mul' := fun g h => (exists_isGLLift hF (hdet (g * h))).choose_spec.1.unique hQ hF
      (hdet (g * h)).isUnit ((exists_isGLLift hF (hdet g)).choose_spec.1.mul
        (exists_isGLLift hF (hdet h)).choose_spec.1) }

theorem isGLLift_glLift (g : GL (Fin n) K) : IsGLLift Q W e f g (glLift hQ hF g) :=
  (exists_isGLLift hF (isUnits_det_units g).ne_zero).choose_spec.1

/-- `glLift g = s` iff `s` is the normalized lift of `g`. -/
theorem glLift_eq_iff {g : GL (Fin n) K} {s : GSpin Q} :
    glLift hQ hF g = s ↔ IsGLLift Q W e f g s :=
  ⟨fun h => h ▸ isGLLift_glLift hQ hF g,
    fun h => (isGLLift_glLift hQ hF g).unique hQ hF (isUnits_det_units g) h⟩

/-- **`N ∘ glLift = det`**: `s̄ s = det g` for `s = glLift g`.
Unified: any field with `2` invertible. -/
theorem reverse_glLift_mul_self (g : GL (Fin n) K) :
    reverse ((glLift hQ hF g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((glLift hQ hF g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      algebraMap K _ (g : Matrix (Fin n) (Fin n) K).det :=
  (exists_isGLLift hF (isUnits_det_units g).ne_zero).choose_spec.2

/-- `P(glLift g)` acts on `Z'` by `g`. -/
theorem specP_glLift_e (g : GL (Fin n) K) (j : Fin n) :
    specP Q (glLift hQ hF g) (e j) = ∑ i, (g : Matrix (Fin n) (Fin n) K) i j • e i :=
  (isGLLift_glLift hQ hF g).apply_e j

/-- `P(glLift g)` acts on `Z''` by the contragredient of `g`. -/
theorem specP_glLift_f (g : GL (Fin n) K) (j : Fin n) :
    specP Q (glLift hQ hF g) (f j) =
      ∑ i, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j i • f i := by
  have h := isGLLift_glLift hQ hF g
  rw [hF.specP_f_eq h.apply_e h.apply_f (isUnits_det_units g), Matrix.coe_units_inv]

/-- `P(glLift g)` fixes the orthogonal complement `W`. -/
theorem specP_glLift_of_mem (g : GL (Fin n) K) {w : V} (hw : w ∈ W) :
    specP Q (glLift hQ hF g) w = w :=
  (isGLLift_glLift hQ hF g).apply_of_mem w hw

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- The coordinates of `Σ aᵢ eᵢ` determine it. -/
theorem IsHypFrame.sum_smul_e_injective (hF : IsHypFrame Q W e f) :
    Function.Injective fun a : Fin n → K => ∑ i, a i • e i := fun a b hab => by
  ext i
  have h : ∀ a : Fin n → K, polar Q (∑ i, a i • e i) (f i) = a i := fun a => by
    simpa using hF.polar_sum_f a 0 i
  have := congrArg (fun v => polar Q v (f i)) hab
  simpa only [h] using this

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- The matrix of `g` is determined by the action of a lift. -/
theorem eq_of_forall_sum_smul_e_eq (hF : IsHypFrame Q W e f) {g h : GL (Fin n) K}
    (H : ∀ j, ∑ i, (g : Matrix (Fin n) (Fin n) K) i j • e i =
      ∑ i, (h : Matrix (Fin n) (Fin n) K) i j • e i) : g = h := by
  apply Units.ext
  ext i j
  exact congrFun (hF.sum_smul_e_injective (H j)) i

theorem glLift_injective : Function.Injective (glLift hQ hF) := fun g h hgh =>
  eq_of_forall_sum_smul_e_eq hF fun j => by
    rw [← specP_glLift_e hQ hF, hgh, specP_glLift_e]

end Hom

end GSpinGGP
