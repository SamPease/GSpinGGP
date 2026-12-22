/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpLocal
import GSpinGGP.Foundations.NilpotentConj
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Finite exponential and logarithm of skew and orthogonal endomorphisms

For a bilinear form `B` on a vector space `U` over a field `F` of characteristic `0`, with the
finite exponential `IsNilpotent.exp` and logarithm `IsNilpotent.log` (Tau Ceti):

* `isAdjointPair_exp_of_isAdjointPair`, `isOrthogonal_exp_of_isAdjointPair`: `e^N` is an isometry
  for nilpotent skew `N` (`(e^N)^* = e^{-N}`);
* `isAdjointPair_log_of_isOrthogonal`: `log u` is skew for a unipotent isometry `u`;
* `det_sq_eq_one_of_isOrthogonal`: `(det g)^2 = 1` for an isometry `g` of a nondegenerate form
  (Tau Ceti `TauCeti.BilinForm.IsIsometry.det_sq_eq_one`);
* `det_exp_eq_one_of_isAdjointPair`: `det e^N = 1` for nilpotent skew `N` and `B` nondegenerate
  (`e^N = (e^{N/2})^2`).

The proofs pass to pairs `(X, Y) ∈ End U × (End U)ᵐᵒᵖ` with `B(X u, v) = B(u, Y v)`, a subalgebra
(`adjointPairSubalgebra`) stable under finite sums of powers.
-/

noncomputable section

open IsNilpotent

set_option linter.style.haveILetI false

namespace GSpinGGP

theorem _root_.IsNilpotent.unop_log_op {A : Type*} [Ring A] [Module ℚ A] {x : A}
    (hx : IsNilpotent (x - 1)) : MulOpposite.unop (log (MulOpposite.op x)) = log x := by
  obtain ⟨k, hk⟩ := hx
  have hk' : (MulOpposite.op x - 1) ^ k = 0 := by
    rw [← MulOpposite.op_one, ← MulOpposite.op_sub, ← MulOpposite.op_pow, hk, MulOpposite.op_zero]
  rw [log_eq_sum hk, log_eq_sum hk']
  simp

section Subalgebra

variable {F : Type*} [Field F] [CharZero F]

/-- A finite sum of rational multiples of powers stays in an `F`-subalgebra. -/
private theorem rat_smul_pow_mem {A : Type*} [Ring A] [Algebra F A] [Module ℚ A]
    [IsScalarTower ℚ F A] (S : Subalgebra F A) {x : A} (hx : x ∈ S) (q : ℚ) (i : ℕ) :
    q • x ^ i ∈ S :=
  Submodule.smul_of_tower_mem (Subalgebra.toSubmodule S) q (Subalgebra.pow_mem S hx i)

theorem exp_mem_subalgebra_of_mem {A : Type*} [Ring A] [Algebra F A] [Module ℚ A]
    [IsScalarTower ℚ F A] (S : Subalgebra F A) {x : A} (hx : x ∈ S) : exp x ∈ S := by
  rw [IsNilpotent.exp]
  exact Subalgebra.sum_mem _ fun i _ => rat_smul_pow_mem S hx _ i

theorem log_mem_subalgebra_of_mem {A : Type*} [Ring A] [Algebra F A] [Module ℚ A]
    [IsScalarTower ℚ F A] (S : Subalgebra F A) {x : A} (hx : x ∈ S) : log x ∈ S := by
  rw [log_def]
  exact Subalgebra.sum_mem _ fun i _ =>
    rat_smul_pow_mem S (Subalgebra.sub_mem _ hx (Subalgebra.one_mem _)) _ i

end Subalgebra

section Finite

variable {F : Type*} [NontriviallyNormedField F] [CharZero F]
  {U : Type*} [AddCommGroup U] [Module F U] [Module ℚ U] [IsScalarTower ℚ F U]

variable {B : LinearMap.BilinForm F U}

omit [IsScalarTower ℚ F U] in
/-- **`(e^N)^* = e^{-N}`** for nilpotent `N` with `N^* = -N`. -/
theorem isAdjointPair_exp_of_isAdjointPair {N : Module.End F U} (hN : IsNilpotent N)
    (hskew : LinearMap.IsAdjointPair B B ⇑N ⇑(-N)) :
    LinearMap.IsAdjointPair B B ⇑(exp N) ⇑(exp (-N)) := by
  set Z : Module.End F U × (Module.End F U)ᵐᵒᵖ := (N, MulOpposite.op (-N))
  have hZ : Z ∈ adjointPairSubalgebra B := hskew
  have hZn : IsNilpotent Z := by
    obtain ⟨k, hk⟩ := hN
    have hk2 : (-N) ^ k = 0 := by rw [neg_pow, hk, mul_zero]
    refine ⟨k, Prod.ext (by simpa [Z] using hk) ?_⟩
    change MulOpposite.op (-N) ^ k = 0
    rw [← MulOpposite.op_pow, hk2, MulOpposite.op_zero]
  have hm := exp_mem_subalgebra_of_mem _ hZ
  have e1 : (exp Z).1 = exp N := map_exp hZn (RingHom.fst _ _)
  have e2 : MulOpposite.unop (exp Z).2 = exp (-N) := by
    rw [show (exp Z).2 = exp Z.2 from map_exp hZn (RingHom.snd _ _)]
    exact unop_exp_op
  have : LinearMap.IsAdjointPair B B ⇑(exp Z).1 ⇑(MulOpposite.unop (exp Z).2) := hm
  rwa [e1, e2] at this

omit [IsScalarTower ℚ F U] in
/-- **`e^N` is an isometry** for nilpotent `N` with `N^* = -N`. -/
theorem isOrthogonal_exp_of_isAdjointPair {N : Module.End F U} (hN : IsNilpotent N)
    (hskew : LinearMap.IsAdjointPair B B ⇑N ⇑(-N)) :
    B.IsOrthogonal (exp N : Module.End F U) := fun x y => by
  have e : exp (-N) * exp N = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl N)) hN.neg hN, neg_add_cancel,
      exp_zero]
  have e' : (exp (-N) : Module.End F U) ((exp N : Module.End F U) y) = y := by
    rw [← mul_apply_eq_comp, e, one_apply_eq_self]
  rw [isAdjointPair_exp_of_isAdjointPair hN hskew x, e']

/-- **`log u` is skew** for a unipotent isometry `u`. -/
theorem isAdjointPair_log_of_isOrthogonal {u : (Module.End F U)ˣ}
    (hu : IsNilpotent ((u : Module.End F U) - 1)) (horth : B.IsOrthogonal (u : Module.End F U)) :
    LinearMap.IsAdjointPair B B ⇑(log (u : Module.End F U)) ⇑(-log (u : Module.End F U)) := by
  set L := log (u : Module.End F U)
  have hL : IsNilpotent L := isNilpotent_log hu
  have huL : (u : Module.End F U) = exp L := (exp_log hu).symm
  have hinv : ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U) = exp (-L) :=
    val_inv_eq_exp_neg_of_val_eq_exp hL huL
  have hinv1 : IsNilpotent (((u⁻¹ : (Module.End F U)ˣ) : Module.End F U) - 1) := by
    rw [hinv]
    obtain ⟨k, hk⟩ := hL.neg
    exact ⟨k, pow_exp_sub_one_eq_zero hk⟩
  set Z : Module.End F U × (Module.End F U)ᵐᵒᵖ :=
    ((u : Module.End F U), MulOpposite.op ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U))
  have hZ : Z ∈ adjointPairSubalgebra B := by
    intro x y
    change B ((u : Module.End F U) x) y = B x (((u⁻¹ : (Module.End F U)ˣ) : Module.End F U) y)
    conv_lhs => rw [show y = (u : Module.End F U) (((u⁻¹ : (Module.End F U)ˣ) :
      Module.End F U) y) by rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]]
    exact horth _ _
  have hZn : IsNilpotent (Z - 1) := by
    obtain ⟨k, hk⟩ := hu
    obtain ⟨l, hl⟩ := hinv1
    refine ⟨k + l, Prod.ext ?_ ?_⟩
    · simp [Z, pow_add, hk]
    · change (MulOpposite.op (((u⁻¹ : (Module.End F U)ˣ) : Module.End F U)) - 1) ^ (k + l) = 0
      rw [← MulOpposite.op_one, ← MulOpposite.op_sub, ← MulOpposite.op_pow, pow_add, hl,
        mul_zero, MulOpposite.op_zero]
  have hm := log_mem_subalgebra_of_mem _ hZ
  have e1 : (log Z).1 = L := map_log hZn (RingHom.fst _ _)
  have e2 : MulOpposite.unop (log Z).2 = -L := by
    rw [show (log Z).2 = log Z.2 from map_log hZn (RingHom.snd _ _)]
    change MulOpposite.unop (log (MulOpposite.op _)) = -L
    rw [unop_log_op hinv1, hinv, log_exp hL.neg]
  have : LinearMap.IsAdjointPair B B ⇑(log Z).1 ⇑(MulOpposite.unop (log Z).2) := hm
  rwa [e1, e2] at this

omit [CharZero F] [Module ℚ U] [IsScalarTower ℚ F U] in
/-- **The determinant of an isometry of a nondegenerate form squares to `1`** (Tau Ceti
`TauCeti.BilinForm.IsIsometry.det_sq_eq_one`). -/
theorem det_sq_eq_one_of_isOrthogonal [FiniteDimensional F U] (hB : B.Nondegenerate)
    {g : Module.End F U} (hg : B.IsOrthogonal g) : LinearMap.det g ^ 2 = 1 :=
  TauCeti.BilinForm.IsIsometry.det_sq_eq_one (Module.Free.chooseBasis F U)
    (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero _).mp hB.1)) hg

omit [CharZero F] [Module ℚ U] [IsScalarTower ℚ F U] in
/-- The square `g ∘ₗ g` of an isometry of a nondegenerate bilinear form has determinant `1`. -/
theorem det_comp_self_eq_one_of_isOrthogonal [FiniteDimensional F U] (hB : B.Nondegenerate)
    {g : Module.End F U} (hg : B.IsOrthogonal g) : LinearMap.det (g ∘ₗ g) = 1 := by
  rw [LinearMap.det_comp, ← pow_two]
  exact det_sq_eq_one_of_isOrthogonal hB hg

omit [IsScalarTower ℚ F U] in
/-- **`det e^N = 1`** for nilpotent `N` with `N^* = -N`, `B` nondegenerate: `e^N = (e^{N/2})^2`
and `det e^{N/2} = ±1`. -/
theorem det_exp_eq_one_of_isAdjointPair [FiniteDimensional F U] (hB : B.Nondegenerate)
    {N : Module.End F U} (hN : IsNilpotent N) (hskew : LinearMap.IsAdjointPair B B ⇑N ⇑(-N)) :
    LinearMap.det (exp N) = 1 := by
  set M := (2⁻¹ : F) • N
  have hM : IsNilpotent M := hN.smul _
  have hMs : LinearMap.IsAdjointPair B B ⇑M ⇑(-M) := by
    have := hskew.smul (2⁻¹ : F)
    simpa [M, smul_neg] using this
  have e : exp N = exp M * exp M := by
    rw [← exp_add_of_commute (Commute.refl M) hM hM]
    congr 1
    simp only [M, ← add_smul]
    norm_num
  rw [e, map_mul, ← sq]
  exact det_sq_eq_one_of_isOrthogonal hB (isOrthogonal_exp_of_isAdjointPair hM hMs)

end Finite

/-! ## The analytic exponential near `0` (`p`-adic case) -/

section Analytic

open Topology Filter

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
  {U : Type*} [AddCommGroup U] [Module F U] [Module.Finite F U]
  [TopologicalSpace (Module.End F U)] [IsModuleTopology F (Module.End F U)]

/-- **`(e^Y)^* = e^{-Y}`** for skew `Y` near `0` (`expA`; `p`-adic case). -/
theorem eventually_isAdjointPair_expA (B : LinearMap.BilinForm F U) :
    ∀ᶠ (Y : Module.End F U) in 𝓝 0, LinearMap.IsAdjointPair B B ⇑Y ⇑(-Y) →
      LinearMap.IsAdjointPair B B ⇑(expA F Y) ⇑(expA F (-Y)) := by
  let E := Module.End F U
  let A₂ := E × Eᵐᵒᵖ
  let _ : TopologicalSpace A₂ := moduleTopology F A₂
  have : IsModuleTopology F A₂ := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd F A₂
  have := IsModuleTopology.toContinuousAdd F E
  have h1 := eventually_map_expA (F := F) (A := A₂) (B := E) (LinearMap.fst F E Eᵐᵒᵖ)
    (fun Z n => Prod.pow_fst Z n)
  have h2 := eventually_map_expA (F := F) (A := A₂) (B := E)
    ((MulOpposite.opLinearEquiv F).symm.toLinearMap ∘ₗ LinearMap.snd F E Eᵐᵒᵖ)
    (fun Z n => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        MulOpposite.coe_opLinearEquiv_symm]
      change MulOpposite.unop ((Z ^ n : E × Eᵐᵒᵖ).2) = MulOpposite.unop (Z : E × Eᵐᵒᵖ).2 ^ n
      rw [Prod.pow_snd, MulOpposite.unop_pow])
  let j : E →ₗ[F] A₂ :=
    LinearMap.prod LinearMap.id ((MulOpposite.opLinearEquiv F).toLinearMap ∘ₗ (-LinearMap.id))
  have hj : Continuous j := IsModuleTopology.continuous_of_linearMap j
  have hjt : Filter.Tendsto j (𝓝 0) (𝓝 0) := hj.tendsto' 0 0 (map_zero j)
  filter_upwards [hjt.eventually h1, hjt.eventually h2] with Y hY1 hY2 hskew
  have e1 : (expA F (j Y)).1 = expA F Y := hY1
  have e2 : MulOpposite.unop (expA F (j Y)).2 = expA F (-Y) := hY2
  have hP : expA F (j Y) ∈ adjointPairSubalgebra B :=
    expA_mem_subalgebra _ (show j Y ∈ adjointPairSubalgebra B from hskew)
  have : LinearMap.IsAdjointPair B B ⇑(expA F (j Y)).1
    ⇑(MulOpposite.unop (expA F (j Y)).2 : Module.End F U) := hP
  rwa [e1, e2] at this

/-- **`e^Y` is an isometry** for skew `Y` near `0` (`expA`; `p`-adic case). -/
theorem eventually_isOrthogonal_expA (B : LinearMap.BilinForm F U) :
    ∀ᶠ (Y : Module.End F U) in 𝓝 0, LinearMap.IsAdjointPair B B ⇑Y ⇑(-Y) →
      B.IsOrthogonal (expA F Y : Module.End F U) := by
  letI := isTopologicalRing_of_moduleTopology F (Module.End F U)
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := Module.End F U)
  have hneg : ∀ᶠ Y in 𝓝 (0 : Module.End F U), -Y ∈ Ui :=
    (continuous_neg.tendsto' (0 : Module.End F U) 0 neg_zero).eventually hUi
  filter_upwards [eventually_isAdjointPair_expA B, hneg] with Y hY hYn hskew x y
  have e : (expA F (-Y) : Module.End F U) ((expA F Y : Module.End F U) y) = y := by
    have := hinv (-Y) hYn
    rw [neg_neg] at this
    rw [← mul_apply_eq_comp, this, one_apply_eq_self]
  rw [hY hskew x, e]

/-- **`det e^Y = 1`** for skew `Y` near `0`, `B` nondegenerate (`expA`; `p`-adic case):
`e^Y = (e^{Y/2})^2` and `det e^{Y/2} = ±1`. -/
theorem eventually_det_expA_eq_one {B : LinearMap.BilinForm F U} (hB : B.Nondegenerate) :
    ∀ᶠ (Y : Module.End F U) in 𝓝 0, LinearMap.IsAdjointPair B B ⇑Y ⇑(-Y) →
      LinearMap.det (expA F Y : Module.End F U) = 1 := by
  letI := isTopologicalRing_of_moduleTopology F (Module.End F U)
  haveI : ContinuousSMul F (Module.End F U) := IsModuleTopology.toContinuousSMul F _
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := Module.End F U)
  have hc : Continuous fun Y : Module.End F U => (2⁻¹ : F) • Y := continuous_const_smul _
  have ht : Filter.Tendsto (fun Y : Module.End F U => (2⁻¹ : F) • Y) (𝓝 0) (𝓝 0) :=
    hc.tendsto' 0 0 (smul_zero _)
  filter_upwards [ht.eventually (eventually_isOrthogonal_expA B), ht.eventually hUa]
    with Y hY hYa hskew
  have hs : LinearMap.IsAdjointPair B B ⇑((2⁻¹ : F) • Y) ⇑(-((2⁻¹ : F) • Y)) := by
    have := hskew.smul (2⁻¹ : F)
    simpa [smul_neg] using this
  have e : expA F Y = expA F ((2⁻¹ : F) • Y) * expA F ((2⁻¹ : F) • Y) := by
    rw [← hadd _ hYa _ hYa (Commute.refl _), ← add_smul]
    norm_num
  rw [e, map_mul, ← sq]
  exact det_sq_eq_one_of_isOrthogonal hB (hY hs)

end Analytic

end GSpinGGP
