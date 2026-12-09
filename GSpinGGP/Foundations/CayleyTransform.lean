/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.RingTheory.Adjoin.Unit
import GSpinGGP.Foundations.BilinFormAdjoint

/-!
# The Cayley transform of a skew endomorphism

Let `B` be a bilinear form on a finite-dimensional space `V` over a field in which `2` is
invertible, and `X` a `B`-skew endomorphism.  For `μ ≠ 0` with `μ − X` invertible, the Cayley
transform `s = (μ + X)(μ − X)⁻¹` is a `B`-isometry lying in `K[X]`; it fixes exactly `ker X`, and
has no eigenvector with eigenvalue `−1`.

* `LinearMap.BilinForm.cayley_spec`: these properties, for a given `μ`.
* `LinearMap.BilinForm.exists_cayley`: over an infinite field such a `μ` exists (`X` has finitely
  many eigenvalues).
* `LinearMap.BilinForm.exists_cayley_commute_iff`: the Cayley transform has the same commutant as
  `X`.
* `LinearMap.BilinForm.det_cayley_eq_one` and
  `LinearMap.BilinForm.exists_cayley_det_one_commute_iff`: for nondegenerate symmetric `B`, the
  Cayley transform also has determinant `1`.
-/

namespace GSpinGGP

open Module

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]

/-- **The Cayley transform of a skew endomorphism.**  For a `B`-skew endomorphism `X`, `μ ≠ 0` with
`μ − X` invertible, and `s = (μ + X)(μ − X)⁻¹`: `s` is a `B`-isometry in `K[X]`,
`s v = v ↔ X v = 0`, and `s v = −v → v = 0`. -/
theorem _root_.LinearMap.BilinForm.cayley_spec [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} {X : Module.End K V} (hX : B.IsSkewAdjoint X) {μ : K}
    (hμ0 : μ ≠ 0) (hu : IsUnit (algebraMap K (Module.End K V) μ - X)) :
    B.IsOrthogonal ((algebraMap K (Module.End K V) μ + X) *
        Ring.inverse (algebraMap K (Module.End K V) μ - X)) ∧
      (algebraMap K (Module.End K V) μ + X) *
          Ring.inverse (algebraMap K (Module.End K V) μ - X) ∈ Algebra.adjoin K {X} ∧
      (∀ v, ((algebraMap K (Module.End K V) μ + X) *
          Ring.inverse (algebraMap K (Module.End K V) μ - X)) v = v ↔ X v = 0) ∧
      ∀ v, ((algebraMap K (Module.End K V) μ + X) *
          Ring.inverse (algebraMap K (Module.End K V) μ - X)) v = -v → v = 0 := by
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  set u : Module.End K V := algebraMap K (Module.End K V) μ - X with hu_def
  set p : Module.End K V := algebraMap K (Module.End K V) μ + X with hp_def
  set ui : Module.End K V := Ring.inverse u with hui
  have hu_apply : ∀ v, u v = μ • v - X v := fun v => by simp [hu_def]
  have hp_apply : ∀ v, p v = μ • v + X v := fun v => by simp [hp_def]
  have huX : Commute u X := Commute.sub_left (Algebra.commutes μ X) (Commute.refl X)
  have hpu : Commute p u :=
    Commute.add_left (Algebra.commute_algebraMap_left μ _)
      (Commute.sub_right (Algebra.commute_algebraMap_left μ X).symm (Commute.refl X))
  have hU : (hu.unit : Module.End K V) = u := rfl
  have hui' : ui = ((hu.unit⁻¹ : (Module.End K V)ˣ) : Module.End K V) :=
    Ring.inverse_unit hu.unit
  have hpui : Commute p ui := by
    rw [hui']
    exact (Commute.units_inv_left (u := hu.unit) hpu.symm).symm
  have hu_ui : ∀ v, u (ui v) = v := fun v => by
    rw [← mul_apply_eq_comp, hui, Ring.mul_inverse_cancel u hu, one_apply_eq_self]
  have hui_u : ∀ v, ui (u v) = v := fun v => by
    rw [← mul_apply_eq_comp, hui, Ring.inverse_mul_cancel u hu, one_apply_eq_self]
  -- `u (s v) = p v`
  have hus : ∀ v, u ((p * ui) v) = p v := fun v => by
    rw [hpui.eq, mul_apply_eq_comp, hu_ui]
  refine ⟨?_, ?_, fun v => ⟨fun h => ?_, fun h => ?_⟩, fun v h => ?_⟩
  · -- `B((μ + X)a, (μ + X)b) = B((μ − X)a, (μ − X)b)`
    intro a b
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hp_apply, hp_apply]
    conv_rhs => rw [← hu_ui a, ← hu_ui b, hu_apply (ui a), hu_apply (ui b)]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hX.eq (ui a) (ui b)]
    ring
  · have hXm : X ∈ Algebra.adjoin K {X} := Algebra.subset_adjoin (Set.mem_singleton X)
    have hum : u ∈ Algebra.adjoin K {X} :=
      Subalgebra.sub_mem _ (Subalgebra.algebraMap_mem _ μ) hXm
    have hpm : p ∈ Algebra.adjoin K {X} :=
      Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ μ) hXm
    have huim : ui ∈ Algebra.adjoin K {X} := by
      have h := Units.inv_mem_adjoin (K := K) hu.unit (IsIntegral.of_finite K _)
      rw [hU, ← hui'] at h
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hum) h
    exact Subalgebra.mul_mem _ hpm huim
  · have h1 := hus v
    rw [h, hu_apply, hp_apply] at h1
    have h3 : (2 : K) • X v = 0 :=
      calc (2 : K) • X v = (μ • v + X v) - (μ • v - X v) := by rw [two_smul]; abel
        _ = 0 := sub_eq_zero.mpr h1.symm
    exact (smul_eq_zero.mp h3).resolve_left h2
  · have hpv : p v = u v := by rw [hp_apply, hu_apply, h, add_zero, sub_zero]
    rw [hpui.eq, mul_apply_eq_comp, hpv, hui_u]
  · have h1 := hus v
    rw [h, map_neg, hu_apply, hp_apply] at h1
    have h3 : (2 * μ) • v = 0 :=
      calc (2 * μ) • v = (μ • v + X v) - -(μ • v - X v) := by rw [mul_smul, two_smul]; abel
        _ = 0 := sub_eq_zero.mpr h1.symm
    exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero h2 hμ0)

/-- **A Cayley transform exists** over an infinite field: for a `B`-skew endomorphism `X` there is
a `B`-isometry `s ∈ K[X]` with `s v = v ↔ X v = 0` and `s v = −v → v = 0` (`cayley_spec`, for
`μ ≠ 0` outside the finite set of eigenvalues of `X`). -/
theorem _root_.LinearMap.BilinForm.exists_cayley [Infinite K] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} {X : Module.End K V} (hX : B.IsSkewAdjoint X) :
    ∃ s : Module.End K V, B.IsOrthogonal s ∧ s ∈ Algebra.adjoin K {X} ∧
      (∀ v, s v = v ↔ X v = 0) ∧ ∀ v, s v = -v → v = 0 := by
  obtain ⟨μ, hμ⟩ := ((Module.End.finite_hasEigenvalue X).union
    (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hμ
  have hu : IsUnit (algebraMap K (Module.End K V) μ - X) :=
    spectrum.notMem_iff.mp fun h => hμ.1 (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h)
  exact ⟨_, LinearMap.BilinForm.cayley_spec hX hμ.2 hu⟩

/-- The Cayley transform `s = (μ + X)(μ − X)⁻¹` has the same commutant as `X`:
`(s + 1) X = μ (s − 1)` and `s + 1` is injective. -/
theorem _root_.LinearMap.BilinForm.cayley_commute_iff [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} {X : Module.End K V} (hX : B.IsSkewAdjoint X) {μ : K}
    (hμ0 : μ ≠ 0) (hu : IsUnit (algebraMap K (Module.End K V) μ - X)) (h : Module.End K V) :
    Commute h ((algebraMap K (Module.End K V) μ + X) *
        Ring.inverse (algebraMap K (Module.End K V) μ - X)) ↔ Commute h X := by
  obtain ⟨-, hadj, -, hneg⟩ := LinearMap.BilinForm.cayley_spec hX hμ0 hu
  set m : Module.End K V := algebraMap K (Module.End K V) μ with hm
  set s : Module.End K V := (m + X) * Ring.inverse (m - X) with hs
  refine ⟨fun hcs => ?_, fun hcx => Algebra.commute_of_mem_adjoin_singleton_of_commute hadj hcx⟩
  have hsu : s * (m - X) = m + X := by
    rw [hs, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hms : s * m = m * s := (Algebra.commutes μ s).symm
  have key : (s + 1) * X = m * (s - 1) := by
    have h1 : s * m - s * X = m + X := by rw [← mul_sub, hsu]
    rw [hms] at h1
    calc (s + 1) * X = s * X + X := by rw [add_mul, one_mul]
      _ = (m * s - (m * s - s * X)) + X := by abel
      _ = (m * s - (m + X)) + X := by rw [h1]
      _ = m * (s - 1) := by rw [mul_sub, mul_one]; abel
  have hinj : Function.Injective ⇑(s + 1 : Module.End K V) := fun v w hvw => by
    have h0 : s (v - w) = -(v - w) := by
      simp only [LinearMap.add_apply, one_apply_eq_self] at hvw
      rw [map_sub]
      linear_combination (norm := module) hvw
    exact sub_eq_zero.mp (hneg _ h0)
  have hc1 : Commute h (s + 1) := hcs.add_right (Commute.one_right h)
  have hc2 : Commute h (m * (s - 1)) :=
    (Algebra.commute_algebraMap_right μ h).mul_right (hcs.sub_right (Commute.one_right h))
  have e : (s + 1) * (h * X) = (s + 1) * (X * h) := by
    calc (s + 1) * (h * X) = h * ((s + 1) * X) := by
          rw [← mul_assoc, ← hc1.eq, mul_assoc]
      _ = (m * (s - 1)) * h := by rw [key, hc2.eq]
      _ = (s + 1) * (X * h) := by rw [← key, mul_assoc]
  refine LinearMap.ext fun v => hinj ?_
  have := congrArg (fun f : Module.End K V => f v) e
  simpa only [mul_apply_eq_comp] using this

/-- **A Cayley transform with the same commutant.**  Over an infinite field, a `B`-skew
endomorphism `X` has a Cayley transform `s = (μ + X)(μ − X)⁻¹`: a `B`-isometry in `K[X]` without
eigenvector of eigenvalue `−1`, such that an endomorphism commutes with `s` iff it commutes with `X`
(`(s + 1) X = μ (s − 1)` and `s + 1` is injective). -/
theorem _root_.LinearMap.BilinForm.exists_cayley_commute_iff [Infinite K] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} {X : Module.End K V} (hX : B.IsSkewAdjoint X) :
    ∃ s : Module.End K V, B.IsOrthogonal s ∧ s ∈ Algebra.adjoin K {X} ∧
      (∀ v, s v = -v → v = 0) ∧ ∀ h : Module.End K V, Commute h s ↔ Commute h X := by
  obtain ⟨μ, hμ⟩ := ((Module.End.finite_hasEigenvalue X).union
    (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hμ
  have hu : IsUnit (algebraMap K (Module.End K V) μ - X) :=
    spectrum.notMem_iff.mp fun h => hμ.1 (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h)
  obtain ⟨hso, hadj, -, hneg⟩ := LinearMap.BilinForm.cayley_spec hX hμ.2 hu
  exact ⟨_, hso, hadj, hneg, LinearMap.BilinForm.cayley_commute_iff hX hμ.2 hu⟩

omit [Invertible (2 : K)] in
/-- **Determinant of the Cayley transform.**  For a nondegenerate `B` and `B`-skew `X`,
`B((μ + X) u, v) = B(u, (μ − X) v)` gives `M(μ + X)ᵀ J = J M(μ − X)`, hence
`det(μ + X) = det(μ − X)` and `det((μ + X)(μ − X)⁻¹) = 1`. -/
theorem _root_.LinearMap.BilinForm.det_cayley_eq_one [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hnd : B.Nondegenerate)
    {X : Module.End K V} (hX : B.IsSkewAdjoint X) {μ : K}
    (hu : IsUnit (algebraMap K (Module.End K V) μ - X)) :
    LinearMap.det ((algebraMap K (Module.End K V) μ + X) *
      Ring.inverse (algebraMap K (Module.End K V) μ - X)) = 1 := by
  classical
  set p : Module.End K V := algebraMap K (Module.End K V) μ + X
  set u : Module.End K V := algebraMap K (Module.End K V) μ - X
  have hadj : ∀ x y, B (p x) y = B x (u y) := fun x y => by
    simp only [p, u, LinearMap.add_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
      map_add, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hx := hX x y
    simp only [Pi.neg_apply, map_neg] at hx
    rw [hx]
    ring
  let b := Module.finBasis K V
  set J := LinearMap.BilinForm.toMatrix b B
  set P := LinearMap.toMatrix b b p
  set U := LinearMap.toMatrix b b u
  have hJ : J.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd
  have hmat : P.transpose * J = J * U := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, P, U,
      LinearMap.BilinForm.toMatrix_apply]
    have h1 : ∑ k, LinearMap.toMatrix b b p k i * B (b k) (b j) = B (p (b i)) (b j) := by
      have hp : p (b i) = ∑ k, LinearMap.toMatrix b b p k i • b k := by
        simp [LinearMap.toMatrix_apply]
      conv_rhs => rw [hp]
      simp [map_sum, map_smul]
    have h2 : ∑ k, B (b i) (b k) * LinearMap.toMatrix b b u k j = B (b i) (u (b j)) := by
      have hu' : u (b j) = ∑ k, LinearMap.toMatrix b b u k j • b k := by
        simp [LinearMap.toMatrix_apply]
      conv_rhs => rw [hu']
      simp [map_sum, map_smul, mul_comm]
    rw [h1, h2, hadj]
  have hdet_eq : LinearMap.det p = LinearMap.det u := by
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
      LinearMap.det_toMatrix, mul_comm J.det] at hd
    exact mul_right_cancel₀ hJ hd
  have hinv : LinearMap.det (Ring.inverse u) * LinearMap.det u = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  rw [map_mul, hdet_eq, mul_comm, hinv]

/-- **A Cayley transform in `SO(B)` with the same commutant.**  Combines `cayley_spec`,
`cayley_commute_iff`, and `det_cayley_eq_one`. -/
theorem _root_.LinearMap.BilinForm.exists_cayley_det_one_commute_iff [Infinite K]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hnd : B.Nondegenerate)
    {X : Module.End K V} (hX : B.IsSkewAdjoint X) :
    ∃ s : Module.End K V, B.IsOrthogonal s ∧ LinearMap.det s = 1 ∧ s ∈ Algebra.adjoin K {X} ∧
      (∀ v, s v = v ↔ X v = 0) ∧ (∀ v, s v = -v → v = 0) ∧
      ∀ h : Module.End K V, Commute h s ↔ Commute h X := by
  obtain ⟨μ, hμ⟩ := ((Module.End.finite_hasEigenvalue X).union
    (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hμ
  have hu : IsUnit (algebraMap K (Module.End K V) μ - X) :=
    spectrum.notMem_iff.mp fun h => hμ.1 (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h)
  obtain ⟨hso, hadj, hfix, hneg⟩ := LinearMap.BilinForm.cayley_spec hX hμ.2 hu
  exact ⟨_, hso, LinearMap.BilinForm.det_cayley_eq_one hnd hX hu, hadj, hfix, hneg,
    LinearMap.BilinForm.cayley_commute_iff hX hμ.2 hu⟩

end GSpinGGP
