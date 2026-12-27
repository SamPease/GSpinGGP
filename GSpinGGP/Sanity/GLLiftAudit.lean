/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.MirabolicTriple
import GSpinGGP.Foundations.HypPlane

/-!
# Audit of `glLift` for a line

For `dim Z' = 1` the lift of `t ∈ GL₁` is the explicit element `f e + t e f` of `C(V)`
(`glLift_scalar_eq_hypGSpin`).  On `V = ⟨z₋₁, z₀, z₁⟩`, whose group `GSpin(V)` is `GL₂`, it scales
`z₁` by `t`, `z₋₁` by `t⁻¹`, fixes `z₀`, and has similitude norm `t`: it is `diag(t, 1)`
(`rankOne_glLift`).  Any field with `2` invertible.
-/

noncomputable section

open CliffordAlgebra Matrix QuadraticMap

namespace GSpinGGP.Sanity

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- **`glLift` on a line is the explicit one-parameter torus** `t ↦ f e + t e f`. -/
theorem glLift_scalar_eq_hypGSpin {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : IsNondeg Q) {W : Submodule K V} {e f : Fin 1 → V}
    (hF : IsHypFrame Q W e f) (he : Q (e 0) = 0) (hf : Q (f 0) = 0)
    (hp : polar Q (f 0) (e 0) = 1) (t : Kˣ) :
    glLift hQ hF (GeneralLinearGroup.scalar (Fin 1) t) = hypGSpin hf he hp t := by
  refine (glLift_eq_iff hQ hF).2 ⟨fun j => ?_, fun j => ?_, fun w hw => ?_, ?_⟩
  · obtain rfl := Subsingleton.elim j 0
    rw [specP_hypGSpin, polar_self, he, hp]
    simp [sub_smul]
  · obtain rfl := Subsingleton.elim j 0
    rw [specP_hypGSpin, polar_self, hf, polar_comm, hp]
    simp only [smul_zero, zero_smul, add_zero, one_smul, sub_smul, add_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rw [specP_hypGSpin, polar_comm, ((hF.mem_iff w).1 hw 0).1, polar_comm,
      ((hF.mem_iff w).1 hw 0).2]
    simp
  · refine ⟨fun _ => ((t : K) - 1) • ι Q (f 0), ?_⟩
    have h := ι_mul_ι_add_swap (Q := Q) (f 0) (e 0)
    rw [hp, map_one] at h
    rw [Fin.sum_univ_one, coe_hypGSpin]
    change ι Q (f 0) * ι Q (e 0) + (t : K) • (ι Q (e 0) * ι Q (f 0)) = _
    rw [← h, mul_smul_comm, sub_smul, one_smul]
    abel

/-- The datum `W = 0`, `V = ⟨z₋₁, z₀, z₁⟩`, `q(z₀) = 1`, with `GSpin(V) = GL₂`. -/
def rankOne : GGPData K where
  m := 0
  QW := 0
  nondeg := (isNondeg_iff _).2 fun _ _ => Subsingleton.elim _ _
  r := 1
  ν := 1

/-- **`glLift` on `GL₂`**: the lift of `t` for `Z' = ⟨z₁⟩` has similitude norm `t`, scales `z₁` by
`t` and fixes `z₀`. -/
theorem rankOne_glLift (t : Kˣ) :
    let d := rankOne (K := K)
    let s := glLift d.nondeg_QV d.isHypFrame_flag (GeneralLinearGroup.scalar (Fin 1) t)
    reverse ((s : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
        ((s : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) = algebraMap K _ (t : K) ∧
      specP d.QV s (d.zV 1) = (t : K) • d.zV 1 ∧ specP d.QV s (d.zV 0) = d.zV 0 := by
  intro d s
  refine ⟨?_, ?_, specP_glLift_of_mem _ _ _ d.zV_zero_mem_orthFrame⟩
  · refine (reverse_glLift_mul_self d.nondeg_QV d.isHypFrame_flag _).trans ?_
    congr 1
    exact (det_fin_one _).trans (by simp)
  · have h := specP_glLift_e d.nondeg_QV d.isHypFrame_flag
      (GeneralLinearGroup.scalar (Fin 1) t) (0 : Fin 1)
    have h1 : d.flagE (0 : Fin 1) = d.zV 1 := rfl
    change specP d.QV s (d.flagE (0 : Fin 1)) = ∑ i : Fin 1, _ at h
    rw [Fin.sum_univ_one, h1] at h
    exact h.trans (by simp)

end GSpinGGP.Sanity
