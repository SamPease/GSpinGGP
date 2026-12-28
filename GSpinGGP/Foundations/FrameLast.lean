/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FrameAppend
import TauCeti.LinearAlgebra.QuadraticForm.Representation

/-!
# A maximal hyperbolic frame adapted to a vector

`IsHypFrame.exists_anisotropic_last`: for `Q` nondegenerate and `Q(v) ≠ 0` there is a frame with
anisotropic complement which is empty, or whose last pair `(e, f)` satisfies `v = α e + β f` with
`α, β ≠ 0`.  Algebra over a field of characteristic `≠ 2`.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- If a nondegenerate `Q` is isotropic and `Q(v) ≠ 0`, then `v = α e + β f` for a hyperbolic pair
`(e, f)`, with `α, β ≠ 0`. -/
theorem exists_hypPair_eq_smul_add (hQ : IsNondeg Q) (hiso : ¬ Q.Anisotropic) {v : V}
    (hv : Q v ≠ 0) : ∃ (e f : V) (α β : K), Q e = 0 ∧ Q f = 0 ∧ polar Q e f = 1 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      v = α • e + β • f := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  obtain ⟨e, he, hev⟩ := exists_isotropic_polar_eq_one_of_polarBilin_ne_zero
    ((isNondeg_iff_nondegenerate Q).1 hQ).radical_eq_bot hiso (x := v) fun h => by
      have := LinearMap.congr_fun h v
      rw [polarBilin_apply_apply, polar_self, two_nsmul, ← two_mul] at this
      exact mul_ne_zero h2 hv this
  rw [polar_comm] at hev
  refine ⟨e, v - Q v • e, Q v, 1, he, ?_, ?_, hv, one_ne_zero, by rw [one_smul]; abel⟩
  · simp [apply_sub_smul_of_apply_eq_zero he, polar_comm Q v e, hev]
  · simp [polar_sub_right, polar_smul_right, polar_self, he, hev]

/-- **A maximal frame adapted to a vector** `v` with `Q(v) ≠ 0`: it is empty, or `v = α e + β f`
with `α, β ≠ 0` for its last pair `(e, f)`. -/
theorem IsHypFrame.exists_anisotropic_last [FiniteDimensional K V] (hQ : IsNondeg Q) {v : V}
    (hv : Q v ≠ 0) :
    ∃ (s : ℕ) (W : Submodule K V) (e f : Fin s → V), IsHypFrame Q W e f ∧
      (Q.restrict W).Anisotropic ∧ (s = 0 ∨ ∃ (i : Fin s) (α β : K), (i : ℕ) + 1 = s ∧ α ≠ 0 ∧
        β ≠ 0 ∧ v = α • e i + β • f i) := by
  by_cases han : Q.Anisotropic
  · exact ⟨0, ⊤, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun v => by simp⟩, fun w hw => Subtype.ext (han _ hw), Or.inl rfl⟩
  · obtain ⟨e, f, α, β, he, hf, hef, hα, hβ, hveq⟩ := exists_hypPair_eq_smul_add hQ han hv
    have hF : IsHypFrame Q (orthFrame Q (fun _ : Fin 1 => e) fun _ => f) (fun _ : Fin 1 => e)
        fun _ => f := isHypFrame_orthFrame (fun _ _ => by rw [polar_self, he, smul_zero])
      (fun _ _ => by rw [polar_self, hf, smul_zero])
      fun i j => by rw [hef, ite_eq_left (Subsingleton.elim i j)]
    obtain ⟨s, W, e₁, f₁, h₁, hW⟩ := hF.exists_anisotropic hQ
    exact ⟨s + 1, _, _, _, hF.append h₁, anisotropic_restrict_map
      (Q' := Q.restrict _) ⟨Submodule.subtype _, fun _ => rfl⟩ hW,
      Or.inr ⟨Fin.natAdd s 0, α, β, by simp, hα, hβ, by
        rw [Fin.append_right, Fin.append_right]; exact hveq⟩⟩

end GSpinGGP
