/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FrameAppend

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

/-- If a nondegenerate `Q` has an isotropic vector and `Q(v) ≠ 0`, then `v = α e + β f` for a
hyperbolic pair `(e, f)`, with `α, β ≠ 0`. -/
theorem exists_hypPair_eq_smul_add (hQ : IsNondeg Q) {x v : V} (hx : x ≠ 0) (hQx : Q x = 0)
    (hv : Q v ≠ 0) : ∃ (e f : V) (α β : K), Q e = 0 ∧ Q f = 0 ∧ polar Q e f = 1 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      v = α • e + β • f := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  -- an isotropic vector `u` that is not orthogonal to `v`
  obtain ⟨u, hu, huv⟩ : ∃ u, Q u = 0 ∧ polar Q u v ≠ 0 := by
    by_contra! H
    obtain ⟨y, hy⟩ : ∃ y, polar Q x y ≠ 0 := by
      by_contra! h
      refine hx (hQ.1 x fun y => ?_)
      have := h y
      rw [polar_eq_two_mul_bform] at this
      exact (mul_eq_zero.1 this).resolve_left h2
    have hxv := H x hQx
    -- `y - Q(y) polar(x, y)⁻¹ x` is isotropic
    set f := y - (Q y * (polar Q x y)⁻¹) • x
    have hxx : polar Q x x = 0 := by rw [polar_self, hQx, smul_zero]
    have hQf : Q f = 0 := by
      have : Q f = Q y + Q (-((Q y * (polar Q x y)⁻¹) • x)) +
          polar Q y (-((Q y * (polar Q x y)⁻¹) • x)) := by
        rw [← QuadraticMap.map_add Q, ← sub_eq_add_neg]
      rw [this, QuadraticMap.map_neg, QuadraticMap.map_smul, hQx, polar_neg_right,
        polar_smul_right, polar_comm Q y x, smul_eq_mul, smul_eq_mul]
      field_simp; ring
    have hxf : polar Q x f = polar Q x y := by
      rw [polar_sub_right, polar_smul_right, hxx, smul_zero, sub_zero]
    have hfv := H f hQf
    -- `f + v - c x` is isotropic for `c = Q(v) polar(x, y)⁻¹`
    set c := Q v * (polar Q x y)⁻¹
    have hw : Q (f + v - c • x) = 0 := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_neg,
        QuadraticMap.map_smul, hQx, hQf, hfv, polar_neg_right, polar_smul_right, polar_add_left,
        polar_comm Q f x, polar_comm Q v x, hxf, hxv, smul_eq_mul, smul_eq_mul]
      simp only [c]; field_simp; ring
    have := H _ hw
    rw [polar_sub_left, polar_add_left, hfv, polar_smul_left, hxv, polar_self, smul_zero, sub_zero,
      zero_add, two_nsmul, ← two_mul] at this
    exact mul_ne_zero h2 hv this
  -- `v = Q(v) e + f` with `e = polar(u, v)⁻¹ u`
  have huu : polar Q u u = 0 := by rw [polar_self, hu, smul_zero]
  set e := (polar Q u v)⁻¹ • u
  have he : Q e = 0 := by rw [QuadraticMap.map_smul, hu, smul_zero]
  have hev : polar Q e v = 1 := by
    rw [polar_smul_left, smul_eq_mul, inv_mul_cancel₀ huv]
  have hee : polar Q e e = 0 := by rw [polar_self, he, smul_zero]
  refine ⟨e, v - Q v • e, Q v, 1, he, ?_, ?_, hv, one_ne_zero, by rw [one_smul]; abel⟩
  · rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg, QuadraticMap.map_smul, he,
      polar_neg_right, polar_smul_right, polar_comm Q v e, hev]
    simp
  · rw [polar_sub_right, polar_smul_right, hee, hev]; simp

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
  · obtain ⟨x, hQx, hx⟩ : ∃ x, Q x = 0 ∧ x ≠ 0 := by
      simpa only [QuadraticMap.Anisotropic, not_forall, exists_prop] using han
    obtain ⟨e, f, α, β, he, hf, hef, hα, hβ, hveq⟩ := exists_hypPair_eq_smul_add hQ hx hQx hv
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
