/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CayleyTransform
import GSpinGGP.Foundations.Determinant
import GSpinGGP.Foundations.IsometryDet
import GSpinGGP.Foundations.SoSplit

/-!
# Orthogonal decomposition and range parity for skew-adjoint semisimple endomorphisms

* `orthogonal_ker_eq_range_of_skew_isSemisimple`: for a skew-adjoint semisimple endomorphism `X` of
  a nondegenerate quadratic space `(U, Q)`, `(ker X)^⊥ = range X` and `U = ker X ⊥ (ker X)^⊥`.
* `even_finrank_range_of_skew_isSemisimple`: the range of a skew-adjoint semisimple endomorphism
  has even dimension (its Cayley transform lies in `SO(range X)` without fixed vectors).
-/

noncomputable section

open Module

namespace GSpinGGP

section SkewSemisimple

variable {K : Type*} [Field K] [Invertible (2 : K)] [CharZero K]
variable {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]

omit [CharZero K] in
/-- For a skew-adjoint semisimple endomorphism `X` of a nondegenerate quadratic space `(U, Q)`,
`(ker X)^⊥ = range X` and `U = ker X ⊥ (ker X)^⊥`. -/
theorem orthogonal_ker_eq_range_of_skew_isSemisimple {Q : QuadraticForm K U} (hQ : IsNondeg Q)
    {X : Module.End K U} (hX : ∀ u w, bform Q (X u) w = -bform Q u (X w))
    (hss : X.IsSemisimple) :
    (bform Q).orthogonal (LinearMap.ker X) = LinearMap.range X ∧
      IsCompl (LinearMap.ker X) ((bform Q).orthogonal (LinearMap.ker X)) := by
  have hcompl := isCompl_ker_range_of_isSemisimple hss
  have hle : LinearMap.range X ≤ (bform Q).orthogonal (LinearMap.ker X) := by
    rintro _ ⟨v, rfl⟩ u hu
    change bform Q u (X v) = 0
    have h1 := hX u v
    rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply] at h1
    exact neg_eq_zero.mp h1.symm
  have hB : (bform Q).IsSymm := ⟨bform_comm Q⟩
  have hbot : (bform Q).orthogonal ⊤ = ⊥ :=
    eq_bot_iff.mpr fun v hv => hQ.1 v fun w => by rw [bform_comm]; exact hv w trivial
  have hdim_orth : finrank K (LinearMap.ker X) +
      finrank K ((bform Q).orthogonal (LinearMap.ker X)) = finrank K U := by
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal hB.isRefl (LinearMap.ker X)
    rw [hbot, inf_bot_eq, finrank_bot, add_zero] at h
    exact h
  have hdim_range : finrank K (LinearMap.ker X) + finrank K (LinearMap.range X) = finrank K U :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have heq : LinearMap.range X = (bform Q).orthogonal (LinearMap.ker X) :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  exact ⟨heq.symm, heq ▸ hcompl⟩

/-- **The range of a skew-adjoint semisimple endomorphism has even dimension**: `X|_{range X}` is
invertible and skew-adjoint on a nondegenerate space, so its Cayley transform lies in `SO(range X)`
without fixed vectors (`even_finrank_of_isOrthogonal`). -/
theorem even_finrank_range_of_skew_isSemisimple {Q : QuadraticForm K U} (hQ : IsNondeg Q)
    {X : Module.End K U} (hX : ∀ u w, bform Q (X u) w = -bform Q u (X w))
    (hss : X.IsSemisimple) : Even (finrank K (LinearMap.range X)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨horth, hc⟩ := orthogonal_ker_eq_range_of_skew_isSemisimple hQ hX hss
  have hB : (bform Q).IsSymm := ⟨bform_comm Q⟩
  have hRnondeg : IsNondeg (Q.comp (LinearMap.range X).subtype) :=
    horth ▸ isNondeg_comp_subtype_of_isCompl
      (by rw [LinearMap.BilinForm.orthogonal_orthogonal hQ hB.isRefl]; exact hc.symm)
  have hmaps : ∀ v ∈ LinearMap.range X, X v ∈ LinearMap.range X := fun v _ =>
    LinearMap.mem_range_self X v
  set XR : Module.End K (LinearMap.range X) := X.restrict hmaps
  have hXRsk : (bform (Q.comp (LinearMap.range X).subtype)).IsSkewAdjoint XR := by
    intro u w
    rw [Pi.neg_apply, map_neg, bform_comp_subtype, bform_comp_subtype]
    exact hX u.val w.val
  obtain ⟨s, hso, hdet, -, hfix, -, -⟩ :=
    LinearMap.BilinForm.exists_cayley_det_one_commute_iff hRnondeg hXRsk
  have hker : LinearMap.ker (s - 1) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, hfix] at hv
    have hvker : v.val ∈ LinearMap.ker X := LinearMap.mem_ker.mpr (congrArg Subtype.val hv)
    have hvinf : v.val ∈ LinearMap.ker X ⊓ (bform Q).orthogonal (LinearMap.ker X) :=
      ⟨hvker, horth.symm ▸ v.property⟩
    rw [hc.inf_eq_bot] at hvinf
    exact (Submodule.mem_bot K).mpr (Subtype.ext ((Submodule.mem_bot K).mp hvinf))
  exact even_finrank_of_isOrthogonal (Invertible.ne_zero (2 : K)) hRnondeg hso hdet hker

end SkewSemisimple

end GSpinGGP
