/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.QuadraticForms

/-!
# Conjugation by an isometry of quadratic spaces

For an isometry `e : (U, Q) ≅ (U', Q')`, conjugation `Y ↦ e Y e⁻¹`
(`LinearEquiv.conjAlgEquiv`) matches the skew-adjoint endomorphisms of `Q` and `Q'`
(`isSkewAdjoint_conjAlgEquiv_iff`), preserves the trace form (`trace_conjAlgEquiv_mul`), and
matches stable subspaces (`forall_mem_map_conjAlgEquiv_iff`, `map_le_map_conjAlgEquiv_iff`);
`e` carries orthogonal complements to orthogonal complements (`orthogonal_map_isometryEquiv`).
-/

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {U U' : Type*} [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']
  {Q : QuadraticForm K U} {Q' : QuadraticForm K U'} (e : Q.IsometryEquiv Q')

/-- Conjugation by an isometry matches `so(Q)` with `so(Q')`. -/
theorem isSkewAdjoint_conjAlgEquiv_iff (Y : Module.End K U) :
    (bform Q').IsSkewAdjoint (e.toLinearEquiv.conjAlgEquiv K Y) ↔ (bform Q).IsSkewAdjoint Y := by
  have hb : ∀ a b, bform Q' (e.toLinearEquiv a) (e.toLinearEquiv b) = bform Q a b :=
    LeviAux.bform_isometryEquiv e
  rw [LinearEquiv.conjAlgEquiv_apply]
  constructor
  · intro H x y
    have := H (e x) (e y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.neg_apply] at this
    rw [show e.toLinearEquiv.symm (e x) = x from e.symm_apply_apply x,
      show e.toLinearEquiv.symm (e y) = y from e.symm_apply_apply y,
      show e y = e.toLinearEquiv y from rfl, show e x = e.toLinearEquiv x from rfl,
      ← map_neg, hb, hb] at this
    exact this
  · intro H x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.neg_apply]
    conv_lhs => rw [← e.toLinearEquiv.apply_symm_apply y]
    conv_rhs => rw [← e.toLinearEquiv.apply_symm_apply x]
    rw [← map_neg, hb, hb]
    exact H _ _

omit [Invertible (2 : K)] in
/-- Conjugation by an isometry preserves the trace form. -/
theorem trace_conjAlgEquiv_mul [FiniteDimensional K U] (Y Z : Module.End K U) :
    LinearMap.trace K U' (e.toLinearEquiv.conjAlgEquiv K Y * e.toLinearEquiv.conjAlgEquiv K Z) =
      LinearMap.trace K U (Y * Z) := by
  rw [← map_mul]
  exact LinearMap.trace_conj' (Y * Z) e.toLinearEquiv

omit [Invertible (2 : K)] in
theorem forall_mem_map_conjAlgEquiv_iff (S T : Submodule K U) (X : Module.End K U) :
    (∀ v ∈ S.map (e.toLinearEquiv : U →ₗ[K] U'),
      e.toLinearEquiv.conjAlgEquiv K X v ∈ T.map (e.toLinearEquiv : U →ₗ[K] U')) ↔
      ∀ v ∈ S, X v ∈ T := by
  simp only [Submodule.mem_map_equiv, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact ⟨fun H v hv => by simpa using H (e.toLinearEquiv v) (by simpa using hv),
    fun H v hv => H _ hv⟩

omit [Invertible (2 : K)] in
theorem map_le_map_conjAlgEquiv_iff (S : Submodule K U) (X : Module.End K U) :
    (S.map (e.toLinearEquiv : U →ₗ[K] U')).map (e.toLinearEquiv.conjAlgEquiv K X) ≤
      S.map (e.toLinearEquiv : U →ₗ[K] U') ↔ S.map X ≤ S := by
  rw [Submodule.map_le_iff_le_comap (f := e.toLinearEquiv.conjAlgEquiv K X),
    Submodule.map_le_iff_le_comap (f := X)]
  exact ⟨fun H v hv => (forall_mem_map_conjAlgEquiv_iff e S S X).mp (fun w hw => H hw) v hv,
    fun H w hw => (forall_mem_map_conjAlgEquiv_iff e S S X).mpr (fun v hv => H hv) w hw⟩

/-- The orthogonal of the image of `S` under an isometry is the image of its orthogonal. -/
theorem orthogonal_map_isometryEquiv (S : Submodule K U) :
    (bform Q').orthogonal (S.map (e.toLinearEquiv : U →ₗ[K] U')) =
      ((bform Q).orthogonal S).map (e.toLinearEquiv : U →ₗ[K] U') := by
  ext v
  rw [Submodule.mem_map_equiv, LinearMap.BilinForm.mem_orthogonal_iff,
    LinearMap.BilinForm.mem_orthogonal_iff]
  have hb : ∀ n, bform Q' (e.toLinearEquiv n) v = bform Q n (e.toLinearEquiv.symm v) := fun n => by
    conv_lhs => rw [← e.toLinearEquiv.apply_symm_apply v]
    exact LeviAux.bform_isometryEquiv e n _
  constructor
  · intro H n hn
    rw [← hb]
    exact H _ (Submodule.mem_map_of_mem hn)
  · rintro H _ ⟨n, hn, rfl⟩
    rw [LinearEquiv.coe_coe, hb]
    exact H n hn

end GSpinGGP
