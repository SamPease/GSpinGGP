/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# Transporting an isotropic flag along an isometry

An isometry `e : (V, Q) ≅ (V′, Q′)` carries an isotropic flag `Z₁ ⊂ ⋯ ⊂ Z_r` of `V` to the
isotropic flag `e(Z₁) ⊂ ⋯ ⊂ e(Z_r)` of `V′`, and the weight filtration of the image is the image
of the weight filtration (`flagWt_map`).  For `V = V′` and `e = P(g)`, `g ∈ GSpin(V)`, this is the
conjugate parabolic `g P g⁻¹` (used for Levi subgroups in the proof of Thesis Lemma 7.3.1).

## Main results

* `IsotropicFlag.map`: the image flag.
* `orthogonal_map`: an isometry preserves orthogonals.
* `flagWt_map`: `V′_{≥w} = e(V_{≥w})` for the image flag.
-/

open Module

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

/-- An isometry carries the orthogonal of `S` onto the orthogonal of `e(S)`. -/
theorem orthogonal_map (e : Q.IsometryEquiv Q') (S : Submodule K V) :
    (bform Q').orthogonal (S.map (e.toLinearEquiv : V →ₗ[K] V')) =
      ((bform Q).orthogonal S).map (e.toLinearEquiv : V →ₗ[K] V') := by
  have hb : ∀ x y, bform Q' (e x) (e y) = bform Q x y := bform_isometry e.toIsometry
  ext v
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map,
    LinearEquiv.coe_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    refine ⟨e.symm v, fun n hn => ?_, e.apply_symm_apply v⟩
    have := h n hn
    change bform Q' (e n) v = 0 at this
    rwa [← e.apply_symm_apply v, hb] at this
  · rintro ⟨u, hu, rfl⟩ n hn
    change bform Q' (e n) (e u) = 0
    rw [hb]
    exact hu n hn

namespace IsotropicFlag

/-- **The image of an isotropic flag under an isometry**: `e(Z₁) ⊂ ⋯ ⊂ e(Z_r)`. -/
def map (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') : IsotropicFlag Q' where
  len := Fl.len
  sub i := (Fl.sub i).map (e.toLinearEquiv : V →ₗ[K] V')
  sub_zero := by rw [Fl.sub_zero, Submodule.map_bot]
  strictMono := (Submodule.map_strictMono_of_injective e.toLinearEquiv.injective).comp
    Fl.strictMono
  isotropic i := by
    rintro _ ⟨u, hu, rfl⟩
    change Q' (e u) = 0
    rw [e.map_app]
    exact Fl.isotropic i u hu

omit [Invertible (2 : K)] in
@[simp]
theorem map_len (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') : (Fl.map e).len = Fl.len := rfl

omit [Invertible (2 : K)] in
theorem map_sub (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') (i : Fin (Fl.len + 1)) :
    (Fl.map e).sub i = (Fl.sub i).map (e.toLinearEquiv : V →ₗ[K] V') := rfl

omit [Invertible (2 : K)] in
theorem mem_map_sub {Fl : IsotropicFlag Q} {e : Q.IsometryEquiv Q'} {i : Fin (Fl.len + 1)}
    {v : V'} : v ∈ (Fl.map e).sub i ↔ e.symm v ∈ Fl.sub i := by
  change v ∈ (Fl.sub i).map (e.toLinearEquiv : V →ₗ[K] V') ↔ _
  rw [Submodule.mem_map_equiv]
  rfl

omit [Invertible (2 : K)] in
theorem map_top (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') :
    (Fl.map e).top = Fl.top.map (e.toLinearEquiv : V →ₗ[K] V') := rfl

omit [Invertible (2 : K)] in
/-- Mapping an isotropic flag by `e.symm` and then `e` recovers the flag. -/
theorem map_symm_map (Fl : IsotropicFlag Q') (e : Q.IsometryEquiv Q') :
    (Fl.map e.symm).map e = Fl := by
  cases Fl
  simp only [IsotropicFlag.map]
  congr 1
  funext i
  ext v
  simp

end IsotropicFlag

/-- **The weight filtration of an image flag is the image of the weight filtration.** -/
theorem flagWt_map (Fl : IsotropicFlag Q) (e : Q.IsometryEquiv Q') (w : ℤ) :
    flagWt (Fl.map e) w = (flagWt Fl w).map (e.toLinearEquiv : V →ₗ[K] V') := by
  by_cases hw : 1 ≤ w
  · simp only [flagWt, hw, ↓reduceIte]
    rfl
  · simp only [flagWt, hw, ↓reduceIte]
    exact orthogonal_map e _

end GSpinGGP
