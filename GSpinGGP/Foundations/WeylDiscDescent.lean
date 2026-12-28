/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobian
import GSpinGGP.Foundations.Determinant
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# The Weyl discriminant: descent to a centralizer, and products

* `weylDisc_eq_descentJac_mul`: `D^G(y) = η_x^G(y) · D^{G_x}(y)` for `y` commuting with `x`, where
  `η_x^G(y) = |det(1 − Ad y)|_{𝔤/𝔤_x}|_F` is nonzero.
* `weylDisc_prod`: `D^{G₁ × G₂}(y₁, y₂) = D^{G₁}(y₁) · D^{G₂}(y₂)`.

Both hold over every local field.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- **`D^G(y) = η_x^G(y) · D^{G_x}(y)`** (Beuzart-Plessis, Astérisque 418, §3.2, p. 63, the
definition of `η_x^G`): the characteristic polynomial of `1 − Ad y` on `𝔤` is the product of those
on `𝔤_x` and on `𝔤/𝔤_x`, and the latter has constant coefficient `± det ≠ 0`.

Unified (any local field). -/
theorem weylDisc_eq_descentJac_mul {F : Type*} [NontriviallyNormedField F] [LocalField F]
    {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] (𝔤 : LieSubalgebra F A) {x y : Aˣ}
    (hη : descentJac 𝔤 x y ≠ 0) :
    weylDisc 𝔤 y = descentJac 𝔤 x y * weylDisc (lieCentralizer 𝔤 (x : A)) y := by
  classical
  have h : (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) x := by
    by_contra h
    exact hη (by unfold descentJac; rw [dite_eq_right h])
  have hx' : ∀ X ∈ (lieCentralizer 𝔤 (x : A)).toSubmodule,
      conjAd F y X ∈ (lieCentralizer 𝔤 (x : A)).toSubmodule := by
    intro X hX
    have hX' := (mem_lieCentralizer).1 hX
    refine (mem_lieCentralizer).2 ⟨h.1 X hX'.1, ?_⟩
    have hc : Commute (x : A) X := hX'.2
    exact ((h.2.symm.mul_right hc).mul_right h.2.symm.units_inv_right).eq
  have hJ : descentJac 𝔤 x y = absF (LinearMap.det ((lieCentralizerIn 𝔤 x).mapQ
      (lieCentralizerIn 𝔤 x) (oneSubConjOn 𝔤 y h.1) (le_comap_oneSubConjOn h.1 h.2))) := by
    unfold descentJac; rw [dite_eq_left h]
  set W := lieCentralizerIn 𝔤 (x : A) with hW
  set f := oneSubConjOn 𝔤 y h.1 with hf
  have hfW : W ≤ W.comap f := le_comap_oneSubConjOn h.1 h.2
  have hdet : LinearMap.det (W.mapQ W f hfW) ≠ 0 := fun h0 => hη (by rw [hJ, h0, absF_zero])
  have hL : weylDisc 𝔤 y = absF f.charpoly.trailingCoeff := by
    unfold weylDisc; rw [dite_eq_left h.1]; rfl
  set g := 1 - (conjAd F y).toLinearEquiv.toLinearMap.restrict hx' with hg
  have hR : weylDisc (lieCentralizer 𝔤 (x : A)) y = absF g.charpoly.trailingCoeff := by
    unfold weylDisc; rw [dite_eq_left hx']
  let φ : (lieCentralizer 𝔤 (x : A)).toSubmodule →ₗ[F] W :=
    { toFun := fun Y => ⟨⟨Y, ((mem_lieCentralizer).1 Y.2).1⟩,
        mem_lieCentralizerIn.2 ((mem_lieCentralizer).1 Y.2).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Bijective φ :=
    ⟨fun Y Y' e => Subtype.ext (congrArg (fun w : W => ((w : 𝔤.toSubmodule) : A)) e),
      fun w => ⟨⟨w, (mem_lieCentralizer).2 ⟨w.1.2, mem_lieCentralizerIn.1 w.2⟩⟩, rfl⟩⟩
  let e := LinearEquiv.ofBijective φ hφ
  have hres : f.restrict hfW = e.conj g := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨Y, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  rw [hL, hR, hJ, LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hfW,
    Polynomial.trailingCoeff_mul, hres, LinearEquiv.charpoly_conj,
    trailingCoeff_charpoly_of_det_ne_zero hdet]
  have h1 : absF (-1 : F) = 1 := by
    rw [absF_eq_of_norm_eq (one_ne_zero) (by simp), absF_one]
  rw [absF_mul, absF_mul, absF_pow, h1, one_pow, one_mul, mul_comm]

/-- **`D^{G₁ × G₂}(y₁, y₂) = D^{G₁}(y₁) · D^{G₂}(y₂)`**, `𝔤 = 𝔤₁ × 𝔤₂` in a product of algebras:
`1 − Ad(y₁, y₂)` acts factorwise.

Unified (any local field). -/
theorem weylDisc_prod {F : Type*} [NontriviallyNormedField F] [LocalField F]
    {A B : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [Ring B] [Algebra F B]
    [Module.Finite F B] {𝔤 : LieSubalgebra F (A × B)} {𝔤₁ : LieSubalgebra F A}
    {𝔤₂ : LieSubalgebra F B} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X.1 ∈ 𝔤₁ ∧ X.2 ∈ 𝔤₂)
    {y : (A × B)ˣ} {y₁ : Aˣ} {y₂ : Bˣ} (hy₁ : (y : A × B).1 = y₁) (hy₂ : (y : A × B).2 = y₂) :
    weylDisc 𝔤 y = weylDisc 𝔤₁ y₁ * weylDisc 𝔤₂ y₂ := by
  obtain rfl : y = MulEquiv.prodUnits.symm (y₁, y₂) := Units.ext (Prod.ext hy₁ hy₂)
  have hAd : ∀ X : A × B, conjAd F (MulEquiv.prodUnits.symm (y₁, y₂)) X =
      (conjAd F y₁ X.1, conjAd F y₂ X.2) := fun _ => rfl
  have hst : (∀ X ∈ 𝔤.toSubmodule, conjAd F (MulEquiv.prodUnits.symm (y₁, y₂)) X ∈ 𝔤.toSubmodule) ↔
      (∀ X ∈ 𝔤₁.toSubmodule, conjAd F y₁ X ∈ 𝔤₁.toSubmodule) ∧
        ∀ X ∈ 𝔤₂.toSubmodule, conjAd F y₂ X ∈ 𝔤₂.toSubmodule := by
    refine ⟨fun h => ⟨fun X hX => ?_, fun X hX => ?_⟩, fun h X hX => ?_⟩
    · exact ((h𝔤 _).1 (h (X, 0) ((h𝔤 _).2 ⟨hX, 𝔤₂.zero_mem⟩))).1
    · exact ((h𝔤 _).1 (h (0, X) ((h𝔤 _).2 ⟨𝔤₁.zero_mem, hX⟩))).2
    · exact (h𝔤 _).2 ⟨h.1 _ ((h𝔤 _).1 hX).1, h.2 _ ((h𝔤 _).1 hX).2⟩
  by_cases h : ∀ X ∈ 𝔤.toSubmodule, conjAd F (MulEquiv.prodUnits.symm (y₁, y₂)) X ∈ 𝔤.toSubmodule
  swap
  · unfold weylDisc
    rw [dite_eq_right h]
    rcases not_and_or.1 (mt hst.2 h) with h' | h'
    · rw [dite_eq_right h', zero_mul]
    · rw [dite_eq_right h', mul_zero]
  obtain ⟨h₁, h₂⟩ := hst.1 h
  unfold weylDisc
  rw [dite_eq_left h, dite_eq_left h₁, dite_eq_left h₂, ← absF_mul, ← Polynomial.trailingCoeff_mul,
    ← LinearMap.charpoly_prodMap]
  let e : ↥𝔤.toSubmodule ≃ₗ[F] ↥𝔤₁.toSubmodule × ↥𝔤₂.toSubmodule :=
    { toFun := fun X => (⟨X.1.1, ((h𝔤 _).1 X.2).1⟩, ⟨X.1.2, ((h𝔤 _).1 X.2).2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), (h𝔤 _).2 ⟨p.1.2, p.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← LinearEquiv.charpoly_conj e]
  congr 3

end GSpinGGP
