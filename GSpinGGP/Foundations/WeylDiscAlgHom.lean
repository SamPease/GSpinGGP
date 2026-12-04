/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# The Weyl discriminant along an algebra map with a trivially acted complement

`weylDisc 𝔩 (Φ x) = weylDisc 𝔤' x` when an injective algebra map `Φ` carries `𝔤'` into `𝔩` and
`Φ x` acts trivially on `𝔩` modulo `Φ(𝔤')`: the characteristic polynomial of `1 − Ad (Φ x)` on `𝔩`
is that on `Φ(𝔤') ≅ 𝔤'` times a power of `X` (Tau Ceti's
`LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`), and the power of `X` does not change
the trailing coefficient.  This is the shape of `D^L(ι g) = D^{G̃}(g)` for a Levi subgroup
`L = C · ι(G̃)` with `C` commuting with `ι(G̃)` (Waldspurger, arXiv 0904.0314, §2.3: `D^M(x′)` is
the discriminant on `𝔪/𝔪_{x′}`, also at non-regular `x′`).
-/

open Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {A B : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [Ring B] [Algebra F B]
  [Module.Finite F B]

/-- **`D^𝔩(Φ x) = D^{𝔤'}(x)`** for an injective algebra map `Φ : B → A` with `Φ(𝔤') ⊆ 𝔩`, `x`
normalizing `𝔤'`, and every `X ∈ 𝔩` congruent modulo `Φ(𝔤')` to an element commuting with `Φ x`. -/
theorem weylDisc_algHom_eq (Φ : B →ₐ[F] A) (hΦi : Function.Injective Φ)
    (𝔤' : LieSubalgebra F B) (𝔩 : LieSubalgebra F A) (x : Bˣ)
    (hx : ∀ Y ∈ 𝔤', (x : B) * Y * ((x⁻¹ : Bˣ) : B) ∈ 𝔤')
    (hΦ : ∀ Y ∈ 𝔤', Φ Y ∈ 𝔩)
    (hdec : ∀ X ∈ 𝔩, ∃ Y ∈ 𝔤', Φ x * (X - Φ Y) = (X - Φ Y) * Φ x) :
    weylDisc 𝔩 (Units.map Φ.toMonoidHom x) = weylDisc 𝔤' x := by
  set y : Aˣ := Units.map Φ.toMonoidHom x with hydef
  have hyv : (y : A) = Φ x := rfl
  have hyiv : ((y⁻¹ : Aˣ) : A) = Φ ((x⁻¹ : Bˣ) : B) := rfl
  have hconjΦ : ∀ Y, conjAd F y (Φ Y) = Φ ((x : B) * Y * ((x⁻¹ : Bˣ) : B)) := fun Y => by
    change (y : A) * Φ Y * ((y⁻¹ : Aˣ) : A) = _
    rw [hyv, hyiv, map_mul, map_mul]
  have hconjC : ∀ C, Φ x * C = C * Φ x → conjAd F y C = C := fun C hC => by
    change (y : A) * C * ((y⁻¹ : Aˣ) : A) = C
    rw [hyv, hC, mul_assoc, ← hyv, Units.mul_inv, mul_one]
  have hx' : ∀ Y ∈ 𝔤'.toSubmodule, conjAd F x Y ∈ 𝔤'.toSubmodule := fun Y hY => hx Y hY
  have hy : ∀ X ∈ 𝔩.toSubmodule, conjAd F y X ∈ 𝔩.toSubmodule := by
    intro X hX
    obtain ⟨Y, hY, hC⟩ := hdec X hX
    have hXe : X = (X - Φ Y) + Φ Y := by abel
    rw [hXe, map_add, hconjC _ hC, hconjΦ]
    have hC𝔩 : X - Φ Y ∈ 𝔩 := 𝔩.sub_mem hX (hΦ Y hY)
    exact 𝔩.add_mem hC𝔩 (hΦ _ (hx Y hY))
  unfold weylDisc
  rw [dite_eq_left hy, dite_eq_left hx']
  congr 1
  set f := 1 - (conjAd F y).toLinearEquiv.toLinearMap.restrict hy with hfdef
  set g := 1 - (conjAd F x).toLinearEquiv.toLinearMap.restrict hx' with hgdef
  set W : Submodule F 𝔩.toSubmodule :=
    (𝔤'.toSubmodule.map Φ.toLinearMap).comap 𝔩.toSubmodule.subtype with hWdef
  have hfv : ∀ X : 𝔩.toSubmodule, ((f X : 𝔩.toSubmodule) : A) = X - conjAd F y X := fun X => rfl
  have hgv : ∀ Y : 𝔤'.toSubmodule, ((g Y : 𝔤'.toSubmodule) : B) = Y - conjAd F x Y :=
    fun Y => rfl
  -- `f` maps all of `𝔩` into `W`
  have hfW : ∀ X, f X ∈ W := by
    intro X
    obtain ⟨Y, hY, hC⟩ := hdec X X.property
    refine ⟨Y - conjAd F x Y, 𝔤'.toSubmodule.sub_mem hY (hx' Y hY), ?_⟩
    change Φ (Y - conjAd F x Y) = ((f X : 𝔩.toSubmodule) : A)
    rw [hfv]
    have hXe : (X : A) = ((X : A) - Φ Y) + Φ Y := by abel
    conv_rhs => rw [hXe, map_add, hconjC _ hC, hconjΦ]
    rw [map_sub]
    change _ = _ - (_ + Φ (conjAd F x Y))
    abel
  have hf : W ≤ W.comap f := fun X _ => hfW X
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hf]
  have hQ0 : W.mapQ W f hf = 0 := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨X, rfl⟩ := Submodule.mkQ_surjective W q
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hfW X
  -- the restriction of `f` to `W` is `g` transported by `Φ`
  let φ : 𝔤'.toSubmodule →ₗ[F] W :=
    { toFun := fun Y => ⟨⟨Φ Y, hΦ Y Y.property⟩, ⟨Y, Y.property, rfl⟩⟩
      map_add' := fun Y Y' => Subtype.ext (Subtype.ext (map_add Φ _ _))
      map_smul' := fun c Y => Subtype.ext (Subtype.ext (map_smul Φ c _)) }
  have hφ : Function.Bijective φ := by
    refine ⟨fun Y Y' h => Subtype.ext (hΦi (congrArg (fun w : W => ((w : 𝔩.toSubmodule) : A)) h)),
      fun w => ?_⟩
    obtain ⟨Y, hY, hYw⟩ := w.property
    exact ⟨⟨Y, hY⟩, Subtype.ext (Subtype.ext hYw)⟩
  let e : 𝔤'.toSubmodule ≃ₗ[F] W := LinearEquiv.ofBijective φ hφ
  have hres : f.restrict hf = e.conj g := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨Y, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext; apply Subtype.ext
    change ((f (e Y : 𝔩.toSubmodule) : 𝔩.toSubmodule) : A) = Φ ((g Y : 𝔤'.toSubmodule) : B)
    rw [hfv, hgv, map_sub]
    change Φ Y - conjAd F y (Φ Y) = _
    rw [hconjΦ]
    rfl
  rw [hres, LinearEquiv.charpoly_conj, hQ0, LinearMap.charpoly_zero,
    Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_X_pow, mul_one]

end GSpinGGP
