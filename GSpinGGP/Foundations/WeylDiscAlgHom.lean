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

omit [LocalField F] in
/-- **`1 − Ad(Φ(x') t)` on an invariant subspace `K` of `𝔤`**, for an injective algebra map
`Φ : B → A` with `Φ(𝔤') ⊆ K`, `t` commuting with `Φ(B)`, and every element of `K` congruent modulo
`Φ(𝔤')` to an element commuting with `Φ(B)`: the trailing coefficient of the characteristic
polynomial of `1 − Ad(Φ(x') t)` on `K` is that of `1 − Ad x'` on `𝔤'` times that of `1 − Ad t` on
`K`.  Both maps preserve `W = K ∩ Φ(𝔤')`; on `W` they are `1 − Ad x'` (transported by `Φ`) and `0`,
and they induce the same map on `K/W` (Tau Ceti's
`LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`). -/
theorem trailingCoeff_charpoly_restrict_algHom_mul (Φ : B →ₐ[F] A)
    (hΦi : Function.Injective Φ) (𝔤' : LieSubalgebra F B) (𝔤 : LieSubalgebra F A) (x' : Bˣ)
    (t : Aˣ) (hx' : ∀ Y ∈ 𝔤'.toSubmodule, conjAd F x' Y ∈ 𝔤'.toSubmodule)
    (hy : ∀ X ∈ 𝔤.toSubmodule,
      conjAd F (Units.map Φ.toMonoidHom x' * t) X ∈ 𝔤.toSubmodule)
    (ht : ∀ X ∈ 𝔤.toSubmodule, conjAd F t X ∈ 𝔤.toSubmodule)
    (K : Submodule F 𝔤.toSubmodule)
    (hyK : ∀ v ∈ K,
      (1 - (conjAd F (Units.map Φ.toMonoidHom x' * t)).toLinearEquiv.toLinearMap.restrict hy) v ∈ K)
    (htK : ∀ v ∈ K, (1 - (conjAd F t).toLinearEquiv.toLinearMap.restrict ht) v ∈ K)
    (hΦK : ∀ Y ∈ 𝔤', ∃ hY : Φ Y ∈ 𝔤, (⟨Φ Y, hY⟩ : 𝔤.toSubmodule) ∈ K)
    (htΦ : ∀ b, Commute (t : A) (Φ b))
    (hdec : ∀ v ∈ K, ∃ Y ∈ 𝔤', ∀ b, Commute ((v : A) - Φ Y) (Φ b)) :
    ((1 - (conjAd F (Units.map Φ.toMonoidHom x' * t)).toLinearEquiv.toLinearMap.restrict
        hy).restrict hyK).charpoly.trailingCoeff =
      (1 - (conjAd F x').toLinearEquiv.toLinearMap.restrict hx').charpoly.trailingCoeff *
        ((1 - (conjAd F t).toLinearEquiv.toLinearMap.restrict ht).restrict
          htK).charpoly.trailingCoeff := by
  set y : Aˣ := Units.map Φ.toMonoidHom x' * t with hydef
  set f := (1 - (conjAd F y).toLinearEquiv.toLinearMap.restrict hy).restrict hyK with hfdef
  set h := (1 - (conjAd F t).toLinearEquiv.toLinearMap.restrict ht).restrict htK with hhdef
  set g := 1 - (conjAd F x').toLinearEquiv.toLinearMap.restrict hx' with hgdef
  have hfv : ∀ v : K, (((f v : K) : 𝔤.toSubmodule) : A) =
      (v : A) - (y : A) * v * ((y⁻¹ : Aˣ) : A) := fun v => rfl
  have hhv : ∀ v : K, (((h v : K) : 𝔤.toSubmodule) : A) =
      (v : A) - (t : A) * v * ((t⁻¹ : Aˣ) : A) := fun v => rfl
  have hgv : ∀ Y : 𝔤'.toSubmodule, ((g Y : 𝔤'.toSubmodule) : B) =
      (Y : B) - (x' : B) * Y * ((x'⁻¹ : Bˣ) : B) := fun Y => rfl
  have hyv : (y : A) = Φ x' * t := rfl
  have hyiv : ((y⁻¹ : Aˣ) : A) = ((t⁻¹ : Aˣ) : A) * Φ ((x'⁻¹ : Bˣ) : B) := by
    rw [hydef, mul_inv_rev, Units.val_mul]; rfl
  have htiΦ : ∀ b, Commute ((t⁻¹ : Aˣ) : A) (Φ b) := fun b => (htΦ b).units_inv_left
  -- conjugating an element commuting with `Φ(B)`, and an element of `Φ(B)`
  have hconjC : ∀ C : A, (∀ b, Commute C (Φ b)) →
      (y : A) * C * ((y⁻¹ : Aˣ) : A) = (t : A) * C * ((t⁻¹ : Aˣ) : A) := by
    intro C hC
    have hC' : Commute ((t : A) * C * ((t⁻¹ : Aˣ) : A)) (Φ x') :=
      ((htΦ x').mul_left (hC x')).mul_left (htiΦ x')
    rw [hyv, hyiv]
    calc Φ x' * t * C * (((t⁻¹ : Aˣ) : A) * Φ ((x'⁻¹ : Bˣ) : B))
        = Φ x' * ((t : A) * C * ((t⁻¹ : Aˣ) : A)) * Φ ((x'⁻¹ : Bˣ) : B) := by
          simp only [mul_assoc]
      _ = (t : A) * C * ((t⁻¹ : Aˣ) : A) * (Φ x' * Φ ((x'⁻¹ : Bˣ) : B)) := by
          rw [← hC'.eq]; simp only [mul_assoc]
      _ = _ := by rw [← map_mul, Units.mul_inv, map_one, mul_one]
  have hconjΦ : ∀ Y : B, (y : A) * Φ Y * ((y⁻¹ : Aˣ) : A) =
      Φ ((x' : B) * Y * ((x'⁻¹ : Bˣ) : B)) := by
    intro Y
    rw [hyv, hyiv, map_mul, map_mul]
    calc Φ x' * t * Φ Y * (((t⁻¹ : Aˣ) : A) * Φ ((x'⁻¹ : Bˣ) : B))
        = Φ x' * Φ Y * ((t : A) * ((t⁻¹ : Aˣ) : A)) * Φ ((x'⁻¹ : Bˣ) : B) := by
          rw [mul_assoc (Φ x') (t : A), (htΦ Y).eq]; simp only [mul_assoc]
      _ = _ := by rw [Units.mul_inv, mul_one]
  have htconjΦ : ∀ Y : B, (t : A) * Φ Y * ((t⁻¹ : Aˣ) : A) = Φ Y := fun Y => by
    rw [(htΦ Y).eq, mul_assoc, Units.mul_inv, mul_one]
  -- `W = K ∩ Φ(𝔤')`
  set W : Submodule F K :=
    ((𝔤'.toSubmodule.map Φ.toLinearMap).comap 𝔤.toSubmodule.subtype).comap K.subtype with hWdef
  have : Module.Free F W := Module.Free.of_divisionRing F W
  have : Module.Free F (K ⧸ W) := Module.Free.of_divisionRing F _
  have hmemW : ∀ v : K, v ∈ W ↔ ∃ Y ∈ 𝔤', Φ Y = (v : A) := fun v => Iff.rfl
  have hfW : W ≤ W.comap f := by
    intro v hv
    obtain ⟨Y, hY, hYv⟩ := (hmemW v).mp hv
    refine (hmemW _).mpr ⟨(g ⟨Y, hY⟩ : B), (g ⟨Y, hY⟩).property, ?_⟩
    rw [hfv, hgv, map_sub, ← hYv, hconjΦ]
  have hhW : W ≤ W.comap h := by
    intro v hv
    obtain ⟨Y, hY, hYv⟩ := (hmemW v).mp hv
    refine (hmemW _).mpr ⟨0, 𝔤'.zero_mem, ?_⟩
    rw [hhv, ← hYv, htconjΦ, sub_self, map_zero]
  have hh0 : h.restrict (p := W) (q := W) hhW = 0 := by
    refine LinearMap.ext fun v => Subtype.ext (Subtype.ext (Subtype.ext ?_))
    obtain ⟨Y, hY, hYv⟩ := (hmemW v).mp v.property
    change (((h v : K) : 𝔤.toSubmodule) : A) = 0
    rw [hhv, ← hYv, htconjΦ, sub_self]
  -- `f` and `h` agree modulo `W`
  have hfh : ∀ v : K, f v - h v ∈ W := by
    intro v
    obtain ⟨Y, hY, hC⟩ := hdec v v.property
    refine (hmemW _).mpr ⟨(g ⟨Y, hY⟩ : B), (g ⟨Y, hY⟩).property, ?_⟩
    have hve : (v : A) = ((v : A) - Φ Y) + Φ Y := by abel
    change _ = (((f v : K) : 𝔤.toSubmodule) : A) - (((h v : K) : 𝔤.toSubmodule) : A)
    rw [hfv, hhv, hgv, map_sub]
    conv_rhs => rw [hve]
    rw [mul_add, add_mul, mul_add, add_mul, hconjC _ hC, hconjΦ, htconjΦ]
    abel
  have hQ : W.mapQ W f hfW = W.mapQ W h hhW := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W q
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.eq]
    exact hfh v
  -- the restriction of `f` to `W` is `g` transported by `Φ`
  let φ : 𝔤'.toSubmodule →ₗ[F] W :=
    { toFun := fun Y => ⟨⟨⟨Φ Y, (hΦK Y Y.property).1⟩, (hΦK Y Y.property).2⟩, ⟨Y, Y.property, rfl⟩⟩
      map_add' := fun Y Y' => Subtype.ext (Subtype.ext (Subtype.ext (map_add Φ _ _)))
      map_smul' := fun c Y => Subtype.ext (Subtype.ext (Subtype.ext (map_smul Φ c _))) }
  have hφ : Function.Bijective φ := by
    refine ⟨fun Y Y' hYY => Subtype.ext (hΦi (congrArg
      (fun w : W => (((w : K) : 𝔤.toSubmodule) : A)) hYY)), fun w => ?_⟩
    obtain ⟨Y, hY, hYw⟩ := w.property
    exact ⟨⟨Y, hY⟩, Subtype.ext (Subtype.ext (Subtype.ext hYw))⟩
  let e : 𝔤'.toSubmodule ≃ₗ[F] W := LinearEquiv.ofBijective φ hφ
  have hres : f.restrict (p := W) (q := W) hfW = e.conj g := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨Y, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change (((f (e Y : K) : K) : 𝔤.toSubmodule) : A) = Φ ((g Y : 𝔤'.toSubmodule) : B)
    rw [hfv, hgv, map_sub]
    change Φ Y - (y : A) * Φ Y * ((y⁻¹ : Aˣ) : A) = _
    rw [hconjΦ]
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hfW,
    LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W h hhW, hres,
    LinearEquiv.charpoly_conj, hh0, hQ, LinearMap.charpoly_zero, Polynomial.trailingCoeff_mul,
    Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_X_pow, one_mul]

end GSpinGGP
