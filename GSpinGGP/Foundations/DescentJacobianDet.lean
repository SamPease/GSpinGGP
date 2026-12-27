/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobian
import GSpinGGP.Foundations.DetOnRange

/-!
# The descent Jacobian as `det(1 − Ad y)` on `im(Ad x − 1)`

For commuting units `x`, `y` of an algebra whose adjoint actions preserve `𝔤`, the Jacobian
`η_x^𝔤(y) = |det(1 − Ad y)|_{𝔤/𝔤_x}|` of semisimple descent (`descentJac`) is the absolute value of
`jacDet (Ad x) (Ad y)` (`descentJac_eq_absF_jacDet`), which is multiplicative in short exact
sequences (`jacDet_eq_mul_of_exact`); the condition `ker(Ad x − 1) ∩ im(Ad x − 1) = 0` needed there
holds for semisimple `x` (`disjoint_ker_range_conjAdOn`).
-/

open Module

noncomputable section

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Ad

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

/-- `Ad y` on a stable subspace `S` of an algebra. -/
def conjAdOn (S : Submodule F A) (y : Aˣ) (hy : ∀ X ∈ S, conjAd F y X ∈ S) : Module.End F S :=
  (conjAd F y).toLinearEquiv.toLinearMap.restrict hy

theorem coe_conjAdOn (S : Submodule F A) (y : Aˣ) (hy : ∀ X ∈ S, conjAd F y X ∈ S) (X : S) :
    (conjAdOn S y hy X : A) = (y : A) * X * ((y⁻¹ : Aˣ) : A) := rfl

theorem commute_conjAdOn {S : Submodule F A} {x y : Aˣ} (hxy : Commute x y)
    (hx : ∀ X ∈ S, conjAd F x X ∈ S) (hy : ∀ X ∈ S, conjAd F y X ∈ S) :
    Commute (conjAdOn S x hx) (conjAdOn S y hy) := by
  refine LinearMap.ext fun X => Subtype.ext ?_
  have h : ∀ u v : Aˣ, (u : A) * ((v : A) * X * ((v⁻¹ : Aˣ) : A)) * ((u⁻¹ : Aˣ) : A) =
      ((u * v : Aˣ) : A) * X * (((u * v)⁻¹ : Aˣ) : A) := fun u v => by
    simp [mul_assoc]
  exact (h x y).trans ((congrArg (fun u : Aˣ => (u : A) * X * ((u⁻¹ : Aˣ) : A)) hxy.eq).trans
    (h y x).symm)

/-- For `x` semisimple, `ker(Ad x − 1) ∩ im(Ad x − 1) = 0` on every `Ad x`-stable subspace. -/
theorem disjoint_ker_range_conjAdOn [LocalField F] [FiniteDimensional F A] {S : Submodule F A}
    {x : Aˣ}
    (hs : IsSS F (x : A)) (hx : ∀ X ∈ S, conjAd F x X ∈ S) :
    Disjoint (LinearMap.ker (conjAdOn S x hx - 1)) (LinearMap.range (conjAdOn S x hx - 1)) := by
  set D : Module.End F A := LinearMap.mulLeft F (x : A) - LinearMap.mulRight F (x : A)
  have hD : Disjoint (LinearMap.ker D) (LinearMap.range D) :=
    disjoint_ker_range_of_isSemisimple <| Module.End.IsSemisimple.sub_of_commute
      (LinearMap.commute_mulLeft_right _ _) hs (isSemisimple_mulRight_of_mulLeft hs)
  -- `(Ad x − 1) X · x = [x, X]`
  have key : ∀ X : S, ((conjAdOn S x hx - 1) X : S) * (x : A) = D X := fun X => by
    change ((x : A) * X * ((x⁻¹ : Aˣ) : A) - X) * x = x * X - X * x
    rw [sub_mul, mul_assoc _ _ (x : A), Units.inv_mul, mul_one]
  rw [Submodule.disjoint_def]
  rintro _ hk ⟨X, rfl⟩
  set v := (conjAdOn S x hx - 1) X
  have h1 : (v : A) * x * x = x * v * x - (x : A) * v * x + v * x * x := by abel
  have h0 : D v = 0 := by rw [← key v, LinearMap.mem_ker.1 hk]; simp
  have h2 : D ((v : A) * x) = 0 := by
    have : D ((v : A) * x) = D v * x := by
      change (x : A) * (v * x) - v * x * x = (x * v - v * x) * x
      noncomm_ring
    rw [this, h0, zero_mul]
  have h3 : (v : A) * x = 0 :=
    Submodule.disjoint_def.1 hD _ (LinearMap.mem_ker.2 h2) ⟨X, (key X).symm⟩
  exact Subtype.ext ((Units.mul_left_eq_zero x).1 h3)

/-- **`η_x^𝔤(y) = |det(1 − Ad y) on im(Ad x − 1)|`**, for commuting `x`, `y` whose adjoint actions
preserve `𝔤`. -/
theorem descentJac_eq_absF_jacDet [LocalField F] (𝔤 : LieSubalgebra F A) {x y : Aˣ}
    (hxy : Commute x y) (hx : ∀ X ∈ 𝔤.toSubmodule, conjAd F x X ∈ 𝔤.toSubmodule)
    (hy : ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) :
    descentJac 𝔤 x y = absF (jacDet (conjAdOn 𝔤.toSubmodule x hx) (conjAdOn 𝔤.toSubmodule y hy)
      (commute_conjAdOn hxy hx hy)) := by
  have hc : Commute (y : A) x := congrArg Units.val hxy.symm.eq
  unfold descentJac
  rw [dite_eq_left ⟨hy, hc⟩]
  congr 1
  refine det_mapQ_eq_detOnRange _ (Submodule.ext fun X => ?_) _
  rw [mem_lieCentralizerIn, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← Subtype.coe_inj,
    coe_conjAdOn, Units.mul_inv_eq_iff_eq_mul]
  rfl

end Ad

end GSpinGGP
