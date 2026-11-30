/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GermStable

/-!
# Lifting a similitude of the fixed space of a semisimple element

Let `y ∈ GSpin(V)(F)` be semisimple, `U = ker(P(y) − 1)` with `V = U ⊥ U^⊥`, `dim U = 2k + 2`, and
`s ∈ GL(V)` the identity on `U^⊥` and a similitude of `U` of factor `λ` with `det s = λ^{k+1}`.
With `μ ∈ F̄`, `μ² = λ`, the map `k = μ⁻¹ s ⊕ 1` is in `SO(V_{F̄})`, and it lifts to
`g ∈ GSpin(V_{F̄})`, a product of vectors of `U_{F̄}`; such a `g` commutes with `ȳ`. Its Galois
conjugates are `σ(g) = c_σ · g · ū^{ε_σ}` with `c_σ ∈ F̄^×`, `ε_σ ∈ {0, 1}` and `u ∈ GSpin(V)(F)`
a lift of `−1_U ⊕ 1`; since `u` commutes with every element of `GSpin(V_{F̄})` commuting with `ȳ`
(both have determinant `1` on `U_{F̄}`, `Steinberg.commute_iff_det_negFixedSub`), `Ad(g)` is
defined over `F` on the centralizer of `y` (`TorusTransfer.RatAt`), and on its Lie algebra it acts
on `V` as `Z ↦ s Z s⁻¹`.

* `exists_gspin_list_lift`: an isometry of determinant `1` preserving a nondegenerate summand
  `U` and fixing a complement `B ⊥ U` lifts to a product of vectors of `U` in `GSpin`.
* `exists_ratAt_lift_of_similitude`: the lift above.
-/

noncomputable section

open Module CliffordAlgebra
open scoped TensorProduct

namespace GSpinGGP

open TorusTransfer

section ListLift

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- A product of vectors fixed by `P(y)` commutes with `y`. -/
theorem commute_list_prod_ι (y : GSpin Q) {l : List V} (hl : ∀ u ∈ l, specP Q y u = u) :
    Commute ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) (l.map (ι Q)).prod := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  have h := ι_specP y u
  rw [hl u hu] at h
  change _ * _ = _ * _
  conv_rhs => rw [h]
  rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]

variable [FiniteDimensional K V]

/-- **Lifting an isometry fixing a complement**: if `V = U ⊕ B` with `U ⊥ B`, `U` nondegenerate,
and `σ` is an isometry of determinant `1` preserving `U` and fixing `B` pointwise, then `σ = P(g)`
for `g ∈ GSpin(V)` a product of anisotropic vectors of `U` (Cartan–Dieudonné on `U`). -/
theorem exists_gspin_list_lift {U B : Submodule K V} (hUB : U ⊔ B = ⊤)
    (horth : ∀ a ∈ U, ∀ b ∈ B, bform Q a b = 0)
    (hU : ∀ u ∈ U, (∀ w ∈ U, bform Q u w = 0) → u = 0) (σ : V ≃ₗ[K] V)
    (hσ : ∀ v, Q (σ v) = Q v) (hσU : ∀ u ∈ U, σ u ∈ U) (hσB : ∀ b ∈ B, σ b = b)
    (hdet : LinearMap.det (σ : V →ₗ[K] V) = 1) :
    ∃ l : List V, (∀ u ∈ l, u ∈ U ∧ Q u ≠ 0) ∧ ∃ g : GSpin Q,
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod ∧
        (specP Q g : V →ₗ[K] V) = σ := by
  obtain ⟨l, hl, hprod, -⟩ := Steinberg.exists_reflections_eq_on U hU σ hσ hσU
  have hall : (l.map (quadReflection Q)).prod = (σ : V →ₗ[K] V) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hUB ▸ Submodule.mem_top (x := v))
    rw [map_add, map_add, hprod a ha, Steinberg.list_prod_quadReflection_apply_of_polar l
      fun u hu => by rw [polar_eq_two_mul_bform, horth u (hl u hu).1 b hb, mul_zero]]
    simp [hσB b hb]
  have hdl : LinearMap.det (l.map (quadReflection Q)).prod = (-1) ^ l.length := by
    rw [map_list_prod, List.map_map]
    rw [List.map_congr_left (g := fun _ => (-1 : K)) fun u hu => by
      simp only [Function.comp_apply]; exact det_quadReflection (hl u hu).2,
      List.map_const', List.prod_replicate]
  have heven : Even l.length := by
    rw [hall, hdet] at hdl
    exact (neg_one_pow_eq_one_iff_even (by
      intro h
      have h2 : (2 : K) = 0 := by linear_combination -h
      exact two_ne_zero h2)).1 hdl.symm
  obtain ⟨g, hg1, hg2⟩ := Steinberg.exists_gspin_list_prod l (fun u hu => (hl u hu).2) heven
  exact ⟨l, hl, g, hg1, hg2.trans hall⟩

end ListLift

section Scale

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable (L : Type*) [Field L] [Algebra F L]
variable {U B : Submodule F V} (hc : IsCompl U B)

/-- `L ⊗ U × L ⊗ B ≃ L ⊗ V` for `V = U ⊕ B`. -/
def bcProdEquiv : ((L ⊗[F] U) × (L ⊗[F] B)) ≃ₗ[L] (L ⊗[F] V) :=
  (TensorProduct.prodRight F L L U B).symm.trans
    ((Submodule.prodEquivOfIsCompl U B hc).baseChange F L _ _)

theorem bcProdEquiv_inl (x : L) (a : U) : bcProdEquiv L hc (x ⊗ₜ a, 0) = x ⊗ₜ (a : V) := by
  have h : ((x ⊗ₜ[F] a, 0) : (L ⊗[F] U) × (L ⊗[F] B)) = (x ⊗ₜ a, x ⊗ₜ (0 : B)) := by
    rw [TensorProduct.tmul_zero]
  rw [bcProdEquiv, LinearEquiv.trans_apply, h, TensorProduct.prodRight_symm_tmul,
    LinearEquiv.baseChange_tmul, Submodule.coe_prodEquivOfIsCompl']
  simp

theorem bcProdEquiv_inr (x : L) (b : B) : bcProdEquiv L hc (0, x ⊗ₜ b) = x ⊗ₜ (b : V) := by
  have h : ((0, x ⊗ₜ[F] b) : (L ⊗[F] U) × (L ⊗[F] B)) = (x ⊗ₜ (0 : U), x ⊗ₜ b) := by
    rw [TensorProduct.tmul_zero]
  rw [bcProdEquiv, LinearEquiv.trans_apply, h, TensorProduct.prodRight_symm_tmul,
    LinearEquiv.baseChange_tmul, Submodule.coe_prodEquivOfIsCompl']
  simp

/-- The map `c` on `U_L`, `1` on `B_L`. -/
def scaleBC (c : Lˣ) : (L ⊗[F] V) ≃ₗ[L] (L ⊗[F] V) :=
  (bcProdEquiv L hc).symm.trans
    (((LinearEquiv.smulOfUnit c).prodCongr (LinearEquiv.refl L _)).trans (bcProdEquiv L hc))

theorem scaleBC_tmul_left (c : Lˣ) (x : L) {a : V} (ha : a ∈ U) :
    scaleBC L hc c (x ⊗ₜ a) = (c * x : L) ⊗ₜ a := by
  rw [scaleBC, LinearEquiv.trans_apply, ← bcProdEquiv_inl L hc x ⟨a, ha⟩,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  change bcProdEquiv L hc ((c : L) • x ⊗ₜ[F] (⟨a, ha⟩ : U), 0) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, bcProdEquiv_inl]

theorem scaleBC_tmul_right (c : Lˣ) (x : L) {b : V} (hb : b ∈ B) :
    scaleBC L hc c (x ⊗ₜ b) = x ⊗ₜ b := by
  rw [scaleBC, LinearEquiv.trans_apply, ← bcProdEquiv_inr L hc x ⟨b, hb⟩,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  congr 1

theorem det_scaleBC [FiniteDimensional F V] (c : Lˣ) :
    LinearMap.det (scaleBC L hc c : (L ⊗[F] V) →ₗ[L] (L ⊗[F] V)) = (c : L) ^ finrank F U := by
  have : (scaleBC L hc c : (L ⊗[F] V) →ₗ[L] (L ⊗[F] V)) =
      (bcProdEquiv L hc : ((L ⊗[F] U) × (L ⊗[F] B)) →ₗ[L] (L ⊗[F] V)) ∘ₗ
        (((c : L) • LinearMap.id : (L ⊗[F] U) →ₗ[L] (L ⊗[F] U)).prodMap LinearMap.id) ∘ₗ
          ((bcProdEquiv L hc).symm : (L ⊗[F] V) →ₗ[L] ((L ⊗[F] U) × (L ⊗[F] B))) := by
    ext x
    rfl
  rw [this, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_baseChange]

end Scale

end GSpinGGP
