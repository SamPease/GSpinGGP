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

section BCInduction

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {L : Type*} [Field L] [Algebra F L]

/-- Induction over the base change of a submodule. -/
theorem mem_baseChange_induction {p : Submodule F V} {P : L ⊗[F] V → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (htmul : ∀ (c : L) (v : V), v ∈ p → P (c ⊗ₜ v))
    {w : L ⊗[F] V} (hw : w ∈ p.baseChange L) : P w := by
  obtain ⟨x, rfl⟩ := hw
  induction x using TensorProduct.induction_on with
  | zero => simpa using h0
  | tmul c v => exact htmul c v v.property
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

end BCInduction

section Lift

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

local notation "Kb" => AlgebraicClosure F

/-- **Lifting `μ⁻¹ s ⊕ 1` to `GSpin(V_{F̄})`.** Let `y ∈ GSpin(V)(F)` be semisimple with
`V = U ⊥ U^⊥`, `U = ker(P(y) − 1)` of dimension `2k + 2`, and `s` the identity on `U^⊥` and a
similitude of `U` of factor `λ` with `det s = λ^{k+1}`. There is `g ∈ GSpin(V_{F̄})` commuting with
`ȳ`, with `Ad(g)` defined over `F` on the centralizer of `y` (`RatAt`), acting on `V` as
`adV(Ad(g) Z) = s ∘ adV Z ∘ s⁻¹` for `Z` in the Lie algebra of the centralizer. -/
theorem exists_ratAt_lift_of_similitude {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q)
    (hy : IsSS F ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y))) {k : ℕ}
    (hdim : finrank F (fixedSub y) = 2 * k + 2) {lam : F} (hlam : lam ≠ 0) (s : V ≃ₗ[F] V)
    (hsU : ∀ u ∈ fixedSub y, s u ∈ fixedSub y ∧ Q (s u) = lam * Q u)
    (hsB : ∀ b ∈ (bform Q).orthogonal (fixedSub y), s b = b)
    (hdet : LinearMap.det (s : V →ₗ[F] V) = lam ^ (k + 1)) :
    ∃ g : (CliffordAlgebra (Q.baseChange (AlgebraicClosure F)))ˣ,
      g ∈ GSpin (Q.baseChange (AlgebraicClosure F)) ∧
      RatAt (QuadraticMap.IsometryEquiv.refl _) g ((y : GSpin Q) : (CliffordAlgebra Q)ˣ) ∧
      psiA (QuadraticMap.IsometryEquiv.refl _) g
          (bcHom Q (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
        bcHom Q (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∧
      ∀ Z ∈ lieCentralizer (gspin Q) (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
        ∀ v, adV Q (transL (QuadraticMap.IsometryEquiv.refl _) g Z) v = s (adV Q Z (s.symm v)) := by
  classical
  set U := fixedSub y with hU_def
  set B := (bform Q).orthogonal (fixedSub y) with hB_def
  have horth : ∀ a ∈ U, ∀ b ∈ B, bform Q a b = 0 := fun a ha b hb => hb a ha
  have hdecomp : ∀ v : V, ∃ a ∈ U, ∃ b ∈ B, v = a + b := fun v => by
    obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
    exact ⟨a, ha, b, hb, h.symm⟩
  -- `μ² = λ`
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Kb lam) two_pos
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hμ
    exact hlam hμ
  -- `k = μ⁻¹ s ⊕ 1` over `F̄`
  set kL : (Kb ⊗[F] V) ≃ₗ[Kb] (Kb ⊗[F] V) :=
    (scaleBC Kb hc (Units.mk0 μ⁻¹ (inv_ne_zero hμ0))).trans (s.baseChange F Kb V V) with hkL_def
  have hk_left : ∀ (x : Kb) (a : V), a ∈ U → kL (x ⊗ₜ a) = (μ⁻¹ * x) ⊗ₜ s a := fun x a ha => by
    rw [hkL_def, LinearEquiv.trans_apply, scaleBC_tmul_left Kb hc _ x ha,
      LinearEquiv.baseChange_tmul, Units.val_mk0]
  have hk_right : ∀ (x : Kb) (b : V), b ∈ B → kL (x ⊗ₜ b) = x ⊗ₜ b := fun x b hb => by
    rw [hkL_def, LinearEquiv.trans_apply, scaleBC_tmul_right Kb hc _ x hb,
      LinearEquiv.baseChange_tmul, hsB b hb]
  have hpolar : ∀ (x x' : Kb) (v v' : V),
      QuadraticMap.polar (Q.baseChange Kb) (x ⊗ₜ v) (x' ⊗ₜ v') = QuadraticMap.polar Q v v' • (x * x') := by
    intro x x' v v'
    have h := congrArg (fun Bf => Bf (x ⊗ₜ v) (x' ⊗ₜ v'))
      (QuadraticForm.polarBilin_baseChange (A := Kb) Q)
    simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinForm.baseChange_tmul] at h
    exact h
  have hk_iso : ∀ w, Q.baseChange Kb (kL w) = Q.baseChange Kb w := by
    have hext : (Q.baseChange Kb).comp (kL : (Kb ⊗[F] V) →ₗ[Kb] (Kb ⊗[F] V)) =
        Q.baseChange Kb := by
      refine _root_.baseChange_ext fun m => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := hdecomp m
      have hab : QuadraticMap.polar Q a b = 0 := by rw [polar_eq_two_mul_bform, horth a ha b hb, mul_zero]
      have hsab : QuadraticMap.polar Q (s a) b = 0 := by
        rw [polar_eq_two_mul_bform, horth _ (hsU a ha).1 b hb, mul_zero]
      rw [QuadraticMap.comp_apply, TensorProduct.tmul_add, LinearEquiv.coe_coe, LinearEquiv.map_add,
        hk_left 1 a ha, hk_right 1 b hb, QuadraticMap.map_add (Q.baseChange Kb),
        QuadraticMap.map_add (Q.baseChange Kb), hpolar,
        hpolar, hab, hsab]
      simp only [add_zero, QuadraticForm.baseChange_tmul, (hsU a ha).2,
        Algebra.smul_def, map_mul, map_zero, zero_mul]
      have hμ2 : μ * μ = algebraMap F Kb lam := by rw [← hμ]; ring
      congr 1
      rw [← hμ2]
      field_simp
    intro w
    exact congrArg (fun q : QuadraticForm Kb (Kb ⊗[F] V) => q w) hext
  have hk_det : LinearMap.det (kL : (Kb ⊗[F] V) →ₗ[Kb] (Kb ⊗[F] V)) = 1 := by
    rw [hkL_def, LinearEquiv.coe_trans, LinearMap.det_comp, LinearEquiv.coe_baseChange,
      LinearMap.det_baseChange, det_scaleBC, hdet, hdim, Units.val_mk0, map_pow, ← hμ]
    rw [show (μ ^ 2) ^ (k + 1) * μ⁻¹ ^ (2 * k + 2) = (μ * μ⁻¹) ^ (2 * k + 2) by ring,
      mul_inv_cancel₀ hμ0, one_pow]
  -- `U_{F̄}`, `B_{F̄}`
  set E := U.baseChange Kb with hE_def
  set BL := B.baseChange Kb with hBL_def
  have hEB : E ⊔ BL = ⊤ := by
    rw [hE_def, hBL_def, ← Submodule.baseChange_sup, hc.sup_eq_top, Submodule.baseChange_top]
  have hbformL : ∀ (x x' : Kb) (v v' : V),
      bform (Q.baseChange Kb) (x ⊗ₜ v) (x' ⊗ₜ v') = bform Q v v' • (x * x') := by
    intro x x' v v'
    simp only [bform, QuadraticForm.associated_baseChange, LinearMap.BilinForm.baseChange_tmul]
  have horthL : ∀ a ∈ E, ∀ b ∈ BL, bform (Q.baseChange Kb) a b = 0 := by
    intro a ha b hb
    refine mem_baseChange_induction (P := fun a => bform (Q.baseChange Kb) a b = 0) (by simp)
      (fun x x' hx hx' => by simp only [map_add, LinearMap.add_apply, hx, hx', add_zero])
      (fun c a ha => ?_) ha
    refine mem_baseChange_induction (P := fun b => bform (Q.baseChange Kb) (c ⊗ₜ a) b = 0)
      (by simp) (fun x x' hx hx' => by simp only [map_add, hx, hx', add_zero])
      (fun c' b hb => by rw [hbformL, horth a ha b hb, zero_smul]) hb
  -- `E = ker(P(ȳ) − 1)`, semisimplicity, nondegeneracy
  set yL := bcGSpin Q y with hyL_def
  have hE1 : Module.End.eigenspace (specP _ yL : (Kb ⊗[F] V) →ₗ[Kb] (Kb ⊗[F] V)) 1 = E := by
    rw [hyL_def, specP_bcGSpin, ← map_one (algebraMap F Kb),
      Module.End.eigenspace_baseChange_of_flat, ← Steinberg.fixedSub_eq_eigenspace]
  have hssy : Module.End.IsSemisimple (specP _ yL : (Kb ⊗[F] V) →ₗ[Kb] (Kb ⊗[F] V)) := by
    rw [hyL_def, specP_bcGSpin]
    exact IsomCent.isSemisimple_baseChange_algebraicClosure (isSemisimple_specP_of_isSS Q y hy)
  have hQL := isNondeg_baseChange Q hQ
  have hBs : (bform (Q.baseChange Kb)).IsSymm := ⟨fun u v => bform_comm _ u v⟩
  have hEnd : ∀ u ∈ E, (∀ w ∈ E, bform (Q.baseChange Kb) u w = 0) → u = 0 := by
    have h := (IsomCent.pairing_eigenspace hBs hQL (Steinberg.isOrthogonal_specP yL) hssy 1).2
    rw [inv_one, hE1] at h
    exact h
  have hkE : ∀ u ∈ E, kL u ∈ E := by
    intro u hu
    refine mem_baseChange_induction (P := fun u => kL u ∈ E) (by simp)
      (fun x x' hx hx' => by rw [map_add]; exact E.add_mem hx hx')
      (fun c a ha => ?_) hu
    rw [hk_left c a ha]; exact Submodule.tmul_mem_baseChange_of_mem _ (hsU a ha).1
  have hkB : ∀ b ∈ BL, kL b = b := by
    intro b hb
    exact mem_baseChange_induction (P := fun b => kL b = b) (by simp)
      (fun x x' hx hx' => by rw [map_add, hx, hx']) (fun c b hb => hk_right c b hb) hb
  -- the lift
  obtain ⟨l, hl, g, hg1, hg2⟩ := exists_gspin_list_lift hEB horthL hEnd kL hk_iso hkE hkB hk_det
  have hgy : Commute (((g : (CliffordAlgebra (Q.baseChange Kb))ˣ)) : CliffordAlgebra _)
      (bcHom Q (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
    rw [hg1]
    refine (commute_list_prod_ι yL fun u hu => ?_).symm
    have : u ∈ Module.End.eigenspace (specP _ yL : (Kb ⊗[F] V) →ₗ[Kb] (Kb ⊗[F] V)) 1 := by
      rw [hE1]; exact (hl u hu).1
    simpa [Module.End.mem_eigenspace_iff] using this
  have hpsi : psiA (QuadraticMap.IsometryEquiv.refl _) (g : (CliffordAlgebra _)ˣ)
      (bcHom Q (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
        bcHom Q (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
    rw [psiA, map_refl_baseChange, AlgHom.id_apply, hgy.eq, mul_assoc, Units.mul_inv, mul_one]
  -- the rational involution `r = −1_U ⊕ 1` and a lift `u ∈ GSpin(V)(F)`
  set eF := Submodule.prodEquivOfIsCompl U B hc
  set rF : V ≃ₗ[F] V := eF.symm.trans
    (((LinearEquiv.smulOfUnit (-1 : Fˣ)).prodCongr (LinearEquiv.refl F B)).trans eF) with hrF_def
  have hr_left : ∀ a ∈ U, rF a = -a := fun a ha => by
    change eF (((LinearEquiv.smulOfUnit (-1 : Fˣ)).prodCongr (LinearEquiv.refl F B))
      (eF.symm (⟨a, ha⟩ : U))) = _
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    change ((((-1 : Fˣ) : F) • (⟨a, ha⟩ : U) : U) : V) + ((0 : B) : V) = -a
    simp
  have hr_right : ∀ b ∈ B, rF b = b := fun b hb => by
    change eF (((LinearEquiv.smulOfUnit (-1 : Fˣ)).prodCongr (LinearEquiv.refl F B))
      (eF.symm (⟨b, hb⟩ : B))) = _
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
    change ((((-1 : Fˣ) : F) • (0 : U) : U) : V) + ((⟨b, hb⟩ : B) : V) = b
    simp
  have hr_iso : ∀ v, Q (rF v) = Q v := fun v => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hdecomp v
    rw [LinearEquiv.map_add, hr_left a ha, hr_right b hb, QuadraticMap.map_add Q,
      QuadraticMap.map_add Q, QuadraticMap.map_neg, polar_eq_two_mul_bform,
      polar_eq_two_mul_bform, map_neg, LinearMap.neg_apply, horth a ha b hb, neg_zero]
  have hr_det : LinearMap.det (rF : V →ₗ[F] V) = 1 := by
    have : (rF : V →ₗ[F] V) = (eF : (U × B) →ₗ[F] V) ∘ₗ
        (((-1 : F) • LinearMap.id : U →ₗ[F] U).prodMap LinearMap.id) ∘ₗ
          ((eF.symm : V ≃ₗ[F] (U × B)) : V →ₗ[F] (U × B)) := by
      ext x
      rfl
    rw [this, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      LinearMap.det_smul, LinearMap.det_id, mul_one, hdim]
    exact (Even.neg_one_pow ⟨k + 1, by ring⟩)
  have hUnd : ∀ u ∈ U, (∀ w ∈ U, bform Q u w = 0) → u = 0 :=
    radical_free_of_isNondeg (isNondeg_comp_subtype_of_isCompl hc)
  obtain ⟨-, -, u, -, hu⟩ := exists_gspin_list_lift hc.sup_eq_top horth hUnd rF hr_iso
    (fun a ha => by rw [hr_left a ha]; exact U.neg_mem ha) hr_right hr_det
  set uL := bcGSpin Q u with huL_def
  have huL : (specP _ uL : (Kb ⊗[F] V) →ₗ[Kb] (Kb ⊗[F] V)) = (rF : V →ₗ[F] V).baseChange Kb := by
    rw [huL_def, specP_bcGSpin, hu]
  sorry

end Lift

end GSpinGGP
