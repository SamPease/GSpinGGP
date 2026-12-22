/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.HaarNormalQuotient
import GSpinGGP.GGP.LeviOpp
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.TraceFormula.UnipotentExp
import GSpinGGP.TraceFormula.W1InputMeasures
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# Unimodularity of Levi subgroups and modular characters of parabolic subgroups

For a flag Levi datum `L : d.FlagLeviDatum` of `G = GSpin(W) × GSpin(V)` with parabolic `P = L.P`,
Levi `M = L.M`, unipotent radical `U = L.U`, and opposite datum `L.opp` (`P̄ = M Ū`):

* `IsFlagSplitting.oppFlag_oppFlag`, `GGPData.FlagLeviDatum.opp_opp_P`,
  `GGPData.FlagLeviDatum.opp_opp_U`: taking the opposite flag twice returns the original flag,
  parabolic, and unipotent radical.
* `GGPData.FlagLeviDatum.modularCharacter_M_eq_one`,
  `GGPData.FlagLeviDatum.isMulRightInvariant_haar_levi`: `L.M` is unimodular (Thesis §2.1, §5.1.2).
* `GGPData.FlagLeviDatum.mulEquivHaarChar_conjU`,
  `GGPData.FlagLeviDatum.modularCharacter_flagStab_apply`: on `L.M`, the modular character of
  `L.P` equals the Haar-measure modulus of conjugation on `L.U` and equals
  `|det Ad(m)|_𝔲|_F` (Waldspurger 2003, §II.2, p. 253; Beuzart-Plessis, Astérisque 418, §1.1,
  p. 11).
* `GGPData.FlagLeviDatum.modularCharacter_flagStab_eq_prod_wtDet`: explicit formula for
  `δ_{L.P}(m)` in terms of the determinant characters `wtDet` on the positive weight spaces.
* `GGPData.FlagLeviDatum.modularCharacter_oppP_eq_inv`: `δ_{L.opp.P}(m) = δ_{L.P}(m)⁻¹` on `L.M`.
* `GGPData.FlagLeviDatum.modularCharacter_le_eq_mul`,
  `GGPData.FlagLeviDatum.modularCharacter_P_eq_one_of_mem_U`: for any closed subgroup `P₀` with
  `L.U ≤ P₀ ≤ L.P`, `δ_{P₀}(p) = δ_{P₀ ∩ L.M}(p) · δ_{L.P}(p)` on `P₀ ∩ L.M` and `δ_{P₀} = 1` on
  `L.U`.
-/

noncomputable section

open MeasureTheory Topology Module CliffordAlgebra
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-! ## 1. Double opposite flag and explicit adjoint determinant -/

section Algebra

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V} {Fl : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}

/-- Taking the opposite flag twice recovers the original isotropic flag. -/
theorem IsFlagSplitting.oppFlag_oppFlag (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) :
    (hs.isFlagSplitting_oppFlag hQ).oppFlag hQ = Fl := by
  have hext : ∀ {F₁ F₂ : IsotropicFlag Q}, F₁.len = F₂.len →
      (∀ i : ℕ, (hi1 : i ≤ F₁.len) → (hi2 : i ≤ F₂.len) →
        F₁.sub ⟨i, Nat.lt_succ_of_le hi1⟩ = F₂.sub ⟨i, Nat.lt_succ_of_le hi2⟩) → F₁ = F₂ := by
    intro F₁ F₂ hl hs'
    cases F₁; cases F₂
    simp only at hl
    subst hl
    congr 1; funext ⟨i, hi⟩
    exact hs' i (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hi)
  refine hext rfl fun i hi1 hi2 => ?_
  change Submodule.span K (b '' {j | (Fl.len : ℤ) + 1 - i ≤ -(-wt j)}) =
    Fl.sub ⟨i, Nat.lt_succ_of_le hi2⟩
  rw [Fl.sub_eq_flagWt, hs.flagWt_eq_span]
  congr 1; ext v; simp

/-- Conjugation by `m ∈ flagLevi b wt` on `flagUnipLie Q Fl`, as a `K`-linear automorphism. -/
def adFlagUnipEquiv (hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt)) :
    ↥(flagUnipLie Q Fl) ≃ₗ[K] ↥(flagUnipLie Q Fl) where
  toFun X :=
    ⟨(((m : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (X : CliffordAlgebra Q) *
        ((((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
      conj_mem_flagUnipLie (hs.flagLevi_le_flagStab m.property) X.property⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
  invFun X :=
    ⟨((((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (X : CliffordAlgebra Q) *
        (((m : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
      by
        have h := conj_mem_flagUnipLie
          (hs.flagLevi_le_flagStab ((flagLevi b wt).inv_mem m.property)) X.property
        simpa using h⟩
  left_inv X := Subtype.ext (by
    change ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ *
      (((m : GSpin Q) : (CliffordAlgebra Q)ˣ) * (X : CliffordAlgebra Q) *
        ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹) *
      ((m : GSpin Q) : (CliffordAlgebra Q)ˣ) = X
    simp [mul_assoc])
  right_inv X := Subtype.ext (by
    change ((m : GSpin Q) : (CliffordAlgebra Q)ˣ) *
      (((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ * (X : CliffordAlgebra Q) *
        ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)) *
      ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ = X
    simp [mul_assoc])

/-- The exponent of `det(m|_{V_u})` in `det(Ad(m)|_{𝔲_F})`:
`dim V_0 + (dim V_u - 1) + 2 ∑_{0 < w < u} dim V_w`. -/
def wtModExp (wt : ι → ℤ) (u : ℤ) : ℕ :=
  Fintype.card {i // wt i = 0} + (Fintype.card {i // wt i = u} - 1) +
    2 * Fintype.card {i // 0 < wt i ∧ wt i < u}

/-- A square-zero nilpotent shift of the identity has determinant `1`. -/
private theorem det_one_add_of_sq_eq_zero {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (N : Module.End K W) (hN : N ∘ₗ N = 0) :
    LinearMap.det (LinearMap.id + N) = 1 := by
  classical
  let K₀ := LinearMap.ker N
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K₀
  let bK := Module.Free.chooseBasis K K₀
  let bC := Module.Free.chooseBasis K C
  let e : (↥K₀ × ↥C) ≃ₗ[K] W := Submodule.prodEquivOfIsCompl K₀ C hC
  let bW := (bK.prod bC).map e
  rw [← LinearMap.det_toMatrix bW]
  have hM : LinearMap.toMatrix bW bW (LinearMap.id + N) =
      Matrix.fromBlocks 1
        (Matrix.of fun i j => bK.repr ⟨N (bC j).val, by
          rw [LinearMap.mem_ker]; exact congrArg (fun f : Module.End K W => f (bC j).val) hN⟩ i)
        0 1 := by
    have hK_repr : ∀ (x : ↥K₀) (y : ↥C),
        (bW.repr (e (x, y))) =
          (Finsupp.equivFunOnFinite.symm (Sum.elim (bK.repr x) (bC.repr y))) := by
      intro x y
      ext s
      rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      cases s with
      | inl i => simp [Basis.prod_repr_inl]
      | inr j => simp [Basis.prod_repr_inr]
    ext s t
    rw [LinearMap.toMatrix_apply]
    cases t with
    | inl j =>
      have hbWj : bW (Sum.inl j) = (bK j).val := by
        simp [bW, e]
      have hNj : N (bW (Sum.inl j)) = 0 := by
        rw [hbWj]
        exact LinearMap.mem_ker.1 (bK j).property
      have hval : ((LinearMap.id : Module.End K W) + N) (bW (Sum.inl j)) = e (bK j, 0) := by
        rw [LinearMap.add_apply, LinearMap.id_apply, hNj, add_zero, hbWj]
        simp [e]
      rw [hval, hK_repr]
      cases s with
      | inl i => simp [Matrix.fromBlocks_apply₁₁, bK.repr_self, Finsupp.single_apply,
          Matrix.one_apply, eq_comm]
      | inr i => simp [Matrix.fromBlocks_apply₂₁]
    | inr j =>
      have hbWj : bW (Sum.inr j) = (bC j).val := by
        simp [bW, e]
      let nj : ↥K₀ := ⟨N (bC j).val, by
        rw [LinearMap.mem_ker]; exact congrArg (fun f : Module.End K W => f (bC j).val) hN⟩
      have hval : ((LinearMap.id : Module.End K W) + N) (bW (Sum.inr j)) = e (nj, bC j) := by
        rw [LinearMap.add_apply, LinearMap.id_apply, hbWj]
        simp [e, nj, add_comm]
      rw [hval, hK_repr]
      cases s with
      | inl i => simp [Matrix.fromBlocks_apply₁₂, nj]
      | inr i => simp [Matrix.fromBlocks_apply₂₂, bC.repr_self, Finsupp.single_apply,
          Matrix.one_apply, eq_comm]
  rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- Determinant of the linear map `X ↦ A * X * B` on `Matrix α β K`. -/
private theorem det_mulLeft_mulRight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α K) (B : Matrix β β K) :
    LinearMap.det
      ({ toFun := fun X : Matrix α β K => A * X * B
         map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c X => by simp [Matrix.mul_smul, Matrix.smul_mul] } :
        Matrix α β K →ₗ[K] Matrix α β K) =
      A.det ^ Fintype.card β * B.det ^ Fintype.card α := by
  let fL : Matrix α β K →ₗ[K] Matrix α β K :=
    { toFun := fun X => A * X
      map_add' := fun X Y => Matrix.mul_add A X Y
      map_smul' := fun c X => Matrix.mul_smul A c X }
  let fR : Matrix α β K →ₗ[K] Matrix α β K :=
    { toFun := fun X => X * B
      map_add' := fun X Y => Matrix.add_mul X Y B
      map_smul' := fun c X => Matrix.smul_mul c X B }
  have hcomp : ({ toFun := fun X : Matrix α β K => A * X * B
                  map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
                  map_smul' := fun c X => by simp [Matrix.mul_smul, Matrix.smul_mul] } :
      Matrix α β K →ₗ[K] Matrix α β K) = fR ∘ₗ fL := by
    ext X i j; rfl
  rw [hcomp, LinearMap.det_comp, mul_comm]
  have hfL : LinearMap.det fL = A.det ^ Fintype.card β := by
    let eT : Matrix α β K ≃ₗ[K] (β → α → K) :=
      { toFun := Matrix.transpose
        invFun := Matrix.transpose
        left_inv := Matrix.transpose_transpose
        right_inv := Matrix.transpose_transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
    have hconj : eT.toLinearMap ∘ₗ fL ∘ₗ eT.symm.toLinearMap =
        LinearMap.pi (fun j : β => A.mulVecLin ∘ₗ LinearMap.proj j) := by
      refine LinearMap.ext fun X => funext fun j => funext fun i => ?_
      change (A * (X : Matrix β α K)ᵀ) i j = (A.mulVecLin (X j)) i
      simp only [Matrix.mul_apply]
      rfl
    rw [← LinearMap.det_conj fL eT, hconj, LinearMap.det_pi]
    simp [Matrix.det_mulVecLin]
  have hfR : LinearMap.det fR = B.det ^ Fintype.card α := by
    let eR : Matrix α β K ≃ₗ[K] (α → β → K) := LinearEquiv.refl K _
    have hconj : eR.toLinearMap ∘ₗ fR ∘ₗ eR.symm.toLinearMap =
        LinearMap.pi (fun i : α => Bᵀ.mulVecLin ∘ₗ LinearMap.proj i) := by
      refine LinearMap.ext fun X => funext fun i => funext fun j => ?_
      let Xm : Matrix α β K := X
      change (Xm * B) i j = (Bᵀ.mulVecLin (X i)) j
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← LinearMap.det_conj fR eR, hconj, LinearMap.det_pi]
    simp only [Finset.prod_const, Finset.card_univ, Matrix.det_mulVecLin, Matrix.det_transpose]
  rw [hfL, hfR]

/-- Skew-symmetric `α × α` matrices over `K`. -/
private def skewMat (α : Type*) (K : Type*) [Field K] : Submodule K (Matrix α α K) where
  carrier := {X | Xᵀ = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = -(X + Y)
    rw [Matrix.transpose_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X)ᵀ = -(c • X)
    rw [Matrix.transpose_smul, hX, smul_neg]

private theorem skewMat_diag_eq_zero {α : Type*} {X : ↥(skewMat α K)} (i : α) :
    X.val i i = 0 := by
  have h := congrFun (congrFun X.property i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  have h2 : (2 : K) * X.val i i = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 h
  exact mul_left_cancel₀ (Invertible.ne_zero (2 : K)) (by rw [h2, mul_zero])

/-- Congruence `X ↦ Aᵀ * X * A` on skew-symmetric matrices. -/
private def congrSkew {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α K) :
    ↥(skewMat α K) →ₗ[K] ↥(skewMat α K) where
  toFun X := ⟨Aᵀ * X.val * A, by
    change (Aᵀ * X.val * A)ᵀ = -(Aᵀ * X.val * A)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, X.property]
    simp [Matrix.mul_assoc]⟩
  map_add' X Y := Subtype.ext (by
    change Aᵀ * (X.val + Y.val) * A = Aᵀ * X.val * A + Aᵀ * Y.val * A
    rw [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by
    change Aᵀ * (c • X.val) * A = c • (Aᵀ * X.val * A)
    rw [Matrix.mul_smul, Matrix.smul_mul])

private theorem prod_lt_mul_fin : ∀ (n : ℕ) (d : Fin n → K),
    ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (d p.val.1 * d p.val.2) =
      (∏ i : Fin n, d i) ^ (n - 1)
  | 0, d => by simp
  | 1, d => by
    have hempty : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} :=
      ⟨fun ⟨⟨a, b⟩, h⟩ => by omega⟩
    simp
  | n + 2, d => by
    let e : {p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2} ≃
        {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ⊕ Fin (n + 1) :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ =>
          if hb : b = Fin.last (n + 1) then
            Sum.inr ⟨a.val, by rw [hb] at h; exact h⟩
          else
            have hbne : b.val ≠ n + 1 := fun hv => hb (Fin.ext hv)
            have hblt : b.val < n + 1 := by have := b.isLt; omega
            have halt : a.val < n + 1 := by have : a.val < b.val := h; omega
            Sum.inl ⟨(⟨a.val, halt⟩, ⟨b.val, hblt⟩), h⟩
        invFun := Sum.elim
          (fun ⟨⟨a, b⟩, h⟩ => ⟨(a.castSucc, b.castSucc), h⟩)
          (fun a => ⟨(a.castSucc, Fin.last (n + 1)), a.isLt⟩)
        left_inv := by
          rintro ⟨⟨a, b⟩, h⟩
          dsimp only
          split_ifs with hb
          · subst hb; rfl
          · rfl
        right_inv := by
          rintro (⟨⟨a, b⟩, h⟩ | a)
          · change (if hb : b.castSucc = Fin.last (n + 1) then _ else _) = _
            rw [dite_eq_right (Fin.castSucc_ne_last b)]
            rfl
          · change (if hb : Fin.last (n + 1) = Fin.last (n + 1) then _ else _) = _
            rw [dite_eq_left rfl]
            rfl }
    rw [Fintype.prod_equiv e _
      (Sum.elim (fun p => d p.val.1.castSucc * d p.val.2.castSucc)
        (fun a => d a.castSucc * d (Fin.last (n + 1))))]
    · rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hrhs : (∏ i : Fin (n + 2), d i) ^ (n + 2 - 1) =
          (∏ i : Fin (n + 1), d i.castSucc) ^ (n + 1) * d (Fin.last (n + 1)) ^ (n + 1) := by
        rw [show n + 2 - 1 = n + 1 from rfl, Fin.prod_univ_castSucc, mul_pow]
      rw [hrhs, prod_lt_mul_fin (n + 1) (fun i => d i.castSucc),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [Nat.add_sub_cancel]
      ring
    · rintro ⟨⟨a, b⟩, h⟩
      by_cases hb : b = Fin.last (n + 1)
      · subst hb; simp [e]
      · simp [e, hb]

private theorem det_congrSkew_diagonal {n : ℕ} (d : Fin n → K) :
    LinearMap.det (congrSkew (Matrix.diagonal d)) = (Matrix.diagonal d).det ^ (n - 1) := by
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let v : P → ↥(skewMat (Fin n) K) := fun p =>
    ⟨Matrix.single p.val.1 p.val.2 1 - Matrix.single p.val.2 p.val.1 1, by
      change (Matrix.single p.val.1 p.val.2 (1 : K) -
        Matrix.single p.val.2 p.val.1 1)ᵀ = _
      rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]⟩
  have hrv : ∀ (X : ↥(skewMat (Fin n) K)),
      ∑ p : P, (X.val p.val.1 p.val.2) • (v p).val = X.val := by
    intro X
    ext a c
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, v, Matrix.sub_apply, Matrix.single]
    rcases lt_trichotomy a c with hlt | rfl | hgt
    · rw [Finset.sum_eq_single ⟨(a, c), hlt⟩]
      · have hne : ¬ (c = a ∧ a = c) := fun h => ne_of_lt hlt h.1.symm
        simp [hne]
      · intro p _ hp
        have h1 : ¬ (p.val.1 = a ∧ p.val.2 = c) := fun h =>
          hp (Subtype.ext (Prod.ext h.1 h.2))
        have h2 : ¬ (p.val.2 = a ∧ p.val.1 = c) := fun h =>
          not_lt.2 (le_of_lt p.property) (h.1.symm ▸ h.2.symm ▸ hlt)
        simp [h1, h2]
      · simp
    · rw [skewMat_diag_eq_zero a]
      refine Finset.sum_eq_zero fun p _ => ?_
      have h1 : ¬ (p.val.1 = a ∧ p.val.2 = a) := fun h =>
        ne_of_lt p.property (h.1.trans h.2.symm)
      have h2 : ¬ (p.val.2 = a ∧ p.val.1 = a) := fun h =>
        ne_of_lt p.property (h.2.trans h.1.symm)
      simp [h1, h2]
    · rw [Finset.sum_eq_single ⟨(c, a), hgt⟩]
      · have h1 : ¬ (c = a ∧ a = c) := fun h => ne_of_lt hgt h.1
        have hskew : X.val c a = -X.val a c := by
          have := congrFun (congrFun X.property a) c
          simpa [Matrix.transpose_apply] using this
        simp [h1, hskew]
      · intro p _ hp
        have h1 : ¬ (p.val.1 = a ∧ p.val.2 = c) := fun h =>
          not_lt.2 (le_of_lt p.property) (h.1.symm ▸ h.2.symm ▸ hgt)
        have h2 : ¬ (p.val.2 = a ∧ p.val.1 = c) := fun h =>
          hp (Subtype.ext (Prod.ext h.2 h.1))
        simp [h1, h2]
      · simp
  let e : ↥(skewMat (Fin n) K) ≃ₗ[K] (P →₀ K) :=
    { toFun := fun X => Finsupp.equivFunOnFinite.symm fun p => X.val p.val.1 p.val.2
      invFun := fun f => ∑ p : P, f p • v p
      map_add' := fun X Y => by ext p; rfl
      map_smul' := fun c X => by ext p; rfl
      left_inv := fun X => Subtype.ext (by
        change (∑ p : P, (X.val p.val.1 p.val.2) • v p).val = X.val
        simpa [Submodule.coe_sum] using hrv X)
      right_inv := fun f => by
        ext p
        change (∑ q : P, f q • v q).val p.val.1 p.val.2 = f p
        rw [Submodule.coe_sum, Matrix.sum_apply, Finset.sum_eq_single p]
        · have hne : ¬ (p.val.2 = p.val.1 ∧ p.val.1 = p.val.2) := fun h =>
            ne_of_lt p.property h.1.symm
          simp [v, Matrix.single, hne]
        · intro q _ hqp
          have h1 : ¬ (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) := fun h =>
            hqp (Subtype.ext (Prod.ext h.1 h.2))
          have h2 : ¬ (q.val.2 = p.val.1 ∧ q.val.1 = p.val.2) := fun h =>
            not_lt.2 (le_of_lt q.property) (h.1.symm ▸ h.2.symm ▸ p.property)
          simp [v, Matrix.single, h1, h2]
        · simp }
  let bS : Basis P K ↥(skewMat (Fin n) K) := ⟨e⟩
  have hbS_apply : ∀ p : P, bS p = v p := fun p => by
    apply Subtype.ext
    change (∑ q : P, (Finsupp.single p (1 : K) q) • v q).val = (v p).val
    rw [Submodule.coe_sum, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · simp
  have hdiag : LinearMap.toMatrix bS bS (congrSkew (Matrix.diagonal d)) =
      Matrix.diagonal (fun p : P => d p.val.1 * d p.val.2) := by
    ext p q
    rw [LinearMap.toMatrix_apply, hbS_apply]
    change ((Matrix.diagonal d)ᵀ * (v q).val * Matrix.diagonal d) p.val.1 p.val.2 =
      Matrix.diagonal (fun p : P => d p.val.1 * d p.val.2) p q
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hpq : p = q
    · subst hpq
      have hne : ¬ (p.val.2 = p.val.1 ∧ p.val.1 = p.val.2) := fun h =>
        ne_of_lt p.property h.1.symm
      simp [v, Matrix.single, hne]
    · have h1 : ¬ (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) := fun h =>
        hpq (Subtype.ext (Prod.ext h.1.symm h.2.symm))
      have h2 : ¬ (q.val.2 = p.val.1 ∧ q.val.1 = p.val.2) := fun h =>
        not_lt.2 (le_of_lt q.property) (h.1.symm ▸ h.2.symm ▸ p.property)
      simp [v, Matrix.single, h1, h2, hpq]
  rw [← LinearMap.det_toMatrix bS, hdiag, Matrix.det_diagonal, Matrix.det_diagonal,
    prod_lt_mul_fin]

/-- **Determinant of `X ↦ Aᵀ X A` on skew-symmetric `α × α` matrices**: `det(A)^{|α| - 1}`. -/
private theorem det_congrSkew {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α K)
    (hA : A.det ≠ 0) :
    LinearMap.det (congrSkew A) = A.det ^ (Fintype.card α - 1) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => LinearMap.det (congrSkew M) = M.det ^ (Fintype.card α - 1)) A hA
    (fun d _ => ?_) (fun t => ?_) (fun B C _ _ hB hC => ?_)
  · let σ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    let eS : ↥(skewMat α K) ≃ₗ[K] ↥(skewMat (Fin (Fintype.card α)) K) :=
      { toFun := fun X => ⟨X.val.submatrix σ σ, by
          change (X.val.submatrix σ σ)ᵀ = -(X.val.submatrix σ σ)
          rw [Matrix.transpose_submatrix, X.property]; rfl⟩
        invFun := fun Y => ⟨Y.val.submatrix σ.symm σ.symm, by
          change (Y.val.submatrix σ.symm σ.symm)ᵀ = -(Y.val.submatrix σ.symm σ.symm)
          rw [Matrix.transpose_submatrix, Y.property]; rfl⟩
        left_inv := fun X => Subtype.ext (by ext a c; simp)
        right_inv := fun Y => Subtype.ext (by ext a c; simp)
        map_add' := fun X Y => Subtype.ext (by ext a c; rfl)
        map_smul' := fun c X => Subtype.ext (by ext a c; rfl) }
    have hconj : eS.toLinearMap ∘ₗ congrSkew (Matrix.diagonal d) ∘ₗ eS.symm.toLinearMap =
        congrSkew (Matrix.diagonal (d ∘ σ)) := by
      ext Y a c
      change ((Matrix.diagonal d)ᵀ * Y.val.submatrix σ.symm σ.symm * Matrix.diagonal d)
          (σ a) (σ c) = ((Matrix.diagonal (d ∘ σ))ᵀ * Y.val * Matrix.diagonal (d ∘ σ)) a c
      simp [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [← LinearMap.det_conj _ eS, hconj, det_congrSkew_diagonal]
    simp only [Matrix.det_diagonal]
    congr 1
    exact Fintype.prod_equiv σ _ _ fun _ => rfl
  · obtain ⟨i, j, hij, c⟩ := t
    rw [Matrix.TransvectionStruct.toMatrix_mk, Matrix.det_transvection_of_ne i j hij c, one_pow]
    let Eij : Matrix α α K := Matrix.single i j 1
    let Eji : Matrix α α K := Matrix.single j i 1
    let N : ↥(skewMat α K) →ₗ[K] ↥(skewMat α K) :=
      { toFun := fun X => ⟨c • (Eji * X.val + X.val * Eij), by
          change (c • (Eji * X.val + X.val * Eij))ᵀ = -(c • (Eji * X.val + X.val * Eij))
          rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
            Matrix.transpose_mul, X.property]
          have hE1 : Ejiᵀ = Eij := Matrix.transpose_single j i 1
          have hE2 : Eijᵀ = Eji := Matrix.transpose_single i j 1
          rw [hE1, hE2]
          simp [add_comm]⟩
        map_add' := fun X Y => Subtype.ext (by
          simp [Matrix.mul_add, Matrix.add_mul, smul_add]; abel)
        map_smul' := fun r X => Subtype.ext (by
          change c • (Eji * (r • X.val) + (r • X.val) * Eij) =
            r • (c • (Eji * X.val + X.val * Eij))
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]) }
    have hEq : congrSkew (Matrix.transvection i j c) = LinearMap.id + N := by
      ext X a b
      change ((Matrix.transvection i j c)ᵀ * X.val * Matrix.transvection i j c) a b =
        X.val a b + c * ((Eji * X.val) a b + (X.val * Eij) a b)
      have ht : Matrix.transvection i j c = 1 + c • Eij := by
        ext p q; simp [Matrix.transvection, Eij, Matrix.single]
      have htT : (Matrix.transvection i j c)ᵀ = 1 + c • Eji := by
        rw [ht, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
        congr 2; exact Matrix.transpose_single i j 1
      rw [htT, ht]
      have hquad : (Eji * X.val * Eij) a b = 0 := by
        simp only [Matrix.mul_apply, Eji, Eij, Matrix.single, Matrix.of_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hrb : i = r ∧ j = b
        · rcases hrb with ⟨hri, hjb⟩
          subst hri; subst hjb
          rw [Finset.sum_eq_single i]
          · simp [skewMat_diag_eq_zero i]
          · intro s _ hsi; simp [hsi.symm]
          · simp
        · simp [hrb]
      have hexp : (1 + c • Eji) * X.val * (1 + c • Eij) =
          X.val + c • (Eji * X.val + X.val * Eij) + (c * c) • (Eji * X.val * Eij) := by
        simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, smul_smul, add_assoc]
      rw [hexp, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.add_apply, hquad, smul_zero, add_zero, smul_eq_mul]
    have hN2 : N ∘ₗ N = 0 := by
      ext X a b
      change c * ((Eji * (c • (Eji * X.val + X.val * Eij))) a b +
        ((c • (Eji * X.val + X.val * Eij)) * Eij) a b) = 0
      have hEji2 : Eji * Eji = 0 := by
        ext p q
        simp only [Matrix.mul_apply, Eji, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with h1 h2
        · exact (hij (h1.2.trans h2.1.symm)).elim
        all_goals simp
      have hEij2 : Eij * Eij = 0 := by
        ext p q
        simp only [Matrix.mul_apply, Eij, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with h1 h2
        · exact (hij (h2.1.trans h1.2.symm)).elim
        all_goals simp
      have hquad : Eji * X.val * Eij = 0 := by
        ext p q
        simp only [Matrix.mul_apply, Eji, Eij, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hrq : i = r ∧ j = q
        · rcases hrq with ⟨hri, hjq⟩
          subst hri; subst hjq
          rw [Finset.sum_eq_single i]
          · simp [skewMat_diag_eq_zero i]
          · intro s _ hsi; simp [hsi.symm]
          · simp
        · simp [hrq]
      have h1 : Eji * (Eji * X.val + X.val * Eij) = 0 := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hEji2, Matrix.zero_mul, zero_add,
          ← Matrix.mul_assoc, hquad]
      have h2 : (Eji * X.val + X.val * Eij) * Eij = 0 := by
        rw [Matrix.add_mul, hquad, zero_add, Matrix.mul_assoc, hEij2, Matrix.mul_zero]
      rw [Matrix.mul_smul, Matrix.smul_mul, h1, h2, smul_zero]
      simp only [Matrix.zero_apply, add_zero, mul_zero]
    rw [hEq]
    exact det_one_add_of_sq_eq_zero N hN2
  · have hcomp : congrSkew (B * C) = congrSkew C ∘ₗ congrSkew B := by
      ext X a b
      change ((B * C)ᵀ * X.val * (B * C)) a b = (Cᵀ * (Bᵀ * X.val * B) * C) a b
      rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    rw [hcomp, LinearMap.det_comp, hB, hC, Matrix.det_mul, mul_pow, mul_comm]

/-- Determinant of a product of linear maps on a finite dependent product of finite-dimensional
vector spaces. -/
private theorem det_pi_dep {α : Type*} [Fintype α] {M : α → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (f : ∀ i, M i →ₗ[K] M i) :
    LinearMap.det
      ({ toFun := fun x i => f i (x i)
         map_add' := fun x y => funext fun i => map_add (f i) (x i) (y i)
         map_smul' := fun c x => funext fun i => map_smul (f i) c (x i) } :
        (∀ i, M i) →ₗ[K] (∀ i, M i)) = ∏ i, LinearMap.det (f i) := by
  classical
  let b : ∀ i, Basis (Fin (finrank K (M i))) K (M i) := fun i => Module.finBasis K (M i)
  let B := Pi.basis b
  rw [← LinearMap.det_toMatrix B]
  have hM : LinearMap.toMatrix B B
      ({ toFun := fun x i => f i (x i)
         map_add' := fun x y => funext fun i => map_add (f i) (x i) (y i)
         map_smul' := fun c x => funext fun i => map_smul (f i) c (x i) } :
        (∀ i, M i) →ₗ[K] (∀ i, M i)) =
      Matrix.blockDiagonal' (fun i => LinearMap.toMatrix (b i) (b i) (f i)) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal'_apply]
    simp only [B, Pi.basis_apply, Pi.basis_repr, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hij : i = j
    · subst hij
      simp [LinearMap.toMatrix_apply]
    · simp [hij]
  rw [hM, Matrix.det_blockDiagonal']
  simp_rw [LinearMap.det_toMatrix]

/-- Subspace of skew-symmetric `ι × ι` matrices supported on pairs `(i, j)` with
`wt i + wt j < 0`. -/
private def negWtSkewMat (wt : ι → ℤ) : Submodule K (Matrix ι ι K) where
  carrier := {M | Mᵀ = -M ∧ ∀ i j, 0 ≤ wt i + wt j → M i j = 0}
  add_mem' {M N} hM hN :=
    ⟨by rw [Matrix.transpose_add, hM.1, hN.1, neg_add],
     fun i j hij => by rw [Matrix.add_apply, hM.2 i j hij, hN.2 i j hij, add_zero]⟩
  zero_mem' := ⟨by simp, fun _ _ _ => rfl⟩
  smul_mem' c {M} hM :=
    ⟨by rw [Matrix.transpose_smul, hM.1, smul_neg],
     fun i j hij => by rw [Matrix.smul_apply, hM.2 i j hij, smul_zero]⟩

/-- Isomorphism `flagUnipLie Q Fl ≃ₗ negWtSkewMat wt` via `X ↦ (bform Q (b i) (adV Q X (b j)))`. -/
private def flagUnipLieEquivNegWtSkewMat [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) :
    ↥(flagUnipLie Q Fl) ≃ₗ[K] ↥(negWtSkewMat (K := K) wt) := by
  let φ : ↥(flagUnipLie Q Fl) →ₗ[K] ↥(negWtSkewMat (K := K) wt) :=
    { toFun := fun X => ⟨Matrix.of fun i j => bform Q (b i) (adV Q X.val (b j)), by
        refine ⟨?_, ?_⟩
        · ext i j
          simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
          rw [bform_comm, bform_adV X.property.1.1]
        · intro i j hij
          simp only [Matrix.of_apply]
          have hraise : adV Q X.val (b j) ∈ flagWt Fl (wt j + 1) :=
            X.property.2 (wt j) (b j) (hs.mem j)
          rw [← b.sum_repr (adV Q X.val (b j)), map_sum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [map_smul, smul_eq_mul]
          by_cases hr : wt i + wt r = 0
          · rw [hs.repr_eq_zero (wt j + 1) _ hraise r (by omega), zero_mul]
          · rw [hs.orth i r hr, mul_zero]⟩
      map_add' := fun X Y => Subtype.ext (by ext i j; simp)
      map_smul' := fun c X => Subtype.ext (by ext i j; simp) }
  have hinj : Function.Injective φ := by
    intro X Y hXY
    apply Subtype.ext
    have htr : cliffTrace Q (X.val - Y.val) = 0 := by
      rw [sub_eq_add_neg, cliffTrace_add, ← neg_one_smul K Y.val, cliffTrace_smul,
        X.property.1.2, Y.property.1.2, mul_zero, add_zero]
    refine sub_eq_zero.1 (eq_zero_of_adV_eq_zero_of_cliffTrace hQ
      ((gspin Q).sub_mem X.property.1.1 Y.property.1.1) (b.ext fun j => ?_) htr)
    rw [LinearMap.zero_apply, map_sub, LinearMap.sub_apply]
    refine hQ.1 _ fun v => ?_
    rw [bform_comm, ← b.sum_repr v, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub]
    have hEntry := congrFun (congrFun (congrArg Subtype.val hXY) i) j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at hEntry
    rw [hEntry, sub_self, mul_zero]
  have hsurj : Function.Surjective φ := by
    intro M
    let G : Matrix ι ι K := Matrix.of fun i j => bform Q (b i) (b j)
    have hGdet : G.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      apply hv0
      funext j
      have hx : ∑ r, v r • b r = 0 := hQ.1 _ fun w => by
        rw [← b.sum_repr w, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, smul_eq_mul, bform_comm, map_sum]
        have hi := congrFun hv i
        simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.zero_apply] at hi
        have hzero : ∑ r, bform Q (b i) (v r • b r) = 0 := by
          rw [← hi]
          exact Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul, mul_comm]
        rw [hzero, mul_zero]
      have hrep := congrArg (fun z => b.repr z j) hx
      simp only [map_sum, map_smul, map_zero, sum_apply, smul_apply, b.repr_self,
        Finsupp.single_apply, smul_eq_mul, zero_apply] at hrep
      rw [Finset.sum_eq_single j (fun r _ hrj => by rw [ite_eq_right (Ne.symm hrj), mul_zero])
        (by simp), ite_eq_left rfl, mul_one] at hrep
      exact hrep
    let A : Module.End K V := (LinearMap.toMatrix b b).symm (G⁻¹ * M.val)
    have hGA : ∀ i j, bform Q (b i) (A (b j)) = M.val i j := by
      intro i j
      rw [← b.sum_repr (A (b j)), map_sum]
      have hmul : (G * (G⁻¹ * M.val)) i j = M.val i j := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.2 hGdet),
          Matrix.one_mul]
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      congr 1
      have hmat : LinearMap.toMatrix b b A = G⁻¹ * M.val :=
        (LinearMap.toMatrix b b).apply_symm_apply _
      rw [← hmat, LinearMap.toMatrix_apply]
    have hAskew : ∀ u w, bform Q (A u) w = -bform Q u (A w) := by
      intro u w
      rw [← b.sum_repr u, ← b.sum_repr w]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [bform_comm, hGA i j, hGA j i]
      have hskew := congrFun (congrFun M.property.1 j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hskew
      rw [hskew]; ring
    have hAraise : RaisesFil (flagWt Fl) A := by
      intro w v hv
      rw [hs.mem_flagWt_iff] at hv ⊢
      intro r hr
      refine hs.repr_eq_zero_of_bform hQ (fun i hi => ?_) rfl
      rw [← b.sum_repr v, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hj : wt j < w
      · rw [hv j hj, zero_mul]
      · rw [hGA i j, M.property.2 i j (by omega), mul_zero]
    obtain ⟨X, hXg, hXA⟩ := exists_mem_gspin_adV_eq hQ A hAskew
    let c : K := cliffTrace Q X / (finrank K (CliffordAlgebra Q) : K)
    let Y : CliffordAlgebra Q := X - algebraMap K _ c
    have hcmem : algebraMap K (CliffordAlgebra Q) c ∈ gspin Q := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (gspin Q).smul_mem c (one_mem_gspin Q)
    have hYg : Y ∈ gspin Q := (gspin Q).sub_mem hXg hcmem
    have hYA : adV Q Y = A := by rw [map_sub, hXA, adV_algebraMap, sub_zero]
    have hYtr : cliffTrace Q Y = 0 := by
      dsimp only [Y]
      rw [sub_eq_add_neg, cliffTrace_add, ← neg_one_smul K (algebraMap K _ c), cliffTrace_smul,
        cliffTrace_algebraMap]
      have hne : (finrank K (CliffordAlgebra Q) : K) ≠ 0 := cast_finrank_cliffordAlgebra_ne_zero Q
      simp [c, div_mul_cancel₀ _ hne]
    refine ⟨⟨Y, ⟨hYg, hYtr⟩, hYA ▸ hAraise⟩, Subtype.ext (Matrix.ext fun i j => ?_)⟩
    change bform Q (b i) (adV Q Y (b j)) = M.val i j
    rw [hYA, hGA i j]
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

private theorem flagUnipLieEquivNegWtSkewMat_apply [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) (X : ↥(flagUnipLie Q Fl)) (i j : ι) :
    (flagUnipLieEquivNegWtSkewMat hQ hs X).val i j = bform Q (b i) (adV Q X.val (b j)) := rfl

/-- Index type for the off-diagonal weight blocks paired with `-((k : ℤ) + 1)`. -/
private abbrev OffWtIdx (n : ℕ) (k : Fin n) :=
  {c : ℤ // -((k : ℤ) + 1) < c ∧ c < (k : ℤ) + 1}

private instance instFintypeOffWtIdx (n : ℕ) (k : Fin n) : Fintype (OffWtIdx n k) :=
  Fintype.ofEquiv (Finset.Ioo (-((k : ℤ) + 1)) ((k : ℤ) + 1))
    { toFun := fun x => ⟨x.val, Finset.mem_Ioo.1 x.property⟩
      invFun := fun x => ⟨x.val, Finset.mem_Ioo.2 x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Block decomposition of `negWtSkewMat wt` into off-diagonal matrix blocks and diagonal
skew-symmetric blocks. -/
private def negWtSkewMatEquivBlocks [DecidableEq ι] (hs : IsFlagSplitting Fl b wt) :
    ↥(negWtSkewMat (K := K) wt) ≃ₗ[K]
      (∀ k : Fin Fl.len, ∀ c : OffWtIdx Fl.len k,
        Matrix {i : ι // wt i = -((k : ℤ) + 1)} {j : ι // wt j = c.val} K) ×
      (∀ k : Fin Fl.len, ↥(skewMat {i : ι // wt i = -((k : ℤ) + 1)} K)) where
  toFun M :=
    (fun k c => M.val.toBlock (fun i => wt i = -((k : ℤ) + 1)) (fun j => wt j = c.val),
     fun k => ⟨M.val.toBlock (fun i => wt i = -((k : ℤ) + 1))
        (fun j => wt j = -((k : ℤ) + 1)), by
      ext s t
      change M.val t.val s.val = -M.val s.val t.val
      have := congrFun (congrFun M.property.1 s.val) t.val
      simpa [Matrix.transpose_apply] using this⟩)
  invFun p := ⟨Matrix.of fun i j =>
    if hlt : wt i + wt j < 0 then
      if hij : wt i < wt j then
        let k : Fin Fl.len := ⟨(-wt i - 1).toNat, by have := hs.neg_len_le i; omega⟩;
        p.1 k ⟨wt j, by simp only [k]; omega⟩ ⟨i, by simp only [k]; omega⟩ ⟨j, rfl⟩
      else if hji : wt j < wt i then
        let k : Fin Fl.len := ⟨(-wt j - 1).toNat, by have := hs.neg_len_le j; omega⟩;
        -(p.1 k ⟨wt i, by simp only [k]; omega⟩ ⟨j, by simp only [k]; omega⟩ ⟨i, rfl⟩)
      else
        let k : Fin Fl.len := ⟨(-wt i - 1).toNat, by have := hs.neg_len_le i; omega⟩;
        (p.2 k).val ⟨i, by simp only [k]; omega⟩ ⟨j, by simp only [k]; omega⟩
    else 0, by
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      by_cases hlt : wt i + wt j < 0
      · have hlt' : wt j + wt i < 0 := by omega
        rw [dite_eq_left hlt', dite_eq_left hlt]
        rcases lt_trichotomy (wt i) (wt j) with h1 | h2 | h3
        · rw [dite_eq_right (not_lt.2 h1.le), dite_eq_left h1, dite_eq_left h1]
        · rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega)]
          let k : Fin Fl.len := ⟨(-wt i - 1).toNat, by have := hs.neg_len_le i; omega⟩
          have hcongr : ∀ (k₁ k₂ : Fin Fl.len) (_ : k₁ = k₂)
              (h1 : wt j = -((k₁ : ℤ) + 1)) (h2 : wt i = -((k₁ : ℤ) + 1))
              (h3 : wt j = -((k₂ : ℤ) + 1)) (h4 : wt i = -((k₂ : ℤ) + 1)),
              (p.2 k₁).val ⟨j, h1⟩ ⟨i, h2⟩ = (p.2 k₂).val ⟨j, h3⟩ ⟨i, h4⟩ := by
            rintro k₁ _ rfl _ _ _ _; rfl
          rw [hcongr _ k (Fin.ext (by dsimp only [k]; omega)) _ _
            (by dsimp only [k]; omega) (by dsimp only [k]; omega)]
          have hsk := congrFun (congrFun (p.2 k).property ⟨i, by dsimp only [k]; omega⟩)
            ⟨j, by dsimp only [k]; omega⟩
          simpa [Matrix.transpose_apply] using hsk
        · rw [dite_eq_left h3, dite_eq_right (not_lt.2 h3.le), dite_eq_left h3, neg_neg]
      · rw [dite_eq_right (by omega), dite_eq_right hlt, neg_zero]
    · intro i j hij
      simp only [Matrix.of_apply]
      rw [dite_eq_right (by omega)]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    apply Subtype.ext; ext i j
    simp only [Matrix.of_apply]
    by_cases hlt : wt i + wt j < 0
    · rw [dite_eq_left hlt]
      rcases lt_trichotomy (wt i) (wt j) with h1 | h2 | h3
      · rw [dite_eq_left h1]; rfl
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      · rw [dite_eq_right (not_lt.2 h3.le), dite_eq_left h3]
        have hsk := congrFun (congrFun M.property.1 j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
        change -(M.val j i) = M.val i j
        exact hsk.symm
    · rw [dite_eq_right hlt, M.property.2 i j (by omega)]
  right_inv p := by
    refine Prod.ext (funext fun k => funext fun c => Matrix.ext fun s t => ?_)
      (funext fun k => Subtype.ext (Matrix.ext fun s t => ?_))
    · simp only [Matrix.toBlock_apply, Matrix.of_apply]
      have hlt : wt s.val + wt t.val < 0 := by
        rw [s.property, t.property]; have := c.property; omega
      have hij : wt s.val < wt t.val := by
        rw [s.property, t.property]; have := c.property; omega
      rw [dite_eq_left hlt, dite_eq_left hij]
      have hcongr : ∀ (k₁ k₂ : Fin Fl.len) (_ : k₁ = k₂)
          (c₁ : OffWtIdx Fl.len k₁) (c₂ : OffWtIdx Fl.len k₂) (_ : c₁.val = c₂.val)
          (s₁ : {i : ι // wt i = -((k₁ : ℤ) + 1)}) (s₂ : {i : ι // wt i = -((k₂ : ℤ) + 1)})
          (_ : s₁.val = s₂.val)
          (t₁ : {j : ι // wt j = c₁.val}) (t₂ : {j : ι // wt j = c₂.val})
          (_ : t₁.val = t₂.val),
          p.1 k₁ c₁ s₁ t₁ = p.1 k₂ c₂ s₂ t₂ := by
        rintro k₁ _ rfl c₁ c₂ hc s₁ s₂ hs' t₁ t₂ ht'
        have hc' : c₁ = c₂ := Subtype.ext hc
        subst hc'
        have hs'' : s₁ = s₂ := Subtype.ext hs'
        have ht'' : t₁ = t₂ := Subtype.ext ht'
        subst hs''; subst ht''; rfl
      exact hcongr ⟨(-wt s.val - 1).toNat, by have := hs.neg_len_le s.val; omega⟩ k
        (Fin.ext (by have := s.property; dsimp only; omega))
        ⟨wt t.val, by have := s.property; have := t.property; have := c.property; dsimp only; omega⟩
        c t.property
        ⟨s.val, by have := s.property; dsimp only; omega⟩ s rfl
        ⟨t.val, rfl⟩ t rfl
    · simp only [Matrix.toBlock_apply, Matrix.of_apply]
      have hlt : wt s.val + wt t.val < 0 := by rw [s.property, t.property]; omega
      have hne1 : ¬ wt s.val < wt t.val := by rw [s.property, t.property]; omega
      have hne2 : ¬ wt t.val < wt s.val := by rw [s.property, t.property]; omega
      rw [dite_eq_left hlt, dite_eq_right hne1, dite_eq_right hne2]
      have hcongr : ∀ (k₁ k₂ : Fin Fl.len) (_ : k₁ = k₂)
          (s₂ t₂ : {i : ι // wt i = -((k₂ : ℤ) + 1)})
          (hs1 : wt s₂.val = -((k₁ : ℤ) + 1)) (ht1 : wt t₂.val = -((k₁ : ℤ) + 1)),
          (p.2 k₁).val ⟨s₂.val, hs1⟩ ⟨t₂.val, ht1⟩ = (p.2 k₂).val s₂ t₂ := by
        rintro k₁ _ rfl _ _ _ _; rfl
      exact hcongr ⟨(-wt s.val - 1).toNat, by have := hs.neg_len_le s.val; omega⟩ k
        (Fin.ext (by have := s.property; dsimp only; omega)) s t
        (by have := s.property; dsimp only; omega) (by have := t.property; dsimp only; omega)

/-- Conjugating `adFlagUnipEquiv hs m` through `flagUnipLieEquivNegWtSkewMat` gives matrix
congruence by `Minv = toMatrix b b (specP Q m⁻¹)`. -/
private theorem adFlagUnipEquiv_conj_negWtSkewMat [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt)) (X : ↥(flagUnipLie Q Fl)) :
    (flagUnipLieEquivNegWtSkewMat hQ hs (adFlagUnipEquiv hs m X)).val =
      (LinearMap.toMatrix b b (specP Q m.val⁻¹ : V →ₗ[K] V))ᵀ *
        (flagUnipLieEquivNegWtSkewMat hQ hs X).val *
        LinearMap.toMatrix b b (specP Q m.val⁻¹ : V →ₗ[K] V) := by
  set Minv : Matrix ι ι K := LinearMap.toMatrix b b (specP Q m.val⁻¹ : V →ₗ[K] V)
  ext i j
  rw [flagUnipLieEquivNegWtSkewMat_apply]
  have hstep : bform Q (b i) (adV Q (adFlagUnipEquiv hs m X).val (b j)) =
      bform Q (specP Q m.val⁻¹ (b i)) (adV Q X.val (specP Q m.val⁻¹ (b j))) := by
    have hconj : adV Q (adFlagUnipEquiv hs m X).val (b j) =
        specP Q m.val (adV Q X.val (specP Q m.val⁻¹ (b j))) :=
      adV_conj m.val X.property.1.1 (b j)
    have hinv_app : specP Q m.val⁻¹ (specP Q m.val (adV Q X.val (specP Q m.val⁻¹ (b j)))) =
        adV Q X.val (specP Q m.val⁻¹ (b j)) := by
      rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
    rw [hconj, ← bform_specP m.val⁻¹ (b i), hinv_app]
  rw [hstep]
  have hspec : ∀ k, specP Q m.val⁻¹ (b k) = ∑ r, Minv r k • b r := fun k => by
    conv_lhs => rw [← b.sum_repr (specP Q m.val⁻¹ (b k))]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Minv, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
  rw [hspec i, hspec j]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    flagUnipLieEquivNegWtSkewMat_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem sum_card_offWtIdx (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) (k : Fin Fl.len) :
    ∑ c : OffWtIdx Fl.len k, Fintype.card {j : ι // wt j = c.val} =
      Fintype.card {i : ι // wt i = 0} +
        2 * Fintype.card {i : ι // 0 < wt i ∧ wt i < (k : ℤ) + 1} := by
  classical
  set u : ℤ := (k : ℤ) + 1
  have hsum_eq : ∑ c : OffWtIdx Fl.len k, Fintype.card {j : ι // wt j = c.val} =
      Fintype.card {j : ι // -u < wt j ∧ wt j < u} := by
    simp_rw [Fintype.card_subtype]
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨c, hc⟩ => hc ▸ c.property, fun h => ⟨⟨wt j, h⟩, rfl⟩⟩
    · intro a _ b _ hab
      exact Finset.disjoint_filter.2 fun j _ ha hb => hab (Subtype.ext (ha.symm.trans hb))
  rw [hsum_eq]
  have hpart : Fintype.card {j : ι // -u < wt j ∧ wt j < u} =
      Fintype.card {j : ι // wt j = 0} + Fintype.card {j : ι // 0 < wt j ∧ wt j < u} +
        Fintype.card {j : ι // -u < wt j ∧ wt j < 0} := by
    rw [← Fintype.card_sum, ← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨j, hj⟩ =>
          if h0 : wt j = 0 then Sum.inl (Sum.inl ⟨j, h0⟩)
          else if hp : 0 < wt j then Sum.inl (Sum.inr ⟨j, hp, hj.2⟩)
          else Sum.inr ⟨j, hj.1, by omega⟩
        invFun := Sum.elim
          (Sum.elim (fun ⟨j, h0⟩ => ⟨j, by omega, by omega⟩)
            (fun ⟨j, hp⟩ => ⟨j, by omega, hp.2⟩))
          (fun ⟨j, hn⟩ => ⟨j, hn.1, by omega⟩)
        left_inv := fun ⟨j, hj⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro ((⟨j, h0⟩ | ⟨j, hp⟩) | ⟨j, hn⟩)
          · simp [h0]
          · simp [ne_of_gt hp.1, hp.1]
          · simp [ne_of_lt hn.2, not_lt.2 hn.2.le] }
  have hsymm : Fintype.card {j : ι // -u < wt j ∧ wt j < 0} =
      Fintype.card {j : ι // 0 < wt j ∧ wt j < u} := by
    have hpos : Fintype.card {j : ι // 0 < wt j ∧ wt j < u} =
        ∑ w ∈ Finset.Ioo (0 : ℤ) u, Fintype.card {j : ι // wt j = w} := by
      simp_rw [Fintype.card_subtype]
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Ioo]
        exact ⟨fun h => ⟨wt j, h, rfl⟩, fun ⟨_, hw, he⟩ => he ▸ hw⟩
      · intro a _ b _ hab
        exact Finset.disjoint_filter.2 fun j _ ha hb => hab (ha.symm.trans hb)
    have hneg : Fintype.card {j : ι // -u < wt j ∧ wt j < 0} =
        ∑ w ∈ Finset.Ioo (0 : ℤ) u, Fintype.card {j : ι // wt j = -w} := by
      simp_rw [Fintype.card_subtype]
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Ioo]
        exact ⟨fun h => ⟨-wt j, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, hw, he⟩ => by omega⟩
      · intro a _ b _ hab
        exact Finset.disjoint_filter.2 fun j _ ha hb => hab (by omega)
    rw [hneg, hpos]
    exact Finset.sum_congr rfl fun w _ => hs.card_wt_neg hQ w
  rw [hpart, hsymm]; ring

/-- **Explicit formula for `det(Ad(m)|_{𝔲_F})`** on one factor:
`det(Ad(m)|_{𝔲_F}) = ∏_{u=1}^{len} det(m|_{V_u})^{wtModExp wt u}`. -/
theorem det_adFlagUnipEquiv (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    (m : ↥(flagLevi (Q := Q) b wt)) :
    LinearMap.det (adFlagUnipEquiv hs m : ↥(flagUnipLie Q Fl) →ₗ[K] ↥(flagUnipLie Q Fl)) =
      ∏ i : Fin Fl.len,
        ((wtDet (Q := Q) b wt ((i : ℤ) + 1) m : Kˣ) : K) ^ wtModExp wt ((i : ℤ) + 1) := by
  classical
  let e1 := flagUnipLieEquivNegWtSkewMat hQ hs
  let Minv : Matrix ι ι K := LinearMap.toMatrix b b (specP Q m.val⁻¹ : V →ₗ[K] V)
  have hMinv0 : ∀ i j, wt i ≠ wt j → Minv i j = 0 := fun i j h =>
    toMatrix_specP_eq_zero_of_wt_ne ((flagLevi b wt).inv_mem m.property) h
  let f1 : ↥(negWtSkewMat (K := K) wt) →ₗ[K] ↥(negWtSkewMat (K := K) wt) :=
    e1.toLinearMap ∘ₗ (adFlagUnipEquiv hs m : ↥(flagUnipLie Q Fl) →ₗ[K] ↥(flagUnipLie Q Fl)) ∘ₗ
      e1.symm.toLinearMap
  have hf1_eq : ∀ M : ↥(negWtSkewMat (K := K) wt),
      (f1 M).val = Minvᵀ * M.val * Minv := by
    intro M
    obtain ⟨X, rfl⟩ := e1.surjective M
    have he1 : f1 (e1 X) = e1 (adFlagUnipEquiv hs m X) := by simp [f1]
    rw [he1]
    exact adFlagUnipEquiv_conj_negWtSkewMat hQ hs m X
  rw [← LinearMap.det_conj _ e1]
  change LinearMap.det f1 = _
  let eB := negWtSkewMatEquivBlocks (K := K) hs
  let Bw (w : ℤ) : Matrix {i : ι // wt i = w} {j : ι // wt j = w} K :=
    Minv.toBlock (fun i => wt i = w) (fun j => wt j = w)
  have hmul_block : ∀ (M : ↥(negWtSkewMat (K := K) wt)) (w₁ w₂ : ℤ),
      (Minvᵀ * M.val * Minv).toBlock (fun i => wt i = w₁) (fun j => wt j = w₂) =
        (Bw w₁)ᵀ * (M.val.toBlock (fun i => wt i = w₁) (fun j => wt j = w₂)) * (Bw w₂) := by
    intro M w₁ w₂
    ext s t
    simp only [Matrix.toBlock_apply, Matrix.mul_apply, Matrix.transpose_apply, Bw]
    rw [sum_eq_sum_subtype_of_wt wt w₂ _ fun r hr => by
      rw [hMinv0 r t.val (by rw [t.property]; exact hr), mul_zero]]
    refine Finset.sum_congr rfl fun r _ => congrArg (· * Minv r.val t.val) ?_
    exact sum_eq_sum_subtype_of_wt wt w₁ _ fun q hq => by
      rw [hMinv0 q s.val (by rw [s.property]; exact hq), zero_mul]
  let OffSpace := ∀ k : Fin Fl.len, ∀ c : OffWtIdx Fl.len k,
    Matrix {i : ι // wt i = -((k : ℤ) + 1)} {j : ι // wt j = c.val} K
  let DiagSpace := ∀ k : Fin Fl.len, ↥(skewMat {i : ι // wt i = -((k : ℤ) + 1)} K)
  let fOff : OffSpace →ₗ[K] OffSpace :=
    { toFun := fun X k c => (Bw (-((k : ℤ) + 1)))ᵀ * X k c * Bw c.val
      map_add' := fun X Y => funext fun k => funext fun c => by
        change (Bw (-((k : ℤ) + 1)))ᵀ * (X k c + Y k c) * Bw c.val =
          (Bw (-((k : ℤ) + 1)))ᵀ * X k c * Bw c.val + (Bw (-((k : ℤ) + 1)))ᵀ * Y k c * Bw c.val
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => funext fun k => funext fun c => by
        change (Bw (-((k : ℤ) + 1)))ᵀ * (r • X k c) * Bw c.val =
          r • ((Bw (-((k : ℤ) + 1)))ᵀ * X k c * Bw c.val)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  let fDiag : DiagSpace →ₗ[K] DiagSpace :=
    { toFun := fun Y k => congrSkew (Bw (-((k : ℤ) + 1))) (Y k)
      map_add' := fun Y Z => funext fun k => map_add _ (Y k) (Z k)
      map_smul' := fun r Y => funext fun k => map_smul _ r (Y k) }
  have hconjB : eB.toLinearMap ∘ₗ f1 ∘ₗ eB.symm.toLinearMap = LinearMap.prodMap fOff fDiag := by
    refine LinearMap.ext fun p =>
      Prod.ext (funext fun k => funext fun c => Matrix.ext fun s t => ?_)
        (funext fun k => Subtype.ext (Matrix.ext fun s t => ?_))
    · change ((f1 (eB.symm p)).val.toBlock _ _) s t =
        ((Bw (-((k : ℤ) + 1)))ᵀ * p.1 k c * Bw c.val) s t
      rw [hf1_eq, hmul_block]
      have h1 : (eB (eB.symm p)).1 k c = p.1 k c :=
        congrFun (congrFun (congrArg Prod.fst (eB.apply_symm_apply p)) k) c
      exact congrFun (congrFun (congrArg (fun Z => (Bw (-((k : ℤ) + 1)))ᵀ * Z * Bw c.val) h1) s) t
    · change ((f1 (eB.symm p)).val.toBlock _ _) s t =
        ((Bw (-((k : ℤ) + 1)))ᵀ * (p.2 k).val * Bw (-((k : ℤ) + 1))) s t
      rw [hf1_eq, hmul_block]
      have h2 : ((eB (eB.symm p)).2 k).val = (p.2 k).val :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd (eB.apply_symm_apply p)) k)
      exact congrFun (congrFun (congrArg (fun Z =>
        (Bw (-((k : ℤ) + 1)))ᵀ * Z * Bw (-((k : ℤ) + 1))) h2) s) t
  rw [← LinearMap.det_conj f1 eB, hconjB, LinearMap.det_prodMap]
  have hBw_det_mul : ∀ w : ℤ,
      (Bw w).det * ((wtDet (Q := Q) b wt w m : Kˣ) : K) = 1 := by
    intro w
    have h1 : (Bw w).det = LinearMap.det (wtBlock b wt w (specP Q m.val⁻¹ : V →ₗ[K] V)) := by
      rw [det_wtBlock_eq_det_toSquareBlockProp ((flagLevi b wt).inv_mem m.property)]
    rw [h1, wtDet_apply, ← LinearMap.det_comp, wtBlock_comp ((flagLevi b wt).inv_mem m.property w)]
    have hinv : (specP Q m.val⁻¹ : V →ₗ[K] V) ∘ₗ (specP Q m.val : V →ₗ[K] V) = LinearMap.id := by
      ext v
      change specP Q m.val⁻¹ (specP Q m.val v) = v
      rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
    rw [hinv, wtBlock_id, LinearMap.det_id]
  have hBw_det_neg : ∀ w : ℤ, (Bw (-w)).det = ((wtDet (Q := Q) b wt w m : Kˣ) : K) := by
    intro w
    have h1 := hBw_det_mul (-w)
    have h2 : ((wtDet (Q := Q) b wt (-w) m : Kˣ) : K) *
        ((wtDet (Q := Q) b wt w m : Kˣ) : K) = 1 := by
      have hd := det_wtBlock_neg_mul hQ hs m.property w
      rwa [wtBlock_neg_wt] at hd
    have hne : ((wtDet (Q := Q) b wt (-w) m : Kˣ) : K) ≠ 0 := Units.ne_zero _
    rw [mul_comm] at h2
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  have hBw_det_zero : (Bw 0).det = 1 := by
    have h0 := det_wtBlock_zero_eq_one hQ hs ((flagLevi b wt).inv_mem m.property)
    rwa [det_wtBlock_eq_det_toSquareBlockProp ((flagLevi b wt).inv_mem m.property)] at h0
  have hBw_det_pos_mul : ∀ w : ℤ, (Bw w).det * (Bw (-w)).det = 1 := fun w => by
    rw [hBw_det_neg]; exact hBw_det_mul w
  have hfOff_det : LinearMap.det fOff =
      ∏ k : Fin Fl.len, ∏ c : OffWtIdx Fl.len k,
        (Bw (-((k : ℤ) + 1))).det ^ Fintype.card {j : ι // wt j = c.val} *
          (Bw c.val).det ^ Fintype.card {i : ι // wt i = -((k : ℤ) + 1)} := by
    let fOff_k (k : Fin Fl.len) :
        (∀ c : OffWtIdx Fl.len k,
          Matrix {i : ι // wt i = -((k : ℤ) + 1)} {j : ι // wt j = c.val} K) →ₗ[K]
        (∀ c : OffWtIdx Fl.len k,
          Matrix {i : ι // wt i = -((k : ℤ) + 1)} {j : ι // wt j = c.val} K) :=
      { toFun := fun X c => (Bw (-((k : ℤ) + 1)))ᵀ * X c * Bw c.val
        map_add' := fun X Y => funext fun c => by
          simp only [Pi.add_apply]; rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r X => funext fun c => by
          simp only [Pi.smul_apply, RingHom.id_apply]; rw [Matrix.mul_smul, Matrix.smul_mul] }
    have hfOff_eq : fOff =
        { toFun := fun X k => fOff_k k (X k)
          map_add' := fun X Y => funext fun k => map_add (fOff_k k) (X k) (Y k)
          map_smul' := fun r X => funext fun k => map_smul (fOff_k k) r (X k) } := rfl
    rw [hfOff_eq, det_pi_dep fOff_k]
    refine Finset.prod_congr rfl fun k _ => ?_
    let fOff_kc (c : OffWtIdx Fl.len k) :
        Matrix {i : ι // wt i = -((k : ℤ) + 1)} {j : ι // wt j = c.val} K →ₗ[K]
        Matrix {i : ι // wt i = -((k : ℤ) + 1)} {j : ι // wt j = c.val} K :=
      { toFun := fun X => (Bw (-((k : ℤ) + 1)))ᵀ * X * Bw c.val
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r X => by
          change (Bw (-((k : ℤ) + 1)))ᵀ * (r • X) * Bw c.val =
            r • ((Bw (-((k : ℤ) + 1)))ᵀ * X * Bw c.val)
          rw [Matrix.mul_smul, Matrix.smul_mul] }
    have hfOff_k_eq : fOff_k k =
        { toFun := fun X c => fOff_kc c (X c)
          map_add' := fun X Y => funext fun c => map_add (fOff_kc c) (X c) (Y c)
          map_smul' := fun r X => funext fun c => map_smul (fOff_kc c) r (X c) } := rfl
    rw [hfOff_k_eq, det_pi_dep fOff_kc]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [det_mulLeft_mulRight, Matrix.det_transpose]
  have hfDiag_det : LinearMap.det fDiag =
      ∏ k : Fin Fl.len,
        ((wtDet (Q := Q) b wt ((k : ℤ) + 1) m : Kˣ) : K) ^
          (Fintype.card {i : ι // wt i = (k : ℤ) + 1} - 1) := by
    rw [det_pi_dep (fun k : Fin Fl.len => congrSkew (Bw (-((k : ℤ) + 1))))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hne : (Bw (-((k : ℤ) + 1))).det ≠ 0 := by
      rw [hBw_det_neg]; exact Units.ne_zero _
    rw [det_congrSkew _ hne, hBw_det_neg, hs.card_wt_neg hQ ((k : ℤ) + 1)]
  rw [hfOff_det, hfDiag_det, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  set u : ℤ := (k : ℤ) + 1
  set d_u : K := ((wtDet (Q := Q) b wt u m : Kˣ) : K)
  have hBneg : (Bw (-u)).det = d_u := hBw_det_neg u
  have hIoo : ∏ c : OffWtIdx Fl.len k,
      (Bw (-u)).det ^ Fintype.card {j : ι // wt j = c.val} *
        (Bw c.val).det ^ Fintype.card {i : ι // wt i = -u} =
      d_u ^ (Fintype.card {i : ι // wt i = 0} +
        2 * Fintype.card {i : ι // 0 < wt i ∧ wt i < u}) := by
    rw [Finset.prod_mul_distrib]
    have h1 : ∏ c : OffWtIdx Fl.len k, (Bw (-u)).det ^ Fintype.card {j : ι // wt j = c.val} =
        d_u ^ (Fintype.card {i : ι // wt i = 0} +
          2 * Fintype.card {i : ι // 0 < wt i ∧ wt i < u}) := by
      simp_rw [hBneg]
      rw [Finset.prod_pow_eq_pow_sum, sum_card_offWtIdx hQ hs k]
    have h2 : ∏ c : OffWtIdx Fl.len k, (Bw c.val).det ^ Fintype.card {i : ι // wt i = -u} = 1 := by
      rw [Finset.prod_pow]
      suffices hprod : ∏ c : OffWtIdx Fl.len k, (Bw c.val).det = 1 by rw [hprod, one_pow]
      have hset : ∏ c : OffWtIdx Fl.len k, (Bw c.val).det =
          ∏ c ∈ Finset.Ioo (-u) u, (Bw c).det := by
        refine Finset.prod_bij (fun c _ => c.val) (fun c _ => Finset.mem_Ioo.2 c.property)
          (fun a _ b _ h => Subtype.ext h)
          (fun c hc => ⟨⟨c, Finset.mem_Ioo.1 hc⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hset]
      refine (Finset.prod_eq_of_mul_neg (fun a ha => ?_) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
        (fun a => (Bw a).det) (fun a _ _ => hBw_det_pos_mul a)).trans hBw_det_zero
      simp only [Finset.mem_Ioo] at ha ⊢; omega
    rw [h1, h2, mul_one]
  rw [hIoo, ← pow_add]
  congr 1
  unfold wtModExp
  ring

private theorem wtModExp_neg (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (u : ℤ) :
    wtModExp (-wt) u = wtModExp wt u := by
  classical
  unfold wtModExp
  have h0 : Fintype.card {i : ι // (-wt) i = 0} = Fintype.card {i : ι // wt i = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
  have hu : Fintype.card {i : ι // (-wt) i = u} = Fintype.card {i : ι // wt i = u} := by
    have h1 : Fintype.card {i : ι // (-wt) i = u} = Fintype.card {i : ι // wt i = -u} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [neg_eq_iff_eq_neg])
    rw [h1, hs.card_wt_neg hQ u]
  have hmid : Fintype.card {i : ι // 0 < (-wt) i ∧ (-wt) i < u} =
      Fintype.card {i : ι // 0 < wt i ∧ wt i < u} := by
    have hpos : Fintype.card {i : ι // 0 < wt i ∧ wt i < u} =
        ∑ w ∈ Finset.Ioo (0 : ℤ) u, Fintype.card {i : ι // wt i = w} := by
      simp_rw [Fintype.card_subtype]
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ioo]
        exact ⟨fun h => ⟨wt j, h, rfl⟩, fun ⟨_, hw, he⟩ => he ▸ hw⟩
      · intro a _ b _ hab
        exact Finset.disjoint_filter.2 fun j _ ha hb => hab (ha.symm.trans hb)
    have hneg : Fintype.card {i : ι // 0 < (-wt) i ∧ (-wt) i < u} =
        ∑ w ∈ Finset.Ioo (0 : ℤ) u, Fintype.card {i : ι // wt i = -w} := by
      simp_rw [Fintype.card_subtype]
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ioo,
          Pi.neg_apply]
        exact ⟨fun h => ⟨-wt j, h, by omega⟩, fun ⟨_, hw, he⟩ => by omega⟩
      · intro a _ b _ hab
        exact Finset.disjoint_filter.2 fun j _ ha hb => hab (by omega)
    rw [hneg, hpos]
    exact Finset.sum_congr rfl fun w _ => hs.card_wt_neg hQ w
  rw [h0, hu, hmid]

omit [Fintype ι] in
private theorem wtDet_eq_one_of_wt_ne_zero {ι : Type*} [Finite ι] {b : Basis ι K V} {wt : ι → ℤ}
    (g : ↥(flagLevi (Q := Q) b wt))
    (hg : ∀ i, wt i ≠ 0 → specP Q g.val (b i) = b i) {u : ℤ} (hu : u ≠ 0) :
    ((wtDet (Q := Q) b wt u g : Kˣ) : K) = 1 := by
  rw [wtDet_apply]
  have hblock : wtBlock b wt u (specP Q g.val : V →ₗ[K] V) = LinearMap.id := by
    refine b.ext fun i => ?_
    simp only [wtBlock, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    by_cases hi : wt i = u
    · rw [hg i (hi ▸ hu), wtProj_basis, ite_eq_left hi, sub_self, add_zero]
    · have h0 : wtProj b wt u (specP Q g.val (b i)) = 0 := by
        refine b.repr.injective (Finsupp.ext fun j => ?_)
        rw [repr_wtProj, map_zero, zero_apply]
        split_ifs with hj
        · exact mem_flagLevi_iff.1 g.property i j (by omega)
        · rfl
      rw [h0, wtProj_basis, ite_eq_right hi, sub_zero, zero_add]
  rw [hblock, LinearMap.det_id]

end Algebra

/-! ## 2. Unimodularity of `flagLevi` on one factor -/

section FactorUnimodular

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [Invertible (2 : F)]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}

/-- A basis of the weight-`w` space `wtSpan b wt w` formed by the basis vectors of weight `w`. -/
private def wtSpanBasis (b : Basis ι F V) (wt : ι → ℤ) (w : ℤ) :
    Basis {i : ι // wt i = w} F ↥(wtSpan b wt w) :=
  (Basis.span (b.linearIndependent.comp (Subtype.val : {i : ι // wt i = w} → ι)
    Subtype.val_injective)).map (LinearEquiv.ofEq _ _ (by
      unfold wtSpan; congr 1; ext v; simp))

private theorem wtSpanBasis_apply {ι : Type*} (b : Basis ι F V) (wt : ι → ℤ) (w : ℤ)
    (i : {i : ι // wt i = w}) :
    ((wtSpanBasis b wt w i : ↥(wtSpan b wt w)) : V) = b i.val := by
  simp [wtSpanBasis, Basis.span_apply]

private theorem wtSpanBasis_repr_apply {ι : Type*} [Finite ι] (b : Basis ι F V) (wt : ι → ℤ)
    (w : ℤ) (v : ↥(wtSpan b wt w)) (i : {i : ι // wt i = w}) :
    (wtSpanBasis b wt w).repr v i = b.repr v.val i.val := by
  classical
  have := Fintype.ofFinite ι
  have hsum : v.val = ∑ j : {j : ι // wt j = w}, (wtSpanBasis b wt w).repr v j • b j.val := by
    have hv := ((wtSpanBasis b wt w).sum_repr v).symm
    have hval := congrArg Subtype.val hv
    simpa only [Submodule.coe_sum, SetLike.val_smul, wtSpanBasis_apply] using hval
  conv_rhs => rw [hsum]
  rw [map_sum, sum_apply, Finset.sum_eq_single i]
  · simp [b.repr_self]
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    simp [b.repr_self, hne]
  · simp

private theorem specP_mapsTo_wtSpan {ι : Type*} [Finite ι] {b : Basis ι F V} {wt : ι → ℤ}
    {g : GSpin Q} (hg : g ∈ flagLevi (Q := Q) b wt) {w : ℤ}
    {v : V} (hv : v ∈ wtSpan b wt w) : specP Q g v ∈ wtSpan b wt w := by
  have := Fintype.ofFinite ι
  rw [← isHomog_iff_mem_wtSpan] at hv ⊢
  intro i hi
  rw [← b.sum_repr v, map_sum, map_sum, sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, map_smul, smul_apply, smul_eq_mul]
  by_cases hj : wt j = w
  · rw [mem_flagLevi_iff.1 hg j i (by omega), mul_zero]
  · rw [hv j hj, zero_mul]

private theorem isClosed_SOu {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [TopologicalSpace (Module.End F U)] [IsModuleTopology F (Module.End F U)]
    (Q₀ : QuadraticForm F U) :
    IsClosed (LuoDatum.SOu Q₀ : Set (Module.End F U)ˣ) := by
  classical
  let : TopologicalSpace U := moduleTopology F U
  have : IsModuleTopology F U := ⟨rfl⟩
  have : ContinuousAdd U := IsModuleTopology.toContinuousAdd F U
  let b₀ := Module.finBasis F U
  have : T2Space U :=
    b₀.equivFun.toContinuousLinearEquivOfIsModuleTopology.toHomeomorph.isEmbedding.t2Space
  have hQcont : Continuous (Q₀ : U → F) := by
    have hrepr : (Q₀ : U → F) =
        fun v => ∑ i, ∑ j, b₀.repr v i * b₀.repr v j * bform Q₀ (b₀ i) (b₀ j) := by
      funext v
      rw [← QuadraticMap.associated_eq_self_apply F Q₀]
      conv_lhs => rw [← b₀.sum_repr v]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : (QuadraticMap.associatedHom F Q₀) (b₀ j) (b₀ i) = bform Q₀ (b₀ i) (b₀ j) :=
        bform_comm Q₀ (b₀ j) (b₀ i)
      rw [hc]; ring
    rw [hrepr]
    have hi : ∀ i, Continuous fun v : U => b₀.repr v i := fun i =>
      IsModuleTopology.continuous_of_linearMap (b₀.coord i)
    fun_prop
  have heval : ∀ v : U, Continuous fun u : (Module.End F U)ˣ => (u : Module.End F U) v := fun v =>
    (IsModuleTopology.continuous_of_linearMap
      ({ toFun := fun f : Module.End F U => f v
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Module.End F U →ₗ[F] U)).comp Units.continuous_val
  have hdet : Continuous fun u : (Module.End F U)ˣ => LinearMap.det (u : Module.End F U) := by
    simp_rw [← LinearMap.det_toMatrix b₀]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hEntry : (fun u : (Module.End F U)ˣ =>
        LinearMap.toMatrix b₀ b₀ (u : Module.End F U) i j) =
        fun u : (Module.End F U)ˣ => b₀.coord i ((u : Module.End F U) (b₀ j)) := funext fun u => by
      rw [LinearMap.toMatrix_apply, Basis.coord_apply]
    rw [hEntry]
    exact (IsModuleTopology.continuous_of_linearMap (b₀.coord i)).comp (heval (b₀ j))
  have hset : (LuoDatum.SOu Q₀ : Set (Module.End F U)ˣ) =
      (⋂ v : U, {u : (Module.End F U)ˣ | Q₀ ((u : Module.End F U) v) = Q₀ v}) ∩
      {u : (Module.End F U)ˣ | LinearMap.det (u : Module.End F U) = 1} := by
    ext u
    simp only [SetLike.mem_coe, LuoDatum.SOu, Subgroup.mem_comap, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rfl
  rw [hset]
  exact (isClosed_iInter fun v => isClosed_eq (hQcont.comp (heval v)) continuous_const).inter
    (isClosed_eq hdet continuous_const)

private def flagLeviBlockMat [DecidableEq ι] (b : Basis ι F V) (wt : ι → ℤ) (w : ℤ) :
    ↥(flagLevi (Q := Q) b wt) →* Matrix {i : ι // wt i = w} {i : ι // wt i = w} F where
  toFun g :=
    (LinearMap.toMatrix b b (specP Q g.val : V →ₗ[F] V)).toBlock
      (fun i => wt i = w) (fun i => wt i = w)
  map_one' := by
    ext s t
    rw [Subgroup.coe_one, map_one]
    change LinearMap.toMatrix b b (LinearMap.id : V →ₗ[F] V) s.val t.val =
      (1 : Matrix {i : ι // wt i = w} {i : ι // wt i = w} F) s t
    rw [LinearMap.toMatrix_id]
    simp [Matrix.one_apply, Subtype.ext_iff]
  map_mul' g₁ g₂ := by
    ext s t
    have hcomp : (specP Q (g₁ * g₂).val : V →ₗ[F] V) =
        (specP Q g₁.val : V →ₗ[F] V) ∘ₗ (specP Q g₂.val : V →ₗ[F] V) := by
      rw [Subgroup.coe_mul, map_mul]; rfl
    change LinearMap.toMatrix b b (specP Q (g₁ * g₂).val : V →ₗ[F] V) s.val t.val =
      ∑ r : {i : ι // wt i = w},
        LinearMap.toMatrix b b (specP Q g₁.val : V →ₗ[F] V) s.val r.val *
          LinearMap.toMatrix b b (specP Q g₂.val : V →ₗ[F] V) r.val t.val
    rw [hcomp, LinearMap.toMatrix_comp b b b, Matrix.mul_apply]
    exact sum_eq_sum_subtype_of_wt wt w
      (fun r => LinearMap.toMatrix b b (specP Q g₁.val : V →ₗ[F] V) s.val r *
        LinearMap.toMatrix b b (specP Q g₂.val : V →ₗ[F] V) r t.val)
      (fun r hr => by
        rw [toMatrix_specP_eq_zero_of_wt_ne g₂.property (by rw [t.property]; exact hr), mul_zero])

private def flagLeviRes0 (b : Basis ι F V) (wt : ι → ℤ) :
    ↥(flagLevi (Q := Q) b wt) →* Module.End F ↥(wtSpan b wt 0) where
  toFun g := (specP Q g.val : V →ₗ[F] V).restrict
    (fun _ hv => specP_mapsTo_wtSpan g.property hv)
  map_one' := by ext ⟨v, hv⟩; simp
  map_mul' g₁ g₂ := by ext ⟨v, hv⟩; simp

private def flagLeviHom [DecidableEq ι] (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) :
    ↥(flagLevi (Q := Q) b wt) →*
      (∀ k : Fin Fl.len, GL {i : ι // wt i = (k : ℤ) + 1} F) ×
        ↥(LuoDatum.SOu (Q.comp (wtSpan b wt 0).subtype)) :=
  (MonoidHom.pi fun k : Fin Fl.len =>
      MonoidHom.toHomUnits (flagLeviBlockMat (Q := Q) b wt ((k : ℤ) + 1))).prod
    ((MonoidHom.toHomUnits (flagLeviRes0 (Q := Q) b wt)).codRestrict _ fun g => by
      refine ⟨fun v => specP_isometry g.val v.val, ?_⟩
      change LinearMap.det (flagLeviRes0 (Q := Q) b wt g) = 1
      let b₀ := wtSpanBasis b wt 0
      rw [← LinearMap.det_toMatrix b₀]
      have hmat : LinearMap.toMatrix b₀ b₀ (flagLeviRes0 (Q := Q) b wt g) =
          flagLeviBlockMat (Q := Q) b wt 0 g := by
        ext s t
        rw [LinearMap.toMatrix_apply, wtSpanBasis_repr_apply]
        change b.repr (specP Q g.val (b₀ t).val) s.val =
          LinearMap.toMatrix b b (specP Q g.val : V →ₗ[F] V) s.val t.val
        rw [wtSpanBasis_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
      rw [hmat]
      have hd := det_wtBlock_zero_eq_one hQ hs g.property
      rwa [det_wtBlock_eq_det_toSquareBlockProp g.property] at hd)

private theorem continuous_flagLeviHom [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt)
    [TopologicalSpace (Module.End F ↥(wtSpan b wt 0))]
    [IsModuleTopology F (Module.End F ↥(wtSpan b wt 0))] :
    Continuous (flagLeviHom hQ hs) := by
  let : TopologicalSpace V := moduleTopology F V
  have : IsModuleTopology F V := ⟨rfl⟩
  let U₀ := ↥(wtSpan b wt 0)
  let : TopologicalSpace U₀ := moduleTopology F U₀
  have : IsModuleTopology F U₀ := ⟨rfl⟩
  have : IsTopologicalGroup (GSpin Q) := subgroup_isTopologicalGroup F (CliffordAlgebra Q) (GSpin Q)
  have : IsTopologicalGroup ↥(flagLevi (Q := Q) b wt) := inferInstance
  let b₀ := wtSpanBasis b wt 0
  have hcont_block : ∀ k : Fin Fl.len,
      Continuous (MonoidHom.toHomUnits (flagLeviBlockMat (Q := Q) b wt ((k : ℤ) + 1))) := by
    intro k
    have hmat : Continuous (flagLeviBlockMat (Q := Q) b wt ((k : ℤ) + 1)) :=
      continuous_pi fun s => continuous_pi fun t => by
        have hEntry : (fun g : ↥(flagLevi (Q := Q) b wt) =>
            flagLeviBlockMat (Q := Q) b wt ((k : ℤ) + 1) g s t) =
            fun g => b.coord s.val (specP Q g.val (b t.val)) := funext fun g => by
          change LinearMap.toMatrix b b (specP Q g.val : V →ₗ[F] V) s.val t.val = _
          rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, Basis.coord_apply]
        rw [hEntry]
        exact (IsModuleTopology.continuous_of_linearMap (b.coord s.val)).comp
          (continuous_specP_apply (Q := Q) (x := fun g : ↥(flagLevi (Q := Q) b wt) => g.val)
            continuous_subtypeVal (b t.val))
    rw [Units.continuous_iff]
    refine ⟨hmat, ?_⟩
    have hinv : (fun g : ↥(flagLevi (Q := Q) b wt) =>
        ((MonoidHom.toHomUnits (flagLeviBlockMat (Q := Q) b wt ((k : ℤ) + 1)) g)⁻¹ : GL _ F).val) =
        fun g => flagLeviBlockMat (Q := Q) b wt ((k : ℤ) + 1) g⁻¹ := funext fun g => by
      rw [← map_inv]; rfl
    rw [hinv]
    exact hmat.comp continuous_inv
  have hcont_res0 : Continuous fun g : ↥(flagLevi (Q := Q) b wt) => (flagLeviHom hQ hs g).2 := by
    refine Continuous.subtype_mk ?_ _
    have hEnd : Continuous (flagLeviRes0 (Q := Q) b wt) := by
      let eMat := (LinearMap.toMatrix b₀ b₀).toContinuousLinearEquivOfIsModuleTopology
      have hmat : Continuous fun g : ↥(flagLevi (Q := Q) b wt) =>
          eMat (flagLeviRes0 (Q := Q) b wt g) :=
        continuous_pi fun s => continuous_pi fun t => by
          have hf : (fun g : ↥(flagLevi (Q := Q) b wt) =>
              eMat (flagLeviRes0 (Q := Q) b wt g) s t) =
              fun g => b.coord s.val (specP Q g.val (b t.val)) := funext fun g => by
            dsimp only [eMat]
            rw [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology, LinearMap.toMatrix_apply,
              wtSpanBasis_repr_apply]
            change b.repr (specP Q g.val (b₀ t).val) s.val = _
            rw [wtSpanBasis_apply, Basis.coord_apply]
          rw [hf]
          exact (IsModuleTopology.continuous_of_linearMap (b.coord s.val)).comp
            (continuous_specP_apply (Q := Q) (x := fun g : ↥(flagLevi (Q := Q) b wt) => g.val)
              continuous_subtypeVal (b t.val))
      have heq : (flagLeviRes0 (Q := Q) b wt : ↥(flagLevi (Q := Q) b wt) → Module.End F U₀) =
          fun g => eMat.symm (eMat (flagLeviRes0 (Q := Q) b wt g)) :=
        funext fun g => (eMat.symm_apply_apply _).symm
      rw [heq]
      exact eMat.symm.continuous.comp hmat
    rw [Units.continuous_iff]
    refine ⟨hEnd, ?_⟩
    have hinv : (fun g => (((MonoidHom.toHomUnits (flagLeviRes0 (Q := Q) b wt) g)⁻¹ :
        (Module.End F U₀)ˣ) : Module.End F U₀)) =
        fun g => flagLeviRes0 (Q := Q) b wt g⁻¹ := funext fun g => by
      rw [← map_inv]; rfl
    rw [hinv]
    exact hEnd.comp continuous_inv
  exact (continuous_pi hcont_block).prodMk hcont_res0

/-- Given invertible blocks `A k` on the positive weight spaces of a flag splitting, produces the
dual blocks `C k` on the negative weight spaces preserving the bilinear pairing `B_k` with
`det (C k) * det (A k) = 1`. -/
private theorem exists_dual_wtBlock [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt)
    (A : ∀ k : Fin Fl.len, GL {i : ι // wt i = (k : ℤ) + 1} F) (k : Fin Fl.len) :
    ∃ C : Matrix {i : ι // wt i = -((k : ℤ) + 1)} {i : ι // wt i = -((k : ℤ) + 1)} F,
      ((A k).valᵀ * Matrix.of fun (s : {i : ι // wt i = (k : ℤ) + 1})
          (t : {i : ι // wt i = -((k : ℤ) + 1)}) => bform Q (b s.val) (b t.val)) * C =
        (Matrix.of fun (s : {i : ι // wt i = (k : ℤ) + 1})
          (t : {i : ι // wt i = -((k : ℤ) + 1)}) => bform Q (b s.val) (b t.val)) ∧
      C.det * (A k).val.det = 1 := by
  let e_k : {i : ι // wt i = -((k : ℤ) + 1)} ≃ {i : ι // wt i = (k : ℤ) + 1} :=
    Fintype.equivOfCardEq (hs.card_wt_neg hQ ((k : ℤ) + 1))
  let B_k : Matrix {i : ι // wt i = (k : ℤ) + 1} {i : ι // wt i = -((k : ℤ) + 1)} F :=
    Matrix.of fun s t => bform Q (b s.val) (b t.val)
  let B'_k : Matrix {i : ι // wt i = (k : ℤ) + 1} {i : ι // wt i = (k : ℤ) + 1} F :=
    B_k.submatrix id e_k.symm
  have hB'_det : B'_k.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set y : V := ∑ s, v s • b (e_k.symm s).val
    have hy : ∀ r, wt r = -(-((k : ℤ) + 1)) → bform Q (b r) y = 0 := by
      intro r hr
      rw [neg_neg] at hr
      have h1 := congrFun hv ⟨r, hr⟩
      simp only [Matrix.mulVec, dotProduct, B'_k, B_k, Matrix.submatrix_apply, Matrix.of_apply,
        id, Pi.zero_apply] at h1
      simp only [y, map_sum, map_smul, smul_eq_mul]
      rw [← h1]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    apply hv0
    funext s
    have h2 := hs.repr_eq_zero_of_bform hQ hy (e_k.symm s).property
    have hinj : ∀ s', (e_k.symm s').val = (e_k.symm s).val → s' = s :=
      fun s' h => e_k.symm.injective (Subtype.ext h)
    simp only [y, map_sum, map_smul, b.repr_self, sum_apply,
      smul_apply, Finsupp.single_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single s
      (fun s' _ hs' => by rw [ite_eq_right (fun h => hs' (hinj s' h.symm)), mul_zero])
      (by simp), ite_eq_left rfl, mul_one] at h2
    exact h2
  let C' : Matrix {i : ι // wt i = (k : ℤ) + 1} {i : ι // wt i = (k : ℤ) + 1} F :=
    B'_k⁻¹ * ((A k)⁻¹.val)ᵀ * B'_k
  let C : Matrix {i : ι // wt i = -((k : ℤ) + 1)} {i : ι // wt i = -((k : ℤ) + 1)} F :=
    C'.submatrix e_k e_k
  refine ⟨C, ?_, ?_⟩
  · have hmul' : ((A k).valᵀ * B'_k) * C' = B'_k := by
      have hAinv : (A k).valᵀ * ((A k)⁻¹.val)ᵀ = 1 := by
        rw [← Matrix.transpose_mul]
        change ((A k)⁻¹ * (A k)).valᵀ = 1
        rw [inv_mul_cancel, Units.val_one, Matrix.transpose_one]
      calc ((A k).valᵀ * B'_k) * (B'_k⁻¹ * ((A k)⁻¹.val)ᵀ * B'_k)
          = (A k).valᵀ * (B'_k * B'_k⁻¹) *
              ((A k)⁻¹.val)ᵀ * B'_k := by simp [Matrix.mul_assoc]
        _ = ((A k).valᵀ * ((A k)⁻¹.val)ᵀ) * B'_k := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB'_det),
                Matrix.mul_one, Matrix.mul_assoc]
        _ = B'_k := by rw [hAinv, Matrix.one_mul]
    ext s t
    have hEntry := congrFun (congrFun hmul' s) (e_k t)
    have h1 : B'_k * C' = (B_k * C).submatrix id e_k.symm := by
      ext p q
      simp only [Matrix.mul_apply, B'_k, C, Matrix.submatrix_apply, id]
      exact Fintype.sum_equiv e_k.symm _ _ fun r => by simp
    have h2 : ((A k).valᵀ * B'_k) * C' = (((A k).valᵀ * B_k) * C).submatrix id e_k.symm := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_assoc]; rfl
    rw [h2] at hEntry
    simpa [B'_k, B_k, Matrix.submatrix_apply] using hEntry
  · have hdetC : C.det = C'.det := Matrix.det_submatrix_equiv_self e_k C'
    rw [hdetC]
    simp only [C', Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv']
    have hAdet : ((A k)⁻¹.val).det * (A k).val.det = 1 := by
      rw [← Matrix.det_mul]
      change ((A k)⁻¹ * (A k)).val.det = 1
      rw [inv_mul_cancel, Units.val_one, Matrix.det_one]
    calc B'_k.det⁻¹ * ((A k)⁻¹.val).det * B'_k.det * (A k).val.det
        = (B'_k.det⁻¹ * B'_k.det) * (((A k)⁻¹.val).det * (A k).val.det) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hB'_det, hAdet, mul_one]

/-- A weight-preserving linear endomorphism whose opposite-weight blocks have product determinant
`1` and whose weight-`0` block has determinant `1` has total determinant `1`. -/
private theorem det_eq_one_of_wtBlock_pair [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) (T : V →ₗ[F] V)
    (hT_mem : ∀ j, T (b j) ∈ wtSpan b wt (wt j))
    (h0det : ((LinearMap.toMatrix b b T).toBlock (fun i => wt i = 0) (fun i => wt i = 0)).det = 1)
    (hpair : ∀ k : Fin Fl.len,
      ((LinearMap.toMatrix b b T).toBlock (fun i => wt i = -((k : ℤ) + 1))
        (fun i => wt i = -((k : ℤ) + 1))).det *
      ((LinearMap.toMatrix b b T).toBlock (fun i => wt i = (k : ℤ) + 1)
        (fun i => wt i = (k : ℤ) + 1)).det = 1) :
    LinearMap.det T = 1 := by
  rw [det_eq_prod_toSquareBlock hT_mem]
  have hdet_eq : ∀ w : ℤ,
      ((LinearMap.toMatrix b b T).toSquareBlock wt w).det =
        ((LinearMap.toMatrix b b T).toBlock (fun i => wt i = w) (fun i => wt i = w)).det :=
    fun _ => rfl
  have hdet_congr : ∀ {w₁ w₂ : ℤ}, w₁ = w₂ →
      ((LinearMap.toMatrix b b T).toBlock (fun i => wt i = w₁) (fun i => wt i = w₁)).det =
      ((LinearMap.toMatrix b b T).toBlock (fun i => wt i = w₂) (fun i => wt i = w₂)).det := by
    rintro _ _ rfl; rfl
  have himg : ∀ a ∈ Finset.univ.image wt, -a ∈ Finset.univ.image wt := by
    intro a ha
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ha
    have hc := hs.card_wt_neg hQ a
    have : 0 < Fintype.card {i // wt i = -a} := by
      rw [hc]; exact Fintype.card_pos_iff.2 ⟨⟨j, hj⟩⟩
    obtain ⟨⟨r, hr⟩⟩ := Fintype.card_pos_iff.1 this
    exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩
  have hpair_det : ∀ a ∈ Finset.univ.image wt, a ≠ 0 →
      ((LinearMap.toMatrix b b T).toSquareBlock wt a).det *
        ((LinearMap.toMatrix b b T).toSquareBlock wt (-a)).det = 1 := by
    intro a ha ha0
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    rw [hdet_eq, hdet_eq]
    rcases lt_trichotomy (wt j) 0 with hlt | heq | hgt
    · let k : Fin Fl.len := ⟨(-wt j - 1).toNat, by have := hs.neg_len_le j; omega⟩
      rw [hdet_congr (show wt j = -((k : ℤ) + 1) by simp only [k]; omega),
        hdet_congr (show -wt j = (k : ℤ) + 1 by simp only [k]; omega)]
      exact hpair k
    · exact (ha0 heq).elim
    · let k : Fin Fl.len := ⟨(wt j - 1).toNat, by have := hs.wt_le j; omega⟩
      rw [hdet_congr (show wt j = (k : ℤ) + 1 by simp only [k]; omega),
        hdet_congr (show -wt j = -((k : ℤ) + 1) by simp only [k]; omega), mul_comm]
      exact hpair k
  have h0det' : ((LinearMap.toMatrix b b T).toSquareBlock wt 0).det = 1 := h0det
  by_cases h0 : 0 ∈ Finset.univ.image wt
  · rw [Finset.prod_eq_of_mul_neg himg h0 _ hpair_det, h0det']
  · have hins : ∏ a ∈ insert (0 : ℤ) (Finset.univ.image wt),
        ((LinearMap.toMatrix b b T).toSquareBlock wt a).det = 1 := by
      rw [Finset.prod_eq_of_mul_neg
        (fun a ha => by
          rcases Finset.mem_insert.1 ha with rfl | ha'
          · simp
          · exact Finset.mem_insert_of_mem (himg a ha'))
        (Finset.mem_insert_self 0 _) _
        (fun a ha ha0 => hpair_det a ((Finset.mem_insert.1 ha).resolve_left ha0) ha0), h0det']
    rw [Finset.prod_insert h0, h0det', one_mul] at hins
    exact hins

private theorem surjective_flagLeviHom [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) :
    Function.Surjective (flagLeviHom hQ hs) := by
  rintro ⟨A, g₀⟩
  let U₀ := ↥(wtSpan b wt 0)
  let Q₀ : QuadraticForm F U₀ := Q.comp (wtSpan b wt 0).subtype
  let b₀ := wtSpanBasis b wt 0
  choose C_k hBC hC_det using fun k => exists_dual_wtBlock hQ hs A k
  let Tfun : ι → V := fun j =>
    if hpos : 1 ≤ wt j then
      let k : Fin Fl.len := ⟨(wt j - 1).toNat, by have := hs.wt_le j; omega⟩
      ∑ s : {i : ι // wt i = (k : ℤ) + 1},
        (A k).val s ⟨j, by simp only [k]; omega⟩ • b s.val
    else if h0 : wt j = 0 then
      ((g₀.val : Module.End F U₀) ⟨b j, h0 ▸ basis_mem_wtSpan j⟩).val
    else
      let k : Fin Fl.len := ⟨(-wt j - 1).toNat, by have := hs.neg_len_le j; omega⟩
      ∑ t : {i : ι // wt i = -((k : ℤ) + 1)},
        C_k k t ⟨j, by simp only [k]; omega⟩ • b t.val
  let T : V →ₗ[F] V := b.constr F Tfun
  have hT_mem : ∀ j, T (b j) ∈ wtSpan b wt (wt j) := by
    intro j
    rw [Basis.constr_basis]
    dsimp only [Tfun]
    split_ifs with hpos h0
    · refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      have hs' : wt s.val = wt j := by rw [s.property]; omega
      simpa [hs'] using basis_mem_wtSpan (b := b) (wt := wt) s.val
    · simp [h0]
    · refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      have ht' : wt t.val = wt j := by rw [t.property]; omega
      simpa [ht'] using basis_mem_wtSpan (b := b) (wt := wt) t.val
  have hTpos : ∀ (k : Fin Fl.len) (r : {i : ι // wt i = (k : ℤ) + 1}),
      T (b r.val) = ∑ s : {i : ι // wt i = (k : ℤ) + 1}, (A k).val s r • b s.val := by
    intro k r
    rw [Basis.constr_basis]
    dsimp only [Tfun]
    rw [dite_eq_left (by rw [r.property]; omega)]
    have hcongr : ∀ (k₁ k₂ : Fin Fl.len) (_ : k₁ = k₂)
        (h1 : wt r.val = (k₁ : ℤ) + 1) (h2 : wt r.val = (k₂ : ℤ) + 1),
        ∑ s : {i : ι // wt i = (k₁ : ℤ) + 1}, (A k₁).val s ⟨r.val, h1⟩ • b s.val =
        ∑ s : {i : ι // wt i = (k₂ : ℤ) + 1}, (A k₂).val s ⟨r.val, h2⟩ • b s.val := by
      rintro k₁ _ rfl h1 h2; rfl
    simpa using hcongr ⟨(wt r.val - 1).toNat, by have := hs.wt_le r.val; omega⟩ k
      (Fin.ext (by have := r.property; dsimp only; omega))
      (show wt r.val = ((wt r.val - 1).toNat : ℤ) + 1 by have := r.property; omega) r.property
  have hTneg : ∀ (k : Fin Fl.len) (r : {i : ι // wt i = -((k : ℤ) + 1)}),
      T (b r.val) = ∑ t : {i : ι // wt i = -((k : ℤ) + 1)}, C_k k t r • b t.val := by
    intro k r
    rw [Basis.constr_basis]
    dsimp only [Tfun]
    rw [dite_eq_right (by rw [r.property]; omega), dite_eq_right (by rw [r.property]; omega)]
    have hcongr : ∀ (k₁ k₂ : Fin Fl.len) (_ : k₁ = k₂)
        (h1 : wt r.val = -((k₁ : ℤ) + 1)) (h2 : wt r.val = -((k₂ : ℤ) + 1)),
        ∑ t : {i : ι // wt i = -((k₁ : ℤ) + 1)}, C_k k₁ t ⟨r.val, h1⟩ • b t.val =
        ∑ t : {i : ι // wt i = -((k₂ : ℤ) + 1)}, C_k k₂ t ⟨r.val, h2⟩ • b t.val := by
      rintro k₁ _ rfl h1 h2; rfl
    simpa using hcongr ⟨(-wt r.val - 1).toNat, by have := hs.neg_len_le r.val; omega⟩ k
      (Fin.ext (by have := r.property; dsimp only; omega))
      (show wt r.val = -(((-wt r.val - 1).toNat : ℤ) + 1) by have := r.property; omega)
      r.property
  have hTzero : ∀ (r : {i : ι // wt i = 0}),
      T (b r.val) = ((g₀.val : Module.End F U₀) (b₀ r)).val := by
    intro r
    rw [Basis.constr_basis]
    dsimp only [Tfun]
    rw [dite_eq_right (by rw [r.property]; omega), dite_eq_left r.property]
    congr 2
    exact Subtype.ext (wtSpanBasis_apply b wt 0 r).symm
  have hTbform : ∀ i j, bform Q (T (b i)) (T (b j)) = bform Q (b i) (b j) := by
    intro i j
    by_cases hij : wt i + wt j ≠ 0
    · rw [bform_eq_zero_of_mem_wtSpan hs.orth (hT_mem i) (hT_mem j) hij, hs.orth i j hij]
    · push Not at hij
      have hpair : ∀ (k : Fin Fl.len) (r : {i : ι // wt i = (k : ℤ) + 1})
          (q : {i : ι // wt i = -((k : ℤ) + 1)}),
          bform Q (T (b r.val)) (T (b q.val)) = bform Q (b r.val) (b q.val) := by
        intro k r q
        rw [hTpos k r, hTneg k q]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hEntry := congrFun (congrFun (hBC k) r) q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Finset.sum_mul] at hEntry
        rw [← hEntry]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        ring
      rcases lt_trichotomy (wt i) 0 with hlt | heq | hgt
      · let k : Fin Fl.len := ⟨(-wt i - 1).toNat, by have := hs.neg_len_le i; omega⟩
        have hi : wt i = -((k : ℤ) + 1) := by simp only [k]; omega
        have hj : wt j = (k : ℤ) + 1 := by omega
        rw [bform_comm, hpair k ⟨j, hj⟩ ⟨i, hi⟩, bform_comm]
      · have hj : wt j = 0 := by omega
        rw [hTzero ⟨i, heq⟩, hTzero ⟨j, hj⟩]
        have hg0_iso : ∀ x y : U₀,
            bform Q₀ ((g₀.val : Module.End F U₀) x) ((g₀.val : Module.End F U₀) y) =
              bform Q₀ x y := fun x y => by
          have hQiso : ∀ z : U₀, Q₀ ((g₀.val : Module.End F U₀) z) = Q₀ z := g₀.property.1
          simp only [bform, QuadraticMap.associated_apply]
          rw [← map_add, hQiso (x + y), hQiso x, hQiso y]
        have h3 : bform Q ((g₀.val : Module.End F U₀) (b₀ ⟨i, heq⟩)).val
              ((g₀.val : Module.End F U₀) (b₀ ⟨j, hj⟩)).val =
            bform Q (b₀ ⟨i, heq⟩).val (b₀ ⟨j, hj⟩).val :=
          hg0_iso (b₀ ⟨i, heq⟩) (b₀ ⟨j, hj⟩)
        dsimp only [b₀] at h3
        rw [wtSpanBasis_apply, wtSpanBasis_apply] at h3
        exact h3
      · let k : Fin Fl.len := ⟨(wt i - 1).toNat, by have := hs.wt_le i; omega⟩
        have hi : wt i = (k : ℤ) + 1 := by simp only [k]; omega
        have hj : wt j = -((k : ℤ) + 1) := by omega
        exact hpair k ⟨i, hi⟩ ⟨j, hj⟩
  have hTiso : ∀ v : V, Q (T v) = Q v := by
    intro v
    rw [← QuadraticMap.associated_eq_self_apply F Q, ← QuadraticMap.associated_eq_self_apply F Q]
    conv_lhs => rw [← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg (b.repr v i * ·)
      (Finset.sum_congr rfl fun j _ => congrArg (b.repr v j * ·) (hTbform j i))
  have hTblock_pos : ∀ k : Fin Fl.len,
      (LinearMap.toMatrix b b T).toBlock (fun i => wt i = (k : ℤ) + 1)
        (fun i => wt i = (k : ℤ) + 1) = (A k).val := by
    intro k
    ext s t
    simp only [Matrix.toBlock_apply, LinearMap.toMatrix_apply]
    rw [hTpos k t, map_sum, sum_apply, Finset.sum_eq_single s]
    · simp [b.repr_self]
    · intro r _ hrs
      have hne : r.val ≠ s.val := fun h => hrs (Subtype.ext h)
      simp [b.repr_self, hne]
    · simp
  have hTblock_neg : ∀ k : Fin Fl.len,
      (LinearMap.toMatrix b b T).toBlock (fun i => wt i = -((k : ℤ) + 1))
        (fun i => wt i = -((k : ℤ) + 1)) = C_k k := by
    intro k
    ext s t
    simp only [Matrix.toBlock_apply, LinearMap.toMatrix_apply]
    rw [hTneg k t, map_sum, sum_apply, Finset.sum_eq_single s]
    · simp [b.repr_self]
    · intro r _ hrs
      have hne : r.val ≠ s.val := fun h => hrs (Subtype.ext h)
      simp [b.repr_self, hne]
    · simp
  have hTblock_zero :
      (LinearMap.toMatrix b b T).toBlock (fun i => wt i = 0) (fun i => wt i = 0) =
        LinearMap.toMatrix b₀ b₀ (g₀.val : Module.End F U₀) := by
    ext s t
    simp only [Matrix.toBlock_apply, LinearMap.toMatrix_apply]
    rw [hTzero t, wtSpanBasis_repr_apply]
  have hTdet : LinearMap.det T = 1 :=
    det_eq_one_of_wtBlock_pair hQ hs T hT_mem
      (by rw [hTblock_zero, LinearMap.det_toMatrix]; exact g₀.property.2)
      (fun k => by rw [hTblock_neg k, hTblock_pos k]; exact hC_det k)
  have hTbij : Function.Bijective T :=
    (Module.End.isUnit_iff T).1 ((LinearMap.isUnit_iff_isUnit_det T).2
      (isUnit_iff_ne_zero.2 (by rw [hTdet]; exact one_ne_zero)))
  let Te : V ≃ₗ[F] V := LinearEquiv.ofBijective T hTbij
  obtain ⟨g, hg⟩ := gspin_specP_surjective_SO Q hQ Te hTiso hTdet
  have hg_mem : g ∈ flagLevi (Q := Q) b wt := by
    refine mem_flagLevi_iff.2 fun j => isHomog_iff_mem_wtSpan.2 ?_
    have h1 : specP Q g (b j) = T (b j) := by rw [hg]; rfl
    rw [h1]; exact hT_mem j
  refine ⟨⟨g, hg_mem⟩, Prod.ext (funext fun k => Units.ext ?_) (Subtype.ext (Units.ext ?_))⟩
  · change (LinearMap.toMatrix b b (specP Q g : V →ₗ[F] V)).toBlock
      (fun i => wt i = (k : ℤ) + 1) (fun i => wt i = (k : ℤ) + 1) = (A k).val
    have hspec : (specP Q g : V →ₗ[F] V) = T := by rw [hg]; rfl
    rw [hspec]
    exact hTblock_pos k
  · change flagLeviRes0 (Q := Q) b wt ⟨g, hg_mem⟩ = (g₀.val : Module.End F U₀)
    refine b₀.ext fun s => Subtype.ext ?_
    change specP Q g (b₀ s).val = ((g₀.val : Module.End F U₀) (b₀ s)).val
    rw [wtSpanBasis_apply, hg]
    exact hTzero s

private theorem ker_flagLeviHom_comm [DecidableEq ι] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt))
    (a : ↥(flagLeviHom hQ hs).ker) :
    Commute ((flagLeviHom hQ hs).ker.subtype a) m := by
  have ha := MonoidHom.mem_ker.1 a.property
  have hpos : ∀ j, 1 ≤ wt j → specP Q a.val.val (b j) = b j := by
    intro j hj
    let k : Fin Fl.len := ⟨(wt j - 1).toNat, by have := hs.wt_le j; omega⟩
    have hwk : wt j = (k : ℤ) + 1 := by simp only [k]; omega
    have hAk : flagLeviBlockMat (Q := Q) b wt ((k : ℤ) + 1) a.val = 1 :=
      congrArg Units.val (congrFun (congrArg Prod.fst ha) k)
    refine b.repr.injective (Finsupp.ext fun i => ?_)
    by_cases hi : wt i = wt j
    · have hEntry := congrFun (congrFun hAk ⟨i, hi.trans hwk⟩) ⟨j, hwk⟩
      rw [Matrix.one_apply] at hEntry
      simp only [flagLeviBlockMat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toBlock_apply,
        LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap] at hEntry
      simp [hEntry, b.repr_self, Finsupp.single_apply, Subtype.mk.injEq, eq_comm]
    · have hij : i ≠ j := fun h => hi (h ▸ rfl)
      rw [mem_flagLevi_iff.1 a.val.property j i hi, b.repr_self, Finsupp.single_apply,
        ite_eq_right hij]
  have hzero : ∀ j, wt j = 0 → specP Q a.val.val (b j) = b j := by
    intro j hj
    have h0 : flagLeviRes0 (Q := Q) b wt a.val = 1 :=
      congrArg Units.val (congrArg Subtype.val (congrArg Prod.snd ha))
    exact congrArg (fun f : Module.End F ↥(wtSpan b wt 0) =>
      (f ⟨b j, hj ▸ basis_mem_wtSpan j⟩).val) h0
  have hspec : specP Q a.val.val = 1 := by
    refine LinearEquiv.toLinearMap_injective (b.ext fun j => ?_)
    change specP Q a.val.val (b j) = b j
    rcases lt_trichotomy (wt j) 0 with hlt | heq | hgt
    · refine sub_eq_zero.1 (b.repr.injective (Finsupp.ext fun i => ?_))
      rw [map_zero, zero_apply]
      by_cases hi : wt i = wt j
      · refine hs.repr_eq_zero_of_bform hQ (fun r hr => ?_) hi
        rw [map_sub, ← hpos r (by omega), bform_specP, hpos r (by omega), sub_self]
      · have hij : i ≠ j := fun h => hi (h ▸ rfl)
        rw [map_sub, sub_apply, mem_flagLevi_iff.1 a.val.property j i hi,
          b.repr_self, Finsupp.single_apply, ite_eq_right hij, sub_self]
    · exact hzero j heq
    · exact hpos j (by omega)
  have hsc : a.val.val ∈ (scalarGSpin Q).range := by
    rw [← ker_specP hQ, MonoidHom.mem_ker]; exact hspec
  obtain ⟨c, hc⟩ := hsc
  exact Subtype.ext (by
    change a.val.val * m.val = m.val * a.val.val
    rw [← hc]
    exact (scalarGSpin_commute Q c m.val).eq)

/-- **`flagLevi b wt` is unimodular** for every flag splitting of a nondegenerate quadratic space
over a local field. -/
theorem modularCharacter_flagLevi_eq_one [LocallyCompactSpace ↥(flagLevi (Q := Q) b wt)]
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt)) :
    Measure.modularCharacter m = 1 := by
  classical
  have : NeZero (2 : F) := ⟨Invertible.ne_zero (2 : F)⟩
  let U₀ := ↥(wtSpan b wt 0)
  let Q₀ : QuadraticForm F U₀ := Q.comp (wtSpan b wt 0).subtype
  let : TopologicalSpace (Module.End F U₀) := moduleTopology F (Module.End F U₀)
  have : IsModuleTopology F (Module.End F U₀) := ⟨rfl⟩
  have : IsTopologicalRing (Module.End F U₀) := isTopologicalRing_of_moduleTopology F _
  have hQ₀ : IsNondeg Q₀ := isNondeg_comp_wtSpan_zero hQ hs.orth
  have hSOu_closed : IsClosed (LuoDatum.SOu Q₀ : Set (Module.End F U₀)ˣ) := isClosed_SOu Q₀
  have : IsTopologicalGroup ↥(LuoDatum.SOu Q₀) := subgroup_isTopologicalGroup F _ _
  have : T2Space ↥(LuoDatum.SOu Q₀) := subgroup_t2Space F _ _
  have : LocallyCompactSpace ↥(LuoDatum.SOu Q₀) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ hSOu_closed
  have : SecondCountableTopology ↥(LuoDatum.SOu Q₀) := subgroup_secondCountableTopology F _ _
  have : IsTopologicalGroup (GSpin Q) := subgroup_isTopologicalGroup F (CliffordAlgebra Q) (GSpin Q)
  have : T2Space (GSpin Q) := subgroup_t2Space F (CliffordAlgebra Q) (GSpin Q)
  have : SecondCountableTopology (GSpin Q) :=
    subgroup_secondCountableTopology F (CliffordAlgebra Q) (GSpin Q)
  have : IsTopologicalGroup ↥(flagLevi (Q := Q) b wt) := inferInstance
  have : T2Space ↥(flagLevi (Q := Q) b wt) := inferInstance
  have : SecondCountableTopology ↥(flagLevi (Q := Q) b wt) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace ↥(flagLevi (Q := Q) b wt) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  let ψ := flagLeviHom hQ hs
  have hcont : Continuous ψ := continuous_flagLeviHom hQ hs
  have hsurj : Function.Surjective ψ := surjective_flagLeviHom hQ hs
  have hopen : IsOpenMap ψ := ψ.isOpenMap_of_sigmaCompact hsurj hcont
  have hSES : TopologicalGroup.IsSES ψ.ker.subtype ψ :=
    TopologicalGroup.IsSES.ofIsOpenQuotientMap ⟨hsurj, hcont, hopen⟩ ψ.ker
      ((isClosed_singleton (x := 1)).preimage hcont) (fun _ => Iff.rfl)
  rw [hSES.modularCharacter_eq_of_commute (ker_flagLeviHom_comm hQ hs m),
    Measure.modularCharacter_prod, Measure.modularCharacter_pi]
  have hGL : ∀ k : Fin Fl.len, Measure.modularCharacter ((ψ m).1 k) = 1 := fun k =>
    Measure.modularCharacter_GL_eq_one _
  have hSO : Measure.modularCharacter (ψ m).2 = 1 := by
    borelize ↥(LuoDatum.SOu Q₀)
    exact LuoDatum.modularCharacter_SOu_eq_one ((isNondeg_iff_nondegenerate Q₀).1 hQ₀) (ψ m).2
  simp [hGL, hSO]

end FactorUnimodular

/-! ## 3. Levi unimodularity and parabolic modular characters in `G = GSpin(W) × GSpin(V)` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- `L.opp.opp.P = L.P`. -/
theorem opp_opp_P : L.opp.opp.P = L.P := by
  change d.whittB ((L.hsW.isFlagSplitting_oppFlag d.nondeg).oppFlag d.nondeg)
      ((L.hsV.isFlagSplitting_oppFlag d.nondeg_QV).oppFlag d.nondeg_QV) = d.whittB L.FW L.FV
  rw [L.hsW.oppFlag_oppFlag d.nondeg, L.hsV.oppFlag_oppFlag d.nondeg_QV]

/-- `L.opp.opp.U = L.U`. -/
theorem opp_opp_U : L.opp.opp.U = L.U := by
  change d.whittU ((L.hsW.isFlagSplitting_oppFlag d.nondeg).oppFlag d.nondeg)
      ((L.hsV.isFlagSplitting_oppFlag d.nondeg_QV).oppFlag d.nondeg_QV) = d.whittU L.FW L.FV
  rw [L.hsW.oppFlag_oppFlag d.nondeg, L.hsV.oppFlag_oppFlag d.nondeg_QV]

/-- **The Levi subgroup `L.M` is unimodular**: `Δ_{L.M} ≡ 1`. -/
theorem modularCharacter_M_eq_one (m : ↥L.M) : Measure.modularCharacter m = 1 := by
  have : IsTopologicalGroup (GSpin d.QW) :=
    subgroup_isTopologicalGroup F (CliffordAlgebra d.QW) (GSpin d.QW)
  have : IsTopologicalGroup (GSpin d.QV) :=
    subgroup_isTopologicalGroup F (CliffordAlgebra d.QV) (GSpin d.QV)
  have : T2Space (GSpin d.QW) := subgroup_t2Space F (CliffordAlgebra d.QW) (GSpin d.QW)
  have : T2Space (GSpin d.QV) := subgroup_t2Space F (CliffordAlgebra d.QV) (GSpin d.QV)
  have : LocallyCompactSpace (GSpin d.QW) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QW)
  have : LocallyCompactSpace (GSpin d.QV) :=
    subgroup_locallyCompactSpace_of_isClosed F _ _ (isClosed_GSpin d.QV)
  have : LocallyCompactSpace ↥(flagLevi (Q := d.QW) L.bW L.wtW) :=
    (isClosed_flagLevi (Q := d.QW)).locallyCompactSpace
  have : LocallyCompactSpace ↥(flagLevi (Q := d.QV) L.bV L.wtV) :=
    (isClosed_flagLevi (Q := d.QV)).locallyCompactSpace
  let eM : (↥(flagLevi (Q := d.QW) L.bW L.wtW) × ↥(flagLevi (Q := d.QV) L.bV L.wtV)) ≃ₜ* ↥L.M :=
    { toFun := fun p => ⟨d.pair (p.1.val, p.2.val),
        Subgroup.mem_inf.2 ⟨by simp [Subgroup.mem_comap, d.fst_pair],
          by simp [Subgroup.mem_comap, d.snd_pair]⟩⟩
      invFun := fun x => (⟨d.fst x.val, x.property.1⟩, ⟨d.snd x.val, x.property.2⟩)
      left_inv := fun p => Prod.ext (Subtype.ext (d.fst_pair _)) (Subtype.ext (d.snd_pair _))
      right_inv := fun x => Subtype.ext (d.pair_fst_snd x.val)
      map_mul' := fun p q => Subtype.ext (map_mul d.pair (p.1.val, p.2.val) (q.1.val, q.2.val))
      continuous_toFun :=
        (d.continuous_pair.comp ((continuous_subtypeVal.comp _root_.continuous_fst).prodMk
          (continuous_subtypeVal.comp _root_.continuous_snd))).subtype_mk _
      continuous_invFun :=
        ((d.continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
          ((d.continuous_snd.comp continuous_subtypeVal).subtype_mk _) }
  have hm : m = eM (eM.symm m) := (eM.right_inv m).symm
  conv_lhs => rw [hm]
  rw [Measure.modularCharacter_continuousMulEquiv eM, Measure.modularCharacter_prod,
    modularCharacter_flagLevi_eq_one d.nondeg L.hsW,
    modularCharacter_flagLevi_eq_one d.nondeg_QV L.hsV, mul_one]

/-- **The Haar measure of a Levi subgroup `L.M` is right invariant** (Thesis §2.1, §5.1.2). -/
instance isMulRightInvariant_haar_levi : (Measure.haar : Measure ↥L.M).IsMulRightInvariant :=
  Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one L.modularCharacter_M_eq_one

/-- `L.M` normalizes `L.U`. -/
theorem conj_mem_U (m : ↥L.M) {u : ↥d.G} (hu : u ∈ L.U) :
    (m : ↥d.G) * u * (m : ↥d.G)⁻¹ ∈ L.U :=
  (Subgroup.normal_subgroupOf_iff (d.whittU_le_whittB L.FW L.FV)).1
    (d.whittU_normal L.FW L.FV) u (m : ↥d.G) hu (L.isLevi.le m.property)

/-- Inverse conjugation by `m ∈ L.M` preserves `L.U`. -/
theorem inv_conj_mem_U (m : ↥L.M) {u : ↥d.G} (hu : u ∈ L.U) :
    (m : ↥d.G)⁻¹ * u * (m : ↥d.G) ∈ L.U := by
  simpa [inv_inv] using L.conj_mem_U m⁻¹ hu

/-- Conjugation `u ↦ m u m⁻¹` on `L.U` by `m ∈ L.M`, as a topological group automorphism. -/
def conjU (m : ↥L.M) : ↥L.U ≃ₜ* ↥L.U :=
  { toFun := fun u => ⟨(m : ↥d.G) * (u : ↥d.G) * (m : ↥d.G)⁻¹, L.conj_mem_U m u.property⟩
    invFun := fun u => ⟨(m : ↥d.G)⁻¹ * (u : ↥d.G) * (m : ↥d.G), L.inv_conj_mem_U m u.property⟩
    left_inv := fun u => Subtype.ext (by simp [mul_assoc])
    right_inv := fun u => Subtype.ext (by simp [mul_assoc])
    map_mul' := fun u v => Subtype.ext (by
      change (m : ↥d.G) * ((u : ↥d.G) * (v : ↥d.G)) * (m : ↥d.G)⁻¹ =
        ((m : ↥d.G) * (u : ↥d.G) * (m : ↥d.G)⁻¹) * ((m : ↥d.G) * (v : ↥d.G) * (m : ↥d.G)⁻¹)
      simp [mul_assoc])
    continuous_toFun := by
      exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
    continuous_invFun := by
      exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _ }

/-- Adjoint action `X ↦ m X m⁻¹` of `m ∈ L.M` on `𝔲 = d.lieUnip L.FW L.FV`, as an `F`-linear
automorphism. -/
def adUnipEquiv (m : ↥L.M) : ↥(d.lieUnip L.FW L.FV) ≃ₗ[F] ↥(d.lieUnip L.FW L.FV) where
  toFun X :=
    ⟨(((m : ↥d.G) : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient),
      by
        have hiff := SetLike.ext_iff.mp (d.unipLie_toSubmodule L.FW L.FV)
        exact (hiff _).1 (d.conj_mem_unipLie (L.isLevi.le m.property) ((hiff _).2 X.property))⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
  invFun X :=
    ⟨((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        (((m : ↥d.G) : d.ambientˣ) : d.ambient),
      by
        have hiff := SetLike.ext_iff.mp (d.unipLie_toSubmodule L.FW L.FV)
        have h := d.conj_mem_unipLie (L.P.inv_mem (L.isLevi.le m.property)) ((hiff _).2 X.property)
        exact (hiff _).1 (by simpa using h)⟩
  left_inv X := Subtype.ext (by
    change ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
      ((((m : ↥d.G) : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) *
      (((m : ↥d.G) : d.ambientˣ) : d.ambient) = (X : d.ambient)
    simp [mul_assoc])
  right_inv X := Subtype.ext (by
    change (((m : ↥d.G) : d.ambientˣ) : d.ambient) *
      (((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        (((m : ↥d.G) : d.ambientˣ) : d.ambient)) *
      ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) = (X : d.ambient)
    simp [mul_assoc])

/-- **The modulus of conjugation on `L.U` equals `δ_{L.P}(m)`** (since `L.P = L.M ⋉ L.U` and
`L.M` is unimodular). -/
theorem mulEquivHaarChar_conjU (m : ↥L.M) :
    mulEquivHaarChar (L.conjU m) =
      Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) := by
  let φ : ↥L.U →* ↥L.P := Subgroup.inclusion (d.whittU_le_whittB L.FW L.FV)
  let ψ : ↥L.P →* ↥L.M := L.isLevi.proj
  have hUcl : IsClosed (L.U : Set ↥d.G) := d.isClosed_whittU L.FW L.FV
  have hPcl : IsClosed (L.P : Set ↥d.G) := d.isClosed_whittB L.FW L.FV
  have hopen : IsOpenQuotientMap ψ := by
    have hfact : (ψ : ↥L.P → ↥L.M) =
        L.isLevi.leviQuotContinuousMulEquiv.symm ∘ QuotientGroup.mk := funext fun p =>
      (L.isLevi.leviQuotEquiv_symm_mk p).symm
    rw [hfact]
    exact L.isLevi.leviQuotContinuousMulEquiv.symm.toHomeomorph.isOpenQuotientMap.comp
      QuotientGroup.isOpenQuotientMap_mk
  have hSES : TopologicalGroup.IsSES φ ψ :=
    { isClosedEmbedding := by
        have hInd : Topology.IsInducing φ :=
          Topology.IsInducing.of_comp (f := φ) (g := (Subtype.val : ↥L.P → ↥d.G))
            (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
            Topology.IsInducing.subtypeVal
        refine ⟨⟨hInd, Subgroup.inclusion_injective (d.whittU_le_whittB L.FW L.FV)⟩, ?_⟩
        have hrange : Set.range φ = (Subtype.val : ↥L.P → ↥d.G) ⁻¹' (L.U : Set ↥d.G) := by
          ext p
          refine ⟨by rintro ⟨u, rfl⟩; exact u.property,
            fun hp => ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩⟩
        rw [hrange]
        exact hUcl.preimage continuous_subtypeVal
      isOpenQuotientMap := hopen
      mulExact := fun p => by
        constructor
        · intro hp
          have hmem : p.val ∈ L.U := by
            have := L.isLevi.inv_proj_mul_mem p
            simpa [ψ, hp] using this
          exact ⟨⟨p.val, hmem⟩, Subtype.ext rfl⟩
        · rintro ⟨u, rfl⟩
          change L.isLevi.proj ⟨u.val, d.whittU_le_whittB L.FW L.FV u.property⟩ = 1
          simpa using L.isLevi.proj_mul 1 u.property }
  have hα : ∀ u : ↥L.U, φ (L.conjU m u) =
      (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) * φ u *
        (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P)⁻¹ := fun u => Subtype.ext rfl
  have hproj : ψ ⟨(m : ↥d.G), L.isLevi.le m.property⟩ = m := by
    simpa [ψ] using L.isLevi.proj_mul m L.U.one_mem
  have hmod := hSES.modularCharacter_eq_mul_mulEquivHaarChar
    ⟨(m : ↥d.G), L.isLevi.le m.property⟩ (L.conjU m) hα
  rw [hproj, L.modularCharacter_M_eq_one m, one_mul] at hmod
  exact hmod.symm

/-- **Lie-algebra determinant formula for the parabolic modular character** (Waldspurger 2003,
§II.2, p. 253: `δ_P(m) = |det Ad(m)|_𝔲|_F`; Beuzart-Plessis, Astérisque 418, §1.1, p. 11). -/
theorem modularCharacter_flagStab_apply (m : ↥L.M) :
    (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ) =
      absF (LinearMap.det
        (L.adUnipEquiv m : ↥(d.lieUnip L.FW L.FV) →ₗ[F] ↥(d.lieUnip L.FW L.FV))) := by
  rw [← L.mulEquivHaarChar_conjU m]
  obtain ⟨e, he, he'⟩ := d.exists_homeomorph_lieUnip_parabolicU L.FW L.FV
  obtain ⟨h1, -, -, h4, -⟩ := submodule_topology (d.lieUnip L.FW L.FV)
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : IsModuleTopology F ↥(d.lieUnip L.FW L.FV) := submodule_isModuleTopology _
  have : SecondCountableTopology ↥L.U := e.symm.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace ↥L.U := (d.isClosed_whittU L.FW L.FV).locallyCompactSpace
  -- Conjugation by `m` intertwines `e` with `L.adUnipEquiv m`.
  have hconj_e : ∀ N : ↥(d.lieUnip L.FW L.FV), L.conjU m (e N) = e (L.adUnipEquiv m N) := by
    intro N
    apply (d.isEmbedding_unipIncl L.FW L.FV).injective
    apply Units.ext
    change (((m : ↥d.G) : d.ambientˣ) : d.ambient) * (d.unipIncl L.FW L.FV (e N) : d.ambient) *
        ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      (d.unipIncl L.FW L.FV (e (L.adUnipEquiv m N)) : d.ambient)
    rw [he N, he (L.adUnipEquiv m N),
      d.expA_eq_exp_of_mem_lieUnip N.property,
      d.expA_eq_exp_of_mem_lieUnip (L.adUnipEquiv m N).property]
    let u : d.ambientˣ := (m : ↥d.G)
    let conjRing : d.ambient →+* d.ambient :=
      { toFun := fun x => (u : d.ambient) * x * ((u⁻¹ : d.ambientˣ) : d.ambient)
        map_one' := by simp
        map_mul' := fun x y => by simp [mul_assoc]
        map_zero' := by simp
        map_add' := fun x y => by simp [mul_add, add_mul] }
    have hnil : IsNilpotent (N : d.ambient) :=
      ⟨finrank F d.ambient, d.pow_finrank_eq_zero_of_mem_lieUnip N.property⟩
    exact IsNilpotent.map_exp hnil conjRing
  let μ𝔲 : Measure ↥(d.lieUnip L.FW L.FV) := Measure.addHaar
  obtain ⟨c, hc0, hc⟩ :=
    d.exists_map_expHomeomorph_eq_smul e he he' μ𝔲 (Measure.haar : Measure ↥L.U)
  let δ : NNReal := distribHaarChar F (L.adUnipEquiv m).det
  have hmeas_e : Measurable e := e.continuous.measurable
  have hmeas_ad : Measurable (L.adUnipEquiv m :
      ↥(d.lieUnip L.FW L.FV) → ↥(d.lieUnip L.FW L.FV)) :=
    (IsModuleTopology.continuous_of_linearMap (L.adUnipEquiv m).toLinearMap).measurable
  have hmeas_c : Measurable (L.conjU m) := (L.conjU m).continuous.measurable
  have hmap : (Measure.haar : Measure ↥L.U).map (L.conjU m) =
      δ⁻¹ • (Measure.haar : Measure ↥L.U) := by
    have h1' : (c • (Measure.haar : Measure ↥L.U)).map (L.conjU m) =
        c • (δ⁻¹ • (Measure.haar : Measure ↥L.U)) := by
      calc (c • (Measure.haar : Measure ↥L.U)).map (L.conjU m)
          = (μ𝔲.map e).map (L.conjU m) := by rw [hc]
        _ = μ𝔲.map (L.conjU m ∘ e) := Measure.map_map hmeas_c hmeas_e
        _ = μ𝔲.map (e ∘ (L.adUnipEquiv m)) := by congr 1; exact funext hconj_e
        _ = (μ𝔲.map (L.adUnipEquiv m)).map e := (Measure.map_map hmeas_e hmeas_ad).symm
        _ = (distribHaarChar F (L.adUnipEquiv m).det⁻¹ • μ𝔲).map e := by
              rw [LinearEquiv.map_addHaar_eq_smul]
        _ = distribHaarChar F (L.adUnipEquiv m).det⁻¹ • (μ𝔲.map e) :=
              Measure.map_smul _ hmeas_e.aemeasurable
        _ = δ⁻¹ • (c • (Measure.haar : Measure ↥L.U)) := by rw [hc, map_inv]
        _ = c • (δ⁻¹ • (Measure.haar : Measure ↥L.U)) := smul_comm _ _ _
    rw [Measure.map_smul _ hmeas_c.aemeasurable] at h1'
    have h2' := congrArg (fun ν : Measure ↥L.U => c⁻¹ • ν) h1'
    simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul, one_smul] at h2'
    exact h2'
  have hδ0 : δ ≠ 0 := (distribHaarChar_pos (g := (L.adUnipEquiv m).det)).ne'
  have hhaar_eq : (Measure.haar : Measure ↥L.U) =
      δ • (Measure.haar : Measure ↥L.U).map (L.conjU m) := by
    rw [hmap, smul_smul, mul_inv_cancel₀ hδ0, one_smul]
  have hchar : mulEquivHaarChar (L.conjU m) = δ := by
    rw [mulEquivHaarChar_eq (Measure.haar : Measure ↥L.U) (L.conjU m)]
    have hmap_haar : ((Measure.haar : Measure ↥L.U).map (L.conjU m)).IsHaarMeasure :=
      (L.conjU m).toMulEquiv.isHaarMeasure_map Measure.haar (L.conjU m).continuous
        (L.conjU m).symm.continuous
    have hsf : Measure.haarScalarFactor (Measure.haar : Measure ↥L.U)
        ((Measure.haar : Measure ↥L.U).map (L.conjU m)) =
        Measure.haarScalarFactor (δ • (Measure.haar : Measure ↥L.U).map (L.conjU m))
        ((Measure.haar : Measure ↥L.U).map (L.conjU m)) := by
      congr 1
    rw [hsf, Measure.haarScalarFactor_smul, Measure.haarScalarFactor_self, smul_eq_mul, mul_one]
  rw [hchar]
  have hdet_ne : LinearMap.det
      (L.adUnipEquiv m : ↥(d.lieUnip L.FW L.FV) →ₗ[F] ↥(d.lieUnip L.FW L.FV)) ≠ 0 := by
    rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
  rw [absF_of_ne_zero hdet_ne]
  dsimp only [δ]
  congr 2
  exact Units.ext (LinearEquiv.coe_det _)

/-- **Explicit formula for `δ_{L.P}(m)` in terms of `wtDet`**: product over the positive weights of
both flags of `|det(m|_{V_u})|_F^{wtModExp u}`. -/
theorem modularCharacter_flagStab_eq_prod_wtDet (m : ↥L.M) :
    (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ) =
      (∏ i : Fin L.FW.len,
        absF ((wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1) ⟨d.fst m.val, m.property.1⟩ : Fˣ) : F) ^
          wtModExp L.wtW ((i : ℤ) + 1)) *
      (∏ i : Fin L.FV.len,
        absF ((wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1) ⟨d.snd m.val, m.property.2⟩ : Fˣ) : F) ^
          wtModExp L.wtV ((i : ℤ) + 1)) := by
  rw [L.modularCharacter_flagStab_apply m]
  let e : ↥(d.lieUnip L.FW L.FV) ≃ₗ[F]
      ↥(flagUnipLie d.QW L.FW) × ↥(flagUnipLie d.QV L.FV) :=
    { toFun := fun X => (⟨X.val.1, X.property.2.1⟩, ⟨X.val.2, X.property.2.2⟩)
      invFun := fun p => ⟨(p.1.val, p.2.val), ⟨⟨p.1.property.1, p.2.property.1⟩, p.1.property,
        p.2.property⟩⟩
      left_inv := fun X => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun p => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun X Y => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun c X => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  let mW : ↥(flagLevi (Q := d.QW) L.bW L.wtW) := ⟨d.fst m.val, m.property.1⟩
  let mV : ↥(flagLevi (Q := d.QV) L.bV L.wtV) := ⟨d.snd m.val, m.property.2⟩
  have hconj : e.toLinearMap ∘ₗ (L.adUnipEquiv m).toLinearMap ∘ₗ e.symm.toLinearMap =
      LinearMap.prodMap (adFlagUnipEquiv L.hsW mW).toLinearMap
        (adFlagUnipEquiv L.hsV mV).toLinearMap := by
    ext p <;> rfl
  have hdet : LinearMap.det (L.adUnipEquiv m).toLinearMap =
      LinearMap.det (adFlagUnipEquiv L.hsW mW).toLinearMap *
        LinearMap.det (adFlagUnipEquiv L.hsV mV).toLinearMap := by
    rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_prodMap]
  have habs_prod : ∀ {α : Type} (s : Finset α) (f : α → F),
      absF (∏ i ∈ s, f i) = ∏ i ∈ s, absF (f i) := by
    intro α s f
    induction s using Finset.cons_induction with
    | empty => simp [absF_one]
    | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, absF_mul, ih]
  have habs_pow : ∀ (x : F) (n : ℕ), absF (x ^ n) = absF x ^ n := by
    intro x n
    induction n with
    | zero => simp [absF_one]
    | succ n ih => rw [pow_succ, pow_succ, absF_mul, ih]
  rw [show (L.adUnipEquiv m : ↥(d.lieUnip L.FW L.FV) →ₗ[F] ↥(d.lieUnip L.FW L.FV)) =
      (L.adUnipEquiv m).toLinearMap from rfl, hdet,
    det_adFlagUnipEquiv d.nondeg L.hsW mW, det_adFlagUnipEquiv d.nondeg_QV L.hsV mV,
    absF_mul, habs_prod, habs_prod]
  simp_rw [habs_pow]
  rfl

/-- **`δ_{L.P}(m) = 1` when `m` acts trivially on all nonzero weight spaces** (in particular on
the `GSpin`-factor `G₀ ⊆ L.M`). -/
theorem modularCharacter_flagStab_eq_one_of_wt_ne_zero (m : ↥L.M)
    (hW : ∀ i, L.wtW i ≠ 0 → specP d.QW (d.fst m.val) (L.bW i) = L.bW i)
    (hV : ∀ i, L.wtV i ≠ 0 → specP d.QV (d.snd m.val) (L.bV i) = L.bV i) :
    Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) = 1 := by
  apply NNReal.coe_injective
  rw [NNReal.coe_one, L.modularCharacter_flagStab_eq_prod_wtDet m]
  have hWp : ∀ i : Fin L.FW.len,
      ((wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1) ⟨d.fst m.val, m.property.1⟩ : Fˣ) : F) = 1 :=
    fun i => wtDet_eq_one_of_wt_ne_zero ⟨d.fst m.val, m.property.1⟩ hW (by positivity)
  have hVp : ∀ i : Fin L.FV.len,
      ((wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1) ⟨d.snd m.val, m.property.2⟩ : Fˣ) : F) = 1 :=
    fun i => wtDet_eq_one_of_wt_ne_zero ⟨d.snd m.val, m.property.2⟩ hV (by positivity)
  simp [hWp, hVp, absF_one]

/-- **Opposite parabolic modular character**: `δ_{P̄}(m) = δ_P(m)⁻¹` on `L.M` (Waldspurger 2003,
§II.2; Beuzart-Plessis, Prop. 1.5.1(iv), Prop. 6.7.1(vii)). -/
theorem modularCharacter_oppP_eq_inv (m : ↥L.M) :
    Measure.modularCharacter
        (⟨(m : ↥d.G), L.opp.isLevi.le (L.opp_M.symm ▸ m.property)⟩ : ↥L.opp.P) =
      (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P))⁻¹ := by
  classical
  apply NNReal.coe_injective
  rw [NNReal.coe_inv]
  let m' : ↥L.opp.M := ⟨m.val, L.opp_M.symm ▸ m.property⟩
  have h1 := L.opp.modularCharacter_flagStab_eq_prod_wtDet m'
  have h2 := L.modularCharacter_flagStab_eq_prod_wtDet m
  rw [h2]
  change (Measure.modularCharacter (⟨m'.val, L.opp.isLevi.le m'.property⟩ : ↥L.opp.P) : ℝ) = _
  rw [h1]
  rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hmul := det_wtBlock_neg_mul d.nondeg L.hsW m.property.1 ((i : ℤ) + 1)
    have hmW : d.fst m.val ∈ flagLevi (Q := d.QW) L.bW (-L.wtW) :=
      (flagLevi_neg (Q := d.QW) (b := L.bW) (wt := L.wtW)).symm ▸ m.property.1
    have habs : absF ((wtDet (Q := d.QW) L.bW (-L.wtW) ((i : ℤ) + 1)
        ⟨d.fst m.val, hmW⟩ : Fˣ) : F) =
        (absF ((wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1)
          ⟨d.fst m.val, m.property.1⟩ : Fˣ) : F))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← absF_mul]
      change absF (LinearMap.det (wtBlock L.bW (-L.wtW) ((i : ℤ) + 1)
          (specP d.QW (d.fst m.val) : (Fin d.m → F) →ₗ[F] (Fin d.m → F))) *
        LinearMap.det (wtBlock L.bW L.wtW ((i : ℤ) + 1)
          (specP d.QW (d.fst m.val) : (Fin d.m → F) →ₗ[F] (Fin d.m → F)))) = 1
      rw [hmul, absF_one]
    change absF ((wtDet (Q := d.QW) L.bW (-L.wtW) ((i : ℤ) + 1)
        ⟨d.fst m.val, hmW⟩ : Fˣ) : F) ^
        wtModExp (-L.wtW) ((i : ℤ) + 1) = _
    rw [wtModExp_neg d.nondeg L.hsW, habs, inv_pow]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hmul := det_wtBlock_neg_mul d.nondeg_QV L.hsV m.property.2 ((i : ℤ) + 1)
    have hmV : d.snd m.val ∈ flagLevi (Q := d.QV) L.bV (-L.wtV) :=
      (flagLevi_neg (Q := d.QV) (b := L.bV) (wt := L.wtV)).symm ▸ m.property.2
    have habs : absF ((wtDet (Q := d.QV) L.bV (-L.wtV) ((i : ℤ) + 1)
        ⟨d.snd m.val, hmV⟩ : Fˣ) : F) =
        (absF ((wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1)
          ⟨d.snd m.val, m.property.2⟩ : Fˣ) : F))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← absF_mul]
      change absF (LinearMap.det (wtBlock L.bV (-L.wtV) ((i : ℤ) + 1)
          (specP d.QV (d.snd m.val) : d.V →ₗ[F] d.V)) *
        LinearMap.det (wtBlock L.bV L.wtV ((i : ℤ) + 1)
          (specP d.QV (d.snd m.val) : d.V →ₗ[F] d.V))) = 1
      rw [hmul, absF_one]
    change absF ((wtDet (Q := d.QV) L.bV (-L.wtV) ((i : ℤ) + 1)
        ⟨d.snd m.val, hmV⟩ : Fˣ) : F) ^
        wtModExp (-L.wtV) ((i : ℤ) + 1) = _
    rw [wtModExp_neg d.nondeg_QV L.hsV, habs, inv_pow]

/-- **Two-step modular character formula**: for any closed subgroup `P₀` with `L.U ≤ P₀ ≤ L.P`
(in particular any minimal parabolic `P₀ ≤ L.P`), `δ_{P₀}(p) = δ_{P₀ ∩ L.M}(p) · δ_{L.P}(p)` on
`P₀ ∩ L.M`. -/
theorem modularCharacter_le_eq_mul {P0 : Subgroup ↥d.G} [LocallyCompactSpace ↥P0]
    [LocallyCompactSpace ↥(P0.subgroupOf L.M)]
    (hU : L.U ≤ P0) (hP0 : P0 ≤ L.P) (p : ↥(P0.subgroupOf L.M)) :
    Measure.modularCharacter (⟨(p : ↥d.G), Subgroup.mem_subgroupOf.1 p.property⟩ : ↥P0) =
      Measure.modularCharacter p *
        Measure.modularCharacter (⟨(p : ↥d.G), L.isLevi.le p.val.property⟩ : ↥L.P) := by
  let φ : ↥L.U →* ↥P0 := Subgroup.inclusion hU
  let incP : ↥P0 →* ↥L.P := Subgroup.inclusion hP0
  have hproj_mem : ∀ x : ↥P0, (L.isLevi.proj (incP x) : ↥L.M).val ∈ P0 := by
    intro x
    have hu : ((L.isLevi.proj (incP x) : ↥L.M) : ↥d.G)⁻¹ * x.val ∈ L.U :=
      L.isLevi.inv_proj_mul_mem (incP x)
    have hm : ((L.isLevi.proj (incP x) : ↥L.M) : ↥d.G) =
        x.val * (((L.isLevi.proj (incP x) : ↥L.M) : ↥d.G)⁻¹ * x.val)⁻¹ := by
      group
    rw [hm]
    exact P0.mul_mem x.property (P0.inv_mem (hU hu))
  let ψ : ↥P0 →* ↥(P0.subgroupOf L.M) :=
    { toFun := fun x => ⟨L.isLevi.proj (incP x), Subgroup.mem_subgroupOf.2 (hproj_mem x)⟩
      map_one' := Subtype.ext (by
        change L.isLevi.proj (incP 1) = 1
        rw [map_one, map_one])
      map_mul' := fun x y => Subtype.ext (by
        change L.isLevi.proj (incP (x * y)) = L.isLevi.proj (incP x) * L.isLevi.proj (incP y)
        rw [map_mul, map_mul]) }
  have hcont : Continuous ψ :=
    (L.isLevi.continuous_proj.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  have hsurj : Function.Surjective ψ := fun q =>
    ⟨⟨q.val.val, Subgroup.mem_subgroupOf.1 q.property⟩,
      Subtype.ext (by
        change L.isLevi.proj ⟨q.val.val, hP0 (Subgroup.mem_subgroupOf.1 q.property)⟩ = q.val
        simpa using L.isLevi.proj_mul q.val L.U.one_mem)⟩
  have hopen_proj : IsOpenMap L.isLevi.proj := by
    have hfact : (L.isLevi.proj : ↥L.P → ↥L.M) =
        L.isLevi.leviQuotContinuousMulEquiv.symm ∘ QuotientGroup.mk := funext fun q =>
      (L.isLevi.leviQuotEquiv_symm_mk q).symm
    rw [hfact]
    exact L.isLevi.leviQuotContinuousMulEquiv.symm.toHomeomorph.isOpenMap.comp
      QuotientGroup.isOpenMap_coe
  have hopen : IsOpenMap ψ := by
    intro U hUopen
    have hIndP : Topology.IsInducing incP :=
      Topology.IsInducing.of_comp (f := incP) (g := (Subtype.val : ↥L.P → ↥d.G))
        (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal Topology.IsInducing.subtypeVal
    obtain ⟨V, hVopen, hVU⟩ := hIndP.isOpen_iff.1 hUopen
    have himg : ψ '' U =
        (Subtype.val : ↥(P0.subgroupOf L.M) → ↥L.M) ⁻¹' (L.isLevi.proj '' V) := by
      ext q
      constructor
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨incP x, by rw [← hVU] at hxU; exact hxU, rfl⟩
      · rintro ⟨x, hxV, hxq⟩
        have hu : ((q.val : ↥L.M) : ↥d.G)⁻¹ * x.val ∈ L.U := by
          rw [← hxq]; exact L.isLevi.inv_proj_mul_mem x
        have hxP0 : x.val ∈ P0 := by
          have heq : x.val = ((q.val : ↥L.M) : ↥d.G) * (((q.val : ↥L.M) : ↥d.G)⁻¹ * x.val) := by
            group
          rw [heq]
          exact P0.mul_mem (Subgroup.mem_subgroupOf.1 q.property) (hU hu)
        exact ⟨⟨x.val, hxP0⟩, by rw [← hVU]; exact hxV, Subtype.ext hxq⟩
    rw [himg]
    exact (hopen_proj V hVopen).preimage continuous_subtypeVal
  have hInd : Topology.IsInducing φ :=
    Topology.IsInducing.of_comp (f := φ) (g := (Subtype.val : ↥P0 → ↥d.G))
      (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal Topology.IsInducing.subtypeVal
  have hrange : Set.range φ = (Subtype.val : ↥P0 → ↥d.G) ⁻¹' (L.U : Set ↥d.G) := by
    ext x
    exact ⟨by rintro ⟨u, rfl⟩; exact u.property,
      fun hx => ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩⟩
  have hcl : IsClosed (Set.range φ) := by
    rw [hrange]
    exact (d.isClosed_whittU L.FW L.FV).preimage continuous_subtypeVal
  have hSES : TopologicalGroup.IsSES φ ψ :=
    { isClosedEmbedding := ⟨⟨hInd, Subgroup.inclusion_injective hU⟩, hcl⟩
      isOpenQuotientMap := ⟨hsurj, hcont, hopen⟩
      mulExact := fun x => by
        constructor
        · intro hx
          have h1 : L.isLevi.proj ⟨x.val, hP0 x.property⟩ = 1 := congrArg Subtype.val hx
          have hmem : x.val ∈ L.U := by
            have := L.isLevi.inv_proj_mul_mem ⟨x.val, hP0 x.property⟩
            simpa [h1] using this
          exact ⟨⟨x.val, hmem⟩, Subtype.ext rfl⟩
        · rintro ⟨u, rfl⟩
          apply Subtype.ext
          change L.isLevi.proj ⟨u.val, hP0 (hU u.property)⟩ = 1
          simpa using L.isLevi.proj_mul 1 u.property }
  let pP0 : ↥P0 := ⟨(p : ↥d.G), Subgroup.mem_subgroupOf.1 p.property⟩
  have hα : ∀ u : ↥L.U, φ (L.conjU p.val u) = pP0 * φ u * pP0⁻¹ :=
    fun _ => Subtype.ext rfl
  have hψp : ψ pP0 = p := by
    apply Subtype.ext
    change L.isLevi.proj ⟨(p : ↥d.G), hP0 (Subgroup.mem_subgroupOf.1 p.property)⟩ = p.val
    simpa using L.isLevi.proj_mul p.val L.U.one_mem
  have hmod := hSES.modularCharacter_eq_mul_mulEquivHaarChar pP0 (L.conjU p.val) hα
  rw [hψp, L.mulEquivHaarChar_conjU p.val] at hmod
  exact hmod

/-- **`δ_{P₀} = 1` on `L.U`** for any closed subgroup `P₀` containing `L.U`. -/
theorem modularCharacter_P_eq_one_of_mem_U {P0 : Subgroup ↥d.G} (hP0c : IsClosed (P0 : Set ↥d.G))
    [LocallyCompactSpace ↥P0] (hU : L.U ≤ P0) {u : ↥d.G} (hu : u ∈ L.U) :
    Measure.modularCharacter (⟨u, hU hu⟩ : ↥P0) = 1 := by
  obtain ⟨C, hC, hCu⟩ := d.exists_isCompact_zpow_of_mem_whittU hu
  have hC' : IsCompact ((Subtype.val : ↥P0 → ↥d.G) ⁻¹' C) :=
    hP0c.isClosedEmbedding_subtypeVal.isCompact_preimage hC
  exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact
    (K := (Subgroup.zpowers (⟨u, hU hu⟩ : ↥P0)).topologicalClosure)
    (hC'.of_isClosed_subset isClosed_closure
      (closure_minimal (by
        rintro _ ⟨k, rfl⟩
        change (((⟨u, hU hu⟩ : ↥P0) ^ k : ↥P0) : ↥d.G) ∈ C
        rw [Subgroup.coe_zpow]; exact hCu k) hC'.isClosed))
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))

end FlagLeviDatum

end GGPData

end GSpinGGP
