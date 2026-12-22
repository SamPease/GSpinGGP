/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic

/-!
# Equivariant Witt cancellation for semisimple isometries

Over a field `K` of characteristic `0`, let `(V₀, Q₀, T₀)`, `(V₁, Q₁, T₁)`, and `(V₂, Q₂, T₂)`
be finite-dimensional nondegenerate quadratic spaces equipped with semisimple isometries.  If
`T₀ ⊕ T₁` on `Q₀ ⊥ Q₁` and `T₀ ⊕ T₂` on `Q₀ ⊥ Q₂` are conjugate by an isometry, then `T₁` and
`T₂` are conjugate by an isometry `Q₁ ≃qᵢ Q₂` (`exists_isometryEquiv_intertwine_of_prod`;
Milnor, *On isometries of inner product spaces*, Invent. Math. 8 (1969), 83–97, §3; Wall,
*On the axiomatic foundations of the theory of Hermitian forms*, Proc. Cambridge Philos. Soc. 67
(1970)).

The proof inducts on the finite set `F` of monic irreducible factors of the squarefree minimal
polynomials of `T₀, T₁, T₂`, splitting off one primary block `ker A(T)` at a time via
`Module.End.isCompl_ker_aeval_of_isCoprime`:
* conjugate pairs `{p, p*}` (`p ≠ p*`) are paired nondegenerately by `polarBilin` and matched by
  dimension over `AdjoinRoot p` plus the contragredient equivalence
  (`exists_dual_intertwine_of_nondegenerate_pairing`);
* self-reciprocal `p` of degree `1` (`X ± 1`) act by scalars `±1` and cancel by ordinary Witt
  cancellation (`TauCeti.equivalent_of_equivalent_prod`);
* self-reciprocal `p` of degree `≥ 2` give a finite field extension `E = AdjoinRoot p` with
  nontrivial involution `α ↦ α⁻¹`, carry a trace-lifted hermitian form, and cancel by hermitian
  Witt cancellation (`TauCeti.SignedHermitianSpace.equivalent_of_equivalent_prod`).
-/

noncomputable section

open Module Polynomial

namespace GSpinGGP

variable {K : Type*} [Field K]

/-! ## 1. Contragredient of an equivalence between paired spaces -/

private def pairingToDualEquiv
    {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (M : X →ₗ[K] Y →ₗ[K] K)
    (hM₁ : ∀ x, (∀ y, M x y = 0) → x = 0)
    (hM₂ : ∀ y, (∀ x, M x y = 0) → y = 0) :
    Y ≃ₗ[K] Module.Dual K X := by
  have hinj1 : Function.Injective M :=
    (injective_iff_map_eq_zero M).2 fun x hx => hM₁ x fun y => LinearMap.congr_fun hx y
  have hinj2 : Function.Injective M.flip :=
    (injective_iff_map_eq_zero M.flip).2 fun y hy => hM₂ y fun x => LinearMap.congr_fun hy x
  have hle1 : finrank K X ≤ finrank K Y := by
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj1
  have hle2 : finrank K Y ≤ finrank K X := by
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj2
  exact LinearEquiv.ofInjective M.flip hinj2 |>.trans
    (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq
      (by rw [LinearMap.finrank_range_of_inj hinj2, Subspace.dual_finrank_eq]; omega)))

private lemma pairingToDualEquiv_apply
    {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (M : X →ₗ[K] Y →ₗ[K] K) (hM₁ hM₂) (y : Y) (x : X) :
    pairingToDualEquiv M hM₁ hM₂ y x = M x y := rfl

/-- **Contragredient of an equivalence between paired spaces.**  Given nondegenerate pairings
`B : V₁ × V₂ → K` and `B' : W₁ × W₂ → K` of finite-dimensional spaces and a linear equivalence
`φ : V₁ ≃ W₁`, there is a linear equivalence `ψ : V₂ ≃ W₂` satisfying `B' (φ u) (ψ v) = B u v`.
If `(T₁, T₂)` preserves `B`, `(S₁, S₂)` preserves `B'`, and `φ` intertwines `T₁` and `S₁`, then
`ψ` intertwines `T₂` and `S₂`. -/
theorem exists_dual_intertwine_of_nondegenerate_pairing
    {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    {B : V₁ →ₗ[K] V₂ →ₗ[K] K} {B' : W₁ →ₗ[K] W₂ →ₗ[K] K}
    (hB₁ : ∀ u, (∀ v, B u v = 0) → u = 0) (hB₂ : ∀ v, (∀ u, B u v = 0) → v = 0)
    (hB'₁ : ∀ u, (∀ v, B' u v = 0) → u = 0) (hB'₂ : ∀ v, (∀ u, B' u v = 0) → v = 0)
    (φ : V₁ ≃ₗ[K] W₁)
    (T₁ : V₁ ≃ₗ[K] V₁) (T₂ : V₂ ≃ₗ[K] V₂) (S₁ : W₁ ≃ₗ[K] W₁) (S₂ : W₂ ≃ₗ[K] W₂)
    (hT : ∀ u v, B (T₁ u) (T₂ v) = B u v) (hS : ∀ u v, B' (S₁ u) (S₂ v) = B' u v)
    (hφ : ∀ u, φ (T₁ u) = S₁ (φ u)) :
    ∃ ψ : V₂ ≃ₗ[K] W₂, (∀ u v, B' (φ u) (ψ v) = B u v) ∧ ∀ v, ψ (T₂ v) = S₂ (ψ v) := by
  let eB : V₂ ≃ₗ[K] Module.Dual K V₁ := pairingToDualEquiv B hB₁ hB₂
  let eB' : W₂ ≃ₗ[K] Module.Dual K W₁ := pairingToDualEquiv B' hB'₁ hB'₂
  let ψ : V₂ ≃ₗ[K] W₂ := eB.trans (φ.symm.dualMap.trans eB'.symm)
  have hpair : ∀ u v, B' (φ u) (ψ v) = B u v := fun u v => by
    rw [← pairingToDualEquiv_apply B' hB'₁ hB'₂,
      show eB' (ψ v) = φ.symm.dualMap (eB v) from eB'.apply_symm_apply _]
    simp [eB, pairingToDualEquiv_apply]
  refine ⟨ψ, hpair, fun v => sub_eq_zero.1 (hB'₂ _ fun w => ?_)⟩
  rw [map_sub, sub_eq_zero]
  set u := φ.symm w
  have hw : w = φ u := (φ.apply_symm_apply w).symm
  rw [hw, hpair u (T₂ v)]
  have h1 : B u (T₂ v) = B (T₁.symm u) v := by
    have := hT (T₁.symm u) v
    rwa [T₁.apply_symm_apply] at this
  have h2 : φ (T₁.symm u) = S₁.symm (φ u) := by
    apply S₁.injective
    rw [S₁.apply_symm_apply, ← hφ, T₁.apply_symm_apply]
  rw [h1, ← hpair (T₁.symm u) v, h2]
  have := hS (S₁.symm (φ u)) (ψ v)
  rw [S₁.apply_symm_apply] at this
  exact this.symm

/-! ## 2. Reciprocal polynomials and isometry adjointness -/

private lemma eq_zero_of_forall_polarBilin [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) {u : V} (hu : ∀ v, Q.polarBilin u v = 0) : u = 0 := by
  have : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  rw [← Submodule.mem_bot K, ← hQ.radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    LinearMap.mem_ker]
  exact LinearMap.ext hu

private lemma nondegenerate_of_forall_polarBilin [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (h : ∀ u, (∀ v, Q.polarBilin u v = 0) → u = 0) : Q.Nondegenerate := by
  have : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    LinearMap.ker_eq_bot']
  intro u hu
  exact h u fun v => LinearMap.congr_fun hu v

private lemma polarBilin_comm {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u v : V) : Q.polarBilin u v = Q.polarBilin v u := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_comm]

private def recipPoly (p : K[X]) : K[X] :=
  C (p.coeff 0)⁻¹ * p.reverse

private theorem recipPoly_monic {p : K[X]} (h0 : p.coeff 0 ≠ 0) :
    (recipPoly p).Monic := by
  have htrail : p.trailingCoeff = p.coeff 0 := by
    rw [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_eq_zero.2 (Or.inr h0)]
  rw [recipPoly, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.reverse_leadingCoeff, htrail, inv_mul_cancel₀ h0]

private theorem recipPoly_coeff_zero {p : K[X]} (hp : p.Monic) :
    (recipPoly p).coeff 0 = (p.coeff 0)⁻¹ := by
  rw [recipPoly, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse, hp.leadingCoeff, mul_one]

private theorem recipPoly_natDegree {p : K[X]} (h0 : p.coeff 0 ≠ 0) :
    (recipPoly p).natDegree = p.natDegree := by
  have htr : p.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.2 (Or.inr h0)
  rw [recipPoly, Polynomial.natDegree_C_mul (inv_ne_zero h0), Polynomial.reverse_natDegree, htr,
    Nat.sub_zero]

private theorem reverse_reverse_of_coeff_zero_ne_zero {p : K[X]} (h0 : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have htr : p.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.2 (Or.inr h0)
  ext i
  rw [coeff_reverse, coeff_reverse, reverse_natDegree, htr, Nat.sub_zero, revAt_invol]

private theorem recipPoly_recipPoly {p : K[X]} (hp : p.Monic) (h0 : p.coeff 0 ≠ 0) :
    recipPoly (recipPoly p) = p := by
  have h1 : (recipPoly p).coeff 0 = (p.coeff 0)⁻¹ := recipPoly_coeff_zero hp
  rw [recipPoly, h1, inv_inv, recipPoly, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C,
    reverse_reverse_of_coeff_zero_ne_zero h0, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ h0, map_one, one_mul]

private theorem recipPoly_irreducible {p : K[X]} (hp : p.Monic) (hirr : Irreducible p)
    (h0 : p.coeff 0 ≠ 0) : Irreducible (recipPoly p) := by
  have hdeg0 : 0 < p.natDegree := by
    by_contra h
    have hd : p.natDegree = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd
    exact hirr.not_isUnit (hp1 ▸ isUnit_one)
  have hru : ¬ IsUnit (recipPoly p) := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [recipPoly_natDegree h0] at this
    omega
  refine ⟨hru, fun a b hab => ?_⟩
  have ha0 : a.coeff 0 ≠ 0 := fun h => by
    have := congrArg (fun q : K[X] => q.coeff 0) hab
    rw [recipPoly_coeff_zero hp, Polynomial.mul_coeff_zero, h, zero_mul] at this
    exact inv_ne_zero h0 this
  have hb0 : b.coeff 0 ≠ 0 := fun h => by
    have := congrArg (fun q : K[X] => q.coeff 0) hab
    rw [recipPoly_coeff_zero hp, Polynomial.mul_coeff_zero, h, mul_zero] at this
    exact inv_ne_zero h0 this
  have hrev := congrArg (fun q : K[X] => C (p.coeff 0) * q.reverse) hab
  have hlhs : C (p.coeff 0) * (recipPoly p).reverse = p := by
    have := recipPoly_recipPoly hp h0
    rwa [recipPoly, recipPoly_coeff_zero hp, inv_inv] at this
  rw [hlhs, Polynomial.reverse_mul_of_domain, ← mul_assoc] at hrev
  rcases hirr.isUnit_or_isUnit hrev with hu | hu
  · left
    have hca : (C (p.coeff 0) * a.reverse).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_C_mul h0, Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_eq_zero.2 (Or.inr ha0), Nat.sub_zero] at hca
    exact Polynomial.isUnit_iff.2
      ⟨a.coeff 0, isUnit_iff_ne_zero.2 ha0, (Polynomial.eq_C_of_natDegree_eq_zero hca).symm⟩
  · right
    have hcb : b.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_eq_zero.2 (Or.inr hb0), Nat.sub_zero] at hcb
    exact Polynomial.isUnit_iff.2
      ⟨b.coeff 0, isUnit_iff_ne_zero.2 hb0, (Polynomial.eq_C_of_natDegree_eq_zero hcb).symm⟩

private theorem isCoprime_of_monic_irreducible_ne {p q : K[X]}
    (hp : p.Monic) (hq : q.Monic) (hpI : Irreducible p) (hqI : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q := by
  refine hpI.coprime_iff_not_dvd.2 fun hdvd => ?_
  have hass : Associated p q := hpI.associated_of_dvd hqI hdvd
  exact hne (Polynomial.eq_of_monic_of_associated hp hq hass)

section IsometryEnd

variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

private theorem polarBilin_aeval_left (T : Q.IsometryEquiv Q) (f : K[X]) (u v : V) :
    Q.polarBilin (aeval (T.toLinearEquiv : Module.End K V) f u) v =
      Q.polarBilin u (aeval (T.symm.toLinearEquiv : Module.End K V) f v) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul]
    congr 1
    induction n generalizing u v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      have h1 : Q.polarBilin (T ((T.toLinearEquiv.toLinearMap ^ n) u)) v =
          Q.polarBilin ((T.toLinearEquiv.toLinearMap ^ n) u) (T.symm v) := by
        simpa [QuadraticMap.polarBilin_apply_apply] using
          T.polar_apply ((T.toLinearEquiv.toLinearMap ^ n) u) (T.symm v)
      rw [show (T.toLinearEquiv : Module.End K V) ((T.toLinearEquiv.toLinearMap ^ n) u) =
        T ((T.toLinearEquiv.toLinearMap ^ n) u) from rfl, h1, ih]
      rfl

private theorem reverse_eq_sum_range (f : K[X]) :
    f.reverse = ∑ i ∈ Finset.range (f.natDegree + 1),
      C (f.coeff (f.natDegree - i)) * X ^ i := by
  ext i
  have hsum :
      (∑ j ∈ Finset.range (f.natDegree + 1), C (f.coeff (f.natDegree - j)) * X ^ j).coeff i =
      ∑ j ∈ Finset.range (f.natDegree + 1), (C (f.coeff (f.natDegree - j)) * X ^ j).coeff i :=
    map_sum (Polynomial.lcoeff K i) _ _
  rw [hsum]
  by_cases hi : i ≤ f.natDegree
  · rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl, coeff_reverse, revAt_le hi]
    · intro j _ hji; rw [coeff_C_mul_X_pow, ite_eq_right hji.symm]
    · intro hi'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) hi'
  · rw [coeff_reverse, revAt_eq_self_of_lt (Nat.lt_of_not_ge hi),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    rw [coeff_C_mul_X_pow, ite_eq_right (by have := Finset.mem_range.1 hj; omega)]

private theorem aeval_reverse_eq (T : Q.IsometryEquiv Q) (f : K[X]) :
    aeval (T.toLinearEquiv : Module.End K V) f.reverse =
      aeval (T.symm.toLinearEquiv : Module.End K V) f *
        (T.toLinearEquiv : Module.End K V) ^ f.natDegree := by
  have hTinv :
      (T.toLinearEquiv : Module.End K V) * (T.symm.toLinearEquiv : Module.End K V) = 1 := by
    ext x; simp
  have hTinv' :
      (T.symm.toLinearEquiv : Module.End K V) * (T.toLinearEquiv : Module.End K V) = 1 := by
    ext x; simp
  have hcomm :
      Commute (T.toLinearEquiv : Module.End K V) (T.symm.toLinearEquiv : Module.End K V) :=
    hTinv.trans hTinv'.symm
  set d := f.natDegree with hd
  rw [reverse_eq_sum_range f, ← hd]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f, ← hd]
  rw [map_sum, map_sum, Finset.sum_mul]
  rw [← Finset.sum_range_reflect (fun i =>
    aeval (T.symm.toLinearEquiv : Module.End K V) (C (f.coeff i) * X ^ i) *
      (T.toLinearEquiv : Module.End K V) ^ d) (d + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hile : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [Nat.add_sub_cancel, map_mul, aeval_C, map_pow, aeval_X, mul_assoc]
  congr 1
  have hpow : (T.symm.toLinearEquiv : Module.End K V) ^ (d - i) *
      (T.toLinearEquiv : Module.End K V) ^ d =
      (T.toLinearEquiv : Module.End K V) ^ i := by
    have hsplit : d = (d - i) + i := (Nat.sub_add_cancel hile).symm
    conv_lhs => arg 2; rw [hsplit, pow_add]
    rw [← mul_assoc, ← hcomm.symm.mul_pow, hTinv', one_pow, one_mul]
  exact hpow.symm

private theorem polarBilin_eq_zero_of_isCoprime_recipPoly (T : Q.IsometryEquiv Q)
    {p q : K[X]} (hcop : IsCoprime (recipPoly p) q)
    {u v : V} (hu : aeval (T.toLinearEquiv : Module.End K V) p u = 0)
    (hv : aeval (T.toLinearEquiv : Module.End K V) q v = 0) :
    Q.polarBilin u v = 0 := by
  set t : Module.End K V := T.toLinearEquiv.toLinearMap
  have hperp : ∀ w : V, Q.polarBilin u (aeval t (recipPoly p) w) = 0 := by
    intro w
    rw [recipPoly, map_mul, aeval_C, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, aeval_reverse_eq, mul_apply_eq_comp,
      ← polarBilin_aeval_left, hu, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_zero_left, smul_zero]
  obtain ⟨a, b, hab⟩ := hcop
  have hv' : v = aeval t (recipPoly p) (aeval t a v) := by
    have h1 := congrArg (fun r => aeval t r v) hab
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, one_apply_eq_self,
      mul_apply_eq_comp] at h1
    have hcomm : aeval t a * aeval t (recipPoly p) = aeval t (recipPoly p) * aeval t a := by
      rw [← map_mul, ← map_mul, mul_comm]
    have h2 : aeval t a (aeval t (recipPoly p) v) = aeval t (recipPoly p) (aeval t a v) := by
      rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp]
    rw [h2, hv, map_zero, add_zero] at h1
    exact h1.symm
  rw [hv']
  exact hperp _

end IsometryEnd

/-! ## 3. `AdjoinRoot p`-module structure and orthogonal splitting helpers -/

private def endAlgHomOfAevalZero {V : Type*} [AddCommGroup V] [Module K V]
    {p : K[X]} (T : Module.End K V) (hTp : aeval T p = 0) :
    AdjoinRoot p →ₐ[K] Module.End K V :=
  Ideal.Quotient.liftₐ (Ideal.span {p}) (aeval T) fun g hg => by
    rcases Ideal.mem_span_singleton.1 hg with ⟨y, rfl⟩
    rw [map_mul, hTp, zero_mul]

private lemma endAlgHomOfAevalZero_root {V : Type*} [AddCommGroup V] [Module K V]
    {p : K[X]} (T : Module.End K V) (hTp : aeval T p = 0) :
    endAlgHomOfAevalZero T hTp (AdjoinRoot.root p) = T := by
  change aeval T X = T
  exact aeval_X T

private def isometryEquivProdOfIsCompl {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {U W : Submodule K V} (hc : IsCompl U W)
    (horth : ∀ u ∈ U, ∀ w ∈ W, Q.polarBilin u w = 0) :
    ((Q.comp U.subtype).prod (Q.comp W.subtype)).IsometryEquiv Q where
  toLinearEquiv := Submodule.prodEquivOfIsCompl U W hc
  map_app' x := by
    change Q (x.1.val + x.2.val) = Q x.1.val + Q x.2.val
    rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
      horth x.1.val x.1.property x.2.val x.2.property, add_zero]

private theorem nondegenerate_comp_of_isCompl [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {U W : Submodule K V}
    (hc : IsCompl U W) (horth : ∀ u ∈ U, ∀ w ∈ W, Q.polarBilin u w = 0) :
    (Q.comp U.subtype).Nondegenerate :=
  nondegenerate_of_forall_polarBilin fun u hu => Subtype.ext <|
    eq_zero_of_forall_polarBilin hQ fun v => by
      have hv : v ∈ U ⊔ W := hc.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.1 hv with ⟨u', hu', w', hw', rfl⟩
      rw [map_add, horth u.val u.property w' hw', add_zero]
      exact hu ⟨u', hu'⟩

private def restrictIsometryEquiv {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (T : Q.IsometryEquiv Q)
    {U : Submodule K V} (hU : ∀ u ∈ U, T u ∈ U) (hUs : ∀ u ∈ U, T.symm u ∈ U) :
    (Q.comp U.subtype).IsometryEquiv (Q.comp U.subtype) where
  toLinearEquiv :=
    { toFun := fun u => ⟨T u.val, hU u.val u.property⟩
      invFun := fun u => ⟨T.symm u.val, hUs u.val u.property⟩
      map_add' := fun u v => Subtype.ext (map_add T u.val v.val)
      map_smul' := fun c u => Subtype.ext (map_smul T c u.val)
      left_inv := fun u => Subtype.ext (T.symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext (T.apply_symm_apply u.val) }
  map_app' u := T.map_app u.val

private theorem aeval_symm_ker {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (T : Q.IsometryEquiv Q) (A : K[X]) :
    ∀ u ∈ LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) A),
      T.symm u ∈ LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) A) := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have hcomm : (T.toLinearEquiv : Module.End K V) ∘ₗ (T.symm.toLinearEquiv : Module.End K V) =
      (T.symm.toLinearEquiv : Module.End K V) ∘ₗ (T.toLinearEquiv : Module.End K V) := by
    ext x; simp
  have h1 := Module.End.aeval_comp_of_comp_eq hcomm A
  have h2 := LinearMap.congr_fun h1 u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    QuadraticMap.IsometryEquiv.coe_toLinearEquiv] at h2
  rw [h2, hu, map_zero]

private def kerIsometryEquiv {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (T : Q.IsometryEquiv Q) (A : K[X]) :
    (Q.comp (LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) A)).subtype).IsometryEquiv
      (Q.comp (LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) A)).subtype) :=
  restrictIsometryEquiv T (Module.End.mapsTo_ker_aeval (T.toLinearEquiv : Module.End K V) A)
    (aeval_symm_ker T A)

private theorem aeval_kerIsometryEquiv {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (T : Q.IsometryEquiv Q) (A : K[X]) :
    aeval ((kerIsometryEquiv T A).toLinearEquiv.toLinearMap :
      Module.End K (LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) A))) A = 0 := by
  have heq : ((kerIsometryEquiv T A).toLinearEquiv.toLinearMap :
      Module.End K (LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) A))) =
      (T.toLinearEquiv : Module.End K V).restrict
        (Module.End.mapsTo_ker_aeval (T.toLinearEquiv : Module.End K V) A) := by
    ext u; rfl
  rw [heq]
  exact Module.End.aeval_restrict_ker_aeval _ A

private def prodCongrIsometryEquiv {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    {R₁ : QuadraticForm K W₁} {R₂ : QuadraticForm K W₂}
    (e₁ : Q₁.IsometryEquiv R₁) (e₂ : Q₂.IsometryEquiv R₂) :
    (Q₁.prod Q₂).IsometryEquiv (R₁.prod R₂) where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_app' x := by simp [QuadraticMap.prod_apply, e₁.map_app, e₂.map_app]

private theorem aeval_prodIsometryEquiv {V₀ V₁ : Type*} [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁] {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁}
    (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (f : K[X]) (x : V₀ × V₁) :
    aeval ((prodCongrIsometryEquiv T₀ T₁).toLinearEquiv : Module.End K (V₀ × V₁)) f x =
      (aeval (T₀.toLinearEquiv : Module.End K V₀) f x.1,
        aeval (T₁.toLinearEquiv : Module.End K V₁) f x.2) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq, Prod.mk_add_mk]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    have hpow : ∀ m : ℕ, (((prodCongrIsometryEquiv T₀ T₁).toLinearEquiv.toLinearMap :
        Module.End K (V₀ × V₁)) ^ m) x =
        ((((T₀.toLinearEquiv.toLinearMap : Module.End K V₀) ^ m)) x.1,
          (((T₁.toLinearEquiv.toLinearMap : Module.End K V₁) ^ m)) x.2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          mul_apply_eq_comp, ih]
        rfl
    rw [hpow n, Prod.smul_mk]

private def restrictProdIntertwine
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂)
    (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂))
    (he : ∀ x, e (T₀ x.1, T₁ x.2) = (T₀ (e x).1, T₂ (e x).2))
    (A : K[X]) :
    ((Q₀.comp (LinearMap.ker (aeval (T₀.toLinearEquiv : Module.End K V₀) A)).subtype).prod
      (Q₁.comp (LinearMap.ker
        (aeval (T₁.toLinearEquiv : Module.End K V₁) A)).subtype)).IsometryEquiv
    ((Q₀.comp (LinearMap.ker (aeval (T₀.toLinearEquiv : Module.End K V₀) A)).subtype).prod
      (Q₂.comp (LinearMap.ker
        (aeval (T₂.toLinearEquiv : Module.End K V₂) A)).subtype)) := by
  have he_lin : ((prodCongrIsometryEquiv T₀ T₂).toLinearEquiv : Module.End K (V₀ × V₂)) ∘ₗ
      e.toLinearEquiv.toLinearMap =
      e.toLinearEquiv.toLinearMap ∘ₗ
        ((prodCongrIsometryEquiv T₀ T₁).toLinearEquiv : Module.End K (V₀ × V₁)) :=
    LinearMap.ext fun x => (he x).symm
  have hes_lin : ((prodCongrIsometryEquiv T₀ T₁).toLinearEquiv : Module.End K (V₀ × V₁)) ∘ₗ
      e.symm.toLinearEquiv.toLinearMap =
      e.symm.toLinearEquiv.toLinearMap ∘ₗ
        ((prodCongrIsometryEquiv T₀ T₂).toLinearEquiv : Module.End K (V₀ × V₂)) :=
    LinearMap.ext fun y => by
      apply e.injective
      change e (T₀ (e.symm y).1, T₁ (e.symm y).2) = e (e.symm (T₀ y.1, T₂ y.2))
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
  have hmap : ∀ (u : LinearMap.ker (aeval (T₀.toLinearEquiv : Module.End K V₀) A))
      (v : LinearMap.ker (aeval (T₁.toLinearEquiv : Module.End K V₁) A)),
      (e (u.val, v.val)).1 ∈ LinearMap.ker (aeval (T₀.toLinearEquiv : Module.End K V₀) A) ∧
      (e (u.val, v.val)).2 ∈ LinearMap.ker (aeval (T₂.toLinearEquiv : Module.End K V₂) A) := by
    intro u v
    have h1 := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq he_lin A) (u.val, v.val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      QuadraticMap.IsometryEquiv.coe_toLinearEquiv, aeval_prodIsometryEquiv,
      LinearMap.mem_ker.1 u.property, LinearMap.mem_ker.1 v.property] at h1
    rw [show (e (0, 0) : V₀ × V₂) = (0, 0) from map_zero e] at h1
    exact ⟨LinearMap.mem_ker.2 (congrArg Prod.fst h1), LinearMap.mem_ker.2 (congrArg Prod.snd h1)⟩
  have hmaps : ∀ (u : LinearMap.ker (aeval (T₀.toLinearEquiv : Module.End K V₀) A))
      (w : LinearMap.ker (aeval (T₂.toLinearEquiv : Module.End K V₂) A)),
      (e.symm (u.val, w.val)).1 ∈ LinearMap.ker (aeval (T₀.toLinearEquiv : Module.End K V₀) A) ∧
      (e.symm (u.val, w.val)).2 ∈ LinearMap.ker (aeval (T₁.toLinearEquiv : Module.End K V₁) A) := by
    intro u w
    have h1 := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq hes_lin A) (u.val, w.val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      QuadraticMap.IsometryEquiv.coe_toLinearEquiv, aeval_prodIsometryEquiv,
      LinearMap.mem_ker.1 u.property, LinearMap.mem_ker.1 w.property] at h1
    rw [show (e.symm (0, 0) : V₀ × V₁) = (0, 0) from map_zero e.symm] at h1
    exact ⟨LinearMap.mem_ker.2 (congrArg Prod.fst h1), LinearMap.mem_ker.2 (congrArg Prod.snd h1)⟩
  exact
    { toLinearEquiv :=
        { toFun := fun p =>
            (⟨(e (p.1.val, p.2.val)).1, (hmap p.1 p.2).1⟩,
              ⟨(e (p.1.val, p.2.val)).2, (hmap p.1 p.2).2⟩)
          invFun := fun q =>
            (⟨(e.symm (q.1.val, q.2.val)).1, (hmaps q.1 q.2).1⟩,
              ⟨(e.symm (q.1.val, q.2.val)).2, (hmaps q.1 q.2).2⟩)
          map_add' := fun p₁ p₂ => Prod.ext
            (Subtype.ext (congrArg Prod.fst
              (map_add e (p₁.1.val, p₁.2.val) (p₂.1.val, p₂.2.val))))
            (Subtype.ext (congrArg Prod.snd
              (map_add e (p₁.1.val, p₁.2.val) (p₂.1.val, p₂.2.val))))
          map_smul' := fun c p => Prod.ext
            (Subtype.ext (congrArg Prod.fst (map_smul e c (p.1.val, p.2.val))))
            (Subtype.ext (congrArg Prod.snd (map_smul e c (p.1.val, p.2.val))))
          left_inv := fun p => Prod.ext
            (Subtype.ext (congrArg Prod.fst (e.symm_apply_apply (p.1.val, p.2.val))))
            (Subtype.ext (congrArg Prod.snd (e.symm_apply_apply (p.1.val, p.2.val))))
          right_inv := fun q => Prod.ext
            (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (q.1.val, q.2.val))))
            (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (q.1.val, q.2.val)))) }
      map_app' := fun p => e.map_app (p.1.val, p.2.val) }

/-! ## 4. Single-block cancellation cases -/

/-! ### Case 1: conjugate pair `p ≠ recipPoly p` -/

private lemma quadratic_eq_zero_of_polarBilin_self [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (v : V)
    (hv : Q.polarBilin v v = 0) : Q v = 0 := by
  have h2 : (2 : K) * Q v = 0 := by
    have h := QuadraticMap.polar_self Q v
    rw [← QuadraticMap.polarBilin_apply_apply] at h
    simpa [hv, two_mul] using h.symm
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

private theorem exists_isometryEquiv_intertwine_of_prod_pair [CharZero K]
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate)
    (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂)
    {p : K[X]} (hp : p.Monic) (hirr : Irreducible p) (h0 : p.coeff 0 ≠ 0)
    (hne : recipPoly p ≠ p)
    (hA₁ : aeval (T₁.toLinearEquiv : Module.End K V₁) (p * recipPoly p) = 0)
    (hA₂ : aeval (T₂.toLinearEquiv : Module.End K V₂) (p * recipPoly p) = 0)
    (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂))
    (he : ∀ x, e (T₀ x.1, T₁ x.2) = (T₀ (e x).1, T₂ (e x).2)) :
    ∃ g : Q₁.IsometryEquiv Q₂, ∀ x, g (T₁ x) = T₂ (g x) := by
  -- Step 1: Split `V_i = U_i ⊕ W_i` with `U_i = ker p(T_i)`, `W_i = ker p*(T_i)`.
  have : Fact (Irreducible p) := ⟨hirr⟩
  let E := AdjoinRoot p
  have : FiniteDimensional K E := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hrm : (recipPoly p).Monic := recipPoly_monic h0
  have hri : Irreducible (recipPoly p) := recipPoly_irreducible hp hirr h0
  have hcop : IsCoprime p (recipPoly p) :=
    isCoprime_of_monic_irreducible_ne hp hrm hirr hri hne.symm
  have hc₁ := Module.End.isCompl_ker_aeval_of_isCoprime hcop hA₁
  have hc₂ := Module.End.isCompl_ker_aeval_of_isCoprime hcop hA₂
  set U₁ := LinearMap.ker (aeval (T₁.toLinearEquiv : Module.End K V₁) p)
  set U₂ := LinearMap.ker (aeval (T₂.toLinearEquiv : Module.End K V₂) p)
  set W₁ := LinearMap.ker (aeval (T₁.toLinearEquiv : Module.End K V₁) (recipPoly p))
  set W₂ := LinearMap.ker (aeval (T₂.toLinearEquiv : Module.End K V₂) (recipPoly p))
  -- Step 2: Match `U₁ ≃ U₂` as `E`-vector spaces via equal `K`-dimensions from `e|_{ker p}`.
  have heU := (restrictProdIntertwine T₀ T₁ T₂ e he p).toLinearEquiv
  have hdimK : finrank K U₁ = finrank K U₂ := by
    have h := LinearEquiv.finrank_eq heU
    rw [Module.finrank_prod, Module.finrank_prod] at h
    exact Nat.add_left_cancel h
  let hA₁U := aeval_kerIsometryEquiv T₁ p
  let hA₂U := aeval_kerIsometryEquiv T₂ p
  let _ : Module E U₁ := Module.compHom U₁
    (endAlgHomOfAevalZero (kerIsometryEquiv T₁ p).toLinearEquiv.toLinearMap hA₁U).toRingHom
  let _ : Module E U₂ := Module.compHom U₂
    (endAlgHomOfAevalZero (kerIsometryEquiv T₂ p).toLinearEquiv.toLinearMap hA₂U).toRingHom
  have : IsScalarTower K E U₁ := IsScalarTower.of_algebraMap_smul fun c u => by
    change endAlgHomOfAevalZero _ hA₁U (algebraMap K E c) u = c • u
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  have : IsScalarTower K E U₂ := IsScalarTower.of_algebraMap_smul fun c u => by
    change endAlgHomOfAevalZero _ hA₂U (algebraMap K E c) u = c • u
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  have : FiniteDimensional E U₁ := Module.Finite.of_restrictScalars_finite K E U₁
  have : FiniteDimensional E U₂ := Module.Finite.of_restrictScalars_finite K E U₂
  have hdimE : finrank E U₁ = finrank E U₂ := by
    have h1 := Module.finrank_mul_finrank K E U₁
    have h2 := Module.finrank_mul_finrank K E U₂
    have hpos : 0 < finrank K E := Module.finrank_pos
    nlinarith
  let φE : U₁ ≃ₗ[E] U₂ := LinearEquiv.ofFinrankEq U₁ U₂ hdimE
  let φ : U₁ ≃ₗ[K] U₂ := φE.restrictScalars K
  have hφ : ∀ u : U₁, φ (kerIsometryEquiv T₁ p u) = kerIsometryEquiv T₂ p (φ u) := fun u => by
    have h1 : kerIsometryEquiv T₁ p u = AdjoinRoot.root p • u := by
      change _ = endAlgHomOfAevalZero _ hA₁U (AdjoinRoot.root p) u
      rw [endAlgHomOfAevalZero_root]; rfl
    have h2 : kerIsometryEquiv T₂ p (φ u) = AdjoinRoot.root p • φ u := by
      change _ = endAlgHomOfAevalZero _ hA₂U (AdjoinRoot.root p) (φ u)
      rw [endAlgHomOfAevalZero_root]; rfl
    rw [h1, h2]
    exact φE.map_smul (AdjoinRoot.root p) u
  -- Step 3: Both `U_i` and `W_i` are totally isotropic; take the contragredient `ψ : W₁ ≃ W₂`.
  have hU₁_iso : ∀ u u' : U₁, Q₁.polarBilin u.val u'.val = 0 := fun u u' =>
    polarBilin_eq_zero_of_isCoprime_recipPoly T₁ hcop.symm (LinearMap.mem_ker.1 u.property)
      (LinearMap.mem_ker.1 u'.property)
  have hW₁_iso : ∀ w w' : W₁, Q₁.polarBilin w.val w'.val = 0 := fun w w' =>
    polarBilin_eq_zero_of_isCoprime_recipPoly T₁
      (by rw [recipPoly_recipPoly hp h0]; exact hcop)
      (LinearMap.mem_ker.1 w.property) (LinearMap.mem_ker.1 w'.property)
  have hU₂_iso : ∀ u u' : U₂, Q₂.polarBilin u.val u'.val = 0 := fun u u' =>
    polarBilin_eq_zero_of_isCoprime_recipPoly T₂ hcop.symm (LinearMap.mem_ker.1 u.property)
      (LinearMap.mem_ker.1 u'.property)
  have hW₂_iso : ∀ w w' : W₂, Q₂.polarBilin w.val w'.val = 0 := fun w w' =>
    polarBilin_eq_zero_of_isCoprime_recipPoly T₂
      (by rw [recipPoly_recipPoly hp h0]; exact hcop)
      (LinearMap.mem_ker.1 w.property) (LinearMap.mem_ker.1 w'.property)
  let B₁ : U₁ →ₗ[K] W₁ →ₗ[K] K := Q₁.polarBilin.compl₁₂ U₁.subtype W₁.subtype
  let B₂ : U₂ →ₗ[K] W₂ →ₗ[K] K := Q₂.polarBilin.compl₁₂ U₂.subtype W₂.subtype
  have hB₁_1 : ∀ u : U₁, (∀ w : W₁, B₁ u w = 0) → u = 0 := fun u hu => Subtype.ext <|
    eq_zero_of_forall_polarBilin hQ₁ fun v => by
      rcases Submodule.mem_sup.1 (hc₁.codisjoint.eq_top.symm ▸ Submodule.mem_top : v ∈ U₁ ⊔ W₁)
        with ⟨u', hu', w', hw', rfl⟩
      rw [map_add, hU₁_iso u ⟨u', hu'⟩, zero_add]
      exact hu ⟨w', hw'⟩
  have hB₁_2 : ∀ w : W₁, (∀ u : U₁, B₁ u w = 0) → w = 0 := fun w hw => Subtype.ext <|
    eq_zero_of_forall_polarBilin hQ₁ fun v => by
      rcases Submodule.mem_sup.1 (hc₁.codisjoint.eq_top.symm ▸ Submodule.mem_top : v ∈ U₁ ⊔ W₁)
        with ⟨u', hu', w', hw', rfl⟩
      rw [map_add, polarBilin_comm, hW₁_iso w ⟨w', hw'⟩, add_zero]
      exact hw ⟨u', hu'⟩
  have hB₂_1 : ∀ u : U₂, (∀ w : W₂, B₂ u w = 0) → u = 0 := fun u hu => Subtype.ext <|
    eq_zero_of_forall_polarBilin hQ₂ fun v => by
      rcases Submodule.mem_sup.1 (hc₂.codisjoint.eq_top.symm ▸ Submodule.mem_top : v ∈ U₂ ⊔ W₂)
        with ⟨u', hu', w', hw', rfl⟩
      rw [map_add, hU₂_iso u ⟨u', hu'⟩, zero_add]
      exact hu ⟨w', hw'⟩
  have hB₂_2 : ∀ w : W₂, (∀ u : U₂, B₂ u w = 0) → w = 0 := fun w hw => Subtype.ext <|
    eq_zero_of_forall_polarBilin hQ₂ fun v => by
      rcases Submodule.mem_sup.1 (hc₂.codisjoint.eq_top.symm ▸ Submodule.mem_top : v ∈ U₂ ⊔ W₂)
        with ⟨u', hu', w', hw', rfl⟩
      rw [map_add, polarBilin_comm, hW₂_iso w ⟨w', hw'⟩, add_zero]
      exact hw ⟨u', hu'⟩
  obtain ⟨ψ, hpair, hψ⟩ := exists_dual_intertwine_of_nondegenerate_pairing
    hB₁_1 hB₁_2 hB₂_1 hB₂_2 φ
    (kerIsometryEquiv T₁ p).toLinearEquiv (kerIsometryEquiv T₁ (recipPoly p)).toLinearEquiv
    (kerIsometryEquiv T₂ p).toLinearEquiv (kerIsometryEquiv T₂ (recipPoly p)).toLinearEquiv
    (fun u w => T₁.polar_apply u.val w.val) (fun u w => T₂.polar_apply u.val w.val) hφ
  -- Step 4: Assemble `g = φ ⊕ ψ : Q₁ ≃qᵢ Q₂`.
  let e₁ : (U₁ × W₁) ≃ₗ[K] V₁ := Submodule.prodEquivOfIsCompl U₁ W₁ hc₁
  let e₂ : (U₂ × W₂) ≃ₗ[K] V₂ := Submodule.prodEquivOfIsCompl U₂ W₂ hc₂
  let gLin : V₁ ≃ₗ[K] V₂ := e₁.symm.trans ((φ.prodCongr ψ).trans e₂)
  have hg_apply : ∀ (u : U₁) (w : W₁), gLin (u.val + w.val) = (φ u).val + (ψ w).val :=
    fun u w => by
      change e₂ (φ (e₁.symm (e₁ (u, w))).1, ψ (e₁.symm (e₁ (u, w))).2) = (φ u).val + (ψ w).val
      rw [e₁.symm_apply_apply]
      rfl
  refine ⟨⟨gLin, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨⟨u, w⟩, rfl⟩ := e₁.surjective x
    change Q₂ (gLin (u.val + w.val)) = Q₁ (u.val + w.val)
    rw [hg_apply, QuadraticMap.map_add Q₂, QuadraticMap.map_add Q₁,
      quadratic_eq_zero_of_polarBilin_self Q₁ u.val (hU₁_iso u u),
      quadratic_eq_zero_of_polarBilin_self Q₁ w.val (hW₁_iso w w),
      quadratic_eq_zero_of_polarBilin_self Q₂ (φ u).val (hU₂_iso (φ u) (φ u)),
      quadratic_eq_zero_of_polarBilin_self Q₂ (ψ w).val (hW₂_iso (ψ w) (ψ w)),
      zero_add, zero_add, zero_add,
      ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
    exact hpair u w
  · obtain ⟨⟨u, w⟩, rfl⟩ := e₁.surjective x
    change gLin (T₁ (u.val + w.val)) = T₂ (gLin (u.val + w.val))
    rw [map_add T₁, hg_apply, map_add T₂]
    have h1 : T₁ u.val = (kerIsometryEquiv T₁ p u).val := rfl
    have h2 : T₁ w.val = (kerIsometryEquiv T₁ (recipPoly p) w).val := rfl
    rw [h1, h2, hg_apply, hφ]
    exact congrArg₂ (· + ·) rfl (congrArg Subtype.val (hψ w))

/-! ### Case 2: `recipPoly p = p` and `p.natDegree = 1` -/

private theorem exists_isometryEquiv_intertwine_of_prod_deg_one [CharZero K]
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.Nondegenerate)
    (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂)
    {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = 1)
    (hA₁ : aeval (T₁.toLinearEquiv : Module.End K V₁) p = 0)
    (hA₂ : aeval (T₂.toLinearEquiv : Module.End K V₂) p = 0)
    (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂)) :
    ∃ g : Q₁.IsometryEquiv Q₂, ∀ x, g (T₁ x) = T₂ (g x) := by
  have : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  obtain ⟨g⟩ := TauCeti.equivalent_of_equivalent_prod hQ₀ ⟨e⟩
  have hp_eq : p = X + C (p.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · change p.coeff 1 = (X + C (p.coeff 0)).coeff 1
      rw [← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff, hdeg, Polynomial.coeff_add,
        Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
    · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ,
        ite_eq_right (by omega), add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hT₁ : ∀ x, T₁ x = (-p.coeff 0) • x := fun x => by
    have := LinearMap.congr_fun hA₁ x
    rw [hp_eq, map_add, aeval_X, aeval_C, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this |>.trans (neg_smul _ _).symm
  have hT₂ : ∀ y, T₂ y = (-p.coeff 0) • y := fun y => by
    have := LinearMap.congr_fun hA₂ y
    rw [hp_eq, map_add, aeval_X, aeval_C, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this |>.trans (neg_smul _ _).symm
  exact ⟨g, fun x => by rw [hT₁, hT₂, map_smul]⟩

/-! ### Case 3: `recipPoly p = p` and `2 ≤ p.natDegree` (Hermitian Witt cancellation) -/

private theorem eval₂_reverse_inv {E : Type*} [Field E] (i : K →+* E) (f : K[X])
    {α : E} (hα : α ≠ 0) :
    f.reverse.eval₂ i α⁻¹ = α⁻¹ ^ f.natDegree * f.eval₂ i α := by
  set d := f.natDegree with hd
  rw [reverse_eq_sum_range f, ← hd]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f, ← hd]
  change Polynomial.eval₂RingHom i α⁻¹ _ = α⁻¹ ^ d * Polynomial.eval₂RingHom i α _
  rw [map_sum, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k =>
    α⁻¹ ^ d * Polynomial.eval₂RingHom i α (C (f.coeff k) * X ^ k)) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Nat.add_sub_cancel, Polynomial.coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow]
  have hpow : α⁻¹ ^ d * α ^ (d - k) = α⁻¹ ^ k := by
    have hsplit : d = (d - k) + k := (Nat.sub_add_cancel hkle).symm
    conv_lhs => arg 1; rw [hsplit, pow_add]
    rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hα, one_pow, one_mul]
  rw [← mul_left_comm, hpow, mul_comm]

private def selfRecipInvolution {p : K[X]} [Fact (Irreducible p)] (hp : p.Monic)
    (h0 : p.coeff 0 ≠ 0) (hself : recipPoly p = p) (hdeg : 2 ≤ p.natDegree) :
    AdjoinRoot p ≃ₐ[K] AdjoinRoot p := by
  have hα0 : AdjoinRoot.root p ≠ 0 := fun h => by
    have h1 := AdjoinRoot.eval₂_root p
    rw [h, eval₂_at_zero] at h1
    exact h0 ((AdjoinRoot.of.injective_of_monic_of_degree_pos hp
      (by rw [Polynomial.degree_eq_natDegree hp.ne_zero]
          exact_mod_cast (by omega : 0 < p.natDegree)))
      (by simpa using h1))
  have hαinv : p.eval₂ (Algebra.ofId K (AdjoinRoot p)) (AdjoinRoot.root p)⁻¹ = 0 := by
    have hr := eval₂_reverse_inv (AdjoinRoot.of p) p hα0
    rw [AdjoinRoot.eval₂_root, mul_zero] at hr
    have hmul : p = C (p.coeff 0)⁻¹ * p.reverse := hself.symm
    change p.eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p)⁻¹ = 0
    conv_lhs => arg 3; rw [hmul]
    rw [eval₂_mul, hr, mul_zero]
  let σHom : AdjoinRoot p →ₐ[K] AdjoinRoot p :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId K (AdjoinRoot p)) (AdjoinRoot.root p)⁻¹ hαinv
  have hσα : σHom (AdjoinRoot.root p) = (AdjoinRoot.root p)⁻¹ :=
    AdjoinRoot.liftAlgHom_root p _ _ _
  have hcomp : σHom.comp σHom = AlgHom.id K (AdjoinRoot p) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply, hσα, map_inv₀, hσα, inv_inv]
  exact AlgEquiv.ofAlgHom σHom σHom hcomp hcomp

private lemma selfRecipInvolution_root {p : K[X]} [Fact (Irreducible p)] (hp : p.Monic)
    (h0 : p.coeff 0 ≠ 0) (hself : recipPoly p = p) (hdeg : 2 ≤ p.natDegree) :
    selfRecipInvolution hp h0 hself hdeg (AdjoinRoot.root p) = (AdjoinRoot.root p)⁻¹ := by
  simp [selfRecipInvolution]

private lemma selfRecipInvolution_invol {p : K[X]} [Fact (Irreducible p)] (hp : p.Monic)
    (h0 : p.coeff 0 ≠ 0) (hself : recipPoly p = p) (hdeg : 2 ≤ p.natDegree) (z : AdjoinRoot p) :
    selfRecipInvolution hp h0 hself hdeg (selfRecipInvolution hp h0 hself hdeg z) = z :=
  AlgEquiv.symm_apply_apply (selfRecipInvolution hp h0 hself hdeg) z

private lemma selfRecipInvolution_ne_id {p : K[X]} [Fact (Irreducible p)] (hp : p.Monic)
    (h0 : p.coeff 0 ≠ 0) (hself : recipPoly p = p) (hdeg : 2 ≤ p.natDegree) :
    ∃ z : AdjoinRoot p, selfRecipInvolution hp h0 hself hdeg z ≠ z := by
  have hirr : Irreducible p := Fact.out
  have hα0 : AdjoinRoot.root p ≠ 0 := fun h => by
    have h1 := AdjoinRoot.eval₂_root p
    rw [h, eval₂_at_zero] at h1
    exact h0 ((AdjoinRoot.of.injective_of_monic_of_degree_pos hp
      (by rw [Polynomial.degree_eq_natDegree hp.ne_zero]
          exact_mod_cast (by omega : 0 < p.natDegree)))
      (by simpa using h1))
  refine ⟨AdjoinRoot.root p, fun h => ?_⟩
  rw [selfRecipInvolution_root] at h
  have hsq : (AdjoinRoot.root p) ^ 2 = 1 := by
    rw [sq]
    conv_lhs => arg 2; rw [← h]
    exact mul_inv_cancel₀ hα0
  have hdvd : p ∣ (X ^ 2 - 1 : K[X]) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one]
    change (AdjoinRoot.root p) ^ 2 - 1 = 0
    rw [hsq, sub_self]
  have hfact : (X ^ 2 - 1 : K[X]) = (X - C 1) * (X - C (-1)) := by
    simp [sub_eq_add_neg]; ring
  rw [hfact] at hdvd
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr).dvd_or_dvd hdvd with h1 | h1
  · have := Polynomial.natDegree_le_of_dvd h1 (Polynomial.X_sub_C_ne_zero 1)
    rw [Polynomial.natDegree_X_sub_C] at this; omega
  · have := Polynomial.natDegree_le_of_dvd h1 (Polynomial.X_sub_C_ne_zero (-1))
    rw [Polynomial.natDegree_X_sub_C] at this; omega

private def traceHermitianSpace [CharZero K] {p : K[X]} [Fact (Irreducible p)]
    (hp : p.Monic) (h0 : p.coeff 0 ≠ 0) (hself : recipPoly p = p) (hdeg : 2 ≤ p.natDegree)
    {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (T : Q.IsometryEquiv Q)
    (hTp : aeval (T.toLinearEquiv : Module.End K V) p = 0) :
    letI : Module (AdjoinRoot p) V :=
      Module.compHom V (endAlgHomOfAevalZero (T.toLinearEquiv : Module.End K V) hTp).toRingHom
    TauCeti.SignedHermitianSpace (AdjoinRoot p) V
      (selfRecipInvolution hp h0 hself hdeg).toAlgHom.toRingHom 1 := by
  -- Step 1: Set up `E = AdjoinRoot p`, the involution `σ`, and the trace pairing `E ≃ Dual K E`.
  let E := AdjoinRoot p
  haveI : FiniteDimensional K E :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).finite
  let σEquiv := selfRecipInvolution hp h0 hself hdeg
  let σ : E →+* E := σEquiv.toAlgHom.toRingHom
  have hσα : σ (AdjoinRoot.root p) = (AdjoinRoot.root p)⁻¹ :=
    selfRecipInvolution_root hp h0 hself hdeg
  have hσ_invol : ∀ z : E, σ (σ z) = z := selfRecipInvolution_invol hp h0 hself hdeg
  have hα0 : AdjoinRoot.root p ≠ 0 := fun h => by
    have h1 := AdjoinRoot.eval₂_root p
    rw [h, eval₂_at_zero] at h1
    exact h0 ((AdjoinRoot.of.injective_of_monic_of_degree_pos hp
      (by rw [Polynomial.degree_eq_natDegree hp.ne_zero]
          exact_mod_cast (by omega : 0 < p.natDegree)))
      (by simpa using h1))
  have htr_ne : Algebra.trace K E ≠ 0 := fun h0' => by
    have h1 := LinearMap.congr_fun h0' (1 : E)
    rw [Algebra.trace_apply, map_one, LinearMap.trace_one, LinearMap.zero_apply] at h1
    have hpos : 0 < finrank K E := Module.finrank_pos
    exact (Nat.cast_ne_zero.2 hpos.ne') h1
  have htr_nd : (Algebra.traceForm K E).Nondegenerate :=
    ((traceForm_nondegenerate_tfae K E).out 2 3 (by rfl) (by rfl)).mp htr_ne
  let trEquiv : E ≃ₗ[K] Module.Dual K E :=
    pairingToDualEquiv (Algebra.traceForm K E)
      (fun x hx => htr_nd.1 x hx) (fun y hy => htr_nd.2 y hy)
  have htr_apply : ∀ z w : E, trEquiv z w = Algebra.trace K E (w * z) := fun _ _ => rfl
  have htr_σ : ∀ z : E, Algebra.trace K E (σ z) = Algebra.trace K E z :=
    Algebra.trace_eq_of_algEquiv σEquiv
  have htr_inj : ∀ z₁ z₂ : E,
      (∀ w : E, Algebra.trace K E (w * z₁) = Algebra.trace K E (w * z₂)) →
      z₁ = z₂ := fun z₁ z₂ h => trEquiv.injective (LinearMap.ext fun w => by
        rw [htr_apply, htr_apply, h w])
  -- Step 2: Check `Q.polarBilin (c • u) v = Q.polarBilin u (σ c • v)` for the `E`-action via `T`.
  letI : Module E V := Module.compHom V (endAlgHomOfAevalZero _ hTp).toRingHom
  have hsmul_mk : ∀ (f : K[X]) (v : V), AdjoinRoot.mk p f • v =
      aeval (T.toLinearEquiv : Module.End K V) f v := fun _ _ => rfl
  have hsmul_K : ∀ (c : K) (v : V), algebraMap K E c • v = c • v := fun c v => by
    change endAlgHomOfAevalZero _ hTp (algebraMap K E c) v = c • v
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  have hsmul_adj : ∀ (c : E) (u v : V), Q.polarBilin (c • u) v = Q.polarBilin u (σ c • v) := by
    intro c u v
    induction c using AdjoinRoot.induction_on with
    | ih f =>
      rw [hsmul_mk, polarBilin_aeval_left]
      congr 1
      induction f using Polynomial.induction_on' with
      | add a b ha hb =>
        simp only [map_add, LinearMap.add_apply, add_smul, ha, hb]
      | monomial n r =>
        have hpow_σ : ∀ m : ℕ, σ (AdjoinRoot.mk p (X ^ m)) • v =
            ((T.symm.toLinearEquiv.toLinearMap : Module.End K V) ^ m) v := by
          intro m
          induction m with
          | zero =>
            rw [pow_zero, map_one, map_one, one_smul, pow_zero, one_apply_eq_self]
          | succ m ih =>
            rw [pow_succ', map_mul, map_mul, mul_smul, ih, pow_succ', mul_apply_eq_comp]
            apply T.injective
            have hTact : ∀ w : V, T w = AdjoinRoot.root p • w := fun w => by
              change T w = endAlgHomOfAevalZero _ hTp (AdjoinRoot.root p) w
              rw [endAlgHomOfAevalZero_root]; rfl
            change T (σ (AdjoinRoot.mk p X) • _) = T (T.symm _)
            rw [hTact, smul_smul, T.apply_symm_apply]
            have hmul1 : AdjoinRoot.root p * σ (AdjoinRoot.mk p X) = 1 := by
              change AdjoinRoot.root p * σ (AdjoinRoot.root p) = 1
              rw [hσα, mul_inv_cancel₀ hα0]
            rw [hmul1, one_smul]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, aeval_C, map_pow,
          aeval_X, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          one_apply_eq_self, mul_smul, hpow_σ n]
        have hC : σ (AdjoinRoot.mk p (C r)) = algebraMap K E r := σEquiv.commutes r
        rw [hC, hsmul_K]
  -- Step 3: Lift `Q.polarBilin` through `Algebra.trace K E` to a signed hermitian space.
  let rawForm (u v : V) : E :=
    trEquiv.symm
      { toFun := fun w : E => Q.polarBilin u (w • v)
        map_add' := fun w₁ w₂ => by rw [add_smul, map_add]
        map_smul' := fun c w => by
          rw [Algebra.smul_def, mul_smul, hsmul_K, map_smul, RingHom.id_apply] }
  have hraw : ∀ (u v : V) (w : E),
      Algebra.trace K E (w * rawForm u v) = Q.polarBilin u (w • v) := fun u v w => by
    rw [← htr_apply]; exact LinearMap.congr_fun (trEquiv.apply_symm_apply _) w
  let innerLin (u : V) : V →ₗ[E] E :=
    { toFun := fun v => rawForm u v
      map_add' := fun v₁ v₂ => htr_inj _ _ fun w => by
        rw [mul_add, map_add, hraw, hraw, hraw, smul_add, map_add]
      map_smul' := fun c v => htr_inj _ _ fun w => by
        rw [RingHom.id_apply, smul_eq_mul, ← mul_assoc, hraw, hraw, mul_smul] }
  refine
    { form :=
        { toFun := innerLin
          map_add' := fun u₁ u₂ => LinearMap.ext fun v => htr_inj _ _ fun w => by
            change Algebra.trace K E (w * rawForm (u₁ + u₂) v) =
              Algebra.trace K E (w * (rawForm u₁ v + rawForm u₂ v))
            rw [mul_add, map_add, hraw, hraw, hraw, map_add, LinearMap.add_apply]
          map_smul' := fun c u => LinearMap.ext fun v => htr_inj _ _ fun w => by
            change Algebra.trace K E (w * rawForm (c • u) v) =
              Algebra.trace K E (w * (σ c * rawForm u v))
            rw [← mul_assoc, hraw, hraw, hsmul_adj, ← mul_smul, mul_comm (σ c) w] }
      form_swap := fun u v => by
        rw [one_smul]
        refine htr_inj _ _ fun w => ?_
        change Algebra.trace K E (w * rawForm v u) = Algebra.trace K E (w * σ (rawForm u v))
        rw [hraw, ← htr_σ (w * σ (rawForm u v)), map_mul, hσ_invol, hraw,
          polarBilin_comm, hsmul_adj]
      separatingLeft := fun u hu => eq_zero_of_forall_polarBilin hQ fun v => by
        have h := hraw u v 1
        have huv : rawForm u v = 0 := hu v
        rw [huv, mul_zero, map_zero, one_smul] at h
        exact h.symm }

private theorem traceHermitianSpace_trace [CharZero K] {p : K[X]} [Fact (Irreducible p)]
    (hp : p.Monic) (h0 : p.coeff 0 ≠ 0) (hself : recipPoly p = p) (hdeg : 2 ≤ p.natDegree)
    {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (T : Q.IsometryEquiv Q)
    (hTp : aeval (T.toLinearEquiv : Module.End K V) p = 0)
    (u v : V) (w : AdjoinRoot p) :
    letI : Module (AdjoinRoot p) V :=
      Module.compHom V (endAlgHomOfAevalZero (T.toLinearEquiv : Module.End K V) hTp).toRingHom
    Algebra.trace K (AdjoinRoot p)
      (w * (traceHermitianSpace hp h0 hself hdeg hQ T hTp).form u v) =
      Q.polarBilin u (w • v) := by
  let E := AdjoinRoot p
  let _ : Module E V :=
    Module.compHom V (endAlgHomOfAevalZero (T.toLinearEquiv : Module.End K V) hTp).toRingHom
  have : FiniteDimensional K E :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).finite
  have htr_ne : Algebra.trace K E ≠ 0 := fun h0' => by
    have h1 := LinearMap.congr_fun h0' (1 : E)
    rw [Algebra.trace_apply, map_one, LinearMap.trace_one, LinearMap.zero_apply] at h1
    have hpos : 0 < finrank K E := Module.finrank_pos
    exact (Nat.cast_ne_zero.2 hpos.ne') h1
  have htr_nd : (Algebra.traceForm K E).Nondegenerate :=
    ((traceForm_nondegenerate_tfae K E).out 2 3 (by rfl) (by rfl)).mp htr_ne
  let trEquiv : E ≃ₗ[K] Module.Dual K E :=
    pairingToDualEquiv (Algebra.traceForm K E)
      (fun x hx => htr_nd.1 x hx) (fun y hy => htr_nd.2 y hy)
  change trEquiv ((traceHermitianSpace hp h0 hself hdeg hQ T hTp).form u v) w = _
  exact LinearMap.congr_fun (trEquiv.apply_symm_apply _) w

private theorem exists_isometryEquiv_intertwine_of_prod_self_recip [CharZero K]
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.Nondegenerate) (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate)
    (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂)
    {p : K[X]} (hp : p.Monic) (hirr : Irreducible p) (h0 : p.coeff 0 ≠ 0)
    (hself : recipPoly p = p) (hdeg : 2 ≤ p.natDegree)
    (hA₀ : aeval (T₀.toLinearEquiv : Module.End K V₀) p = 0)
    (hA₁ : aeval (T₁.toLinearEquiv : Module.End K V₁) p = 0)
    (hA₂ : aeval (T₂.toLinearEquiv : Module.End K V₂) p = 0)
    (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂))
    (he : ∀ x, e (T₀ x.1, T₁ x.2) = (T₀ (e x).1, T₂ (e x).2)) :
    ∃ g : Q₁.IsometryEquiv Q₂, ∀ x, g (T₁ x) = T₂ (g x) := by
  -- Step 1: Set up `E = AdjoinRoot p`, the nontrivial involution `σ`, and the `E`-modules `V_i`.
  have : Fact (Irreducible p) := ⟨hirr⟩
  let E := AdjoinRoot p
  have : FiniteDimensional K E := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  let σ : E →+* E := (selfRecipInvolution hp h0 hself hdeg).toAlgHom.toRingHom
  have : RingHomInvPair σ σ :=
    ⟨RingHom.ext (selfRecipInvolution_invol hp h0 hself hdeg),
      RingHom.ext (selfRecipInvolution_invol hp h0 hself hdeg)⟩
  have hσ_ne : ∃ z : E, σ z ≠ z := selfRecipInvolution_ne_id hp h0 hself hdeg
  have htr_ne : Algebra.trace K E ≠ 0 := fun h0' => by
    have h1 := LinearMap.congr_fun h0' (1 : E)
    rw [Algebra.trace_apply, map_one, LinearMap.trace_one, LinearMap.zero_apply] at h1
    have hpos : 0 < finrank K E := Module.finrank_pos
    exact (Nat.cast_ne_zero.2 hpos.ne') h1
  have htr_nd : (Algebra.traceForm K E).Nondegenerate :=
    ((traceForm_nondegenerate_tfae K E).out 2 3 (by rfl) (by rfl)).mp htr_ne
  have htr_inj : ∀ z₁ z₂ : E,
      (∀ w : E, Algebra.trace K E (w * z₁) = Algebra.trace K E (w * z₂)) →
      z₁ = z₂ := fun z₁ z₂ h => sub_eq_zero.1 <| htr_nd.2 (z₁ - z₂) fun w => by
    change Algebra.trace K E (w * (z₁ - z₂)) = 0
    rw [mul_sub, map_sub, h w, sub_self]
  let _ : Module E V₀ := Module.compHom V₀ (endAlgHomOfAevalZero _ hA₀).toRingHom
  let _ : Module E V₁ := Module.compHom V₁ (endAlgHomOfAevalZero _ hA₁).toRingHom
  let _ : Module E V₂ := Module.compHom V₂ (endAlgHomOfAevalZero _ hA₂).toRingHom
  have : IsScalarTower K E V₀ := IsScalarTower.of_algebraMap_smul fun c u => by
    change endAlgHomOfAevalZero _ hA₀ (algebraMap K E c) u = c • u
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  have : FiniteDimensional E V₀ := Module.Finite.of_restrictScalars_finite K E V₀
  -- Step 2: Lift `e` to a hermitian isometry `H₀ ⊥ H₁ ≅ H₀ ⊥ H₂` and cancel `H₀`.
  let H₀ := traceHermitianSpace hp h0 hself hdeg hQ₀ T₀ hA₀
  let H₁ := traceHermitianSpace hp h0 hself hdeg hQ₁ T₁ hA₁
  let H₂ := traceHermitianSpace hp h0 hself hdeg hQ₂ T₂ hA₂
  have hH₀_tr := traceHermitianSpace_trace hp h0 hself hdeg hQ₀ T₀ hA₀
  have hH₁_tr := traceHermitianSpace_trace hp h0 hself hdeg hQ₁ T₁ hA₁
  have hH₂_tr := traceHermitianSpace_trace hp h0 hself hdeg hQ₂ T₂ hA₂
  have he_smul : ∀ (w : E) (x : V₀ × V₁), e (w • x) = w • e x := fun w x => by
    induction w using AdjoinRoot.induction_on with
    | ih f =>
      have he_lin : ((prodCongrIsometryEquiv T₀ T₂).toLinearEquiv : Module.End K (V₀ × V₂)) ∘ₗ
          e.toLinearEquiv.toLinearMap =
          e.toLinearEquiv.toLinearMap ∘ₗ
            ((prodCongrIsometryEquiv T₀ T₁).toLinearEquiv : Module.End K (V₀ × V₁)) :=
        LinearMap.ext fun y => (he y).symm
      have h1 := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq he_lin f) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        QuadraticMap.IsometryEquiv.coe_toLinearEquiv, aeval_prodIsometryEquiv] at h1
      exact h1.symm
  let eH : TauCeti.SignedHermitianSpace.IsometryEquiv (H₀.prod H₁) (H₀.prod H₂) :=
    { toFun := e
      invFun := e.symm
      map_add' := map_add e
      map_smul' := he_smul
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_app' := fun x y => htr_inj _ _ fun w => by
        change Algebra.trace K E (w * (H₀.form (e x).1 (e y).1 + H₂.form (e x).2 (e y).2)) =
          Algebra.trace K E (w * (H₀.form x.1 y.1 + H₁.form x.2 y.2))
        rw [mul_add, map_add, mul_add, map_add, hH₀_tr, hH₂_tr, hH₀_tr, hH₁_tr]
        have hp' := e.polar_apply x (w • y)
        rw [he_smul] at hp'
        simpa [QuadraticMap.polarBilin_apply_apply] using hp' }
  obtain ⟨gH⟩ := TauCeti.SignedHermitianSpace.equivalent_of_equivalent_prod hσ_ne ⟨eH⟩
  -- Step 3: Forget to `K`-linear isometry `Q₁ ≃qᵢ Q₂`; `E`-linearity gives intertwining.
  have hg_Ksmul : ∀ (c : K) (x : V₁), gH (c • x) = c • gH x := fun c x => by
    have h1 : c • x = (algebraMap K E c) • x := by
      change c • x = endAlgHomOfAevalZero _ hA₁ (algebraMap K E c) x
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    have h2 : c • gH x = (algebraMap K E c) • gH x := by
      change c • gH x = endAlgHomOfAevalZero _ hA₂ (algebraMap K E c) (gH x)
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    rw [h1, h2, map_smul]
  let gLin : V₁ ≃ₗ[K] V₂ :=
    { toFun := gH
      invFun := gH.symm
      map_add' := map_add gH
      map_smul' := hg_Ksmul
      left_inv := gH.symm_apply_apply
      right_inv := gH.apply_symm_apply }
  refine ⟨⟨gLin, fun x => ?_⟩, fun x => ?_⟩
  · have hp' : Q₂.polarBilin (gH x) (gH x) = Q₁.polarBilin x x := by
      have h1 := hH₂_tr (gH x) (gH x) 1
      have h2 := hH₁_tr x x 1
      rw [one_mul, one_smul, gH.map_app] at h1
      rw [one_mul, one_smul] at h2
      exact h1.symm.trans h2
    have h2 : (2 : K) * Q₂ (gH x) = (2 : K) * Q₁ x := by
      have s1 := QuadraticMap.polar_self Q₁ x
      have s2 := QuadraticMap.polar_self Q₂ (gH x)
      rw [← QuadraticMap.polarBilin_apply_apply] at s1 s2
      simpa [two_mul, s1, s2] using hp'
    exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h2
  · have h1 : T₁ x = AdjoinRoot.root p • x := by
      change T₁ x = endAlgHomOfAevalZero _ hA₁ (AdjoinRoot.root p) x
      rw [endAlgHomOfAevalZero_root]; rfl
    have h2 : T₂ (gH x) = AdjoinRoot.root p • gH x := by
      change T₂ (gH x) = endAlgHomOfAevalZero _ hA₂ (AdjoinRoot.root p) (gH x)
      rw [endAlgHomOfAevalZero_root]; rfl
    change gH (T₁ x) = T₂ (gH x)
    rw [h1, h2]
    exact gH.toLinearEquiv.map_smul (AdjoinRoot.root p) x

private theorem exists_isometryEquiv_intertwine_of_prod_block [CharZero K]
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.Nondegenerate) (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate)
    (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂)
    {p A : K[X]} (hp_m : p.Monic) (hp_i : Irreducible p) (hp_0 : p.coeff 0 ≠ 0)
    (hA : (recipPoly p = p ∧ A = p) ∨ (recipPoly p ≠ p ∧ A = p * recipPoly p))
    (h0 : aeval (T₀.toLinearEquiv : Module.End K V₀) A = 0)
    (h1 : aeval (T₁.toLinearEquiv : Module.End K V₁) A = 0)
    (h2 : aeval (T₂.toLinearEquiv : Module.End K V₂) A = 0)
    (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂))
    (he : ∀ x, e (T₀ x.1, T₁ x.2) = (T₀ (e x).1, T₂ (e x).2)) :
    ∃ g : Q₁.IsometryEquiv Q₂, ∀ x, g (T₁ x) = T₂ (g x) := by
  rcases hA with ⟨hself, hAp⟩ | ⟨hne, hAp⟩
  · rw [hAp] at h0 h1 h2
    have hdeg_pos : 0 < p.natDegree := by
      by_contra h; have hd : p.natDegree = 0 := by omega
      exact hp_i.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hp_m hd ▸ isUnit_one)
    by_cases hdeg1 : p.natDegree = 1
    · exact exists_isometryEquiv_intertwine_of_prod_deg_one hQ₀ T₁ T₂ hp_m hdeg1 h1 h2 e
    · exact exists_isometryEquiv_intertwine_of_prod_self_recip hQ₀ hQ₁ hQ₂ T₀ T₁ T₂
        hp_m hp_i hp_0 hself (by omega) h0 h1 h2 e he
  · rw [hAp] at h1 h2
    exact exists_isometryEquiv_intertwine_of_prod_pair hQ₁ hQ₂ T₀ T₁ T₂
      hp_m hp_i hp_0 hne h1 h2 e he

/-! ## 5. Strong induction on the set of irreducible factors -/

private theorem polarBilin_eq_zero_ker_AB {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (T : Q.IsometryEquiv Q)
    {p B : K[X]} (hp_m : p.Monic) (hp_i : Irreducible p) (hp_0 : p.coeff 0 ≠ 0)
    (hcop_pB : IsCoprime p B) (hcop_rB : IsCoprime (recipPoly p) B)
    (A : K[X]) (hA : (recipPoly p = p ∧ A = p) ∨ (recipPoly p ≠ p ∧ A = p * recipPoly p)) :
    ∀ u ∈ LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) A),
    ∀ v ∈ LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) B),
    Q.polarBilin u v = 0 := by
  intro u hu v hv
  rw [LinearMap.mem_ker] at hu hv
  have hrm : (recipPoly p).Monic := recipPoly_monic hp_0
  have hri : Irreducible (recipPoly p) := recipPoly_irreducible hp_m hp_i hp_0
  rcases hA with ⟨_, rfl⟩ | ⟨hself, rfl⟩
  · exact polarBilin_eq_zero_of_isCoprime_recipPoly T hcop_rB hu hv
  · have hcop_pr : IsCoprime p (recipPoly p) :=
      isCoprime_of_monic_irreducible_ne hp_m hrm hp_i hri (Ne.symm hself)
    obtain ⟨a, b, hab⟩ := hcop_pr
    have hu_split : u = aeval (T.toLinearEquiv : Module.End K V) (a * p) u +
        aeval (T.toLinearEquiv : Module.End K V) (b * recipPoly p) u := by
      have := LinearMap.congr_fun (congrArg (aeval (T.toLinearEquiv : Module.End K V)) hab) u
      simpa using this.symm
    have h1 : aeval (T.toLinearEquiv : Module.End K V) (recipPoly p)
        (aeval (T.toLinearEquiv : Module.End K V) (a * p) u) = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul,
        show recipPoly p * (a * p) = a * (p * recipPoly p) by ring, map_mul,
        mul_apply_eq_comp, hu, map_zero]
    have h2 : aeval (T.toLinearEquiv : Module.End K V) p
        (aeval (T.toLinearEquiv : Module.End K V) (b * recipPoly p) u) = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul,
        show p * (b * recipPoly p) = b * (p * recipPoly p) by ring, map_mul,
        mul_apply_eq_comp, hu, map_zero]
    rw [hu_split, map_add, LinearMap.add_apply,
      polarBilin_eq_zero_of_isCoprime_recipPoly T
        (by rw [recipPoly_recipPoly hp_m hp_0]; exact hcop_pB) h1 hv,
      polarBilin_eq_zero_of_isCoprime_recipPoly T hcop_rB h2 hv, add_zero]

private theorem aeval_erase_eq_zero_of_recip_not_mem [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (T : Q.IsometryEquiv Q)
    {p B : K[X]} (hcop_r : IsCoprime (recipPoly p) (p * B)) (hcop_pB : IsCoprime p B)
    (hTF : aeval (T.toLinearEquiv : Module.End K V) (p * B) = 0) :
    aeval (T.toLinearEquiv : Module.End K V) B = 0 := by
  have hker0 : LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) p) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact eq_zero_of_forall_polarBilin hQ fun v =>
      polarBilin_eq_zero_of_isCoprime_recipPoly T hcop_r
        (LinearMap.mem_ker.1 hu) (by rw [hTF, LinearMap.zero_apply])
  have hc := Module.End.isCompl_ker_aeval_of_isCoprime hcop_pB hTF
  rw [hker0] at hc
  have htop : LinearMap.ker (aeval (T.toLinearEquiv : Module.End K V) B) = ⊤ :=
    eq_top_iff.2 fun x _ => by
      have := hc.codisjoint.eq_top
      rw [bot_sup_eq] at this
      rw [this]; trivial
  ext x
  exact LinearMap.mem_ker.1 (htop.symm ▸ Submodule.mem_top)

private theorem exists_isometryEquiv_intertwine_of_prod_finset [CharZero K] :
    ∀ (n : ℕ) (F : Finset K[X]), F.card ≤ n →
    (∀ p ∈ F, p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0) →
    ∀ {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
      [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
      [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
      {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂},
      Q₀.Nondegenerate → Q₁.Nondegenerate → Q₂.Nondegenerate →
      ∀ (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂),
      aeval (T₀.toLinearEquiv : Module.End K V₀) (∏ p ∈ F, p) = 0 →
      aeval (T₁.toLinearEquiv : Module.End K V₁) (∏ p ∈ F, p) = 0 →
      aeval (T₂.toLinearEquiv : Module.End K V₂) (∏ p ∈ F, p) = 0 →
      ∀ (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂)),
      (∀ x, e (T₀ x.1, T₁ x.2) = (T₀ (e x).1, T₂ (e x).2)) →
      ∃ g : Q₁.IsometryEquiv Q₂, ∀ x, g (T₁ x) = T₂ (g x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro F hcard _ V₀ V₁ V₂ _ _ _ _ _ _ _ _ _ Q₀ Q₁ Q₂ _ _ _ T₀ T₁ T₂ _ h₁ h₂ _ _
    have hF : F = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    rw [hF, Finset.prod_empty, map_one] at h₁ h₂
    have hV₁ : ∀ x : V₁, x = 0 := fun x => by
      have := LinearMap.congr_fun h₁ x; simpa using this
    have hV₂ : ∀ y : V₂, y = 0 := fun y => by
      have := LinearMap.congr_fun h₂ y; simpa using this
    let gLin : V₁ ≃ₗ[K] V₂ :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        map_add' := fun _ _ => (add_zero 0).symm
        map_smul' := fun _ _ => (smul_zero _).symm
        left_inv := fun x => (hV₁ x).symm
        right_inv := fun y => (hV₂ y).symm }
    refine ⟨⟨gLin, fun x => ?_⟩, fun x => (hV₂ _).symm⟩
    rw [hV₁ x, map_zero, map_zero]
  | succ n ih =>
    intro F hcard hF V₀ V₁ V₂ _ _ _ _ _ _ _ _ _ Q₀ Q₁ Q₂ hQ₀ hQ₁ hQ₂ T₀ T₁ T₂ h₀ h₁ h₂ e he
    by_cases hFe : F = ∅
    · exact ih F (by rw [hFe]; simp) hF hQ₀ hQ₁ hQ₂ T₀ T₁ T₂ h₀ h₁ h₂ e he
    obtain ⟨p, hpF⟩ := Finset.ne_empty_iff_nonempty.1 hFe
    obtain ⟨hp_m, hp_i, hp_0⟩ := hF p hpF
    have hrm : (recipPoly p).Monic := recipPoly_monic hp_0
    have hri : Irreducible (recipPoly p) := recipPoly_irreducible hp_m hp_i hp_0
    by_cases hrF : recipPoly p ∈ F
    · -- Step 1: Both `p` and `recipPoly p` lie in `F`; split `∏ F = A * B`.
      set F' := (F.erase p).erase (recipPoly p)
      set A : K[X] := if recipPoly p = p then p else p * recipPoly p
      set B : K[X] := ∏ q ∈ F', q
      have hcard' : F'.card ≤ n := by
        have h1 : F'.card ≤ (F.erase p).card := Finset.card_erase_le
        have h2 : (F.erase p).card = F.card - 1 := Finset.card_erase_of_mem hpF
        omega
      have hF' : ∀ q ∈ F', q.Monic ∧ Irreducible q ∧ q.coeff 0 ≠ 0 :=
        fun q hq => hF q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      have hprod : ∏ q ∈ F, q = A * B := by
        by_cases hself : recipPoly p = p
        · simp only [A, B, F', hself, ite_true, Finset.erase_idem]
          exact (Finset.mul_prod_erase F (fun q => q) hpF).symm
        · simp only [A, B, F', ite_eq_right hself]
          have hr_er : recipPoly p ∈ F.erase p := Finset.mem_erase.2 ⟨hself, hrF⟩
          rw [mul_assoc, Finset.mul_prod_erase (F.erase p) (fun q => q) hr_er,
            Finset.mul_prod_erase F (fun q => q) hpF]
      have hA_cases : (recipPoly p = p ∧ A = p) ∨ (recipPoly p ≠ p ∧ A = p * recipPoly p) := by
        by_cases hself : recipPoly p = p
        · exact Or.inl ⟨hself, ite_eq_left hself⟩
        · exact Or.inr ⟨hself, ite_eq_right hself⟩
      have hcop_pB : IsCoprime p B := IsCoprime.prod_right fun q hq =>
        isCoprime_of_monic_irreducible_ne hp_m (hF' q hq).1 hp_i (hF' q hq).2.1
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)).symm
      have hcop_rB : IsCoprime (recipPoly p) B := IsCoprime.prod_right fun q hq =>
        isCoprime_of_monic_irreducible_ne hrm (hF' q hq).1 hri (hF' q hq).2.1
          (Finset.ne_of_mem_erase hq).symm
      have hcopAB : IsCoprime A B := by
        by_cases hself : recipPoly p = p
        · simpa only [A, ite_eq_left hself] using hcop_pB
        · simpa only [A, ite_eq_right hself] using hcop_pB.mul_left hcop_rB
      -- Step 2: Orthogonal complementary splitting `V_i = ker A(T_i) ⊥ ker B(T_i)`.
      have horth0 := polarBilin_eq_zero_ker_AB T₀ hp_m hp_i hp_0 hcop_pB hcop_rB A hA_cases
      have horth1 := polarBilin_eq_zero_ker_AB T₁ hp_m hp_i hp_0 hcop_pB hcop_rB A hA_cases
      have horth2 := polarBilin_eq_zero_ker_AB T₂ hp_m hp_i hp_0 hcop_pB hcop_rB A hA_cases
      rw [hprod] at h₀ h₁ h₂
      have hc₀ := Module.End.isCompl_ker_aeval_of_isCoprime hcopAB h₀
      have hc₁ := Module.End.isCompl_ker_aeval_of_isCoprime hcopAB h₁
      have hc₂ := Module.End.isCompl_ker_aeval_of_isCoprime hcopAB h₂
      have hQ₀A := nondegenerate_comp_of_isCompl hQ₀ hc₀ horth0
      have hQ₁A := nondegenerate_comp_of_isCompl hQ₁ hc₁ horth1
      have hQ₂A := nondegenerate_comp_of_isCompl hQ₂ hc₂ horth2
      have hQ₀B := nondegenerate_comp_of_isCompl hQ₀ hc₀.symm
        (fun w hw u hu => by rw [polarBilin_comm]; exact horth0 u hu w hw)
      have hQ₁B := nondegenerate_comp_of_isCompl hQ₁ hc₁.symm
        (fun w hw u hu => by rw [polarBilin_comm]; exact horth1 u hu w hw)
      have hQ₂B := nondegenerate_comp_of_isCompl hQ₂ hc₂.symm
        (fun w hw u hu => by rw [polarBilin_comm]; exact horth2 u hu w hw)
      -- Step 3: Restrict `e` to `A` and `B`, solve `B` by IH and `A` by the single-block lemmas.
      let eA := restrictProdIntertwine T₀ T₁ T₂ e he A
      let eB := restrictProdIntertwine T₀ T₁ T₂ e he B
      have heA : ∀ x, eA (kerIsometryEquiv T₀ A x.1, kerIsometryEquiv T₁ A x.2) =
          (kerIsometryEquiv T₀ A (eA x).1, kerIsometryEquiv T₂ A (eA x).2) := fun x =>
        Prod.ext (Subtype.ext (congrArg Prod.fst (he (x.1.val, x.2.val))))
          (Subtype.ext (congrArg Prod.snd (he (x.1.val, x.2.val))))
      have heB : ∀ x, eB (kerIsometryEquiv T₀ B x.1, kerIsometryEquiv T₁ B x.2) =
          (kerIsometryEquiv T₀ B (eB x).1, kerIsometryEquiv T₂ B (eB x).2) := fun x =>
        Prod.ext (Subtype.ext (congrArg Prod.fst (he (x.1.val, x.2.val))))
          (Subtype.ext (congrArg Prod.snd (he (x.1.val, x.2.val))))
      obtain ⟨gB, hgB⟩ := ih F' hcard' hF' hQ₀B hQ₁B hQ₂B
        (kerIsometryEquiv T₀ B) (kerIsometryEquiv T₁ B) (kerIsometryEquiv T₂ B)
        (aeval_kerIsometryEquiv T₀ B) (aeval_kerIsometryEquiv T₁ B) (aeval_kerIsometryEquiv T₂ B)
        eB heB
      obtain ⟨gA, hgA⟩ := exists_isometryEquiv_intertwine_of_prod_block hQ₀A hQ₁A hQ₂A
        (kerIsometryEquiv T₀ A) (kerIsometryEquiv T₁ A) (kerIsometryEquiv T₂ A)
        hp_m hp_i hp_0 hA_cases
        (aeval_kerIsometryEquiv T₀ A) (aeval_kerIsometryEquiv T₁ A) (aeval_kerIsometryEquiv T₂ A)
        eA heA
      -- Step 4: Glue `gA` and `gB` along the orthogonal direct sum `ker A ⊥ ker B`.
      let iso₁ := isometryEquivProdOfIsCompl hc₁ horth1
      let iso₂ := isometryEquivProdOfIsCompl hc₂ horth2
      let g : Q₁.IsometryEquiv Q₂ := iso₁.symm.trans ((prodCongrIsometryEquiv gA gB).trans iso₂)
      refine ⟨g, fun x => ?_⟩
      obtain ⟨⟨u, w⟩, rfl⟩ := iso₁.surjective x
      change iso₂ (gA (iso₁.symm (T₁ (u.val + w.val))).1,
        gB (iso₁.symm (T₁ (u.val + w.val))).2) =
        T₂ (iso₂ (gA (iso₁.symm (iso₁ (u, w))).1, gB (iso₁.symm (iso₁ (u, w))).2))
      rw [iso₁.symm_apply_apply]
      have hT_iso₁ : T₁ (u.val + w.val) =
          iso₁ (kerIsometryEquiv T₁ A u, kerIsometryEquiv T₁ B w) := by
        rw [map_add T₁]; rfl
      rw [hT_iso₁, iso₁.symm_apply_apply, hgA, hgB]
      change (T₂ (gA u).val) + (T₂ (gB w).val) = T₂ ((gA u).val + (gB w).val)
      rw [map_add]
    · -- Subcase A: `recipPoly p ∉ F`, so `ker p(T_i) = 0` and `F.erase p` already kills `T_i`.
      set F' := F.erase p
      have hcard' : F'.card ≤ n := by
        rw [Finset.card_erase_of_mem hpF]; omega
      have hF' : ∀ q ∈ F', q.Monic ∧ Irreducible q ∧ q.coeff 0 ≠ 0 :=
        fun q hq => hF q (Finset.mem_of_mem_erase hq)
      have hmul : p * ∏ q ∈ F', q = ∏ q ∈ F, q := Finset.mul_prod_erase F (fun q => q) hpF
      have hcop_rF : IsCoprime (recipPoly p) (p * ∏ q ∈ F', q) := by
        rw [hmul]
        exact IsCoprime.prod_right fun q hq =>
          isCoprime_of_monic_irreducible_ne hrm (hF q hq).1 hri (hF q hq).2.1
            (fun heq => hrF (heq ▸ hq))
      have hcop_pF' : IsCoprime p (∏ q ∈ F', q) :=
        IsCoprime.prod_right fun q hq =>
          isCoprime_of_monic_irreducible_ne hp_m (hF' q hq).1 hp_i (hF' q hq).2.1
            (Finset.ne_of_mem_erase hq).symm
      rw [← hmul] at h₀ h₁ h₂
      exact ih F' hcard' hF' hQ₀ hQ₁ hQ₂ T₀ T₁ T₂
        (aeval_erase_eq_zero_of_recip_not_mem hQ₀ T₀ hcop_rF hcop_pF' h₀)
        (aeval_erase_eq_zero_of_recip_not_mem hQ₁ T₁ hcop_rF hcop_pF' h₁)
        (aeval_erase_eq_zero_of_recip_not_mem hQ₂ T₂ hcop_rF hcop_pF' h₂) e he

/-! ## 6. Main theorem -/

private theorem minpoly_coeff_zero_ne_zero_of_equiv {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V ≃ₗ[K] V) {p : K[X]} (hp : p ∣ minpoly K (T : Module.End K V)) :
    p.coeff 0 ≠ 0 := by
  intro h0
  have hXdvd : X ∣ minpoly K (T : Module.End K V) :=
    (Polynomial.X_dvd_iff.2 h0).trans hp
  obtain ⟨q, hq⟩ := hXdvd
  have hTinv' : (T.symm : Module.End K V) * (T : Module.End K V) = 1 := by ext x; simp
  have haev : aeval (T : Module.End K V) q = 0 := by
    have h1 := minpoly.aeval K (T : Module.End K V)
    rw [hq, map_mul, aeval_X] at h1
    calc aeval (T : Module.End K V) q
        = 1 * aeval (T : Module.End K V) q := (one_mul _).symm
      _ = ((T.symm : Module.End K V) * (T : Module.End K V)) * aeval (T : Module.End K V) q := by
          rw [hTinv']
      _ = (T.symm : Module.End K V) * ((T : Module.End K V) * aeval (T : Module.End K V) q) :=
          mul_assoc _ _ _
      _ = 0 := by rw [h1, mul_zero]
  have hq0 : q ≠ 0 := fun h =>
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral _) (by rw [hq, h, mul_zero])
  have hle := minpoly.degree_le_of_ne_zero K (T : Module.End K V) hq0 haev
  have hdeg : (minpoly K (T : Module.End K V)).degree = q.degree + 1 := by
    rw [hq, Polynomial.degree_mul, Polynomial.degree_X, add_comm]
  rw [hdeg] at hle
  have hq_nat : q.degree = (q.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hq0
  rw [hq_nat] at hle
  exact absurd hle (by norm_cast; omega)

private theorem aeval_prod_normalizedFactors_toFinset_eq_zero [DecidableEq K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {T : Module.End K V} (hss : T.IsSemisimple) {F : Finset K[X]}
    (hsub : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors (minpoly K T), p ∈ F) :
    aeval T (∏ p ∈ F, p) = 0 := by
  have hm : (minpoly K T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hsf : Squarefree (minpoly K T) := hss.minpoly_squarefree
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors (minpoly K T)).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero).1 hsf
  have hprod_assoc : Associated (UniqueFactorizationMonoid.normalizedFactors (minpoly K T)).prod
      (minpoly K T) :=
    UniqueFactorizationMonoid.prod_normalizedFactors hm.ne_zero
  have hdvd1 : minpoly K T ∣ (UniqueFactorizationMonoid.normalizedFactors (minpoly K T)).prod :=
    hprod_assoc.symm.dvd
  have hfin_prod : (UniqueFactorizationMonoid.normalizedFactors (minpoly K T)).prod =
      ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors (minpoly K T)).toFinset, p := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup,
      Multiset.map_id']
  have hdvd2 : ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors (minpoly K T)).toFinset, p ∣
      ∏ p ∈ F, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => hsub p (Multiset.mem_toFinset.1 hp))
  obtain ⟨r, hr⟩ := hdvd1.trans (hfin_prod ▸ hdvd2)
  rw [hr, map_mul, minpoly.aeval, zero_mul]

private theorem mem_normalizedFactors_minpoly_spec [DecidableEq K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V ≃ₗ[K] V) {p : K[X]}
    (hpm : p ∈ UniqueFactorizationMonoid.normalizedFactors (minpoly K (T : Module.End K V))) :
    p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0 := by
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hpm
  have hmon : p.Monic :=
    (Polynomial.normalize_eq_self_iff_monic hirr.ne_zero).1
      (UniqueFactorizationMonoid.normalize_normalized_factor p hpm)
  have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpm
  exact ⟨hmon, hirr, minpoly_coeff_zero_ne_zero_of_equiv T hdvd⟩

/-- **Equivariant Witt cancellation for semisimple isometries** (Milnor, Invent. Math. 8 (1969),
§3): over a field of characteristic `0`, if `(V₀, Q₀, T₀)`, `(V₁, Q₁, T₁)`, and `(V₂, Q₂, T₂)`
are finite-dimensional nondegenerate quadratic spaces with semisimple isometries and `T₀ ⊕ T₁` is
isometrically conjugate to `T₀ ⊕ T₂`, then `T₁` is isometrically conjugate to `T₂`. -/
theorem exists_isometryEquiv_intertwine_of_prod [CharZero K]
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.Nondegenerate) (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate)
    (T₀ : Q₀.IsometryEquiv Q₀) (T₁ : Q₁.IsometryEquiv Q₁) (T₂ : Q₂.IsometryEquiv Q₂)
    (hss₀ : Module.End.IsSemisimple (T₀.toLinearEquiv : Module.End K V₀))
    (hss₁ : Module.End.IsSemisimple (T₁.toLinearEquiv : Module.End K V₁))
    (hss₂ : Module.End.IsSemisimple (T₂.toLinearEquiv : Module.End K V₂))
    (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂))
    (he : ∀ x, e (T₀ x.1, T₁ x.2) = (T₀ (e x).1, T₂ (e x).2)) :
    ∃ g : Q₁.IsometryEquiv Q₂, ∀ x, g (T₁ x) = T₂ (g x) := by
  classical
  let F₀ := (UniqueFactorizationMonoid.normalizedFactors
    (minpoly K (T₀.toLinearEquiv : Module.End K V₀))).toFinset
  let F₁ := (UniqueFactorizationMonoid.normalizedFactors
    (minpoly K (T₁.toLinearEquiv : Module.End K V₁))).toFinset
  let F₂ := (UniqueFactorizationMonoid.normalizedFactors
    (minpoly K (T₂.toLinearEquiv : Module.End K V₂))).toFinset
  let F : Finset K[X] := F₀ ∪ F₁ ∪ F₂
  have hF : ∀ p ∈ F, p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0 := by
    intro p hp
    simp only [F, F₀, F₁, F₂, Finset.mem_union, Multiset.mem_toFinset] at hp
    rcases hp with (h | h) | h
    · exact mem_normalizedFactors_minpoly_spec T₀.toLinearEquiv h
    · exact mem_normalizedFactors_minpoly_spec T₁.toLinearEquiv h
    · exact mem_normalizedFactors_minpoly_spec T₂.toLinearEquiv h
  have h0 := aeval_prod_normalizedFactors_toFinset_eq_zero hss₀ (F := F) fun p hp =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.2 hp))
  have h1 := aeval_prod_normalizedFactors_toFinset_eq_zero hss₁ (F := F) fun p hp =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.2 hp))
  have h2 := aeval_prod_normalizedFactors_toFinset_eq_zero hss₂ (F := F) fun p hp =>
    Finset.mem_union_right _ (Multiset.mem_toFinset.2 hp)
  exact exists_isometryEquiv_intertwine_of_prod_finset F.card F le_rfl hF hQ₀ hQ₁ hQ₂ T₀ T₁ T₂
    h0 h1 h2 e he

end GSpinGGP
