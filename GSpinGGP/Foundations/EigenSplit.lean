/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Submodule.Prod.Basic

/-!
# Diagonalizable operators and conjugations

Linear algebra over a field, for operators whose eigenvalues are powers of a fixed scalar `q`.

* `exists_forall_eq_of_apply_pow_apply_eq`: for `S` diagonalizable with eigenvalues powers of `q`
  and `T` commuting with `S`, a fixed vector of `T S^{2N}` is fixed by `S` and by `T`, for some `N`;
* `iSup_eigenspace_zpow_eq_top_of_adjoin`, `iSup_eigenspace_prodMap_eq_top`: diagonalizability from
  a generating set of an algebra, and for a product of two operators;
* `commute_sq_of_mul_eq_central_mul`, `commute_conj_of_mul_eq_central_mul`: elements commuting up to
  a central factor.
-/

noncomputable section

namespace GSpinGGP

section EigenSplit

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Separating two commuting operators by a power**: let `S` be diagonalizable with eigenvalues
among the powers `q^w`, `w ∈ ℤ` (pairwise distinct), and let `T` commute with `S`.  For some `N`, a
fixed vector of `T S^{2N}` is fixed by `S` and by `T`: on the `q^w`-eigenspace of `S` such a vector
is an eigenvector of `T` for `q^{-2Nw}`, and `T` has finitely many eigenvalues. -/
theorem exists_forall_eq_of_apply_pow_apply_eq [FiniteDimensional K V] {q : K}
    (hq : Function.Injective fun w : ℤ => q ^ w) {S T : Module.End K V} (hST : Commute S T)
    (hS : ⨆ w : ℤ, S.eigenspace (q ^ w) = ⊤) :
    ∃ N : ℕ, ∀ v, T ((S ^ (2 * N)) v) = v → S v = v ∧ T v = v := by
  classical
  have hq0 : q ≠ 0 := fun h => by
    have := @hq 1 2 (by simp [h])
    omega
  set E : ℤ → Submodule K V := fun w => S.eigenspace (q ^ w) with hE
  have hind : iSupIndep E := S.eigenspaces_iSupIndep.comp hq
  have hfin : {w | E w ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  -- the bad exponents `N`: `q^{-2Nw}` is an eigenvalue of `T` for some eigenvalue `q^w ≠ 1` of `S`
  have hbad : (⋃ w ∈ {w | E w ≠ ⊥} \ {0},
      {N : ℕ | T.HasEigenvalue (q ^ (-(w * (2 * N : ℕ)) : ℤ))}).Finite := by
    refine (hfin.subset Set.sdiff_subset).biUnion fun w hw => ?_
    refine Set.Finite.preimage (f := fun N : ℕ => q ^ (-(w * (2 * N : ℕ)) : ℤ)) ?_
      T.finite_hasEigenvalue
    intro a _ b _ hab
    have h1 := hq hab
    have hw0 : w ≠ 0 := hw.2
    have h2 : w * (2 * a : ℕ) = w * (2 * b : ℕ) := by omega
    have := mul_left_cancel₀ hw0 h2
    omega
  obtain ⟨N, hN⟩ := hbad.infinite_compl.nonempty
  refine ⟨N, fun v hv => ?_⟩
  -- `T S^{2N}` acts on the `q^w`-eigenspace of `S` by `R w = q^{2Nw} T`
  have hTE : ∀ w, ∀ x ∈ E w, T x ∈ E w := fun w x hx => by
    rw [hE, Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← mul_apply_eq_comp, hST.eq, mul_apply_eq_comp, hx, map_smul]
  have hSE : ∀ w, ∀ x ∈ E w, (S ^ (2 * N)) x = q ^ (w * (2 * N : ℕ)) • x := fun w x hx => by
    rw [hE, Module.End.mem_eigenspace_iff] at hx
    have : ∀ n : ℕ, (S ^ n) x = (q ^ w) ^ n • x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, ih, smul_smul, pow_succ']
    rw [this, zpow_mul, zpow_natCast]
  let R : ∀ w, E w →ₗ[K] E w := fun w =>
    q ^ (w * (2 * N : ℕ)) • T.restrict (hTE w)
  -- the components `x w` of `v` are fixed by the `R w`
  obtain ⟨x, hx⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' E v).mp
    (hS ▸ Submodule.mem_top : v ∈ ⨆ w, E w)
  have hx' : DFinsupp.lsum ℕ (fun w => (E w).subtype) x = v := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]; exact hx
  have hR : DFinsupp.lsum ℕ (fun w => (E w).subtype) (DFinsupp.mapRange.linearMap R x) = v := by
    have h1 : (DFinsupp.lsum ℕ fun w => (E w).subtype) ∘ₗ DFinsupp.mapRange.linearMap R =
        (T ∘ₗ (S ^ (2 * N))) ∘ₗ DFinsupp.lsum ℕ fun w => (E w).subtype := by
      ext w a
      simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.mapRange.linearMap_apply,
        DFinsupp.mapRange_single, DFinsupp.lsum_single, Submodule.subtype_apply]
      rw [hSE w a a.2, map_smul]
      rfl
    have := congr($h1 x)
    simp only [LinearMap.comp_apply] at this
    rw [this, hx']
    exact hv
  have hfix : DFinsupp.mapRange.linearMap R x = x :=
    hind.dfinsupp_lsum_injective (hR.trans hx'.symm)
  have hcomp : ∀ w : ℤ, q ^ (w * (2 * N : ℕ)) • T (x w : V) = x w := fun w => by
    have := congrArg (fun y : Π₀ w, E w => ((y w : E w) : V)) hfix
    rwa [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply] at this
  -- so `x w` is an eigenvector of `T` for `q^{-2Nw}`, which is excluded for `w ≠ 0`
  have hzero : ∀ w : ℤ, w ≠ 0 → x w = 0 := by
    intro w hw
    by_contra h0
    have h0' : (x w : V) ≠ 0 := fun h => h0 (Subtype.ext h)
    refine hN (Set.mem_biUnion (x := w) ⟨fun hb => h0 ?_, hw⟩ ?_)
    · have : (x w : V) ∈ (⊥ : Submodule K V) := hb.le (x w).2
      exact Subtype.ext ((Submodule.mem_bot K).mp this)
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := (x w : V))
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, h0'⟩
      conv_rhs => rw [← hcomp w]
      rw [smul_smul, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_smul]
  -- hence `v = x 0` is fixed by `S` and by `T = R 0`
  have hv0 : v = x 0 := by
    rw [← hx', show x = DFinsupp.single 0 (x 0) from DFinsupp.ext fun w => ?_, DFinsupp.lsum_single]
    · simp
    · by_cases hw : w = 0
      · subst hw; simp
      · rw [hzero w hw, DFinsupp.single_eq_of_ne hw]
  constructor
  · have h0 := Module.End.mem_eigenspace_iff.mp (x 0).2
    rw [zpow_zero, one_smul] at h0
    rw [hv0]; exact h0
  · have := hcomp 0
    rw [zero_mul, zpow_zero, one_smul] at this
    rw [hv0]; exact this

/-- If an algebra endomorphism is diagonalizable on a generating set, with eigenvalues among the
powers of `q`, it is diagonalizable, with eigenvalues among the powers of `q`. -/
theorem iSup_eigenspace_zpow_eq_top_of_adjoin {A : Type*} [Ring A] [Algebra K A] {q : K}
    (hq0 : q ≠ 0) (σ : A →ₐ[K] A) {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    (h : ∀ a ∈ s, a ∈ ⨆ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w)) :
    ⨆ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w) = ⊤ := by
  set P := ⨆ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w)
  have hle : ∀ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w) ≤ P := fun w =>
    le_iSup (fun w : ℤ => Module.End.eigenspace σ.toLinearMap (q ^ w)) w
  have halg : ∀ r : K, algebraMap K A r ∈ P := fun r => hle 0 (by
    rw [Module.End.mem_eigenspace_iff]; simp)
  have hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P := by
    intro a ha b hb
    induction ha using Submodule.iSup_induction' with
    | zero => rw [zero_mul]; exact P.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact P.add_mem hx hy
    | mem w x hx =>
      induction hb using Submodule.iSup_induction' with
      | zero => rw [mul_zero]; exact P.zero_mem
      | add y z _ _ hy hz => rw [mul_add]; exact P.add_mem hy hz
      | mem w' y hy =>
        refine hle (w + w') ?_
        rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
        simp only [AlgHom.toLinearMap_apply] at hx hy ⊢
        rw [map_mul, hx, hy, smul_mul_smul_comm, zpow_add₀ hq0]
  refine eq_top_iff.mpr fun a _ => ?_
  have ha : a ∈ Algebra.adjoin K s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r => exact halg r
  | add x y _ _ hx hy => exact P.add_mem (hx trivial) (hy trivial)
  | mul x y _ _ hx hy => exact hmul _ (hx trivial) _ (hy trivial)

/-- The product `f × g` of two diagonalizable operators is diagonalizable. -/
theorem iSup_eigenspace_prodMap_eq_top {W ι : Type*} [AddCommGroup W] [Module K W]
    {f : Module.End K V} {g : Module.End K W} {c : ι → K}
    (hf : ⨆ w, f.eigenspace (c w) = ⊤) (hg : ⨆ w, g.eigenspace (c w) = ⊤) :
    ⨆ w, Module.End.eigenspace (f.prodMap g) (c w) = ⊤ := by
  simp_rw [Module.End.eigenspace_prodMap]
  rw [TauCeti.iSup_prod_submodule, hf, hg, Submodule.prod_top]

end EigenSplit

/-! ## Elements commuting up to a central factor -/

section Central

variable {A : Type*} [Ring A]

/-- If `m u = e u m` with `e` central and `e² = 1`, then `m` commutes with `u²`. -/
theorem commute_sq_of_mul_eq_central_mul {m u e : A} (he : ∀ x, Commute e x) (he2 : e * e = 1)
    (h : m * u = e * (u * m)) : Commute m (u ^ 2) := by
  change m * u ^ 2 = u ^ 2 * m
  calc m * u ^ 2 = m * u * u := by rw [sq, ← mul_assoc]
    _ = e * (u * (e * (u * m))) := by rw [h, mul_assoc, mul_assoc, h]
    _ = e * e * (u * u * m) := by
      rw [← mul_assoc u e, ← (he u).eq, mul_assoc]; simp only [mul_assoc]
    _ = u ^ 2 * m := by rw [he2, one_mul, sq]

variable (R : Type*) [CommSemiring R] [Algebra R A]

/-- The fixed vectors of the conjugation by `g` are the elements commuting with `g`. -/
theorem toModuleEnd_toConjAct_apply_eq_iff (g : Aˣ) (a : A) :
    DistribMulAction.toModuleEnd R A (ConjAct.toConjAct g) a = a ↔ Commute (g : A) a := by
  change (g : A) * a * ((g⁻¹ : Aˣ) : A) = a ↔ (g : A) * a = a * g
  rw [Units.mul_inv_eq_iff_eq_mul]

/-- If `y u = e u y` with `e` central, the conjugations by `u` and by `y` commute. -/
theorem commute_conj_of_mul_eq_central_mul {u y : Aˣ} {e : A} (he : ∀ x, Commute e x)
    (h : (y : A) * u = e * (u * y)) :
    Commute (DistribMulAction.toModuleEnd R A (ConjAct.toConjAct u))
      (DistribMulAction.toModuleEnd R A (ConjAct.toConjAct y)) := by
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  refine LinearMap.ext fun a => ?_
  change ((u * y : Aˣ) : A) * a * (((u * y)⁻¹ : Aˣ) : A) =
    ((y * u : Aˣ) : A) * a * (((y * u)⁻¹ : Aˣ) : A)
  rw [eq_comm, Units.mul_inv_eq_iff_eq_mul]
  have h' : ((y * u : Aˣ) : A) = e * ((u * y : Aˣ) : A) := h
  rw [h', ← mul_assoc _ e, ← (he _).eq, mul_assoc e, mul_assoc e, Units.inv_mul_cancel_right]

end Central

end GSpinGGP
