/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FrameBasis
import GSpinGGP.GGP.LeviLattice
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.GGP.FlagRefinement

/-!
# The full flag of a hyperbolic frame

Let `e, f : Fin n → V` be a hyperbolic frame of `(V, Q)` with orthogonal complement `W`.  Giving
`eᵢ` the weight `i + 1`, `fᵢ` the weight `-(i + 1)` and `W` the weight `0` defines a weight grading,
hence the isotropic flag `⟨e_{n-1}⟩ ⊂ ⟨e_{n-1}, e_{n-2}⟩ ⊂ ⋯` (`IsHypFrame.flag`), split by a basis
of `V` consisting of the frame and a basis of `W` (`IsHypFrame.frameBasis`, `IsHypFrame.wt`).

* `IsHypFrame.mem_flagStab_flag_iff`: `g` stabilizes the flag iff `g eᵢ ∈ ⟨e_l : l ≥ i⟩`.
* `IsHypFrame.isFull_flag`: the flag is full when `W` is anisotropic.
* `IsHypFrame.IsDiag`: `a ∈ GSpin(V)` acts by `tᵢ`, `tᵢ⁻¹` on `eᵢ`, `fᵢ` and trivially on `W`.
  Such `a` lie in the Levi subgroup of the splitting, with `det(a | V_{i+1}) = tᵢ`
  (`IsDiag.wtDet`), and the exponents of the modular character are `dim W + 2 i`
  (`IsHypFrame.wtModExp`).  Every family `t` occurs (`IsHypFrame.exists_isDiag`).
* `exists_hypFrame_of_isFull`: every full flag has the stabilizer of the flag of a frame, and
  `exists_conj_flagStab_eq`: **the stabilizers of any two full flags are conjugate in `GSpin(V)`**
  (Witt's extension theorem; when `W = 0` an isometry of determinant `-1` is corrected by the
  exchange of `e₀` and `f₀`, which does not change the stabilizer).

Everything here is algebra over a field of characteristic `≠ 2` (`0` where stated).
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

namespace IsHypFrame

variable {Q : QuadraticForm K V} {W : Submodule K V} {n : ℕ} {e f : Fin n → V}

variable (n) in
/-- The weights `i + 1` of `eᵢ`, `-(i + 1)` of `fᵢ`, `0` of the complement. -/
abbrev wt (k : ℕ) : Fin k ⊕ (Fin n ⊕ Fin n) → ℤ := frameWts k fun i => (i : ℤ) + 1

section

variable [Invertible (2 : K)]

theorem isWtGrading (hF : IsHypFrame Q W e f) :
    IsWtGrading Q hF.frameBasis (wt n (finrank K W)) n where
  orth := hF.bform_frameBasis _
  sum_wt := by
    simp only [frameWts, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Finset.sum_neg_distrib, Pi.zero_apply, Finset.sum_const_zero, add_neg_cancel, add_zero]
  wt_le := by rintro (j | j | j) <;> simp [frameWts] <;> omega
  exists_wt_eq w h1 h2 := ⟨.inr (.inl ⟨(w - 1).toNat, by omega⟩), by simp [frameWts]; omega⟩

/-- **The isotropic flag of a frame**: `⟨e_{n-1}⟩ ⊂ ⟨e_{n-1}, e_{n-2}⟩ ⊂ ⋯ ⊂ ⟨e_{n-1}, …, e₀⟩`.
(The flag `IsHypFrame.fullFlag` is that of the frame in the opposite order; it starts with
`⟨e₀⟩`.) -/
def flag (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) : IsotropicFlag Q := hF.isWtGrading.flag hQ

theorem flag_len (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) : (hF.flag hQ).len = n := rfl

theorem isFlagSplitting (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) :
    IsFlagSplitting (hF.flag hQ) hF.frameBasis (wt n (finrank K W)) :=
  hF.isWtGrading.isFlagSplitting_flag hQ

theorem flag_sub (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) (k : Fin (n + 1)) :
    (hF.flag hQ).sub k = Submodule.span K (e '' {i | n ≤ (i : ℕ) + k}) := by
  change Submodule.span K (hF.frameBasis '' {j | (n : ℤ) + 1 - k ≤ wt n _ j}) = _
  have hk := k.isLt
  congr 1
  ext v
  constructor
  · rintro ⟨j | j | j, hj, rfl⟩ <;> simp only [frameWts, Set.mem_ofPred_eq, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, Pi.neg_apply] at hj
    · omega
    · exact ⟨j, by simp only [Set.mem_ofPred_eq]; omega, (hF.frameBasis_inr (.inl j)).symm⟩
    · omega
  · rintro ⟨j, hj, rfl⟩
    simp only [Set.mem_ofPred_eq] at hj
    exact ⟨.inr (.inl j), by
      simp only [frameWts, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]; omega,
      hF.frameBasis_inr (.inl j)⟩

/-- `g` stabilizes the flag of the frame iff `g eᵢ ∈ ⟨e_l : l ≥ i⟩` for all `i`. -/
theorem mem_flagStab_flag_iff (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) {g : GSpin Q} :
    g ∈ flagStab (hF.flag hQ) ↔ ∀ i, specP Q g (e i) ∈ Submodule.span K (e '' {l | i ≤ l}) := by
  rw [mem_flagStab_iff]
  constructor
  · intro h i
    have h1 := h (⟨n - i, by omega⟩ : Fin (n + 1)) (e i) (by
      rw [flag_sub]; exact Submodule.subset_span ⟨i, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩)
    rw [flag_sub] at h1
    refine Submodule.span_mono (Set.image_mono fun l hl => ?_) h1
    simp only [Set.mem_ofPred_eq, Fin.le_def] at hl ⊢; omega
  · intro h k v hv
    obtain ⟨k, hk⟩ := k
    change v ∈ (hF.flag hQ).sub (⟨k, hk⟩ : Fin (n + 1)) at hv
    change _ ∈ (hF.flag hQ).sub (⟨k, hk⟩ : Fin (n + 1))
    rw [flag_sub] at hv ⊢
    refine (Submodule.span_le (p := (Submodule.span K _).comap (specP Q g : V →ₗ[K] V))).2 ?_ hv
    rintro _ ⟨i, hi, rfl⟩
    refine Submodule.span_mono (Set.image_mono fun l hl => ?_) (h i)
    simp only [Set.mem_ofPred_eq, Fin.le_def] at hi hl ⊢; omega

/-- The flag of a frame with anisotropic complement is full. -/
theorem isFull_flag (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q)
    (hW : (Q.restrict W).Anisotropic) : (hF.flag hQ).IsFull := by
  refine ⟨(hF.wittIndex_eq hQ hW).symm, fun k => ?_⟩
  have hk : (k : ℕ) < n + 1 := k.isLt
  refine (congrArg (fun Z : Submodule K V => finrank K Z) (hF.flag_sub hQ k)).trans ?_
  rw [Set.image_eq_range]
  refine (finrank_span_eq_card
    (hF.linearIndependent_e.comp _ Subtype.val_injective)).trans ?_
  rw [Fintype.card_subtype, show
    (Finset.univ.filter fun i : Fin n => i ∈ {i : Fin n | n ≤ (i : ℕ) + k}) =
    (Finset.univ.filter fun i : Fin n => (i : ℕ) < n - k)ᶜ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_compl]; omega]
  rw [Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt]
  omega

/-! ### Diagonal elements -/

/-- `a ∈ GSpin(V)` is **diagonal** in the frame with parameters `t`: `a eᵢ = tᵢ eᵢ`,
`a fᵢ = tᵢ⁻¹ fᵢ`, and `a` fixes `W` pointwise (so its image in `SO(V)` lies in `hypTorus W e f`). -/
def IsDiag (Q : QuadraticForm K V) (W : Submodule K V) (e f : Fin n → V) (a : GSpin Q)
    (t : Fin n → Kˣ) : Prop :=
  (∀ w ∈ W, specP Q a w = w) ∧
    ∀ i, specP Q a (e i) = (t i : K) • e i ∧ specP Q a (f i) = (((t i)⁻¹ : Kˣ) : K) • f i

variable {a : GSpin Q} {t : Fin n → Kˣ}

omit [FiniteDimensional K V] in
theorem isDiag_one : IsDiag Q W e f 1 1 := by simp [IsDiag]

omit [FiniteDimensional K V] in
/-- Products of diagonal elements are diagonal. -/
theorem IsDiag.mul {a a' : GSpin Q} {t t' : Fin n → Kˣ} (ha : IsDiag Q W e f a t)
    (ha' : IsDiag Q W e f a' t') : IsDiag Q W e f (a * a') (t * t') := by
  refine ⟨fun w hw => by rw [map_mul, mul_apply_eq_comp, ha'.1 w hw, ha.1 w hw], fun i => ?_⟩
  simp only [map_mul, mul_apply_eq_comp, (ha'.2 i).1, (ha'.2 i).2, map_smul, (ha.2 i).1,
    (ha.2 i).2, smul_smul, Pi.mul_apply, Units.val_mul, mul_inv, mul_comm, and_self]

omit [FiniteDimensional K V] in
/-- Two diagonal elements with the same parameters have the same image in `SO(V)`. -/
theorem IsDiag.specP_eq (hF : IsHypFrame Q W e f) {a a' : GSpin Q} {t : Fin n → Kˣ}
    (ha : IsDiag Q W e f a t) (ha' : IsDiag Q W e f a' t) : specP Q a = specP Q a' :=
  LinearEquiv.toLinearMap_injective (hF.eq_of_scale ha.1 ha.2 ha'.1 ha'.2)

/-- Every family of parameters is that of a diagonal element of `GSpin(V)`. -/
theorem exists_isDiag (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q)
    (t : Fin n → Kˣ) : ∃ a : GSpin Q, IsDiag Q W e f a t := by
  let S : Submonoid (Fin n → Kˣ) :=
    { carrier := {t | ∃ a : GSpin Q, IsDiag Q W e f a t}
      one_mem' := ⟨1, isDiag_one⟩
      mul_mem' := fun ⟨_, ha⟩ ⟨_, ha'⟩ => ⟨_, ha.mul ha'⟩ }
  refine Submonoid.pi_mem_of_mulSingle_mem (H := S) t fun i => ?_
  have h : (hF.pairTorus i (t i) : V ≃ₗ[K] V) ∈ SOGrp Q := by
    rw [SOGrp_eq_specialOrthogonalGroup]
    exact TauCeti.QuadraticMap.hyperbolicPairTorus_mem_specialOrthogonalGroup _ _ _ _
  rw [← range_specP_eq_SOGrp hQ] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [IsDiag, ha]; exact hF.pairTorus_scale i (t i)⟩

omit [FiniteDimensional K V] in
/-- Exchanging `e_{i₀}` and `f_{i₀}` inverts the parameter `t_{i₀}`. -/
theorem IsDiag.swap (ha : IsDiag Q W e f a t) (i₀ : Fin n) :
    IsDiag Q W (Function.update e i₀ (f i₀)) (Function.update f i₀ (e i₀)) a
      (Function.update t i₀ (t i₀)⁻¹) := by
  refine ⟨ha.1, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi; simpa using (ha.2 i).symm
  · simpa [Function.update_of_ne hi] using ha.2 i

private theorem IsDiag.apply_basis (ha : IsDiag Q W e f a t) (hF : IsHypFrame Q W e f) (j) :
    specP Q a (hF.frameBasis j) =
      Sum.elim (fun _ => (1 : K)) (Sum.elim (fun i => (t i : K)) fun i => (((t i)⁻¹ : Kˣ) : K)) j •
        hF.frameBasis j := by
  rcases j with j | j | j
  · simpa only [frameBasis_inl, Sum.elim_inl, one_smul] using ha.1 _ (finBasis K W j).2
  · simpa only [frameBasis_inr, Sum.elim_inl, Sum.elim_inr] using (ha.2 j).1
  · simpa only [frameBasis_inr, Sum.elim_inr] using (ha.2 j).2

theorem IsDiag.mem_flagLevi (ha : IsDiag Q W e f a t) (hF : IsHypFrame Q W e f)
    (wt : Fin (finrank K W) ⊕ (Fin n ⊕ Fin n) → ℤ) :
    a ∈ flagLevi (Q := Q) hF.frameBasis wt := by
  classical
  refine mem_flagLevi_iff.2 fun j i hi => ?_
  rw [ha.apply_basis hF, map_smul, smul_apply, Basis.repr_self,
    Finsupp.single_eq_of_ne (by rintro rfl; exact hi rfl), smul_zero]

/-- A diagonal element acts by a scalar on each weight space, so it commutes with the Levi
subgroup. -/
theorem IsDiag.commute_specP (hF : IsHypFrame Q W e f) (ha : IsDiag Q W e f a t) {y : GSpin Q}
    (hy : y ∈ flagLevi (Q := Q) hF.frameBasis (wt n (finrank K W))) :
    Commute (specP Q y) (specP Q a) := by
  -- the scalar by which `a` acts in weight `k`
  let c : ℤ → K := fun k => if h : k.natAbs - 1 < n then
    (if 0 < k then (t ⟨_, h⟩ : K) else if k < 0 then ((t ⟨_, h⟩)⁻¹ : Kˣ) else 1) else 1
  refine LinearEquiv.toLinearMap_injective (commute_of_mem_flagLevi hy (c := c) fun j =>
    (ha.apply_basis hF j).trans (congrArg (· • hF.frameBasis j) ?_)).symm
  rcases j with i | i | i
  · simp [c, wt, frameWts]
  · have h1 : ((i : ℤ) + 1).natAbs - 1 = i := by omega
    have h2 : (0 : ℤ) < (i : ℤ) + 1 := by omega
    simp [c, wt, frameWts, h1, h2]
  · have h1 : (-1 + -(i : ℤ)).natAbs - 1 = i := by omega
    have h2 : ¬ (0 : ℤ) < -1 + -(i : ℤ) := by omega
    have h3 : -1 + -(i : ℤ) < 0 := by omega
    simp [c, wt, frameWts, h1, h2, h3]

/-- `det(a | V_{i+1}) = tᵢ` for `a` diagonal with parameters `t`. -/
theorem IsDiag.wtDet (ha : IsDiag Q W e f a t) (hF : IsHypFrame Q W e f) (i : Fin n) :
    (GSpinGGP.wtDet (Q := Q) hF.frameBasis (wt n (finrank K W)) ((i : ℤ) + 1)
      ⟨a, ha.mem_flagLevi hF _⟩ : Kˣ) = t i := by
  apply Units.ext
  rw [wtDet_apply]
  refine (det_wtBlock_of_diag (ha.apply_basis hF) _).trans ?_
  have h1 : ∀ j : Fin n, ¬ (-1 + -(j : ℤ) = i + 1) := fun j => by omega
  have h2 : ¬ ((0 : ℤ) = i + 1) := by omega
  simp [Fintype.prod_sum_type, frameWts, h1, h2, Fin.val_inj]

omit [Field K] [Module K V] [FiniteDimensional K V] [Invertible (2 : K)] [AddCommGroup V] in
/-- The exponents of the modular character of the flag of a frame: `dim W + 2 i` at `eᵢ`. -/
theorem wtModExp_wt (k : ℕ) (i : Fin n) : wtModExp (wt n k) ((i : ℤ) + 1) = k + 2 * i := by
  have key : ∀ (p : ℤ → Prop) [DecidablePred p], Fintype.card {j // p (wt n k j)} =
      (if p 0 then k else 0) + ((∑ j : Fin n, if p ((j : ℤ) + 1) then 1 else 0) +
        ∑ j : Fin n, if p (-((j : ℤ) + 1)) then 1 else 0) := fun p _ => by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [frameWts, -Finset.sum_boole]
  have h0 : ∀ j : Fin n, ¬ ((j : ℤ) + 1 = 0) ∧ ¬ (-((j : ℤ) + 1) = 0) ∧
      ¬ (-((j : ℤ) + 1) = i + 1) ∧ ¬ (0 < -((j : ℤ) + 1)) ∧ (0 < (j : ℤ) + 1) := fun j => by omega
  have h7 : ∑ j : Fin n, (if (j : ℕ) < i then 1 else 0) = (i : ℕ) := by
    rw [← Finset.card_filter, Fin.card_filter_val_lt]; omega
  rw [wtModExp, key (· = 0), key (· = (i : ℤ) + 1), key fun x => 0 < x ∧ x < (i : ℤ) + 1]
  simp only [h0, add_left_inj, Nat.cast_inj, Fin.val_inj, true_and, false_and, add_lt_add_iff_right,
    Nat.cast_lt, h7, show ¬ ((0 : ℤ) = i + 1) by omega, lt_irrefl, ite_true, ite_false,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ]
  omega

/-- The flags of two frames with the same members of `span e` have the same stabilizer. -/
private theorem flagStab_eq_of_sub_eq {F₁ F₂ : IsotropicFlag Q} (hlen : F₁.len = F₂.len)
    (h : ∀ k : ℕ, ∀ (h1 : k < F₁.len + 1) (h2 : k < F₂.len + 1), F₁.sub ⟨k, h1⟩ = F₂.sub ⟨k, h2⟩) :
    flagStab F₁ = flagStab F₂ := by
  ext g
  rw [mem_flagStab_iff, mem_flagStab_iff]
  constructor
  · rintro H ⟨k, hk⟩
    rw [← h k (by omega) hk]; exact H _
  · rintro H ⟨k, hk⟩
    rw [h k hk (by omega)]; exact H _

/-- **Exchanging `e₀` and `f₀` does not change the stabilizer of the flag** when `W = 0`. -/
theorem flagStab_flag_swap {n : ℕ} {e f : Fin (n + 1) → V} (hF : IsHypFrame Q W e f)
    (hQ : IsNondeg Q) (hW : W = ⊥) :
    flagStab ((hF.swap 0).flag hQ) = flagStab (hF.flag hQ) := by
  have hani : (Q.restrict W).Anisotropic := fun w _ =>
    Subtype.ext ((Submodule.mem_bot K).1 (hW ▸ w.2))
  have hbot : wtSpan hF.frameBasis (wt (n + 1) (finrank K W)) 0 = ⊥ := by
    by_contra hne
    obtain ⟨j, hj⟩ := exists_wt_eq_of_wtSpan_ne_bot hne
    rcases j with j | j | j
    · have := j.isLt; have h0 : finrank K W = 0 := by rw [hW, finrank_bot]
      omega
    all_goals simp only [frameWts, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply] at hj; omega
  obtain ⟨F', hF', hstab, hlt, htop⟩ := exists_swap_flagStab_eq hQ (hF.isFull_flag hQ hani)
    (hF.isFlagSplitting hQ) hbot (by rw [flag_len]; omega)
  have hlen : F'.len = n + 1 := hF'.1.trans (hF.isFull_flag hQ hani).1.symm
  rw [← hstab]
  refine flagStab_eq_of_sub_eq (hlen.trans rfl).symm fun k h1 h2 => ?_
  change k < n + 1 + 1 at h1
  refine ((hF.swap 0).flag_sub hQ ⟨k, h1⟩).trans ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with hk | rfl
  · refine Eq.trans ?_ ((hlt ⟨k, h1⟩ hk).trans (hF.flag_sub hQ ⟨k, h1⟩)).symm
    congr 1
    refine Set.image_congr fun i hi => Function.update_of_ne ?_ _ _
    rintro rfl
    simp only [Set.mem_ofPred_eq, Fin.val_zero] at hi; omega
  · have h3 : F'.sub ⟨n + 1, h2⟩ = F'.top := congrArg F'.sub (Fin.ext hlen.symm)
    rw [h3, htop]
    congr 1
    ext v
    constructor
    · rintro ⟨i, -, rfl⟩
      by_cases hi : i = 0
      · subst hi
        exact ⟨.inr (.inr 0), Or.inr (by simp [frameWts]),
          by rw [Function.update_self, hF.frameBasis_inr]; rfl⟩
      · refine ⟨.inr (.inl i), Or.inl ?_,
          by rw [Function.update_of_ne hi, hF.frameBasis_inr]; rfl⟩
        have := Fin.pos_iff_ne_zero.2 hi
        rw [Fin.lt_def, Fin.val_zero] at this
        simp only [frameWts, Sum.elim_inl, Sum.elim_inr]; omega
    · rintro ⟨i | i | i, hi, rfl⟩ <;> simp only [frameWts, Set.mem_ofPred_eq, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, Pi.neg_apply] at hi
      · omega
      · refine ⟨i, by simp, ?_⟩
        rw [Function.update_of_ne (by rintro rfl; simp at hi), hF.frameBasis_inr]; rfl
      · have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst this
        exact ⟨0, by simp, by rw [Function.update_self, hF.frameBasis_inr]; rfl⟩

section Conj

variable {W₁ W₂ : Submodule K V} {e₁ f₁ e₂ f₂ : Fin n → V}

/-- An element carrying `e₁` to `e₂` conjugates the stabilizers of the flags. -/
theorem flagStab_flag_eq_map_conj (hF₁ : IsHypFrame Q W₁ e₁ f₁) (hF₂ : IsHypFrame Q W₂ e₂ f₂)
    (hQ : IsNondeg Q) {y : GSpin Q} (hy : ∀ i, specP Q y (e₁ i) = e₂ i) :
    flagStab (hF₂.flag hQ) = (flagStab (hF₁.flag hQ)).map (MulAut.conj y).toMonoidHom := by
  have hspan : ∀ s : Set (Fin n), ∀ v, specP Q y v ∈ Submodule.span K (e₂ '' s) ↔
      v ∈ Submodule.span K (e₁ '' s) := fun s v => by
    have : Submodule.span K (e₂ '' s) =
        (Submodule.span K (e₁ '' s)).map (specP Q y : V →ₗ[K] V) := by
      rw [Submodule.map_span, ← Set.image_comp]
      exact congrArg _ (Set.image_congr fun i _ => (hy i).symm)
    rw [this]
    exact ⟨fun ⟨x, hx, hxv⟩ => (specP Q y).injective hxv ▸ hx, fun hv => ⟨v, hv, rfl⟩⟩
  ext g
  rw [Subgroup.mem_map_equiv, mem_flagStab_flag_iff, mem_flagStab_flag_iff]
  refine forall_congr' fun i => ?_
  rw [← hspan, ← hy i]
  have : g = y * ((MulAut.conj y).symm g) * y⁻¹ := by
    rw [MulAut.conj_symm_apply]; group
  conv_lhs => rw [this]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (specP Q y⁻¹),
    ← map_mul, inv_mul_cancel, map_one]
  rfl

/-- **The flags of two frames of the same size, with anisotropic complements, have conjugate
stabilizers.** -/
theorem exists_conj_flagStab_flag (hF₁ : IsHypFrame Q W₁ e₁ f₁) (hF₂ : IsHypFrame Q W₂ e₂ f₂)
    (hQ : IsNondeg Q) (hW : (Q.restrict W₂).Anisotropic) :
    ∃ y : GSpin Q,
      flagStab (hF₂.flag hQ) = (flagStab (hF₁.flag hQ)).map (MulAut.conj y).toMonoidHom := by
  have hB : (polarBilin Q).SeparatingLeft := fun x hx => hQ.1 x fun y => by
    have := hx y
    rw [polarBilin_apply_apply, polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left (Invertible.ne_zero 2)
  by_cases hbot : W₂ = ⊥
  · -- `W₂ = 0`: the reflection exchanges `e₀` and `f₀`, which does not change the stabilizer
    rcases n with _ | n
    · exact ⟨1, by ext x; simp [mem_flagStab_flag_iff, Subgroup.mem_map]⟩
    obtain ⟨_, hre, -⟩ := hF₂.reflection_swap 0
    obtain ⟨g, hg, hdet, h⟩ := exists_isometry_det_eq_one hB hF₁ hF₂ (e₂ 0 - f₂ 0)
    obtain ⟨y, rfl⟩ := gspin_specP_surjective_SO Q hQ g hg hdet
    rcases h with h | h
    · exact ⟨y, hF₁.flagStab_flag_eq_map_conj hF₂ hQ fun i => (h i).1⟩
    · exact ⟨y, by rw [← hF₁.flagStab_flag_eq_map_conj (hF₂.swap 0) hQ fun i =>
        (h i).1.trans (hre i), hF₂.flagStab_flag_swap hQ hbot]⟩
  · -- `W₂ ≠ 0`: the reflection in a vector of `W₂` fixes the frame
    obtain ⟨a, haW, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have : Invertible (Q a) :=
      invertibleOfNonzero fun h => ha0 (congrArg Subtype.val (hW ⟨a, haW⟩ h))
    obtain ⟨g, hg, hdet, h⟩ := exists_isometry_det_eq_one hB hF₁ hF₂ a
    obtain ⟨y, rfl⟩ := gspin_specP_surjective_SO Q hQ g hg hdet
    refine ⟨y, hF₁.flagStab_flag_eq_map_conj hF₂ hQ fun i => ?_⟩
    rcases h with h | h
    · exact (h i).1
    · rw [(h i).1, TauCeti.QuadraticMap.reflection_apply, ((hF₂.mem_iff a).1 haW i).1]; simp

end Conj

end

end IsHypFrame

section Full

variable [Invertible (2 : K)] {Q : QuadraticForm K V}

/-- **Every full flag comes from a frame**: its stabilizer is that of the flag of a hyperbolic
frame with anisotropic complement. -/
theorem exists_hypFrame_of_isFull (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} (h : Fl.IsFull) :
    ∃ (W : Submodule K V) (e f : Fin (wittIndex Q) → V) (hF : IsHypFrame Q W e f),
      (Q.restrict W).Anisotropic ∧ flagStab (hF.flag hQ) = flagStab Fl := by
  suffices H : ∀ n, n = Fl.len → ∃ (W : Submodule K V) (e f : Fin n → V)
      (hF : IsHypFrame Q W e f), (Q.restrict W).Anisotropic ∧
        flagStab (hF.flag hQ) = flagStab Fl from H _ h.1.symm
  rintro n rfl
  -- in a basis splitting the flag, take vectors `b (p i)` of weight `i + 1` and `b (q i)` of weight
  -- `-(i + 1)` that are not orthogonal
  obtain ⟨ι, _, _, b, wt, hs⟩ := exists_flagSplitting hQ Fl
  have hE : ∀ i : Fin Fl.len, ∃ j, wt j = (i : ℤ) + 1 := fun i =>
    hs.exists_wt_eq (by omega) (by omega)
  choose p hp using hE
  have hD : ∀ i : Fin Fl.len, ∃ k, wt k = -((i : ℤ) + 1) ∧ bform Q (b (p i)) (b k) ≠ 0 := by
    intro i
    obtain ⟨k, hk, hk'⟩ := exists_bform_ne_of_orth hQ hs.orth (p i)
    exact ⟨k, by rw [hk, hp], hk'⟩
  choose q hq hpq using hD
  have horth : ∀ i j, wt i + wt j ≠ 0 → polar Q (b i) (b j) = 0 := fun i j hij => by
    rw [polar_eq_two_mul_bform, hs.orth i j hij, mul_zero]
  have hne : ∀ i, polar Q (b (p i)) (b (q i)) ≠ 0 := fun i => by
    rw [polar_eq_two_mul_bform]; exact mul_ne_zero (Invertible.ne_zero 2) (hpq i)
  -- after scaling they form a frame
  let e : Fin Fl.len → V := fun i => b (p i)
  let f : Fin Fl.len → V := fun i => (polar Q (b (p i)) (b (q i)))⁻¹ • b (q i)
  have hF : IsHypFrame Q (orthFrame Q e f) e f := by
    refine isHypFrame_orthFrame (fun i j => horth _ _ (by rw [hp, hp]; omega)) (fun i j => ?_)
      fun i j => ?_
    · simp only [f, polar_smul_left, polar_smul_right]
      rw [horth (q i) (q j) (by rw [hq, hq]; omega)]; simp
    · simp only [e, f, polar_smul_right, smul_eq_mul]
      split_ifs with hij
      · subst hij; exact inv_mul_cancel₀ (hne i)
      · rw [horth (p i) (q j) (by rw [hp, hq]; intro h0; exact hij (Fin.ext (by omega))),
          mul_zero]
  -- its complement has weight `0`, hence is anisotropic because the flag is full
  have hW0 : ∀ v ∈ orthFrame Q e f, v ∈ wtSpan b wt 0 := fun v hv => by
    refine isHomog_iff_mem_wtSpan.1 fun j hj => ?_
    refine hs.repr_eq_zero_of_bform hQ (c := wt j) (fun k hk => ?_) rfl
    have key : polar Q v (b k) = 0 := by
      have h1 := hs.wt_le j
      have h2 := hs.neg_len_le j
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · have := hs.eq_of_wt_eq_of_isFull hQ h (w := wt k) (by omega) rfl
          (j := p ⟨(-wt j - 1).toNat, by omega⟩) (by rw [hp]; simp only; omega)
        rw [this]; exact (hv _).1
      · have := hs.eq_of_wt_eq_of_isFull hQ h (w := wt k) (by omega) rfl
          (j := q ⟨(wt j - 1).toNat, by omega⟩) (by rw [hq]; simp only; omega)
        rw [this]
        have h3 := (hv ⟨(wt j - 1).toNat, by omega⟩).2
        simp only [f, polar_smul_right, smul_eq_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_left (inv_ne_zero (hne _))
    rw [polar_eq_two_mul_bform] at key
    rw [bform_comm]
    exact (mul_eq_zero.1 key).resolve_left (Invertible.ne_zero 2)
  refine ⟨_, e, f, hF, fun w hw => Subtype.ext ?_, ?_⟩
  · exact IsFlagSplitting.wtSpan_zero_anisotropic h hs (hW0 _ w.2) hw
  · -- each weight `k > 0` occurs once, so the two flags have the same members
    refine IsHypFrame.flagStab_eq_of_sub_eq rfl fun k h1 h2 => ?_
    refine (hF.flag_sub hQ ⟨k, h1⟩).trans ?_
    rw [Fl.sub_eq_flagWt, hs.flagWt_eq_span]
    congr 1
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      exact ⟨p i, by simp only [Set.mem_ofPred_eq, hp]; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      simp only [Set.mem_ofPred_eq] at hj
      have h3 := hs.wt_le j
      refine ⟨⟨(wt j - 1).toNat, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega, ?_⟩
      exact congrArg b (hs.eq_of_wt_eq_of_isFull hQ h (w := wt j) (by omega)
        (by rw [hp]; simp only; omega) rfl)

/-- **The stabilizers of two full flags are conjugate in `GSpin(V)`.** -/
theorem exists_conj_flagStab_eq (hQ : IsNondeg Q) {F₁ F₂ : IsotropicFlag Q} (h₁ : F₁.IsFull)
    (h₂ : F₂.IsFull) :
    ∃ y : GSpin Q, flagStab F₂ = (flagStab F₁).map (MulAut.conj y).toMonoidHom := by
  obtain ⟨W₁, e₁, f₁, hF₁, -, hs₁⟩ := exists_hypFrame_of_isFull hQ h₁
  obtain ⟨W₂, e₂, f₂, hF₂, hW₂, hs₂⟩ := exists_hypFrame_of_isFull hQ h₂
  rw [← hs₁, ← hs₂]
  exact hF₁.exists_conj_flagStab_flag hF₂ hQ hW₂

end Full

end GSpinGGP
