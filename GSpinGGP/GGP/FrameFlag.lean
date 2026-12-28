/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.Foundations.QuadraticForms

/-!
# The full flag of a hyperbolic frame

Let `e, f : Fin n → V` be a hyperbolic frame of `(V, Q)` with orthogonal complement `W`.  Giving
`eᵢ` the weight `i + 1`, `fᵢ` the weight `-(i + 1)` and `W` the weight `0` defines a weight grading,
hence the isotropic flag `⟨e_{n-1}⟩ ⊂ ⟨e_{n-1}, e_{n-2}⟩ ⊂ ⋯` (`IsHypFrame.flag`), split by a basis
of `V` consisting of the frame and a basis of `W` (`IsHypFrame.basis`, `IsHypFrame.wt`).

* `IsHypFrame.mem_flagStab_flag_iff`: `g` stabilizes the flag iff `g eᵢ ∈ ⟨e_l : l ≥ i⟩`.
* `IsHypFrame.isFull_flag`: the flag is full when `W` is anisotropic.
* `IsHypFrame.IsDiag`: `a ∈ GSpin(V)` acts by `tᵢ`, `tᵢ⁻¹` on `eᵢ`, `fᵢ` and trivially on `W`.
  Such `a` lie in the Levi subgroup of the splitting, with `det(a | V_{i+1}) = tᵢ`
  (`IsDiag.wtDet`), and the exponents of the modular character are `dim W + 2 i`
  (`IsHypFrame.wtModExp`).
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

/-- The basis of `V` formed by a hyperbolic frame and a basis of its orthogonal complement. -/
def basis (hF : IsHypFrame Q W e f) : Basis ((Fin n ⊕ Fin n) ⊕ Fin (finrank K W)) K V :=
  ((Basis.span hF.linearIndependent).prod (finBasis K W)).map
    (Submodule.prodEquivOfIsCompl _ _ hF.isCompl.symm)

theorem basis_e (hF : IsHypFrame Q W e f) (i : Fin n) : hF.basis (.inl (.inl i)) = e i := by
  simp [basis, Basis.span_apply]

theorem basis_f (hF : IsHypFrame Q W e f) (i : Fin n) : hF.basis (.inl (.inr i)) = f i := by
  simp [basis, Basis.span_apply]

theorem basis_inr_mem (hF : IsHypFrame Q W e f) (i : Fin (finrank K W)) :
    hF.basis (.inr i) ∈ W := by
  simp [basis]

variable (n) in
/-- The weights `i + 1` of `eᵢ`, `-(i + 1)` of `fᵢ`, `0` of the complement. -/
def wt (k : ℕ) : (Fin n ⊕ Fin n) ⊕ Fin k → ℤ :=
  Sum.elim (Sum.elim (fun i => (i : ℤ) + 1) fun i => -((i : ℤ) + 1)) fun _ => 0

section

variable [Invertible (2 : K)]

theorem isWtGrading (hF : IsHypFrame Q W e f) :
    IsWtGrading Q hF.basis (wt n (finrank K W)) n where
  orth i j h := by
    have key : polar Q (hF.basis i) (hF.basis j) = 0 := by
      have hW := fun k => (hF.mem_iff _).1 (hF.basis_inr_mem k)
      rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
        simp only [wt, Sum.elim_inl, Sum.elim_inr, basis_e, basis_f] at h ⊢
      · exact hF.polar_ee _ _
      · rw [hF.polar_ef, ite_eq_right]; rintro rfl; omega
      · rw [polar_comm]; exact (hW j i).1
      · rw [hF.polar_fe, ite_eq_right]; rintro rfl; omega
      · exact hF.polar_ff _ _
      · rw [polar_comm]; exact (hW j i).2
      · exact (hW i j).1
      · exact (hW i j).2
      · exact absurd rfl h
    rw [polar_eq_two_mul_bform] at key
    exact (mul_eq_zero.1 key).resolve_left (Invertible.ne_zero 2)
  sum_wt := by simp [wt, Fintype.sum_sum_type, Finset.sum_add_distrib]
  wt_le := by rintro ((j | j) | j) <;> simp only [wt, Sum.elim_inl, Sum.elim_inr] <;> omega
  exists_wt_eq w h1 h2 := ⟨.inl (.inl ⟨(w - 1).toNat, by omega⟩), by
    simp only [wt, Sum.elim_inl]; omega⟩

/-- **The isotropic flag of a frame**: `⟨e_{n-1}⟩ ⊂ ⟨e_{n-1}, e_{n-2}⟩ ⊂ ⋯ ⊂ ⟨e_{n-1}, …, e₀⟩`. -/
def flag (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) : IsotropicFlag Q := hF.isWtGrading.flag hQ

theorem flag_len (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) : (hF.flag hQ).len = n := rfl

theorem isFlagSplitting (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) :
    IsFlagSplitting (hF.flag hQ) hF.basis (wt n (finrank K W)) :=
  hF.isWtGrading.isFlagSplitting_flag hQ

theorem flag_sub (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) (k : Fin (n + 1)) :
    (hF.flag hQ).sub k = Submodule.span K (e '' {i | n ≤ (i : ℕ) + k}) := by
  change Submodule.span K (hF.basis '' {j | (n : ℤ) + 1 - k ≤ wt n _ j}) = _
  have hk := k.isLt
  congr 1
  ext v
  constructor
  · rintro ⟨(j | j) | j, hj, rfl⟩ <;>
      simp only [wt, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hj
    · exact ⟨j, by simp only [Set.mem_ofPred_eq]; omega, (hF.basis_e j).symm⟩
    · omega
    · omega
  · rintro ⟨j, hj, rfl⟩
    simp only [Set.mem_ofPred_eq] at hj
    exact ⟨.inl (.inl j), by simp only [wt, Set.mem_ofPred_eq, Sum.elim_inl]; omega, hF.basis_e j⟩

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

/-- The eigenvalues of a diagonal element on the basis of the frame. -/
private def eig (k : ℕ) (t : Fin n → Kˣ) : (Fin n ⊕ Fin n) ⊕ Fin k → K :=
  Sum.elim (Sum.elim (fun i => (t i : K)) fun i => (((t i)⁻¹ : Kˣ) : K)) fun _ => 1

private theorem IsDiag.apply_basis (ha : IsDiag Q W e f a t) (hF : IsHypFrame Q W e f)
    (j : (Fin n ⊕ Fin n) ⊕ Fin (finrank K W)) :
    specP Q a (hF.basis j) = eig _ t j • hF.basis j := by
  rcases j with (j | j) | j
  · rw [basis_e]; exact (ha.2 j).1
  · rw [basis_f]; exact (ha.2 j).2
  · simpa only [eig, Sum.elim_inr, one_smul] using ha.1 _ (hF.basis_inr_mem j)

theorem IsDiag.mem_flagLevi (ha : IsDiag Q W e f a t) (hF : IsHypFrame Q W e f) :
    a ∈ flagLevi (Q := Q) hF.basis (wt n (finrank K W)) := by
  classical
  refine mem_flagLevi_iff.2 fun j i hi => ?_
  rw [ha.apply_basis hF, map_smul, smul_apply, Basis.repr_self,
    Finsupp.single_eq_of_ne (by rintro rfl; exact hi rfl), smul_zero]

/-- `det(a | V_{i+1}) = tᵢ` for `a` diagonal with parameters `t`. -/
theorem IsDiag.wtDet (ha : IsDiag Q W e f a t) (hF : IsHypFrame Q W e f) (i : Fin n) :
    (GSpinGGP.wtDet (Q := Q) hF.basis (wt n (finrank K W)) ((i : ℤ) + 1)
      ⟨a, ha.mem_flagLevi hF⟩ : Kˣ) = t i := by
  classical
  apply Units.ext
  rw [wtDet_apply]
  set A := wtBlock hF.basis (wt n (finrank K W)) ((i : ℤ) + 1) (specP Q a : V →ₗ[K] V)
  let c : (Fin n ⊕ Fin n) ⊕ Fin (finrank K W) → K := fun j =>
    if wt n _ j = (i : ℤ) + 1 then eig _ t j else 1
  have hA : ∀ j, A (hF.basis j) = c j • hF.basis j := fun j => by
    have h1 : (specP Q a : V →ₗ[K] V) (hF.basis j) = _ := ha.apply_basis hF j
    simp only [A, c, wtBlock, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, wtProj_basis]
    split_ifs with h
    · rw [h1, map_smul, wtProj_basis, ite_eq_left h]; abel
    · rw [h1, map_smul, wtProj_basis, ite_eq_right h]; simp
  have hM : LinearMap.toMatrix hF.basis hF.basis A = Matrix.diagonal c := by
    ext j k
    rw [LinearMap.toMatrix_apply, hA, map_smul, smul_apply, Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : k = j
    · subst h; simp
    · simp [Ne.symm h]
  rw [← LinearMap.det_toMatrix hF.basis, hM, Matrix.det_diagonal, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  have h1 : ∀ j : Fin n, c (.inl (.inl j)) = if j = i then (t j : K) else 1 := fun j => by
    simp only [c, wt, eig, Sum.elim_inl]
    exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl
  have h2 : ∀ j : Fin n, c (.inl (.inr j)) = 1 := fun j => by
    simp only [c, wt, Sum.elim_inl, Sum.elim_inr]
    exact ite_eq_right (by omega)
  have h3 : ∀ j, c (.inr j) = 1 := fun j => by
    simp only [c, wt, Sum.elim_inr]
    exact ite_eq_right (by omega)
  simp [h1, h2, h3]

omit [Field K] [Module K V] [FiniteDimensional K V] [Invertible (2 : K)] [AddCommGroup V] in
/-- The exponents of the modular character of the flag of a frame: `dim W + 2 i` at `eᵢ`. -/
theorem wtModExp_wt (k : ℕ) (i : Fin n) : wtModExp (wt n k) ((i : ℤ) + 1) = k + 2 * i := by
  classical
  have hcard : ∀ p : (Fin n ⊕ Fin n) ⊕ Fin k → Prop, ∀ [DecidablePred p],
      Fintype.card {j // p j} = (Finset.univ.filter fun j : Fin n => p (.inl (.inl j))).card +
        (Finset.univ.filter fun j : Fin n => p (.inl (.inr j))).card +
        (Finset.univ.filter fun j : Fin k => p (.inr j)).card := by
    intro p _
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
      ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
  have e1 : ∀ p : Fin n → Prop, ∀ [DecidablePred p], (∀ j, ¬ p j) →
      (Finset.univ.filter p).card = 0 := fun p _ h => by simp [h]
  have e2 : ∀ p : Fin k → Prop, ∀ [DecidablePred p], (∀ j, ¬ p j) →
      (Finset.univ.filter p).card = 0 := fun p _ h => by simp [h]
  have a0 : Fintype.card {j // wt n k j = 0} = k := by
    rw [hcard, e1 _ (fun j => by simp only [wt, Sum.elim_inl]; omega),
      e1 (fun j => wt n k (.inl (.inr j)) = 0)
        (fun j => by simp only [wt, Sum.elim_inl, Sum.elim_inr]; omega),
      Finset.filter_true_of_mem (p := fun j => wt n k (.inr j) = 0) (fun j _ => rfl),
      Finset.card_univ, Fintype.card_fin]
    omega
  have a1 : Fintype.card {j // wt n k j = (i : ℤ) + 1} = 1 := by
    rw [hcard, e1 (fun j => wt n k (.inl (.inr j)) = _)
        (fun j => by simp only [wt, Sum.elim_inl, Sum.elim_inr]; omega),
      e2 _ (fun j => by simp only [wt, Sum.elim_inr]; omega), add_zero, add_zero]
    refine Finset.card_eq_one.2 ⟨i, ?_⟩
    ext j; simp [wt, Fin.ext_iff]
  have a2 : Fintype.card {j // 0 < wt n k j ∧ wt n k j < (i : ℤ) + 1} = i := by
    rw [hcard, e1 (fun j => 0 < wt n k (.inl (.inr j)) ∧ _)
        (fun j => by simp only [wt, Sum.elim_inl, Sum.elim_inr]; omega),
      e2 _ (fun j => by simp only [wt, Sum.elim_inr]; omega)]
    have : (Finset.univ.filter fun j : Fin n =>
        0 < wt n k (.inl (.inl j)) ∧ wt n k (.inl (.inl j)) < (i : ℤ) + 1) =
        Finset.univ.filter fun j : Fin n => (j : ℕ) < i :=
      Finset.filter_congr fun j _ => by simp only [wt, Sum.elim_inl]; omega
    have hi := i.isLt
    rw [this, Fin.card_filter_val_lt]
    omega
  rw [wtModExp, a0, a1, a2]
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
  have hbot : wtSpan hF.basis (wt (n + 1) (finrank K W)) 0 = ⊥ := by
    by_contra hne
    obtain ⟨j, hj⟩ := exists_wt_eq_of_wtSpan_ne_bot hne
    rcases j with (j | j) | j
    · simp only [wt, Sum.elim_inl] at hj; omega
    · simp only [wt, Sum.elim_inl, Sum.elim_inr] at hj; omega
    · have := j.isLt; have h0 : finrank K W = 0 := by rw [hW, finrank_bot]
      omega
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
        exact ⟨.inl (.inr 0), Or.inr (by simp [wt]), by rw [Function.update_self, hF.basis_f]⟩
      · refine ⟨.inl (.inl i), Or.inl ?_, by rw [Function.update_of_ne hi, hF.basis_e]⟩
        have := Fin.pos_iff_ne_zero.2 hi
        rw [Fin.lt_def, Fin.val_zero] at this
        simp only [wt, Sum.elim_inl]; omega
    · rintro ⟨(i | i) | i, hi, rfl⟩ <;>
        simp only [wt, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hi
      · refine ⟨i, by simp, ?_⟩
        rw [Function.update_of_ne (by rintro rfl; simp at hi), hF.basis_e]
      · have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst this
        exact ⟨0, by simp, by rw [Function.update_self, hF.basis_f]⟩
      · omega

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
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hB : (polarBilin Q).SeparatingLeft := fun x hx => hQ.1 x fun y => by
    have := hx y
    rw [polarBilin_apply_apply, polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  -- an isometry `g` of determinant `1` from one frame to the other lifts to `GSpin(V)`
  have lift : ∀ {e' f' : Fin n → V} (hF' : IsHypFrame Q W₂ e' f') (g : V ≃ₗ[K] V),
      (∀ v, Q (g v) = Q v) → LinearMap.det (g : V →ₗ[K] V) = 1 → (∀ i, g (e₁ i) = e' i) →
      ∃ y : GSpin Q,
        flagStab (hF'.flag hQ) = (flagStab (hF₁.flag hQ)).map (MulAut.conj y).toMonoidHom := by
    intro e' f' hF' g hg hdet he
    obtain ⟨y, rfl⟩ := gspin_specP_surjective_SO Q hQ g hg hdet
    exact ⟨y, hF₁.flagStab_flag_eq_map_conj hF' hQ he⟩
  obtain ⟨g, hge, -⟩ := exists_isometryEquiv hF₁ hF₂
  have hdet : LinearMap.det (g.toLinearEquiv : V →ₗ[K] V) = 1 ∨
      LinearMap.det (g.toLinearEquiv : V →ₗ[K] V) = -1 := by
    have h := TauCeti.QuadraticMap.orthogonalDet_sq hB ⟨g.toLinearEquiv, g.map_app⟩
    rw [QuadraticMap.orthogonalDet_apply] at h
    have h' := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, Units.val_one] at h'
    exact sq_eq_one_iff.1 h'
  rcases hdet with hdet | hdet
  · exact lift hF₂ g.toLinearEquiv g.map_app hdet hge
  -- otherwise correct `g` by the reflection in a vector `a` with `Q a ≠ 0`
  have corr : ∀ {e' f' : Fin n → V} (_ : IsHypFrame Q W₂ e' f') (a : V) (ha : Q a ≠ 0),
      (∀ i, e₂ i - ((Q a)⁻¹ * polar Q a (e₂ i)) • a = e' i) → ∃ g' : V ≃ₗ[K] V,
        (∀ v, Q (g' v) = Q v) ∧ LinearMap.det (g' : V →ₗ[K] V) = 1 ∧ ∀ i, g' (e₁ i) = e' i := by
    intro e' f' _ a ha he
    have : Invertible (Q a) := invertibleOfNonzero ha
    refine ⟨g.toLinearEquiv.trans (TauCeti.QuadraticMap.reflection Q a), fun v =>
      (TauCeti.QuadraticMap.reflection_mem_orthogonalGroup (Q := Q) (v := a) _).trans
        (g.map_app v), ?_, fun i => ?_⟩
    · change LinearMap.det ((TauCeti.QuadraticMap.reflection Q a : V →ₗ[K] V) ∘ₗ
        (g.toLinearEquiv : V →ₗ[K] V)) = 1
      rw [LinearMap.det_comp, hdet, ← LinearEquiv.coe_det, TauCeti.QuadraticMap.det_reflection,
        Units.val_neg, Units.val_one]
      ring
    · change TauCeti.QuadraticMap.reflection Q a (g (e₁ i)) = _
      rw [hge, TauCeti.QuadraticMap.reflection_apply, invOf_eq_inv, he]
  by_cases hbot : W₂ = ⊥
  · -- `W₂ = 0`: exchange `e₀` and `f₀`, which does not change the stabilizer
    rcases n with _ | n
    · exact ⟨1, by ext x; simp [mem_flagStab_flag_iff, Subgroup.mem_map]⟩
    have hQa : Q (e₂ 0 - f₂ 0) = -1 := by
      have : Q (e₂ 0 - f₂ 0) = Q (e₂ 0) + Q (-f₂ 0) + polar Q (e₂ 0) (-f₂ 0) := by
        rw [polar, sub_eq_add_neg]; ring
      rw [this, QuadraticMap.map_neg, polar_neg_right, hF₂.apply_e_eq_zero, hF₂.apply_f_eq_zero,
        hF₂.polar_ef_self]
      ring
    obtain ⟨g', h1, h3, h4⟩ := corr (hF₂.swap 0) (e₂ 0 - f₂ 0)
      (by rw [hQa]; exact neg_ne_zero.2 one_ne_zero) (fun i => by
        rw [hQa, polar_sub_left, hF₂.polar_ee, hF₂.polar_fe]
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi])
    obtain ⟨y, hy⟩ := lift (hF₂.swap 0) g' h1 h3 h4
    exact ⟨y, by rw [← hy, hF₂.flagStab_flag_swap hQ hbot]⟩
  · -- `W₂ ≠ 0`: a reflection in a vector of `W₂` fixes the frame
    obtain ⟨a, haW, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨g', h1, h3, h4⟩ := corr hF₂ a
      (fun h => ha0 (congrArg Subtype.val (hW ⟨a, haW⟩ h)))
      (fun i => by rw [((hF₂.mem_iff a).1 haW i).1]; simp)
    exact lift hF₂ g' h1 h3 h4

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
  let e : Fin Fl.len → V := fun i => b (p i)
  let f : Fin Fl.len → V := fun i => (polar Q (b (p i)) (b (q i)))⁻¹ • b (q i)
  let W : Submodule K V :=
    { carrier := {v | ∀ i, polar Q v (e i) = 0 ∧ polar Q v (f i) = 0}
      add_mem' := fun {a c} ha hc i => by
        rw [polar_add_left, polar_add_left, (ha i).1, (ha i).2, (hc i).1, (hc i).2]; simp
      zero_mem' := fun i => by simp
      smul_mem' := fun c v hv i => by
        rw [polar_smul_left, polar_smul_left, (hv i).1, (hv i).2]; simp }
  have hF : IsHypFrame Q W e f :=
    { polar_ee := fun i j => horth _ _ (by rw [hp, hp]; omega)
      polar_ff := fun i j => by
        simp only [f, polar_smul_left, polar_smul_right]
        rw [horth (q i) (q j) (by rw [hq, hq]; omega)]; simp
      polar_ef := fun i j => by
        simp only [e, f, polar_smul_right, smul_eq_mul]
        split_ifs with hij
        · subst hij; exact inv_mul_cancel₀ (hne i)
        · rw [horth (p i) (q j) (by rw [hp, hq]; intro h0; exact hij (Fin.ext (by omega))),
            mul_zero]
      mem_iff := fun v => Iff.rfl }
  have hW0 : ∀ v ∈ W, v ∈ wtSpan b wt 0 := fun v hv => by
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
  refine ⟨W, e, f, hF, fun w hw => Subtype.ext ?_, ?_⟩
  · exact IsFlagSplitting.wtSpan_zero_anisotropic h hs (hW0 _ w.2) hw
  · refine IsHypFrame.flagStab_eq_of_sub_eq rfl fun k h1 h2 => ?_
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
