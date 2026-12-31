/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpinLipschitz
import GSpinGGP.GGP.WtSpan

/-!
# Flag containment and refined splittings for full isotropic flags

Purely algebraic structure lemmas over a field `K` with `2` invertible (`[Field K]
[Invertible (2 : K)]`), used to refine a parabolic flag splitting to a full isotropic flag whose
stabilizer lies inside `flagStab F`:

1. **Siegel transvections in `flagStab` and `flagLevi`** (`gspinTransvection_mem_flagStab`,
   `gspinTransvection_mem_flagLevi`): an Eichler/Siegel transvection `gspinTransvection`
   (`Foundations/GSpinLipschitz.lean`, via Tau Ceti's `CliffordAlgebra.spinTransvection`) with
   `u ∈ wtSpan w₁` (`w₁ ≥ 1`) and `v ∈ wtSpan w₂` (`w₁ + w₂ ≥ 1`) lies in `flagStab F₀`, and one
   with `u ∈ wtSpan a` and `v ∈ wtSpan (-a)` lies in `flagLevi b wt`.
2. **Flag containment from `flagStab F₀ ≤ flagStab F`** (`exists_isFull_flagStab_eq_sub_mem`):
   for a full flag `F₀` with splitting `(b₀, wt₀)`, a regular cocharacter in `flagStab F₀` splits
   every `flagStab F₀`-invariant subspace `Z` into weight spaces of `(b₀, wt₀)`
   (`wtProj_mem_of_mapsTo`).  The weight-`0` space of `F₀` is anisotropic, all nonzero weight
   spaces are lines, and the Siegel transvections force `Z` to be either a step of `F₀` or (when
   `wtSpan 0 = ⊥`) the maximal isotropic subspace obtained from `F₀.top` by swapping the
   weight-`±1` lines (`mem_isFull_or_swap_of_flagStab_mapsTo`).  In the latter case swapping the
   weight-`±1` lines produces a full flag `F₀'` with `flagStab F₀' = flagStab F₀`
   (`exists_swap_flagStab_eq`, using `det_wtBlock_zero_eq_one` on the hyperbolic plane
   `span {e₁, f₁}`) such that every member of `F` is a member of `F₀'`.
3. **Unipotent inclusion and refined splitting**:
   * `flagUnip_le_flagStab_of_sub_mem`: if every member of `F` is a member of `F₀'`, then
     `flagUnip F ≤ flagStab F₀'`.
   * `exists_flagSplitting_refining`: a splitting `(b', wt')` of `F₀'` whose basis vectors lie in
     weight spaces of `(b, wt)` and whose weight-`0` vectors lie in `wtSpan b wt 0`.
-/

noncomputable section

open CliffordAlgebra Module

namespace GSpinGGP

/-! ## 1. Siegel transvections in `flagStab` -/

section SiegelTransvection

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- An Eichler/Siegel transvection `gspinTransvection` with `u ∈ wtSpan w₁` (`w₁ ≥ 1`) and
`v ∈ wtSpan w₂` (`w₁ + w₂ ≥ 1`) lies in `flagStab F₀`. -/
theorem gspinTransvection_mem_flagStab [FiniteDimensional K V] (hQ : IsNondeg Q)
    {F₀ : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ}
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {w₁ w₂ : ℤ} {u v : V} (hu_wt : u ∈ wtSpan b₀ wt₀ w₁)
    (hv_wt : v ∈ wtSpan b₀ wt₀ w₂) (hw₁ : 1 ≤ w₁) (hw₁₂ : 1 ≤ w₁ + w₂) (hu : Q u = 0)
    (huv : bform Q u v = 0) :
    gspinTransvection hQ hu huv ∈ flagStab F₀ := by
  rw [mem_flagStab_iff]
  intro k x hx
  rw [specP_gspinTransvection]
  by_cases hk : (k : ℕ) = 0
  · rw [show k = 0 from Fin.ext hk, F₀.sub_zero, Submodule.mem_bot] at hx ⊢
    subst hx; simp
  · rw [F₀.sub_eq_flagWt] at hx ⊢
    set w : ℤ := (F₀.len : ℤ) + 1 - k
    have hw1 : 1 ≤ w := by have := k.isLt; omega
    have hux : bform Q u x = 0 := by
      rw [← b₀.sum_repr x, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases hj : wt₀ j < w
      · rw [hs₀.repr_eq_zero w x hx j hj, zero_mul]
      · rw [bform_eq_zero_of_mem_wtSpan hs₀.orth hu_wt (basis_mem_wtSpan j) (by omega), mul_zero]
    rw [hux, mul_zero, zero_smul, add_zero, mul_zero, zero_smul, sub_zero]
    by_cases hvx : bform Q v x = 0
    · rw [hvx, mul_zero, zero_smul, sub_zero]; exact hx
    · have hle : w ≤ w₁ := by
        by_contra hlt
        push Not at hlt
        apply hvx
        rw [← b₀.sum_repr x, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        by_cases hj : wt₀ j < w
        · rw [hs₀.repr_eq_zero w x hx j hj, zero_mul]
        · rw [bform_eq_zero_of_mem_wtSpan hs₀.orth hv_wt (basis_mem_wtSpan j) (by omega),
            mul_zero]
      have hu_mem : u ∈ flagWt F₀ w := by
        refine F₀.flagWt_anti hle ?_
        rw [hs₀.mem_flagWt_iff]
        intro j hj
        exact isHomog_of_mem_wtSpan hu_wt j (by omega)
      exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hu_mem)

/-- A transvection `gspinTransvection hQ hu huv` with `u ∈ wtSpan b wt a` and
`v ∈ wtSpan b wt (-a)` lies in `flagLevi b wt`. -/
theorem gspinTransvection_mem_flagLevi (hQ : IsNondeg Q)
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0)
    {a : ℤ} {u v : V} (hu_wt : u ∈ wtSpan b wt a) (hv_wt : v ∈ wtSpan b wt (-a))
    (hu : Q u = 0) (huv : bform Q u v = 0) :
    gspinTransvection hQ hu huv ∈ flagLevi (Q := Q) b wt := by
  refine mem_flagLevi_iff.2 fun j => isHomog_iff_mem_wtSpan.2 ?_
  rw [specP_gspinTransvection]
  by_cases ha : a = 0
  · subst ha
    rw [neg_zero] at hv_wt
    by_cases hj : wt j = 0
    · exact Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.add_mem _ (basis_mem_wtSpan j) (Submodule.smul_mem _ _ (hj ▸ hv_wt)))
        (Submodule.smul_mem _ _ (hj ▸ hu_wt))) (Submodule.smul_mem _ _ (hj ▸ hu_wt))
    · have h1 : bform Q u (b j) = 0 :=
        bform_eq_zero_of_mem_wtSpan horth hu_wt (basis_mem_wtSpan j) (by omega)
      have h2 : bform Q v (b j) = 0 :=
        bform_eq_zero_of_mem_wtSpan horth hv_wt (basis_mem_wtSpan j) (by omega)
      simp only [h1, h2, mul_zero, zero_smul, add_zero, sub_zero]
      exact basis_mem_wtSpan j
  · have hQv : Q v = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact bform_eq_zero_of_mem_wtSpan horth hv_wt hv_wt (by omega)
    rw [hQv, mul_zero, zero_mul, zero_smul, sub_zero]
    by_cases hj1 : wt j = -a
    · have h1 : bform Q v (b j) = 0 :=
        bform_eq_zero_of_mem_wtSpan horth hv_wt (basis_mem_wtSpan j) (by omega)
      rw [h1, mul_zero, zero_smul, sub_zero]
      exact Submodule.add_mem _ (basis_mem_wtSpan j) (Submodule.smul_mem _ _ (hj1 ▸ hv_wt))
    · by_cases hj2 : wt j = a
      · have h1 : bform Q u (b j) = 0 :=
          bform_eq_zero_of_mem_wtSpan horth hu_wt (basis_mem_wtSpan j) (by omega)
        rw [h1, mul_zero, zero_smul, add_zero]
        exact Submodule.sub_mem _ (basis_mem_wtSpan j) (Submodule.smul_mem _ _ (hj2 ▸ hu_wt))
      · have h1 : bform Q u (b j) = 0 :=
          bform_eq_zero_of_mem_wtSpan horth hu_wt (basis_mem_wtSpan j) (by omega)
        have h2 : bform Q v (b j) = 0 :=
          bform_eq_zero_of_mem_wtSpan horth hv_wt (basis_mem_wtSpan j) (by omega)
        simp only [h1, h2, mul_zero, zero_smul, add_zero, sub_zero]
        exact basis_mem_wtSpan j

end SiegelTransvection

/-! ## 2. Weight-space splitting of invariant subspaces and full-flag containment -/

section FullFlagContainment

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

/-- For a full isotropic flag, every isotropic vector of `Z_lenᗮ` lies in `Z_len`. -/
theorem IsotropicFlag.IsFull.mem_top {F₀ : IsotropicFlag Q} (h₀ : F₀.IsFull) {x : V}
    (hx : x ∈ (bform Q).orthogonal F₀.top) (hQx : Q x = 0) : x ∈ F₀.top := by
  have hiso : IsTotallyIsotropic Q (F₀.top ⊔ Submodule.span K {x}) := by
    intro u hu
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hzx : bform Q z x = 0 := hx z hz
    rw [QuadraticMap.map_add (⇑Q), F₀.isotropic _ z hz, QuadraticMap.map_smul, hQx, smul_zero,
      zero_add, zero_add, QuadraticMap.polar_smul_right, polar_eq_two_mul_bform, hzx, mul_zero,
      smul_zero]
  have hdim : finrank K F₀.top = wittIndex Q := by
    rw [IsotropicFlag.top, h₀.2, Fin.val_last, h₀.1]
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : F₀.top ≤ _)
    ((le_csSup (wittIndex_bdd Q) ⟨_, hiso, rfl⟩).trans_eq hdim.symm)
  rw [heq]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

/-- For a full isotropic flag `F₀` with splitting `(b₀, wt₀)`, `wtSpan b₀ wt₀ 0` is anisotropic. -/
theorem IsFlagSplitting.wtSpan_zero_anisotropic {F₀ : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull) (hs₀ : IsFlagSplitting F₀ b₀ wt₀)
    {x : V} (hx : x ∈ wtSpan b₀ wt₀ 0) (hQx : Q x = 0) : x = 0 := by
  have htop : x ∈ F₀.top := h₀.mem_top (fun z hz => by
    rw [← F₀.flagWt_one] at hz
    change bform Q z x = 0
    rw [← b₀.sum_repr z, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hj : wt₀ j < 1
    · rw [hs₀.repr_eq_zero 1 z hz j hj, zero_mul]
    · rw [bform_eq_zero_of_mem_wtSpan hs₀.orth (basis_mem_wtSpan j) hx (by omega), mul_zero]) hQx
  rw [← F₀.flagWt_one, hs₀.mem_flagWt_iff] at htop
  refine b₀.repr.injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  by_cases hi : wt₀ i = 0
  · exact htop i (by omega)
  · exact isHomog_of_mem_wtSpan hx i hi

omit [FiniteDimensional K V] in
/-- For a full isotropic flag `F₀` with splitting `(b₀, wt₀)`, each positive weight `w ∈ [1, len]`
has a unique basis vector `i` with `wt₀ i = w`. -/
theorem IsFlagSplitting.card_wt_eq_one_of_isFull {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w ≤ F₀.len) :
    Fintype.card {i // wt₀ i = w} = 1 := by
  classical
  have h1 : ∀ k : ℕ, k ≤ F₀.len →
      finrank K (flagWt F₀ ((F₀.len : ℤ) + 1 - k)) = k := by
    intro k hk
    rw [← F₀.sub_eq_flagWt ⟨k, Nat.lt_succ_of_le hk⟩]
    exact h₀.2 ⟨k, Nat.lt_succ_of_le hk⟩
  have hcard_ge := hs₀.finrank_flagWt_eq_card w
  have hcard_gt := hs₀.finrank_flagWt_eq_card (w + 1)
  have hdim_w : finrank K (flagWt F₀ w) = (F₀.len + 1 - w.toNat : ℕ) := by
    have hk : F₀.len + 1 - w.toNat ≤ F₀.len := by omega
    have hw_eq : ((F₀.len : ℤ) + 1 - (F₀.len + 1 - w.toNat : ℕ)) = w := by omega
    have := h1 (F₀.len + 1 - w.toNat) hk
    rwa [hw_eq] at this
  have hdim_w1 : finrank K (flagWt F₀ (w + 1)) = (F₀.len - w.toNat : ℕ) := by
    have hk : F₀.len - w.toNat ≤ F₀.len := by omega
    have hw_eq : ((F₀.len : ℤ) + 1 - (F₀.len - w.toNat : ℕ)) = w + 1 := by omega
    have := h1 (F₀.len - w.toNat) hk
    rwa [hw_eq] at this
  have hsplit : Fintype.card {i // w ≤ wt₀ i} =
      Fintype.card {i // wt₀ i = w} + Fintype.card {i // w + 1 ≤ wt₀ i} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => if h : wt₀ i = w then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, by omega⟩
        invFun := Sum.elim (fun x => ⟨x.1, le_of_eq x.2.symm⟩)
          (fun x => ⟨x.1, le_trans (Int.le_add_one le_rfl) x.2⟩)
        left_inv := fun ⟨i, hi⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with ⟨i, h⟩ | ⟨i, h⟩
          · simp [h]
          · simp [show wt₀ i ≠ w by omega] }
  omega

omit [FiniteDimensional K V] in
/-- For a full isotropic flag `F₀` with splitting `(b₀, wt₀)`, every nonzero weight `w`
has at most one basis vector (`wt₀ i = w → wt₀ j = w → i = j`). -/
theorem IsFlagSplitting.eq_of_wt_eq_of_isFull (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {w : ℤ} (hw : w ≠ 0) {i j : ι}
    (hi : wt₀ i = w) (hj : wt₀ j = w) : i = j := by
  have hcard : Fintype.card {k // wt₀ k = w} = 1 := by
    by_cases hpos : 1 ≤ w
    · exact hs₀.card_wt_eq_one_of_isFull h₀ hpos (hi ▸ hs₀.wt_le i)
    · have hneg : 1 ≤ -w := by omega
      have hneg_le : -w ≤ F₀.len := by have := hs₀.neg_len_le i; omega
      have hcn := hs₀.card_wt_neg hQ (-w)
      simp only [neg_neg] at hcn
      exact hcn.trans (hs₀.card_wt_eq_one_of_isFull h₀ hneg hneg_le)
  have : Subsingleton {k // wt₀ k = w} := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  exact congrArg Subtype.val (Subsingleton.elim (⟨i, hi⟩ : {k // wt₀ k = w}) ⟨j, hj⟩)

omit [FiniteDimensional K V] in
/-- A non-zero weight space of a full flag splitting is contained in `Z` as soon as `Z` contains
some nonzero vector in it. -/
theorem wtSpan_le_of_mem_of_isFull (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {w : ℤ} (hw : w ≠ 0) {Z : Submodule K V}
    {x : V} (hxZ : x ∈ Z) (hxw : x ∈ wtSpan b₀ wt₀ w) (hx0 : x ≠ 0) :
    wtSpan b₀ wt₀ w ≤ Z := by
  have hex : ∃ i, wt₀ i = w := by
    by_contra h
    push Not at h
    apply hx0
    have hwp : wtProj b₀ wt₀ w x = x := (isHomog_iff_wtProj x w).1 (isHomog_of_mem_wtSpan hxw)
    rw [← hwp, wtProj_eq_zero_of_forall_ne h, LinearMap.zero_apply]
  obtain ⟨i, hi⟩ := hex
  set c : K := b₀.repr x i
  have hx_eq : x = c • b₀ i := by
    conv_lhs => rw [← b₀.sum_repr x]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have hne : wt₀ j ≠ w := fun hj => hji (hs₀.eq_of_wt_eq_of_isFull hQ h₀ hw hj hi)
      rw [isHomog_of_mem_wtSpan hxw j hne, zero_smul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hc0 : c ≠ 0 := fun hc => hx0 (by rw [hx_eq, hc, zero_smul])
  have hbi : b₀ i ∈ Z := by
    have := Z.smul_mem c⁻¹ hxZ
    rwa [hx_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  rw [wtSpan, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ hw hj hi]
  exact hbi

/-- **Classification of a `flagStab F₀`-invariant totally isotropic subspace** (for full `F₀`,
over a field with an element `τ` of infinite multiplicative order, e.g. `1 < ‖τ‖` in a
`NontriviallyNormedField`). -/
theorem mem_isFull_or_swap_of_flagStab_mapsTo (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) {τ : K} (hτ : τ ≠ 0)
    (hτ_inj : Function.Injective fun a : ℤ => τ ^ a)
    {Z : Submodule K V} (hZiso : IsTotallyIsotropic Q Z)
    (hZstab : ∀ g ∈ flagStab F₀, ∀ z ∈ Z, specP Q g z ∈ Z) :
    (∃ k : Fin (F₀.len + 1), Z = F₀.sub k) ∨
      (wtSpan b₀ wt₀ 0 = ⊥ ∧ 1 ≤ F₀.len ∧
        Z = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1})) := by
  classical
  -- Step 1: regular cocharacter `T ∈ flagStab F₀` splits `Z` into weight spaces.
  obtain ⟨T, hT⟩ := exists_cochar_lift_of_orth (Q := Q) (b := b₀) (wt := wt₀) hQ hs₀.orth
    hs₀.sum_wt hτ
  have hT_levi : T ∈ flagLevi (Q := Q) b₀ wt₀ :=
    wtScalar_le_flagLevi ⟨fun w => τ ^ w, zpow_zero τ, hT⟩
  have hT_stab : T ∈ flagStab F₀ := hs₀.flagLevi_le_flagStab hT_levi
  have hZproj : ∀ z ∈ Z, ∀ w : ℤ, wtProj b₀ wt₀ w z ∈ Z := fun z hz w =>
    wtProj_mem_of_mapsTo hτ_inj (fun i => hT i) (fun x hx => hZstab T hT_stab x hx) hz w
  -- Step 2: `Z ∩ wtSpan 0 = ⊥`.
  have hZ0 : ∀ z ∈ Z, wtProj b₀ wt₀ 0 z = 0 := fun z hz =>
    hs₀.wtSpan_zero_anisotropic h₀ (isHomog_iff_mem_wtSpan.1 fun i hi => by
      rw [repr_wtProj, ite_eq_right hi]) (hZiso _ (hZproj z hz 0))
  have hZ_eq_span : Z = Submodule.span K (b₀ '' {i | b₀ i ∈ Z}) := by
    refine le_antisymm ?_ (Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hi))
    intro z hz
    rw [← b₀.sum_repr z]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hci : b₀.repr z i = 0
    · rw [hci, zero_smul]; exact Submodule.zero_mem _
    · have hwi0 : wt₀ i ≠ 0 := by
        intro h0
        have := congrArg (fun v => b₀.repr v i) (hZ0 z hz)
        rw [repr_wtProj, ite_eq_left h0, map_zero, Finsupp.zero_apply] at this
        exact hci this
      have hne : wtProj b₀ wt₀ (wt₀ i) z ≠ 0 := by
        intro h0
        have := congrArg (fun v => b₀.repr v i) h0
        rw [repr_wtProj, ite_eq_left rfl, map_zero, Finsupp.zero_apply] at this
        exact hci this
      have hle := wtSpan_le_of_mem_of_isFull hQ h₀ hs₀ hwi0 (hZproj z hz (wt₀ i))
        (isHomog_iff_mem_wtSpan.1 fun j hj => by rw [repr_wtProj, ite_eq_right hj]) hne
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hle (basis_mem_wtSpan i), rfl⟩)
  -- Opposite weights cannot both be in `Z`.
  have hnot_opp : ∀ {i j : ι}, wt₀ i + wt₀ j = 0 → b₀ i ∈ Z → b₀ j ∉ Z := by
    intro i j hij hi hj
    obtain ⟨k, hk, hbk⟩ := exists_bform_ne_of_orth hQ hs₀.orth i
    have hjk : j = k := by
      have hwi0 : wt₀ i ≠ 0 := fun h0 => b₀.ne_zero i
        (hs₀.wtSpan_zero_anisotropic h₀ (h0 ▸ basis_mem_wtSpan i) (hZiso _ hi))
      exact hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) (by omega) hk
    subst hjk
    exact hbk (bform_eq_zero_of_isTotallyIsotropic hZiso hi hj)
  -- No weight-0 basis vector in `Z`.
  have hne0 : ∀ {i : ι}, b₀ i ∈ Z → wt₀ i ≠ 0 := fun {i} hi h0 =>
    b₀.ne_zero i (hs₀.wtSpan_zero_anisotropic h₀ (h0 ▸ basis_mem_wtSpan i) (hZiso _ hi))
  -- Siegel Case 1a: if `1 ≤ wt₀ j < wt₀ i` and `b₀ j ∈ Z`, then `b₀ i ∈ Z`.
  have hup_pos : ∀ {i j : ι}, 1 ≤ wt₀ j → wt₀ j < wt₀ i → b₀ j ∈ Z → b₀ i ∈ Z := by
    intro i j hj1 hji hjZ
    obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
    have huQ : Q (b₀ i) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact hs₀.orth i i (by omega)
    have huv : bform Q (b₀ i) (b₀ k) = 0 := hs₀.orth i k (by omega)
    have hg := gspinTransvection_mem_flagStab hQ hs₀ (basis_mem_wtSpan i) (basis_mem_wtSpan k)
      (by omega) (by omega) huQ huv
    have hact := hZstab _ hg _ hjZ
    rw [specP_gspinTransvection] at hact
    have hij0 : bform Q (b₀ i) (b₀ j) = 0 := hs₀.orth i j (by omega)
    rw [hij0, mul_zero, zero_smul, add_zero, mul_zero, zero_smul, sub_zero] at hact
    have hsmul : (2 * bform Q (b₀ k) (b₀ j)) • b₀ i ∈ Z := by
      have := Z.sub_mem hjZ hact
      simpa using this
    have hc0 : 2 * bform Q (b₀ k) (b₀ j) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hjk)
    have := Z.smul_mem (2 * bform Q (b₀ k) (b₀ j))⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  -- Siegel Case 1b: if `wt₀ i < wt₀ j ≤ -1` and `b₀ i ∈ Z`, then `b₀ j ∈ Z`.
  have hup_neg : ∀ {i j : ι}, wt₀ i < wt₀ j → wt₀ j ≤ -1 → b₀ i ∈ Z → b₀ j ∈ Z := by
    intro i j hij hj1 hiZ
    obtain ⟨k, hk, hik⟩ := exists_bform_ne_of_orth hQ hs₀.orth i
    have huQ : Q (b₀ k) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact hs₀.orth k k (by omega)
    have huv : bform Q (b₀ k) (b₀ j) = 0 := hs₀.orth k j (by omega)
    have hg := gspinTransvection_mem_flagStab hQ hs₀ (basis_mem_wtSpan k) (basis_mem_wtSpan j)
      (by omega) (by omega) huQ huv
    have hact := hZstab _ hg _ hiZ
    rw [specP_gspinTransvection] at hact
    have hji0 : bform Q (b₀ j) (b₀ i) = 0 := hs₀.orth j i (by omega)
    have hQbj : Q (b₀ j) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth j j (by omega)
    rw [hji0, mul_zero, zero_smul, sub_zero, hQbj, mul_zero, zero_mul, zero_smul, sub_zero] at hact
    have hsmul : (2 * bform Q (b₀ k) (b₀ i)) • b₀ j ∈ Z := by
      have := Z.sub_mem hact hiZ
      simpa using this
    have hc0 : 2 * bform Q (b₀ k) (b₀ i) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hik)
    have := Z.smul_mem (2 * bform Q (b₀ k) (b₀ i))⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  -- Siegel Case 2: if `wt₀ j ≤ -1`, `1 ≤ wt₀ i`, `wt₀ i + wt₀ j ≠ 0`, `b₀ j ∈ Z`, then `b₀ i ∈ Z`.
  have hneg_to_pos : ∀ {i j : ι}, wt₀ j ≤ -1 → 1 ≤ wt₀ i → wt₀ i + wt₀ j ≠ 0 →
      b₀ j ∈ Z → b₀ i ∈ Z := by
    intro i j hj1 hi1 hij hjZ
    obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
    have huQ : Q (b₀ i) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth i i (by omega)
    have huv : bform Q (b₀ i) (b₀ k) = 0 := hs₀.orth i k (by omega)
    have hg := gspinTransvection_mem_flagStab hQ hs₀ (basis_mem_wtSpan i) (basis_mem_wtSpan k)
      hi1 (by omega) huQ huv
    have hact := hZstab _ hg _ hjZ
    rw [specP_gspinTransvection] at hact
    have hij0 : bform Q (b₀ i) (b₀ j) = 0 := hs₀.orth i j hij
    rw [hij0, mul_zero, zero_smul, add_zero, mul_zero, zero_smul, sub_zero] at hact
    have hsmul : (2 * bform Q (b₀ k) (b₀ j)) • b₀ i ∈ Z := by
      have := Z.sub_mem hjZ hact
      simpa using this
    have hc0 : 2 * bform Q (b₀ k) (b₀ j) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hjk)
    have := Z.smul_mem (2 * bform Q (b₀ k) (b₀ j))⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  -- Siegel Case 3: if `wt₀ j ≤ -1` and `b₀ j ∈ Z`, then `wtSpan b₀ wt₀ 0 = ⊥`.
  have hneg_forces_wt0_bot : ∀ {j : ι}, wt₀ j ≤ -1 → b₀ j ∈ Z → wtSpan b₀ wt₀ 0 = ⊥ := by
    intro j hj1 hjZ
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
    have huQ : Q (b₀ k) = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth k k (by omega)
    have huv : bform Q (b₀ k) v = 0 :=
      bform_eq_zero_of_mem_wtSpan hs₀.orth (basis_mem_wtSpan k) hv (by omega)
    have hg := gspinTransvection_mem_flagStab hQ hs₀ (basis_mem_wtSpan k) hv
      (by omega) (by omega) huQ huv
    have hact := hZstab _ hg _ hjZ
    have hp0 := hZ0 _ hact
    rw [specP_gspinTransvection] at hp0
    have hvj : bform Q v (b₀ j) = 0 :=
      bform_eq_zero_of_mem_wtSpan hs₀.orth hv (basis_mem_wtSpan j) (by omega)
    rw [hvj, mul_zero, zero_smul, sub_zero, map_sub, map_add, map_smul, map_smul,
      wtProj_apply_of_mem_wtSpan (basis_mem_wtSpan j) 0, ite_eq_right (by omega),
      wtProj_apply_of_mem_wtSpan hv 0, ite_eq_left rfl,
      wtProj_apply_of_mem_wtSpan (basis_mem_wtSpan k) 0, ite_eq_right (by omega),
      smul_zero, sub_zero, zero_add, smul_eq_zero] at hp0
    have hc0 : 2 * bform Q (b₀ k) (b₀ j) ≠ 0 :=
      mul_ne_zero (two_ne_zero' K) (by rw [bform_comm]; exact hjk)
    exact hp0.resolve_left hc0
  -- Split by whether any `j` with `wt₀ j ≤ -1` has `b₀ j ∈ Z`.
  by_cases hneg : ∃ j, wt₀ j ≤ -1 ∧ b₀ j ∈ Z
  · right
    obtain ⟨j₀, hj₀1, hj₀Z⟩ := hneg
    have hbot := hneg_forces_wt0_bot hj₀1 hj₀Z
    have hlen : 1 ≤ F₀.len := by have := hs₀.neg_len_le j₀; omega
    -- `wt₀ j₀` MUST be `-1` (if `wt₀ j₀ < -1`, then `wt = -1` is in `Z`, so `wt = -wt₀ j₀`
    -- is in `Z`, contradicting `hnot_opp`).
    have hneg_only_m1 : ∀ j, wt₀ j ≤ -1 → b₀ j ∈ Z → wt₀ j = -1 := by
      intro j hj1 hjZ
      by_contra hne
      have hjlt : wt₀ j < -1 := by omega
      obtain ⟨j1, hj1_eq⟩ := hs₀.exists_wt_eq_neg hQ (w := 1) le_rfl (by omega)
      have hj1Z : b₀ j1 ∈ Z := hup_neg (by omega) (by omega) hjZ
      obtain ⟨k, hk, -⟩ := exists_bform_ne_of_orth hQ hs₀.orth j
      have hkZ : b₀ k ∈ Z := hneg_to_pos (by omega) (by omega) (by omega) hj1Z
      exact hnot_opp (by omega) hkZ hjZ
    have hj₀_eq : wt₀ j₀ = -1 := hneg_only_m1 j₀ hj₀1 hj₀Z
    refine ⟨hbot, hlen, ?_⟩
    rw [hZ_eq_span]
    congr 1
    ext i
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hjZ, rfl⟩
      refine ⟨j, ?_, rfl⟩
      have hj0 := hne0 hjZ
      by_cases hjpos : 1 ≤ wt₀ j
      · by_cases hj1 : wt₀ j = 1
        · exact (hnot_opp (by omega) hjZ hj₀Z).elim
        · left; omega
      · right; exact hneg_only_m1 j (by omega) hjZ
    · rintro ⟨j, hj2 | hjm1, rfl⟩
      · exact ⟨j, hneg_to_pos (by omega) (by omega) (by omega) hj₀Z, rfl⟩
      · exact ⟨j, by rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) hjm1 hj₀_eq]; exact hj₀Z, rfl⟩
  · left
    push Not at hneg
    -- Every `i` with `b₀ i ∈ Z` has `wt₀ i ≥ 1`, and `{wt₀ i | b₀ i ∈ Z}` is upward closed.
    set s := Finset.univ.filter fun i : ι => b₀ i ∈ Z
    have hs_pos : ∀ i ∈ s, 1 ≤ wt₀ i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have h0' := hne0 hi.2
      by_contra hlt
      exact hneg i (by omega) hi.2
    have hcard_le : s.card ≤ F₀.len := by
      have hinj : Set.InjOn wt₀ (s : Set ι) := fun i hi j hj hij =>
        hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by have := hs_pos i hi; omega) hij rfl
      have himg_sub : s.image wt₀ ⊆ Finset.Icc (1 : ℤ) F₀.len := by
        intro w hw
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
        exact Finset.mem_Icc.2 ⟨hs_pos i hi, hs₀.wt_le i⟩
      have h1 := Finset.card_image_of_injOn hinj
      have h2 := Finset.card_le_card himg_sub
      rw [Int.card_Icc] at h2
      omega
    refine ⟨⟨s.card, Nat.lt_succ_of_le hcard_le⟩, ?_⟩
    rw [F₀.sub_eq_flagWt, hs₀.flagWt_eq_span]
    have hiff : ∀ i : ι, b₀ i ∈ Z ↔ (F₀.len : ℤ) + 1 - s.card ≤ wt₀ i := by
      by_cases hse : s.card = 0
      · intro i
        have hnone : b₀ i ∉ Z := fun hi => by
          have : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
          have := Finset.card_pos.2 ⟨i, this⟩
          omega
        simp only [hnone, hse, Nat.cast_zero, sub_zero, false_iff, not_le]
        have := hs₀.wt_le i; omega
      · have hsne : s.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hse)
        set m := (s.image wt₀).min' (hsne.image wt₀)
        have hm_mem : m ∈ s.image wt₀ := Finset.min'_mem _ _
        obtain ⟨i_min, hi_min_s, hi_min_wt⟩ := Finset.mem_image.1 hm_mem
        have hm1 : 1 ≤ m := hi_min_wt ▸ hs_pos i_min hi_min_s
        have hm_le : m ≤ F₀.len := hi_min_wt ▸ hs₀.wt_le i_min
        have himg_eq : s.image wt₀ = Finset.Icc m F₀.len := by
          refine Finset.Subset.antisymm ?_ ?_
          · intro w hw
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
            exact Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hw, hs₀.wt_le i⟩
          · intro w hw
            rw [Finset.mem_Icc] at hw
            obtain ⟨j, hj⟩ := hs₀.exists_wt_eq (by omega) hw.2
            refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hj⟩
            by_cases hmw : w = m
            · rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) (hj.trans hmw) hi_min_wt]
              exact (Finset.mem_filter.1 hi_min_s).2
            · exact hup_pos (by omega) (by omega) (Finset.mem_filter.1 hi_min_s).2
        have hm_eq : m = (F₀.len : ℤ) + 1 - s.card := by
          have hinj : Set.InjOn wt₀ (s : Set ι) := fun i hi j hj hij =>
            hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by have := hs_pos i hi; omega) hij rfl
          have hc := Finset.card_image_of_injOn hinj
          rw [himg_eq, Int.card_Icc] at hc
          omega
        intro i
        constructor
        · intro hi
          have hmem : wt₀ i ∈ s.image wt₀ :=
            Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
          rw [himg_eq, Finset.mem_Icc] at hmem
          omega
        · intro hi
          have hmem : wt₀ i ∈ s.image wt₀ := by
            rw [himg_eq, Finset.mem_Icc]; exact ⟨by omega, hs₀.wt_le i⟩
          obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem
          rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by omega) rfl hji]
          exact (Finset.mem_filter.1 hj).2
    rw [hZ_eq_span]
    congr 2
    ext i
    exact hiff i

/-- **Hyperbolic-plane swap preserves `flagStab`**: when `F₀` is full with `wtSpan 0 = ⊥` and
`1 ≤ F₀.len`, swapping weights `1 ↔ -1` produces a full flag `F₀'` with
`flagStab F₀' = flagStab F₀`. -/
theorem exists_swap_flagStab_eq (hQ : IsNondeg Q) {F₀ : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b₀ : Basis ι K V} {wt₀ : ι → ℤ} (h₀ : F₀.IsFull)
    (hs₀ : IsFlagSplitting F₀ b₀ wt₀) (hbot : wtSpan b₀ wt₀ 0 = ⊥) (hlen : 1 ≤ F₀.len) :
    ∃ (F₀' : IsotropicFlag Q) (hF' : F₀'.IsFull), flagStab F₀' = flagStab F₀ ∧
      (∀ k : Fin (F₀.len + 1), (k : ℕ) < F₀.len →
        F₀'.sub ⟨k, by have := hF'.1; have := h₀.1; have := k.isLt; omega⟩ = F₀.sub k) ∧
      F₀'.top = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1}) := by
  classical
  let wt' : ι → ℤ := fun i => if wt₀ i = 1 then -1 else if wt₀ i = -1 then 1 else wt₀ i
  have hwt'_ne0 : ∀ i, wt₀ i ≠ 0 := fun i h0 =>
    b₀.ne_zero i ((Submodule.mem_bot K).1 (hbot ▸ (h0 ▸ basis_mem_wtSpan i)))
  have hwt'_neg : ∀ i j, wt' i + wt' j = 0 ↔ wt₀ i + wt₀ j = 0 := by
    intro i j
    simp only [wt']
    split_ifs <;> omega
  have hg' : IsWtGrading Q b₀ wt' F₀.len :=
    { orth := fun i j h => hs₀.orth i j (fun h0 => h ((hwt'_neg i j).2 h0))
      sum_wt := by
        obtain ⟨i1, hi1⟩ := hs₀.exists_wt_eq le_rfl (by omega)
        obtain ⟨im1, him1⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
        have hne : im1 ≠ i1 := fun heq => by rw [heq, hi1] at him1; omega
        have hsum_diff : ∑ i, (wt' i - wt₀ i) = 0 := by
          have h1 : ∀ i, wt' i - wt₀ i =
              (if i = i1 then (-2 : ℤ) else 0) + (if i = im1 then (2 : ℤ) else 0) := by
            intro i
            simp only [wt']
            by_cases h : wt₀ i = 1
            · have hii1 := hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero h hi1
              subst hii1; simp [h, hne.symm]
            · by_cases hm : wt₀ i = -1
              · have hiim1 := hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) hm him1
                subst hiim1; simp [hm, hne]
              · have hne1 : i ≠ i1 := fun heq => h (heq ▸ hi1)
                have hnem1 : i ≠ im1 := fun heq => hm (heq ▸ him1)
                simp [h, hm, hne1, hnem1]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          omega
        rw [Finset.sum_sub_distrib, hs₀.sum_wt, sub_zero] at hsum_diff
        exact hsum_diff
      wt_le := fun j => by
        simp only [wt']
        have := hs₀.wt_le j
        split_ifs <;> omega
      exists_wt_eq := fun w hw1 hw2 => by
        by_cases h1 : w = 1
        · obtain ⟨j, hj⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
          exact ⟨j, by simp [wt', hj, h1]⟩
        · obtain ⟨j, hj⟩ := hs₀.exists_wt_eq hw1 hw2
          exact ⟨j, by simp [wt', hj, h1, show w ≠ -1 by omega]⟩ }
  set F₀' := hg'.flag hQ
  have hsub_lt : ∀ k : Fin (F₀.len + 1), (k : ℕ) < F₀.len → F₀'.sub k = F₀.sub k := by
    intro k hk
    have h2 : (2 : ℤ) ≤ (F₀.len : ℤ) + 1 - k := by omega
    rw [F₀.sub_eq_flagWt, hs₀.flagWt_eq_span]
    change Submodule.span K (b₀ '' {i | (F₀.len : ℤ) + 1 - k ≤ wt' i}) = _
    congr 2; ext i; simp only [Set.mem_ofPred_eq, wt']; split_ifs <;> omega
  have htop' : F₀'.top = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1}) := by
    change Submodule.span K (b₀ '' {i | (F₀.len : ℤ) + 1 - F₀.len ≤ wt' i}) = _
    congr 2; ext i; simp only [Set.mem_ofPred_eq, wt']; split_ifs <;> omega
  have hfull' : F₀'.IsFull := by
    refine ⟨h₀.1, fun k => ?_⟩
    by_cases hk : (k : ℕ) < F₀.len
    · rw [hsub_lt k hk]; exact h₀.2 k
    · have hkl : k = Fin.last F₀.len :=
        Fin.ext (by have : (k : ℕ) < F₀.len + 1 := k.isLt; simp only [Fin.val_last]; omega)
      subst hkl
      change finrank K F₀'.top = F₀.len
      rw [htop']
      have heq : Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1}) =
          Submodule.span K
            (Set.range (b₀ ∘ (Subtype.val : {i // 2 ≤ wt₀ i ∨ wt₀ i = -1} → ι))) := by
        congr 1; ext v; simp
      rw [heq, finrank_span_eq_card (b₀.linearIndependent.comp _ Subtype.val_injective)]
      obtain ⟨i1, hi1⟩ := hs₀.exists_wt_eq le_rfl (by omega)
      obtain ⟨im1, him1⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
      have hcard_top : Fintype.card {i // 1 ≤ wt₀ i} = F₀.len := by
        have h1 := hs₀.finrank_flagWt_eq_card 1
        rw [F₀.flagWt_one] at h1
        exact h1.symm.trans (h₀.2 (Fin.last F₀.len))
      rw [← hcard_top]
      refine Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ => if h : wt₀ i = -1 then ⟨i1, by omega⟩
            else ⟨i, by rcases hi with h2 | hm; omega; exact (h hm).elim⟩
          invFun := fun ⟨i, hi⟩ => if h : wt₀ i = 1 then ⟨im1, Or.inr him1⟩
            else ⟨i, Or.inl (by omega)⟩
          left_inv := fun ⟨i, hi⟩ => by
            dsimp only
            by_cases h : wt₀ i = -1
            · rw [dite_eq_left h, dite_eq_left hi1]
              exact Subtype.ext (hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) him1 h)
            · have h2 : 2 ≤ wt₀ i := hi.resolve_right h
              rw [dite_eq_right h, dite_eq_right (show wt₀ i ≠ 1 by omega)]
          right_inv := fun ⟨i, hi⟩ => by
            dsimp only
            by_cases h : wt₀ i = 1
            · rw [dite_eq_left h, dite_eq_left him1]
              exact Subtype.ext (hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero hi1 h)
            · have h2 : 2 ≤ wt₀ i := by omega
              rw [dite_eq_right h, dite_eq_right (show wt₀ i ≠ -1 by omega)] }
  -- Prove `flagStab F₀' = flagStab F₀` using the truncated flag `F_tr` of length `F₀.len - 1`.
  let wt_tr : ι → ℤ := fun i =>
    if wt₀ i = 1 ∨ wt₀ i = -1 then 0 else if 2 ≤ wt₀ i then wt₀ i - 1 else wt₀ i + 1
  have hg_tr : IsWtGrading Q b₀ wt_tr (F₀.len - 1) :=
    { orth := fun i j h => hs₀.orth i j (by
        intro h0; apply h; have hne0i := hwt'_ne0 i; have hne0j := hwt'_ne0 j
        simp only [wt_tr]; split_ifs <;> omega)
      sum_wt := by
        have : ∀ i : ι, wt_tr i = wt₀ i - if 1 ≤ wt₀ i then 1 else -1 := by
          intro i; have h0' := hwt'_ne0 i; simp only [wt_tr]; split_ifs <;> omega
        simp_rw [this, Finset.sum_sub_distrib, hs₀.sum_wt, zero_sub, neg_eq_zero]
        have hpos_neg : ∑ i : ι, (if 1 ≤ wt₀ i then (1 : ℤ) else -1) =
            ((Finset.univ.filter fun i => 1 ≤ wt₀ i).card : ℤ) -
              ((Finset.univ.filter fun i => ¬ 1 ≤ wt₀ i).card : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          simp [sub_eq_add_neg]
        rw [hpos_neg, sub_eq_zero]
        have hflt : (Finset.univ.filter fun i => ¬ 1 ≤ wt₀ i) =
            (Finset.univ.filter fun i => wt₀ i ≤ -1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := hwt'_ne0 i; omega
        rw [hflt, ← Fintype.card_subtype, ← Fintype.card_subtype, hs₀.card_wt_pos_eq_neg hQ]
      wt_le := fun j => by
        simp only [wt_tr]; have := hs₀.wt_le j; have := hwt'_ne0 j; split_ifs <;> omega
      exists_wt_eq := fun w hw1 hw2 => by
        obtain ⟨i, hi⟩ := hs₀.exists_wt_eq (w := w + 1) (by omega) (by omega)
        refine ⟨i, ?_⟩
        simp only [wt_tr, hi, show ¬ (w + 1 = 1 ∨ w + 1 = -1) by omega, show 2 ≤ w + 1 by omega,
          ite_false, ite_true]
        omega }
  set F_tr := hg_tr.flag hQ
  have hs_tr : IsFlagSplitting F_tr b₀ wt_tr := hg_tr.isFlagSplitting_flag hQ
  have htr_sub : ∀ k : Fin (F_tr.len + 1), F_tr.sub k =
      F₀.sub ⟨k, by have := k.isLt; change (k : ℕ) < F₀.len - 1 + 1 at this; omega⟩ := by
    intro k
    rw [F₀.sub_eq_flagWt, hs₀.flagWt_eq_span]
    change Submodule.span K (b₀ '' {i | ((F₀.len - 1 : ℕ) : ℤ) + 1 - k ≤ wt_tr i}) = _
    congr 2; ext i; simp only [Set.mem_ofPred_eq, wt_tr]
    have hk := k.isLt; change (k : ℕ) < F₀.len - 1 + 1 at hk
    have h0' := hwt'_ne0 i
    split_ifs <;> omega
  -- Every `g ∈ flagStab F_tr` fixes BOTH `F₀.top` and `F₀'.top`.
  have htr_fixes_both : ∀ g ∈ flagStab F_tr,
      (∀ v ∈ F₀.top, specP Q g v ∈ F₀.top) ∧ (∀ v ∈ F₀'.top, specP Q g v ∈ F₀'.top) := by
    intro g hg
    obtain ⟨m, hm, u, hu, rfl⟩ := hs_tr.exists_mem_flagLevi_mul hQ hg
    obtain ⟨i1, hi1⟩ := hs₀.exists_wt_eq le_rfl (by omega)
    obtain ⟨im1, him1⟩ := hs₀.exists_wt_eq_neg hQ le_rfl (by omega)
    have hwt_tr_0 : ∀ i, wt_tr i = 0 ↔ i = i1 ∨ i = im1 := fun i => by
      simp only [wt_tr]
      constructor
      · intro h
        split_ifs at h with h1 h2
        · rcases h1 with h1 | h1
          · exact Or.inl (hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero h1 hi1)
          · exact Or.inr (hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) h1 him1)
        · omega
        · have := hwt'_ne0 i; omega
      · rintro (rfl | rfl) <;> simp [hi1, him1]
    -- `m` acts on `span {b₀ i1, b₀ im1}` as an isometry of det `1`, so it preserves each line.
    have hm_lines : (∃ a : K, specP Q m (b₀ i1) = a • b₀ i1) ∧
        (∃ d : K, specP Q m (b₀ im1) = d • b₀ im1) := by
      have hdet := det_wtBlock_zero_eq_one hQ hs_tr hm
      have hne1 : i1 ≠ im1 := fun h => by rw [h, him1] at hi1; omega
      have hdecomp : ∀ x ∈ wtSpan b₀ wt_tr 0,
          x = b₀.repr x i1 • b₀ i1 + b₀.repr x im1 • b₀ im1 := by
        intro x hx
        conv_lhs => rw [← b₀.sum_repr x]
        rw [← Finset.sum_subset
          (show ({i1, im1} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _)]
        · rw [Finset.sum_pair hne1]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hwtne : wt_tr i ≠ 0 := fun h0 => (hwt_tr_0 i).1 h0 |>.elim hi.1 hi.2
          rw [isHomog_of_mem_wtSpan hx i hwtne, zero_smul]
      have hm1 : specP Q m (b₀ i1) ∈ wtSpan b₀ wt_tr 0 := by
        have := mem_flagLevi_iff.1 hm i1
        rw [(hwt_tr_0 i1).2 (Or.inl rfl)] at this
        exact isHomog_iff_mem_wtSpan.1 this
      have hmm1 : specP Q m (b₀ im1) ∈ wtSpan b₀ wt_tr 0 := by
        have := mem_flagLevi_iff.1 hm im1
        rw [(hwt_tr_0 im1).2 (Or.inr rfl)] at this
        exact isHomog_iff_mem_wtSpan.1 this
      set a := b₀.repr (specP Q m (b₀ i1)) i1
      set b := b₀.repr (specP Q m (b₀ i1)) im1
      set c := b₀.repr (specP Q m (b₀ im1)) i1
      set d := b₀.repr (specP Q m (b₀ im1)) im1
      have he1 : specP Q m (b₀ i1) = a • b₀ i1 + b • b₀ im1 := hdecomp _ hm1
      have hf1 : specP Q m (b₀ im1) = c • b₀ i1 + d • b₀ im1 := hdecomp _ hmm1
      have hQ1 : Q (b₀ i1) = 0 := by
        rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth i1 i1 (by omega)
      have hQm1 : Q (b₀ im1) = 0 := by
        rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs₀.orth im1 im1 (by omega)
      have hB1 : bform Q (b₀ i1) (b₀ im1) ≠ 0 := by
        obtain ⟨k, hk, hbk⟩ := exists_bform_ne_of_orth hQ hs₀.orth i1
        have hkeq : im1 = k := hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) him1 (by omega)
        rwa [hkeq]
      have hab : a * b = 0 := by
        have h := specP_isometry m (b₀ i1)
        rw [hQ1, he1, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul,
          hQ1, hQm1, smul_zero, smul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right, polar_eq_two_mul_bform, smul_eq_mul, smul_eq_mul] at h
        have h' : a * b * (2 * bform Q (b₀ i1) (b₀ im1)) = 0 := by linear_combination h
        exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero (two_ne_zero' K) hB1)
      have hcd : c * d = 0 := by
        have h := specP_isometry m (b₀ im1)
        rw [hQm1, hf1, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul,
          hQ1, hQm1, smul_zero, smul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right, polar_eq_two_mul_bform, smul_eq_mul, smul_eq_mul] at h
        have h' : c * d * (2 * bform Q (b₀ i1) (b₀ im1)) = 0 := by linear_combination h
        exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero (two_ne_zero' K) hB1)
      have had_bc : a * d + b * c = 1 := by
        have h := bform_specP m (b₀ i1) (b₀ im1)
        simp only [he1, hf1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hs₀.orth i1 i1 (by omega), hs₀.orth im1 im1 (by omega), bform_comm Q (b₀ im1) (b₀ i1),
          smul_eq_mul, mul_zero, add_zero, zero_add] at h
        have h' : (a * d + b * c - 1) * bform Q (b₀ i1) (b₀ im1) = 0 := by linear_combination h
        exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hB1)
      have hdet_eq : a * d - b * c = 1 := by
        rw [det_wtBlock_eq_det_toSquareBlockProp hm 0] at hdet
        rw [← hdet]
        let e2 : Fin 2 ≃ {i // wt_tr i = 0} :=
          { toFun := fun k => if k = 0 then ⟨i1, (hwt_tr_0 i1).2 (Or.inl rfl)⟩
              else ⟨im1, (hwt_tr_0 im1).2 (Or.inr rfl)⟩
            invFun := fun ⟨i, _⟩ => if i = i1 then 0 else 1
            left_inv := fun k => by fin_cases k <;> simp [hne1.symm]
            right_inv := fun ⟨i, hi⟩ => by
              rcases (hwt_tr_0 i).1 hi with rfl | rfl <;> simp [hne1.symm] }
        rw [← Matrix.det_reindex_self e2.symm, Matrix.det_fin_two]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.toSquareBlockProp, Matrix.toBlock_apply, Equiv.coe_fn_mk,
          LinearMap.toMatrix_apply, LinearEquiv.coe_coe, e2,
          Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        change a * d - b * c = a * d - c * b
        ring
      have hbc : b * c = 0 := by
        have h2 : 2 * (b * c) = 0 := by linear_combination had_bc - hdet_eq
        exact (mul_eq_zero.1 h2).resolve_left (two_ne_zero' K)
      have had : a * d = 1 := by linear_combination had_bc - hbc
      have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one had
      have hd0 : d ≠ 0 := right_ne_zero_of_mul_eq_one had
      have hb0 : b = 0 := (mul_eq_zero.1 hab).resolve_left ha0
      have hc0 : c = 0 := (mul_eq_zero.1 hcd).resolve_right hd0
      exact ⟨⟨a, by rw [he1, hb0, zero_smul, add_zero]⟩,
        ⟨d, by rw [hf1, hc0, zero_smul, zero_add]⟩⟩
    have hstep : ∀ (T : Submodule K V), F_tr.top ≤ T → T ≤ (bform Q).orthogonal F_tr.top →
        (∀ v ∈ T, specP Q m v ∈ T) → ∀ v ∈ T, specP Q (m * u) v ∈ T := by
      intro T hT1 hT2 hmT v hv
      rw [specP_mul_apply]
      have huT : specP Q u v ∈ T := by
        have hdiff := hu.2.2.1 v (hT2 hv)
        have : specP Q u v = (specP Q u v - v) + v := by abel
        rw [this]
        exact T.add_mem (hT1 hdiff) hv
      exact hmT _ huT
    have hFtr_le0 : F_tr.top ≤ F₀.top := by
      rw [IsotropicFlag.top, htr_sub (Fin.last F_tr.len), IsotropicFlag.top]
      exact F₀.strictMono.monotone (Fin.le_last _)
    have hFtr_le0' : F_tr.top ≤ F₀'.top := by
      rw [IsotropicFlag.top, htr_sub (Fin.last F_tr.len),
        ← hsub_lt _ (by simp only [Fin.val_last]; change F₀.len - 1 < F₀.len; omega),
        IsotropicFlag.top]
      exact F₀'.strictMono.monotone (Fin.le_last _)
    have h0_orth : F₀.top ≤ (bform Q).orthogonal F_tr.top := fun v hv z hz =>
      bform_eq_zero_of_isTotallyIsotropic (F₀.isotropic _) (hFtr_le0 hz) hv
    have h0'_orth : F₀'.top ≤ (bform Q).orthogonal F_tr.top := fun v hv z hz =>
      bform_eq_zero_of_isTotallyIsotropic (F₀'.isotropic _) (hFtr_le0' hz) hv
    have hm_span : ∀ (S : Set ι), (∀ i ∈ S, specP Q m (b₀ i) ∈ Submodule.span K (b₀ '' S)) →
        ∀ v ∈ Submodule.span K (b₀ '' S), specP Q m v ∈ Submodule.span K (b₀ '' S) := by
      intro S hS v hv
      refine Submodule.span_induction (p := fun v _ => specP Q m v ∈ Submodule.span K (b₀ '' S))
        (by rintro _ ⟨i, hi, rfl⟩; exact hS i hi) (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    have hm_top : ∀ v ∈ F₀.top, specP Q m v ∈ F₀.top := by
      have htop_eq : F₀.top = Submodule.span K (b₀ '' {i | 1 ≤ wt₀ i}) :=
        F₀.flagWt_one.symm.trans (hs₀.flagWt_eq_span 1)
      rw [htop_eq]
      refine hm_span _ fun i hi => ?_
      by_cases hi1' : wt₀ i = 1
      · rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ one_ne_zero hi1' hi1]
        obtain ⟨a, ha⟩ := hm_lines.1
        rw [ha]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i1, by simp [hi1], rfl⟩)
      · have hi2 : 2 ≤ wt₀ i := by simp only [Set.mem_ofPred_eq] at hi; omega
        have hmem : specP Q m (b₀ i) ∈ F_tr.top := by
          have := hs_tr.flagLevi_le_flagStab hm
          refine flagStab_mapsTo this (Fin.last F_tr.len) ?_
          refine Submodule.subset_span ⟨i, ?_, rfl⟩
          change ((F₀.len - 1 : ℕ) : ℤ) + 1 - (F₀.len - 1 : ℕ) ≤ wt_tr i
          simp only [wt_tr, show ¬ (wt₀ i = 1 ∨ wt₀ i = -1) by omega, hi2, ite_false, ite_true]
          omega
        exact htop_eq ▸ hFtr_le0 hmem
    have hm_top' : ∀ v ∈ F₀'.top, specP Q m v ∈ F₀'.top := by
      rw [htop']
      refine hm_span _ fun i hi => ?_
      rcases hi with hi2 | him1'
      · have hmem : specP Q m (b₀ i) ∈ F_tr.top := by
          have := hs_tr.flagLevi_le_flagStab hm
          refine flagStab_mapsTo this (Fin.last F_tr.len) ?_
          refine Submodule.subset_span ⟨i, ?_, rfl⟩
          change ((F₀.len - 1 : ℕ) : ℤ) + 1 - (F₀.len - 1 : ℕ) ≤ wt_tr i
          simp only [wt_tr, show ¬ (wt₀ i = 1 ∨ wt₀ i = -1) by omega, hi2, ite_false, ite_true]
          omega
        exact htop' ▸ hFtr_le0' hmem
      · rw [hs₀.eq_of_wt_eq_of_isFull hQ h₀ (by norm_num) him1' him1]
        obtain ⟨d, hd⟩ := hm_lines.2
        rw [hd]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨im1, Or.inr him1, rfl⟩)
    exact ⟨hstep _ hFtr_le0 h0_orth hm_top, hstep _ hFtr_le0' h0'_orth hm_top'⟩
  have hstab_eq : flagStab F₀' = flagStab F₀ := by
    ext g
    simp only [mem_flagStab_iff]
    constructor
    · intro hg k v hv
      by_cases hk : (k : ℕ) < F₀.len
      · rw [← hsub_lt k hk]; exact hg k v (hsub_lt k hk ▸ hv)
      · have hkl : k = Fin.last F₀.len :=
          Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
        subst hkl
        have hgtr : g ∈ flagStab F_tr := mem_flagStab_iff.2 fun j x hx => by
          have hjlt : (j : ℕ) < F₀.len := by
            have := j.isLt; change (j : ℕ) < F₀.len - 1 + 1 at this; omega
          rw [htr_sub j, ← hsub_lt ⟨j, by omega⟩ hjlt] at hx ⊢
          exact hg _ x hx
        exact (htr_fixes_both g hgtr).1 v hv
    · intro hg k v hv
      by_cases hk : (k : ℕ) < F₀.len
      · rw [hsub_lt k hk]; exact hg k v (hsub_lt k hk ▸ hv)
      · have hkl : k = Fin.last F₀.len :=
          Fin.ext (by have : (k : ℕ) < F₀.len + 1 := k.isLt; simp only [Fin.val_last]; omega)
        subst hkl
        have hgtr : g ∈ flagStab F_tr := mem_flagStab_iff.2 fun j x hx => by
          rw [htr_sub j] at hx ⊢
          exact hg _ x hx
        exact (htr_fixes_both g hgtr).2 v hv
  exact ⟨F₀', hfull', hstab_eq, hsub_lt, htop'⟩

/-- **Every member of `F` is a member of a full flag `F₀'` with `flagStab F₀' = flagStab F₀`**
whenever `flagStab F₀ ≤ flagStab F` and `F₀` is full. -/
theorem exists_isFull_flagStab_eq_sub_mem (hQ : IsNondeg Q) {F₀ F : IsotropicFlag Q}
    (h₀ : F₀.IsFull) (hsub : flagStab F₀ ≤ flagStab F) {τ : K} (hτ : τ ≠ 0)
    (hτ_inj : Function.Injective fun a : ℤ => τ ^ a) :
    ∃ F₀' : IsotropicFlag Q, F₀'.IsFull ∧ flagStab F₀' = flagStab F₀ ∧
      ∀ k : Fin (F.len + 1), ∃ j : Fin (F₀'.len + 1), F.sub k = F₀'.sub j := by
  obtain ⟨ι, _, _, b₀, wt₀, hs₀⟩ := exists_flagSplitting hQ F₀
  have hcl : ∀ k : Fin (F.len + 1),
      (∃ j : Fin (F₀.len + 1), F.sub k = F₀.sub j) ∨
        (wtSpan b₀ wt₀ 0 = ⊥ ∧ 1 ≤ F₀.len ∧
          F.sub k = Submodule.span K (b₀ '' {i | 2 ≤ wt₀ i ∨ wt₀ i = -1})) := fun k =>
    mem_isFull_or_swap_of_flagStab_mapsTo hQ h₀ hs₀ hτ hτ_inj (F.isotropic k)
      (fun g hg z hz => flagStab_mapsTo (hsub hg) k hz)
  by_cases hswap : ∃ k : Fin (F.len + 1), ¬ ∃ j : Fin (F₀.len + 1), F.sub k = F₀.sub j
  · obtain ⟨k₀, hk₀⟩ := hswap
    obtain ⟨hbot, hlen, hk₀_eq⟩ := (hcl k₀).resolve_left hk₀
    obtain ⟨F₀', hfull', hstab', hlt', htop'⟩ := exists_swap_flagStab_eq hQ h₀ hs₀ hbot hlen
    refine ⟨F₀', hfull', hstab', fun k => ?_⟩
    rcases hcl k with ⟨j, hj⟩ | ⟨_, _, hkeq⟩
    · by_cases hjl : (j : ℕ) < F₀.len
      · exact ⟨⟨j, by have := hfull'.1; have := h₀.1; omega⟩, hj.trans (hlt' j hjl).symm⟩
      · have hjlast : j = Fin.last F₀.len :=
          Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        subst hjlast
        have hdim_k : finrank K (F.sub k) = F₀.len := by rw [hj]; exact h₀.2 (Fin.last F₀.len)
        have hdim_k0 : finrank K (F.sub k₀) = F₀.len := by
          rw [hk₀_eq, ← htop', IsotropicFlag.top, hfull'.2 (Fin.last F₀'.len), Fin.val_last,
            hfull'.1, h₀.1]
        have hkeqk0 : k = k₀ := by
          rcases lt_trichotomy k k₀ with h | h | h
          · exact absurd (Submodule.finrank_lt_finrank_of_lt (F.strictMono h)) (by omega)
          · exact h
          · exact absurd (Submodule.finrank_lt_finrank_of_lt (F.strictMono h)) (by omega)
        exact (hk₀ ⟨Fin.last F₀.len, hkeqk0 ▸ hj⟩).elim
    · exact ⟨Fin.last F₀'.len, hkeq.trans htop'.symm⟩
  · push Not at hswap
    exact ⟨F₀, h₀, rfl, hswap⟩

end FullFlagContainment

/-! ## 3. Flag refinement, unipotent inclusion, and refined splitting -/

section RefinedSplitting

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- `F` **refines** `F₀` if every subspace in the coarser flag `F₀` is also a subspace in `F`.
This implies `flagStab F ≤ flagStab F₀` (`flagStab_le_of_refines`) and
`flagUnip F₀ ≤ flagUnip F` (`flagUnip_le_of_refines`). -/
def IsotropicFlag.Refines (F F₀ : IsotropicFlag Q) : Prop :=
  ∀ k : Fin (F₀.len + 1), ∃ j : Fin (F.len + 1), F₀.sub k = F.sub j

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.refl (F : IsotropicFlag Q) : F.Refines F :=
  fun k => ⟨k, rfl⟩

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.trans {F₁ F₂ F₃ : IsotropicFlag Q}
    (h₁₂ : F₁.Refines F₂) (h₂₃ : F₂.Refines F₃) : F₁.Refines F₃ := fun k => by
  obtain ⟨j, hj⟩ := h₂₃ k
  obtain ⟨i, hi⟩ := h₁₂ j
  exact ⟨i, hj.trans hi⟩

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.of_len_zero (F : IsotropicFlag Q) {F₀ : IsotropicFlag Q}
    (h0 : F₀.len = 0) : F.Refines F₀ := fun k => by
  have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
  subst hk
  exact ⟨0, F₀.sub_zero.trans F.sub_zero.symm⟩

omit [Invertible (2 : K)] in
theorem IsotropicFlag.Refines.top_le {F F₀ : IsotropicFlag Q} (h : F.Refines F₀) :
    F₀.top ≤ F.top := by
  obtain ⟨j, hj⟩ := h (Fin.last F₀.len)
  rw [IsotropicFlag.top, hj]
  exact F.strictMono.monotone (Fin.le_last j)

/-- A refining flag has a smaller stabilizer: `P_F ≤ P_{F₀}`. -/
theorem flagStab_le_of_refines {F F₀ : IsotropicFlag Q} (h : F.Refines F₀) :
    flagStab F ≤ flagStab F₀ := fun g hg k => by
  obtain ⟨j, hj⟩ := h k
  rw [hj]
  exact hg j

/-- Every isotropic flag of a finite-dimensional nondegenerate quadratic space is refined by a
full isotropic flag. -/
theorem IsotropicFlag.exists_isFull_refines [FiniteDimensional K V] (hQ : IsNondeg Q)
    (Fl : IsotropicFlag Q) : ∃ Fl₀ : IsotropicFlag Q, Fl₀.IsFull ∧ Fl₀.Refines Fl := by
  have hQn : Q.Nondegenerate := (isNondeg_iff_nondegenerate Q).1 hQ
  obtain ⟨U, hFlU, hUiso, hUdim⟩ :=
    QuadraticMap.IsTotallyIsotropic.exists_le_finrank_eq_wittIndex (W := Fl.top) hQn
      (Fl.isotropic (Fin.last Fl.len))
  rw [← wittIndex_eq_regularFormClass_wittIndex Q hQn] at hUdim
  obtain ⟨s, hs0, hsU, hsub⟩ : ∃ s : LTSeries (Submodule K V), s.head = ⊥ ∧ s.last = U ∧
      ∀ i, ∃ j, Fl.sub i = s j := by
    let s₀ : LTSeries (Submodule K V) :=
      ⟨Fl.len, Fl.sub, fun i => Fl.strictMono i.castSucc_lt_succ⟩
    rcases hFlU.eq_or_lt with h | h
    · exact ⟨s₀, Fl.sub_zero, h, fun i => ⟨i, rfl⟩⟩
    · exact ⟨s₀.snoc U h, (RelSeries.head_snoc _ _ _).trans Fl.sub_zero, RelSeries.last_snoc _ _ _,
        fun i => ⟨i.castSucc, (RelSeries.snoc_castSucc s₀ U h i).symm⟩⟩
  obtain ⟨t, i, hti, hi0, hilast⟩ := s.exists_relSeries_covBy
  have ht0 : t 0 = ⊥ := by rw [← hi0]; exact (congrFun hti 0).trans hs0
  have htU : t (Fin.last _) = U := by rw [← hilast]; exact (congrFun hti _).trans hsU
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun j => (t.step j).lt
  have hdim : ∀ j, finrank K (t j) = j := fun j => by
    induction j using Fin.induction with
    | zero => rw [ht0, finrank_bot]; rfl
    | succ j ih =>
      obtain ⟨x, hx, hxj⟩ := Set.exists_of_ssubset (SetLike.coe_ssubset_coe.2 (t.step j).lt)
      have h : t j.castSucc ⊔ K ∙ x = t j.succ := ((t.step j).eq_or_eq le_sup_left
        (sup_le (t.step j).le ((Submodule.span_singleton_le_iff_mem _ _).2 hx))).resolve_left
          fun h => hxj (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
      rw [← h, Submodule.finrank_sup_span_singleton hxj, ih]; rfl
  exact ⟨⟨t.length, t, ht0, hmono, fun j u hu =>
      hUiso u (htU ▸ hmono.monotone (Fin.le_last j) hu)⟩,
    ⟨(hdim (Fin.last _)).symm.trans (htU ▸ hUdim), hdim⟩,
    fun k => (hsub k).elim fun j hj => ⟨i j, hj.trans (congrFun hti j).symm⟩⟩

/-- Every isotropic flag of a finite-dimensional nondegenerate quadratic space is refined by a
full isotropic flag whose stabilizer is contained in `flagStab Fl`. -/
theorem IsotropicFlag.exists_isFull_flagStab_le [FiniteDimensional K V] (hQ : IsNondeg Q)
    (Fl : IsotropicFlag Q) :
    ∃ Fl₀ : IsotropicFlag Q, Fl₀.IsFull ∧ flagStab Fl₀ ≤ flagStab Fl :=
  (Fl.exists_isFull_refines hQ).imp fun _ h => ⟨h.1, flagStab_le_of_refines h.2⟩

omit [Invertible (2 : K)] in
/-- Every step `F.sub j` of a refinement `F` of `F₀` either contains `F₀.top`, or sits inside a
single gap `F₀.sub k ≤ F.sub j < F.sub j' = F₀.sub (k + 1)` of the coarser flag `F₀`. -/
theorem IsotropicFlag.Refines.top_le_or_exists_step {F F₀ : IsotropicFlag Q}
    (h : F.Refines F₀) (j : Fin (F.len + 1)) :
    F₀.top ≤ F.sub j ∨
      ∃ (k : Fin F₀.len) (j' : Fin (F.len + 1)),
        F₀.sub k.castSucc ≤ F.sub j ∧ j < j' ∧ F₀.sub k.succ = F.sub j' := by
  classical
  set S := Finset.univ.filter fun k : Fin (F₀.len + 1) => F₀.sub k ≤ F.sub j
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rw [F₀.sub_zero]; exact bot_le⟩⟩
  set k := S.max' hSne
  have hk_le : F₀.sub k ≤ F.sub j := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
  by_cases hkl : (k : ℕ) = F₀.len
  · left
    have hk' : k = Fin.last F₀.len := Fin.ext hkl
    rw [IsotropicFlag.top, ← hk']
    exact hk_le
  · right
    let k' : Fin F₀.len := ⟨k, by have := k.isLt; omega⟩
    have hnot : ¬ F₀.sub k'.succ ≤ F.sub j := fun hle => by
      have hmax := Finset.le_max' S k'.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
      change (k'.succ : ℕ) ≤ (k : ℕ) at hmax
      simp [k'] at hmax
    obtain ⟨j', hj'⟩ := h k'.succ
    have hlt : j < j' := by
      by_contra hle; push Not at hle
      exact hnot (hj'.symm ▸ F.strictMono.monotone hle)
    exact ⟨k', j', hk_le, hlt, hj'⟩

variable [FiniteDimensional K V]

/-- If every member of `F` is a member of `F₀'`, then `flagUnip F ≤ flagStab F₀'`. -/
theorem flagUnip_le_flagStab_of_sub_mem {F F₀' : IsotropicFlag Q}
    (href : F₀'.Refines F) :
    flagUnip F ≤ flagStab F₀' := by
  intro u hu
  rw [mem_flagStab_iff]
  intro j v hv
  have hadd : ∀ w, w = (w - v) + v := fun w => by abel
  rcases href.top_le_or_exists_step j with htop | ⟨k', j', hk_le, hlt, hj'⟩
  · have hv_orth : v ∈ (bform Q).orthogonal F.top := fun z hz =>
      bform_eq_zero_of_isTotallyIsotropic (F₀'.isotropic j) (htop hz) hv
    rw [hadd (specP Q u v)]
    exact (F₀'.sub j).add_mem (htop (hu.2.2.1 v hv_orth)) hv
  · have hv' : v ∈ F.sub k'.succ := hj'.symm ▸ F₀'.strictMono.monotone hlt.le hv
    rw [hadd (specP Q u v)]
    exact (F₀'.sub j).add_mem (hk_le (hu.2.1 k' v hv')) hv

/-- A refining flag has a larger unipotent radical: `N_{F₀} ≤ N_F`. -/
theorem flagUnip_le_of_refines {F F₀ : IsotropicFlag Q} (h : F.Refines F₀) :
    flagUnip F₀ ≤ flagUnip F := by
  intro u hu
  refine ⟨flagUnip_le_flagStab_of_sub_mem h hu, fun j v hv => ?_, fun v hv => ?_, hu.2.2.2⟩
  · rcases h.top_le_or_exists_step j.castSucc with htop | ⟨k', j', hk_le, hlt, hj'⟩
    · have htop_succ : F₀.top ≤ F.sub j.succ :=
        htop.trans (F.strictMono.monotone (Fin.castSucc_le_succ j))
      have hv_orth : v ∈ (bform Q).orthogonal F₀.top := fun z hz =>
        bform_eq_zero_of_isTotallyIsotropic (F.isotropic j.succ) (htop_succ hz) hv
      exact htop (hu.2.2.1 v hv_orth)
    · have hj_le : j.succ ≤ j' := by
        change (j : ℕ) + 1 ≤ (j' : ℕ)
        have : (j : ℕ) < (j' : ℕ) := hlt
        omega
      exact hk_le (hu.2.1 k' v (hj'.symm ▸ F.strictMono.monotone hj_le hv))
  · exact h.top_le (hu.2.2.1 v fun z hz => hv z (h.top_le hz))

/-- **Refined flag splitting**: given a flag splitting `(b, wt)` of `F` and a full flag `F₀'` whose
steps include every step of `F`, there is a splitting `(b', wt')` of `F₀'` whose every basis vector
lies in a single weight space of `(b, wt)` and whose weight-`0` vectors lie in `wtSpan b wt 0`. -/
theorem exists_flagSplitting_refining (hQ : IsNondeg Q) {F F₀' : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting F b wt) (h₀' : F₀'.IsFull)
    (href : ∀ k : Fin (F.len + 1), ∃ j : Fin (F₀'.len + 1), F.sub k = F₀'.sub j) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (b' : Basis κ K V) (wt' : κ → ℤ),
      IsFlagSplitting F₀' b' wt' ∧
      (∀ i, ∃ w, b' i ∈ wtSpan b wt w) ∧
      (∀ i, wt' i = 0 → b' i ∈ wtSpan b wt 0) := by
  classical
  choose idxF hidxF using href
  have hidxF_zero : idxF 0 = 0 := by
    have h := hidxF 0
    rw [F.sub_zero] at h
    exact Fin.ext (by have := h₀'.2 (idxF 0); rw [← h, finrank_bot] at this; exact this.symm)
  have hidxF_strictMono : StrictMono idxF := by
    intro a b hab
    by_contra hle; push Not at hle
    exact (F.strictMono hab).not_ge
      (by rw [hidxF a, hidxF b]; exact F₀'.strictMono.monotone hle)
  have hstep_pos : ∀ k : Fin F.len,
      F.sub k.succ = F.sub k.castSucc ⊔ wtSpan b wt ((F.len : ℤ) - k) := by
    intro k
    rw [F.sub_eq_flagWt, F.sub_eq_flagWt]
    ext v
    rw [hs.mem_flagWt_iff, Submodule.mem_sup]
    constructor
    · intro hv
      refine ⟨v - wtProj b wt ((F.len : ℤ) - k) v, ?_, wtProj b wt ((F.len : ℤ) - k) v,
        isHomog_iff_mem_wtSpan.1 (fun i hi => by rw [repr_wtProj, ite_eq_right hi]), by abel⟩
      rw [hs.mem_flagWt_iff]
      intro i hi
      simp only [map_sub, Finsupp.sub_apply, repr_wtProj]
      by_cases heq : wt i = (F.len : ℤ) - k
      · rw [ite_eq_left heq, sub_self]
      · rw [ite_eq_right heq, sub_zero]
        exact hv i
          (by simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; push_cast at hi ⊢; omega)
    · rintro ⟨x, hx, y, hy, rfl⟩ i hi
      rw [hs.mem_flagWt_iff] at hx
      simp only [map_add, Finsupp.add_apply]
      rw [hx i (by simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢; push_cast at hi ⊢; omega),
        isHomog_of_mem_wtSpan hy i (by simp only [Fin.val_succ] at hi; push_cast at hi; omega),
        add_zero]
  set jTop : Fin (F₀'.len + 1) := idxF (Fin.last F.len)
  have hj_block : ∀ j : Fin F₀'.len, (j : ℕ) < jTop →
      ∃ k : Fin F.len, (idxF k.castSucc : ℕ) ≤ j ∧ (j : ℕ) < idxF k.succ := by
    intro j hj
    set S := Finset.univ.filter fun k : Fin (F.len + 1) => (idxF k : ℕ) ≤ j
    have hSne : S.Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hidxF_zero]; simp⟩⟩
    set k := S.max' hSne
    have hk_le : (idxF k : ℕ) ≤ j := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
    have hk_lt : (k : ℕ) < F.len := by
      by_contra hge
      have hkl : k = Fin.last F.len :=
        Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
      rw [hkl] at hk_le; change (jTop : ℕ) ≤ j at hk_le; omega
    refine ⟨⟨k, hk_lt⟩, hk_le, ?_⟩
    by_contra hge; push Not at hge
    have hmem : (⟨k, hk_lt⟩ : Fin F.len).succ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
    have := Finset.le_max' S _ hmem
    change (k : ℕ) + 1 ≤ (k : ℕ) at this
    omega
  choose blockK hblock_lo hblock_hi using hj_block
  have hex_e : ∀ j : {j : Fin F₀'.len // (j : ℕ) < jTop},
      ∃ v : V, v ∈ F₀'.sub j.1.succ ∧ v ∉ F₀'.sub j.1.castSucc ∧
        v ∈ wtSpan b wt ((F.len : ℤ) - blockK j.1 j.2) := by
    intro ⟨j, hj⟩
    set k := blockK j hj
    have hle1 : F.sub k.castSucc ≤ F₀'.sub j.castSucc := by
      rw [hidxF k.castSucc]; exact F₀'.strictMono.monotone (hblock_lo j hj)
    have hle2 : F₀'.sub j.succ ≤ F.sub k.succ := by
      rw [hidxF k.succ]; exact F₀'.strictMono.monotone (hblock_hi j hj)
    have hlt : F₀'.sub j.castSucc < F₀'.sub j.succ := F₀'.strictMono (Fin.castSucc_lt_succ)
    obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt hlt
    have hx_sup : x ∈ F.sub k.castSucc ⊔ wtSpan b wt ((F.len : ℤ) - k) :=
      hstep_pos k ▸ hle2 hx1
    rw [Submodule.mem_sup] at hx_sup
    obtain ⟨y, hy, z, hz, rfl⟩ := hx_sup
    refine ⟨z, ?_, ?_, hz⟩
    · have hy' : y ∈ F₀'.sub j.succ := hlt.le (hle1 hy)
      have := (F₀'.sub j.succ).sub_mem hx1 hy'
      rwa [add_sub_cancel_left] at this
    · intro hz'
      exact hx2 ((F₀'.sub j.castSucc).add_mem (hle1 hy) hz')
  choose ePos hePos_mem hePos_notMem hePos_wt using hex_e
  have hePos_li : LinearIndependent K ePos := by
    rw [linearIndependent_iff']
    intro s c hc
    by_contra hne
    push Not at hne
    set t := s.filter fun j => c j ≠ 0
    have htne : t.Nonempty := by
      obtain ⟨j, hj, hcj⟩ := hne
      exact ⟨j, Finset.mem_filter.2 ⟨hj, hcj⟩⟩
    let jMax := t.max' htne
    have hjMax_t : jMax ∈ t := Finset.max'_mem t htne
    have hcMax : c jMax ≠ 0 := (Finset.mem_filter.1 hjMax_t).2
    have hsum_mem : ∑ j ∈ s.erase jMax, c j • ePos j ∈ F₀'.sub jMax.1.castSucc := by
      refine Submodule.sum_mem _ fun j hj => ?_
      by_cases hcj : c j = 0
      · rw [hcj, zero_smul]; exact Submodule.zero_mem _
      · have hjt : j ∈ t := Finset.mem_filter.2 ⟨(Finset.mem_erase.1 hj).2, hcj⟩
        have hle : j ≤ jMax := Finset.le_max' t j hjt
        have hlt : (j.1 : ℕ) < (jMax.1 : ℕ) :=
          lt_of_le_of_ne hle (fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext (Fin.ext h)))
        exact Submodule.smul_mem _ _
          (F₀'.strictMono.monotone (show j.1.succ ≤ jMax.1.castSucc from hlt) (hePos_mem j))
    have hceq : c jMax • ePos jMax = -(∑ j ∈ s.erase jMax, c j • ePos j) := by
      have := Finset.add_sum_erase s (fun j => c j • ePos j) (Finset.mem_filter.1 hjMax_t).1
      rw [hc] at this
      exact eq_neg_of_add_eq_zero_left this
    have he_mem : ePos jMax ∈ F₀'.sub jMax.1.castSucc := by
      have := (F₀'.sub jMax.1.castSucc).smul_mem (c jMax)⁻¹
        ((F₀'.sub jMax.1.castSucc).neg_mem hsum_mem)
      rwa [← hceq, smul_smul, inv_mul_cancel₀ hcMax, one_smul] at this
    exact hePos_notMem jMax he_mem
  have hePos_span_top : Submodule.span K (Set.range ePos) = F.top := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [IsotropicFlag.top, hidxF (Fin.last F.len)]
      exact F₀'.strictMono.monotone (show j.1.succ ≤ jTop from j.2) (hePos_mem j)
    · rw [finrank_span_eq_card hePos_li, IsotropicFlag.top, hidxF (Fin.last F.len), h₀'.2 jTop]
      have hcard : Fintype.card {j : Fin F₀'.len // (j : ℕ) < jTop} = (jTop : ℕ) := by
        refine Fintype.card_congr
          { toFun := fun ⟨j, hj⟩ => ⟨j, hj⟩
            invFun := fun ⟨n, hn⟩ => ⟨⟨n, lt_of_lt_of_le hn (Nat.le_of_lt_succ jTop.isLt)⟩, hn⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl } |>.trans (Fintype.card_fin _)
      exact hcard
  have hex_f : ∀ j : {j : Fin F₀'.len // (j : ℕ) < jTop},
      ∃ v : V, v ∈ wtSpan b wt (-((F.len : ℤ) - blockK j.1 j.2)) ∧
        ∀ j' : {j : Fin F₀'.len // (j : ℕ) < jTop},
          bform Q v (ePos j') = if j' = j then 1 else 0 := by
    intro j
    let bTop : Basis {j : Fin F₀'.len // (j : ℕ) < jTop} K F.top :=
      Basis.span hePos_li |>.map (LinearEquiv.ofEq _ _ hePos_span_top)
    have hbTop : ∀ j', (bTop j' : V) = ePos j' := fun j' => by
      simp [bTop, Basis.span_apply]
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (bTop.coord j)
    set v₀ : V := ((bform Q).toDual hQ).symm φ
    set v : V := wtProj b wt (-((F.len : ℤ) - blockK j.1 j.2)) v₀
    refine ⟨v, isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi],
      fun j' => ?_⟩
    have hpair : bform Q v₀ (ePos j') = if j' = j then 1 else 0 := by
      have h1 := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hQ) φ (ePos j')
      have h2 := congr($hφ (⟨ePos j', hePos_span_top ▸ Submodule.subset_span ⟨j', rfl⟩⟩ : F.top))
      have h3 : (⟨ePos j', hePos_span_top ▸ Submodule.subset_span ⟨j', rfl⟩⟩ : F.top) = bTop j' :=
        Subtype.ext (hbTop j').symm
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
      rw [h3, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h2
      refine h1.trans (h2.trans ?_)
      by_cases h : j' = j
      · subst h; simp
      · simp [h, Ne.symm h]
    by_cases hwk : blockK j'.1 j'.2 = blockK j.1 j.2
    · rw [← hpair]
      conv_rhs => rw [← sum_wtProj_eq_self (b := b) (wt := wt) v₀]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single (-((F.len : ℤ) - blockK j.1 j.2))]
      · intro u _ hu
        exact bform_eq_zero_of_mem_wtSpan hs.orth
          (isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi])
          (hePos_wt j') (by rw [hwk]; omega)
      · intro hnot
        have hv0 : wtProj b wt (-((F.len : ℤ) - ↑(blockK j.1 j.2))) v₀ = 0 := by
          rw [wtProj_eq_zero_of_forall_ne
            (fun i hi => hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)),
            LinearMap.zero_apply]
        change bform Q (wtProj b wt (-((F.len : ℤ) - ↑(blockK j.1 j.2))) v₀) (ePos j') = 0
        rw [hv0, map_zero, LinearMap.zero_apply]
    · have hne : j' ≠ j := fun h => hwk
        (congrArg (fun x : {j : Fin F₀'.len // (j : ℕ) < jTop} => blockK x.1 x.2) h)
      rw [ite_eq_right hne]
      exact bform_eq_zero_of_mem_wtSpan hs.orth
        (isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi])
        (hePos_wt j') (by intro h0; apply hwk; exact Fin.ext (by omega))
  choose fNeg hfNeg_wt hfNeg_bform using hex_f
  -- Induce the full isotropic flag `F_res` on `V₀ := wtSpan b wt 0` from `F₀'` above `jTop`.
  set V₀ := wtSpan b wt 0
  have hQ₀ : IsNondeg (Q.comp V₀.subtype) := isNondeg_comp_wtSpan_zero hQ hs.orth
  set mRes := F₀'.len - jTop
  have hmRes : (jTop : ℕ) + mRes = F₀'.len := Nat.add_sub_of_le (Nat.le_of_lt_succ jTop.isLt)
  have hFtop_orth : (bform Q).orthogonal F.top = F.top ⊔ V₀ := by
    rw [← F.flagWt_zero, ← F.flagWt_one]
    ext v
    rw [hs.mem_flagWt_iff, Submodule.mem_sup]
    constructor
    · intro hv
      refine ⟨v - wtProj b wt 0 v, ?_, wtProj b wt 0 v,
        isHomog_iff_mem_wtSpan.1 (fun i hi => by rw [repr_wtProj, ite_eq_right hi]), by abel⟩
      rw [hs.mem_flagWt_iff]
      intro i hi
      simp only [map_sub, Finsupp.sub_apply, repr_wtProj]
      by_cases h0 : wt i = 0
      · rw [ite_eq_left h0, sub_self]
      · rw [ite_eq_right h0, sub_zero]; exact hv i (by omega)
    · rintro ⟨x, hx, y, hy, rfl⟩ i hi
      rw [hs.mem_flagWt_iff] at hx
      simp only [map_add, Finsupp.add_apply]
      rw [hx i (by omega), isHomog_of_mem_wtSpan hy i (by omega), add_zero]
  have hdisj_top_V0 : Disjoint F.top V₀ := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rw [← F.flagWt_one, hs.mem_flagWt_iff] at hv1
    apply b.repr.injective; ext i
    rw [map_zero, Finsupp.zero_apply]
    by_cases h0 : wt i = 0
    · exact hv1 i (by omega)
    · exact isHomog_of_mem_wtSpan hv2 i h0
  have hsub_res_eq : ∀ r : Fin (mRes + 1),
      F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ =
        F.top ⊔ (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀) := by
    intro r
    have hle1 : F.top ≤ F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ := by
      rw [IsotropicFlag.top, hidxF (Fin.last F.len)]
      exact F₀'.strictMono.monotone
        (show jTop ≤ ⟨(jTop : ℕ) + r, by omega⟩ from Nat.le_add_right _ _)
    have hle2 : F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ≤ F.top ⊔ V₀ := by
      rw [← hFtop_orth]
      intro v hv z hz
      exact bform_eq_zero_of_isTotallyIsotropic (F₀'.isotropic _) (hle1 hz) hv
    exact le_antisymm (fun v hv => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hle2 hv)
      refine Submodule.mem_sup.2 ⟨x, hx, y, ⟨?_, hy⟩, rfl⟩
      have := (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩).sub_mem hv (hle1 hx)
      rwa [add_sub_cancel_left] at this)
      (sup_le hle1 inf_le_left)
  let F_res : IsotropicFlag (Q.comp V₀.subtype) :=
    { len := mRes
      sub := fun r => (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩).comap V₀.subtype
      sub_zero := by
        rw [eq_bot_iff]; rintro ⟨v, hv0⟩ hv
        rw [Submodule.mem_comap, Submodule.subtype_apply,
          show (⟨(jTop : ℕ) + (0 : Fin (mRes + 1)), _⟩ : Fin (F₀'.len + 1)) = jTop by ext; simp,
          ← hidxF (Fin.last F.len)] at hv
        exact (Submodule.mem_bot K).2 (Subtype.ext (Submodule.disjoint_def.1 hdisj_top_V0 v hv hv0))
      strictMono := by
        intro r₁ r₂ hr
        refine lt_of_le_of_ne (Submodule.comap_mono (F₀'.strictMono.monotone (by
          change (jTop : ℕ) + r₁ ≤ (jTop : ℕ) + r₂; omega))) fun heq => ?_
        have hinf : F₀'.sub ⟨(jTop : ℕ) + r₁, by omega⟩ ⊓ V₀ =
            F₀'.sub ⟨(jTop : ℕ) + r₂, by omega⟩ ⊓ V₀ := by
          have := congrArg (Submodule.map V₀.subtype) heq
          simpa [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm] using this
        have heq' : F₀'.sub ⟨(jTop : ℕ) + r₁, by omega⟩ =
            F₀'.sub ⟨(jTop : ℕ) + r₂, by omega⟩ := by
          rw [hsub_res_eq r₁, hsub_res_eq r₂, hinf]
        exact (F₀'.strictMono (show (⟨(jTop : ℕ) + r₁, by omega⟩ : Fin (F₀'.len + 1)) <
          ⟨(jTop : ℕ) + r₂, by omega⟩ by change (jTop : ℕ) + r₁ < (jTop : ℕ) + r₂; omega)).ne heq'
      isotropic := fun r ⟨v, _⟩ hv => F₀'.isotropic _ v hv }
  obtain ⟨ι₀, _, _, b_res, wt_res, hs_res⟩ := exists_flagSplitting hQ₀ F_res
  -- Stack `ePos`, `b_res`, `fNeg` into a single basis `b'`.
  let PIdx := {j : Fin F₀'.len // (j : ℕ) < jTop}
  let rawIdx := (PIdx ⊕ PIdx) ⊕ ι₀
  let rawVec : rawIdx → V := fun x =>
    match x with
    | Sum.inl (Sum.inl j) => ePos j
    | Sum.inl (Sum.inr j) => fNeg j
    | Sum.inr i => (b_res i : V)
  let rawWt : rawIdx → ℤ := fun x =>
    match x with
    | Sum.inl (Sum.inl j) => (F₀'.len : ℤ) - (j.1 : ℕ)
    | Sum.inl (Sum.inr j) => -((F₀'.len : ℤ) - (j.1 : ℕ))
    | Sum.inr i => wt_res i
  have hraw_orth : ∀ x y : rawIdx, rawWt x + rawWt y ≠ 0 →
      bform Q (rawVec x) (rawVec y) = 0 := by
    intro x y hne
    rcases x with (j₁ | j₁) | i₁ <;> rcases y with (j₂ | j₂) | i₂
    · change bform Q (ePos j₁) (ePos j₂) = 0
      exact bform_eq_zero_of_isTotallyIsotropic (F.isotropic (Fin.last F.len))
        (show ePos j₁ ∈ F.top from hePos_span_top ▸ Submodule.subset_span (Set.mem_range_self j₁))
        (show ePos j₂ ∈ F.top from hePos_span_top ▸ Submodule.subset_span (Set.mem_range_self j₂))
    · change bform Q (ePos j₁) (fNeg j₂) = 0
      rw [bform_comm, hfNeg_bform]
      have hne' : j₁ ≠ j₂ := fun h => hne (by subst h; simp [rawWt])
      rw [ite_eq_right hne']
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (hePos_wt j₁) (b_res i₂).2 (by
        have := (blockK j₁.1 j₁.2).isLt; omega)
    · change bform Q (fNeg j₁) (ePos j₂) = 0
      rw [hfNeg_bform]
      have hne' : j₂ ≠ j₁ := fun h => hne (by subst h; simp [rawWt])
      rw [ite_eq_right hne']
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (hfNeg_wt j₁) (hfNeg_wt j₂) (by
        have h1 := (blockK j₁.1 j₁.2).isLt; have h2 := (blockK j₂.1 j₂.2).isLt; omega)
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (hfNeg_wt j₁) (b_res i₂).2 (by
        have := (blockK j₁.1 j₁.2).isLt; omega)
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (b_res i₁).2 (hePos_wt j₂) (by
        have := (blockK j₂.1 j₂.2).isLt; omega)
    · exact bform_eq_zero_of_mem_wtSpan hs.orth (b_res i₁).2 (hfNeg_wt j₂) (by
        have := (blockK j₂.1 j₂.2).isLt; omega)
    · exact hs_res.orth i₁ i₂ hne
  have hraw_li : LinearIndependent K rawVec := by
    rw [linearIndependent_iff']
    intro s c hc x hx
    rcases x with (j | j) | i
    · have h0 := congrArg (bform Q (fNeg j)) hc
      rw [map_zero, map_sum] at h0
      rw [Finset.sum_eq_single (Sum.inl (Sum.inl j))] at h0
      · rw [map_smul, smul_eq_mul] at h0
        change c (Sum.inl (Sum.inl j)) * bform Q (fNeg j) (ePos j) = 0 at h0
        rw [hfNeg_bform, ite_eq_left rfl, mul_one] at h0
        exact h0
      · intro y _ hy
        rw [map_smul, smul_eq_mul]
        have hne : rawWt (Sum.inl (Sum.inr j)) + rawWt y ≠ 0 := by
          rcases y with (j' | j') | i'
          · intro h0'; apply hy; congr 2
            exact Subtype.ext (Fin.ext (by simp [rawWt] at h0'; omega))
          · simp only [rawWt]; have h1 := j.1.isLt; have h2 := j'.1.isLt; omega
          · simp only [rawWt]; have h1 := j.2; have h2 : wt_res i' ≤ mRes := hs_res.wt_le i'; omega
        rw [hraw_orth (Sum.inl (Sum.inr j)) y hne, mul_zero]
      · intro hnot; exact (hnot hx).elim
    · have h0 := congrArg (bform Q (ePos j)) hc
      rw [map_zero, map_sum] at h0
      rw [Finset.sum_eq_single (Sum.inl (Sum.inr j))] at h0
      · rw [map_smul, smul_eq_mul] at h0
        change c (Sum.inl (Sum.inr j)) * bform Q (ePos j) (fNeg j) = 0 at h0
        rw [bform_comm, hfNeg_bform, ite_eq_left rfl, mul_one] at h0
        exact h0
      · intro y _ hy
        rw [map_smul, smul_eq_mul]
        have hne : rawWt (Sum.inl (Sum.inl j)) + rawWt y ≠ 0 := by
          rcases y with (j' | j') | i'
          · simp only [rawWt]; have h1 := j.1.isLt; have h2 := j'.1.isLt; omega
          · intro h0'; apply hy; congr 2
            exact Subtype.ext (Fin.ext (by simp [rawWt] at h0'; omega))
          · simp only [rawWt]; have h1 := j.2
            have h2 : -(mRes : ℤ) ≤ wt_res i' := hs_res.neg_len_le i'; omega
        rw [hraw_orth (Sum.inl (Sum.inl j)) y hne, mul_zero]
      · intro hnot; exact (hnot hx).elim
    · have hproj := congrArg (wtProj b wt 0) hc
      rw [map_zero, map_sum] at hproj
      have hterm : ∀ y : rawIdx, wtProj b wt 0 (c y • rawVec y) =
          match y with
          | Sum.inl _ => 0
          | Sum.inr i' => c (Sum.inr i') • (b_res i' : V) := fun y => by
        rw [map_smul]
        rcases y with (j | j) | i'
        · rw [wtProj_apply_of_mem_wtSpan (hePos_wt j) 0,
            ite_eq_right (by have := (blockK j.1 j.2).isLt; omega), smul_zero]
        · rw [wtProj_apply_of_mem_wtSpan (hfNeg_wt j) 0,
            ite_eq_right (by have := (blockK j.1 j.2).isLt; omega), smul_zero]
        · rw [wtProj_apply_of_mem_wtSpan (b_res i').2 0, ite_eq_left rfl]
      simp_rw [hterm] at hproj
      set s₀ : Finset ι₀ := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
      have hsum0 : ∑ i' ∈ s₀, c (Sum.inr i') • (b_res i' : V) = 0 := by
        rw [← hproj]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not s (fun y : rawIdx => y.isRight)]
        have hleft0 : ∑ y ∈ s.filter (fun y : rawIdx => ¬ y.isRight),
            (match y with
              | Sum.inl _ => (0 : V)
              | Sum.inr i' => c (Sum.inr i') • (b_res i' : V)) = 0 :=
          Finset.sum_eq_zero fun y hy => by
            rcases y with _ | i'
            · rfl
            · simp at hy
        rw [hleft0, add_zero]
        refine Finset.sum_bij (fun y _ => match y with | Sum.inr i' => i' | Sum.inl _ => i)
          ?_ ?_ ?_ ?_
        · intro y hy
          rcases y with _ | i'
          · simp at hy
          · exact Finset.mem_preimage.2 (Finset.mem_filter.1 hy).1
        · intro y₁ hy₁ y₂ hy₂ heq
          rcases y₁ with _ | i₁ <;> rcases y₂ with _ | i₂
          · simp at hy₁
          · simp at hy₁
          · simp at hy₂
          · exact congrArg Sum.inr heq
        · intro i' hi'
          exact ⟨Sum.inr i', Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hi', rfl⟩, rfl⟩
        · intro y hy; rcases y with _ | i' <;> simp at hy ⊢
      have hsum0' : ∑ i' ∈ s₀, c (Sum.inr i') • b_res i' = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simpa only [Submodule.coe_smul] using hsum0
      exact linearIndependent_iff'.1 b_res.linearIndependent s₀ (fun i' => c (Sum.inr i'))
        hsum0' i (Finset.mem_preimage.2 hx)
  have hcard_raw : Fintype.card rawIdx = finrank K V := by
    have hcard_p : Fintype.card PIdx = finrank K F.top := by
      rw [← hePos_span_top, finrank_span_eq_card hePos_li]
    have hcard_0 : Fintype.card ι₀ = finrank K V₀ := (Module.finrank_eq_card_basis b_res).symm
    have hcard_b : finrank K V = Fintype.card ι := Module.finrank_eq_card_basis b
    have hcard_top_wt : finrank K F.top = Fintype.card {i : ι // 1 ≤ wt i} := by
      rw [← F.flagWt_one]; exact hs.finrank_flagWt_eq_card 1
    have hcard_V0_wt : finrank K V₀ = Fintype.card {i : ι // wt i = 0} := by
      have hV0_eq : V₀ =
          Submodule.span K (Set.range (b ∘ (Subtype.val : {i : ι // wt i = 0} → ι))) := by
        simp only [V₀, wtSpan]; congr 1; ext v; simp
      rw [hV0_eq, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)]
    have hcard_pos_eq_neg := hs.card_wt_pos_eq_neg hQ
    have hpart : Fintype.card ι =
        Fintype.card {i : ι // 1 ≤ wt i} + Fintype.card {i : ι // wt i ≤ -1} +
          Fintype.card {i : ι // wt i = 0} := by
      rw [← Fintype.card_sum, ← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun i => if h : 1 ≤ wt i then Sum.inl (Sum.inl ⟨i, h⟩)
            else if h' : wt i ≤ -1 then Sum.inl (Sum.inr ⟨i, h'⟩)
            else Sum.inr ⟨i, by omega⟩
          invFun := fun s => s.elim (fun s' => s'.elim Subtype.val Subtype.val) Subtype.val
          left_inv := fun i => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by
            rcases s with (⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩
            · simp [h]
            · simp [show ¬ 1 ≤ wt i by omega, h]
            · simp [show ¬ 1 ≤ wt i by omega, show ¬ wt i ≤ -1 by omega] }
    change Fintype.card ((PIdx ⊕ PIdx) ⊕ ι₀) = finrank K V
    rw [Fintype.card_sum, Fintype.card_sum, hcard_p, hcard_0, hcard_b, hpart, ← hcard_pos_eq_neg,
      hcard_top_wt, hcard_V0_wt]
  have hraw_span : ⊤ ≤ Submodule.span K (Set.range rawVec) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hraw_li).trans hcard_raw)).symm
  let bRaw : Basis rawIdx K V := Basis.mk hraw_li hraw_span
  have hbRaw_apply : ∀ x, bRaw x = rawVec x := fun x => Basis.mk_apply hraw_li hraw_span x
  have hgRaw : IsWtGrading Q bRaw rawWt F₀'.len :=
    { orth := fun x y h => by rw [hbRaw_apply, hbRaw_apply]; exact hraw_orth x y h
      sum_wt := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        change (∑ j : PIdx, ((F₀'.len : ℤ) - (j.1 : ℕ))) +
            (∑ j : PIdx, -((F₀'.len : ℤ) - (j.1 : ℕ))) + ∑ i : ι₀, wt_res i = 0
        rw [Finset.sum_neg_distrib, add_neg_cancel, zero_add, hs_res.sum_wt]
      wt_le := fun x => by
        rcases x with (j | j) | i
        · simp only [rawWt]; omega
        · simp only [rawWt]; have := j.1.isLt; omega
        · simp only [rawWt]; have : wt_res i ≤ mRes := hs_res.wt_le i; omega
      exists_wt_eq := fun w hw1 hw2 => by
        by_cases hwm : w ≤ mRes
        · obtain ⟨i, hi⟩ := hs_res.exists_wt_eq hw1 hwm
          exact ⟨Sum.inr i, hi⟩
        · have hjlt : F₀'.len - w.toNat < F₀'.len := by omega
          have hjtop : F₀'.len - w.toNat < (jTop : ℕ) := by omega
          exact ⟨Sum.inl (Sum.inl ⟨⟨F₀'.len - w.toNat, hjlt⟩, hjtop⟩),
            by simp only [rawWt]; omega⟩ }
  have hsub_eq : ∀ s : Fin (F₀'.len + 1), (hgRaw.flag hQ).sub s = F₀'.sub s := by
    intro s
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · change Submodule.span K (bRaw '' {x | (F₀'.len : ℤ) + 1 - s ≤ rawWt x}) ≤ F₀'.sub s
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [hbRaw_apply]
      simp only [Set.mem_ofPred_eq] at hx
      rcases x with (j | j) | i
      · simp only [rawWt] at hx
        exact F₀'.strictMono.monotone (show j.1.succ ≤ s by
          change (j.1 : ℕ) + 1 ≤ (s : ℕ); omega) (hePos_mem j)
      · simp only [rawWt] at hx
        have h1 := j.1.isLt; have h2 := s.isLt; omega
      · simp only [rawWt] at hx
        have hres_mem := hs_res.mem i
        have hwi : 1 ≤ wt_res i := by have := s.isLt; omega
        have hwi_le : wt_res i ≤ mRes := hs_res.wt_le i
        rw [F_res.flagWt_of_pos hwi] at hres_mem
        change (b_res i : V) ∈ F₀'.sub _ at hres_mem
        refine F₀'.strictMono.monotone ?_ hres_mem
        change (jTop : ℕ) + (F_res.idx (mRes + 1 - wt_res i) : ℕ) ≤ (s : ℕ)
        simp only [IsotropicFlag.idx]
        omega
    · rw [h₀'.2 s]
      have hsp : (hgRaw.flag hQ).sub s =
          Submodule.span K (Set.range (bRaw ∘
            (Subtype.val : {x : rawIdx // (F₀'.len : ℤ) + 1 - s ≤ rawWt x} → rawIdx))) := by
        change Submodule.span K (bRaw '' _) = _; congr 1; ext v; simp
      rw [hsp, finrank_span_eq_card (bRaw.linearIndependent.comp _ Subtype.val_injective)]
      have hres_full : F_res.IsFull := by
        have hres_dim : ∀ r : Fin (mRes + 1), finrank K (F_res.sub r) = (r : ℕ) := by
          intro r
          have h1 := hsub_res_eq r
          have hdisj : Disjoint F.top (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀) :=
            hdisj_top_V0.mono_right inf_le_right
          have hfr := Submodule.finrank_sup_add_finrank_inf_eq F.top
            (F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀)
          rw [← h1, hdisj.eq_bot, finrank_bot, add_zero, h₀'.2, IsotropicFlag.top,
            hidxF (Fin.last F.len), h₀'.2 jTop] at hfr
          dsimp only at hfr
          have hmap : finrank K (F_res.sub r) =
              finrank K ↥(F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩ ⊓ V₀) := by
            rw [← Submodule.finrank_map_subtype_eq V₀ (F_res.sub r)]
            change finrank K ↥(Submodule.map V₀.subtype
              ((F₀'.sub ⟨(jTop : ℕ) + r, by omega⟩).comap V₀.subtype)) = _
            rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
          omega
        have hres_len : mRes = wittIndex (Q.comp V₀.subtype) := by
          refine le_antisymm ?_ ?_
          · have : finrank K (F_res.sub (Fin.last mRes)) ≤ wittIndex (Q.comp V₀.subtype) :=
              le_csSup (wittIndex_bdd _) ⟨_, F_res.isotropic (Fin.last mRes), rfl⟩
            rw [hres_dim (Fin.last mRes), Fin.val_last] at this
            exact this
          · obtain ⟨U, hUiso, hUdim⟩ := exists_wittIndex (Q.comp V₀.subtype)
            set U' : Submodule K V := F.top ⊔ U.map V₀.subtype
            have hU'iso : IsTotallyIsotropic Q U' := by
              intro u hu
              obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
              obtain ⟨⟨v, hv0⟩, hvU, rfl⟩ := Submodule.mem_map.1 hy
              have hzv : bform Q z v = 0 :=
                (hFtop_orth ▸ Submodule.mem_sup_right hv0 : v ∈ (bform Q).orthogonal F.top) z hz
              have hQv : Q (V₀.subtype ⟨v, hv0⟩) = 0 := hUiso _ hvU
              rw [QuadraticMap.map_add (⇑Q), F.isotropic _ z hz, zero_add, hQv, zero_add,
                polar_eq_two_mul_bform, Submodule.subtype_apply, hzv, mul_zero]
            have hle : finrank K ↥(F.top ⊔ U.map V₀.subtype) ≤ wittIndex Q :=
              le_csSup (wittIndex_bdd Q) ⟨U', hU'iso, rfl⟩
            have hdisj : Disjoint F.top (U.map V₀.subtype) :=
              hdisj_top_V0.mono_right (fun x hx => by obtain ⟨⟨v, hv0⟩, _, rfl⟩ := hx; exact hv0)
            have hfr := Submodule.finrank_sup_add_finrank_inf_eq F.top (U.map V₀.subtype)
            rw [hdisj.eq_bot, finrank_bot, add_zero, IsotropicFlag.top, hidxF (Fin.last F.len),
              h₀'.2 jTop, Submodule.finrank_map_subtype_eq V₀ U, hUdim] at hfr
            rw [IsotropicFlag.top, hidxF (Fin.last F.len)] at hle
            have := h₀'.1
            have hm : mRes = F₀'.len - (jTop : ℕ) := rfl
            omega
        exact ⟨hres_len, hres_dim⟩
      have hraw_card_pos : ∀ w : ℤ, 1 ≤ w → w ≤ F₀'.len →
          Fintype.card {x : rawIdx // rawWt x = w} = 1 := by
        intro w hw1 hw2
        by_cases hwm : w ≤ mRes
        · have h1 := hs_res.card_wt_eq_one_of_isFull hres_full hw1 hwm
          refine (Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => match x with
                | Sum.inl (Sum.inl j) => absurd hx (by simp only [rawWt]; have := j.2; omega)
                | Sum.inl (Sum.inr j) => absurd hx (by simp only [rawWt]; have := j.1.isLt; omega)
                | Sum.inr i => ⟨i, hx⟩
              invFun := fun ⟨i, hi⟩ => ⟨Sum.inr i, hi⟩
              left_inv := fun ⟨x, hx⟩ => by
                rcases x with (j | j) | i
                · exfalso; simp only [rawWt] at hx; have := j.2; omega
                · exfalso; simp only [rawWt] at hx; have := j.1.isLt; omega
                · rfl
              right_inv := fun ⟨_, _⟩ => rfl }).trans h1
        · have hjlt : F₀'.len - w.toNat < F₀'.len := by omega
          have hjtop : F₀'.len - w.toNat < (jTop : ℕ) := by omega
          let j₀ : PIdx := ⟨⟨F₀'.len - w.toNat, hjlt⟩, hjtop⟩
          have hj₀ : rawWt (Sum.inl (Sum.inl j₀)) = w := by simp only [rawWt, j₀]; omega
          have : Unique {x : rawIdx // rawWt x = w} :=
            { default := ⟨Sum.inl (Sum.inl j₀), hj₀⟩
              uniq := fun ⟨x, hx⟩ => by
                apply Subtype.ext
                rcases x with (j | j) | i
                · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Fin.ext (by
                    simp only [rawWt] at hx; change (j.1 : ℕ) = F₀'.len - w.toNat; omega)))
                · exfalso; simp only [rawWt] at hx; have := j.1.isLt; omega
                · exfalso; simp only [rawWt] at hx
                  have : wt_res i ≤ mRes := hs_res.wt_le i; omega }
          exact Fintype.card_unique
      have hpart_s : Fintype.card {x : rawIdx // (F₀'.len : ℤ) + 1 - s ≤ rawWt x} =
          ∑ w ∈ Finset.Icc ((F₀'.len : ℤ) + 1 - s) F₀'.len,
            Fintype.card {x : rawIdx // rawWt x = w} := by
        simp_rw [Fintype.card_subtype]
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_Icc]
          exact ⟨fun h => ⟨rawWt x, ⟨h, hgRaw.wt_le x⟩, rfl⟩, fun ⟨_, hw, heq⟩ => heq ▸ hw.1⟩
        · intro a _ b _ hab
          exact Finset.disjoint_filter.2 fun x _ ha hb => hab (ha.symm.trans hb)
      rw [hpart_s, Finset.sum_congr rfl fun w hw => hraw_card_pos w (by
        rw [Finset.mem_Icc] at hw; have := s.isLt; omega) (Finset.mem_Icc.1 hw).2,
        Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
      have := s.isLt; omega
  have hflagWt_eq : ∀ w : ℤ, flagWt (hgRaw.flag hQ) w = flagWt F₀' w := by
    intro w
    by_cases hw : 1 ≤ w
    · rw [(hgRaw.flag hQ).flagWt_of_pos hw, F₀'.flagWt_of_pos hw]; exact hsub_eq _
    · rw [(hgRaw.flag hQ).flagWt_of_nonpos (by omega), F₀'.flagWt_of_nonpos (by omega)]
      congr 1; exact hsub_eq _
  have hsRaw0 := hgRaw.isFlagSplitting_flag hQ
  have hsRaw : IsFlagSplitting F₀' bRaw rawWt :=
    { mem := fun i => hflagWt_eq _ ▸ hsRaw0.mem i
      repr_eq_zero := fun w v hv i hi => hsRaw0.repr_eq_zero w v (hflagWt_eq w ▸ hv) i hi
      orth := hsRaw0.orth
      sum_wt := hsRaw0.sum_wt }
  let eFin : rawIdx ≃ Fin (Fintype.card rawIdx) := Fintype.equivFin rawIdx
  have hre : (bRaw.reindex eFin).unitsSMul (fun _ => (1 : Kˣ)) = bRaw.reindex eFin := by
    ext i; simp [Basis.unitsSMul_apply]
  refine ⟨Fin (Fintype.card rawIdx), inferInstance, inferInstance, bRaw.reindex eFin,
    rawWt ∘ eFin.symm, hre ▸ hsRaw.reindexUnits eFin (fun _ => 1), ?_, ?_⟩
  · intro i
    rw [Basis.reindex_apply, hbRaw_apply]
    rcases eFin.symm i with (j | j) | l
    · exact ⟨_, hePos_wt j⟩
    · exact ⟨_, hfNeg_wt j⟩
    · exact ⟨0, (b_res l).2⟩
  · intro i hi
    rw [Basis.reindex_apply, hbRaw_apply]
    simp only [Function.comp_apply] at hi
    rcases hx : eFin.symm i with (j | j) | l
    · exfalso; rw [hx] at hi; simp only [rawWt] at hi; have := j.1.isLt; omega
    · exfalso; rw [hx] at hi; simp only [rawWt] at hi; have := j.1.isLt; omega
    · exact (b_res l).2

end RefinedSplitting

end GSpinGGP
