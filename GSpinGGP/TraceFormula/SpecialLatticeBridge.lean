/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SpecialK
import GSpinGGP.TraceFormula.W1Lie
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.Foundations.ValueGroup
import GSpinGGP.Foundations.Misc

/-!
# The two transcriptions of W1's special lattices agree

Waldspurger's special lattices (*Une formule intégrale reliée à la conjecture locale de
Gross–Prasad*, Compositio Math. 146 (2010), §7.1, arXiv p. 34) are transcribed twice:

* `SpecialLattice Q` (`GGP/SpecialK.lean`) takes W1's bilinear form to be `polar Q`, and
  `r = |ϖ^c|` as a norm of `F^×`, so that no uniformizer is chosen;
* `LuoDatum.IsSpecialLattice Q ϖ` (`TraceFormula/W1Lie.lean`) takes it to be `bform Q = ½ polar Q`,
  with a uniformizer `ϖ`, `c ∈ ℤ` and the absolute value `absF`.

`SpecialLattice.isSpecialLattice`: the lattice `S.R` of a `SpecialLattice` satisfies
`IsSpecialLattice Q ϖ` for every uniformizer `ϖ`; conversely
`LuoDatum.IsSpecialLattice.exists_specialLattice`: a lattice with `IsSpecialLattice Q ϖ` is `S.R`
for some `SpecialLattice S`.  The dictionary: the hyperbolic system
`w_i = v_{i−1}`, `w_{−i} = 2 v'_{i−1}` (`i = 1, …, n`), so that
`bform(w_i, w_{−i}) = polar(v, v') = 1`;
the same `V_an`; and `c` with `|ϖ|^c = r / ‖2‖`, so that W1's `q(v) = ½ Q v` has
`val_F(½ Q v) ≥ c` exactly when `‖Q v‖ ≤ r`, and the coefficient `b` of `ϖ^c w_{−i} = 2ϖ^c v'`
has `|b| ≤ 1` exactly when `‖2ϖ^c b‖ ≤ r`.
-/

noncomputable section

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace LuoDatum

/-- A uniformizer is nonzero. -/
theorem IsUniformizer.ne_zero {ϖ : F} (hϖ : IsUniformizer ϖ) : ϖ ≠ 0 := by
  rintro rfl
  have h := hϖ.1
  rw [absF_zero] at h
  exact lt_irrefl _ h

/-- A uniformizer for `absF` is one for `‖·‖`. -/
theorem IsUniformizer.norm {ϖ : F} (hϖ : IsUniformizer ϖ) :
    0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖ := by
  have hne := hϖ.ne_zero
  obtain ⟨h0, h1, hmax⟩ := hϖ
  refine ⟨norm_pos_iff.2 hne, ?_, fun x hx => absF_le_absF_iff.1 (hmax x
    (absF_lt_one_of_norm_lt_one hx))⟩
  by_contra h
  push Not at h
  have := absF_le_absF_iff.2 (show ‖(1 : F)‖ ≤ ‖ϖ‖ by rwa [norm_one])
  rw [absF_one] at this
  linarith

/-- In a discrete value group: `‖t‖ < ‖s‖` gives `‖t‖ ≤ ‖ϖ‖ ‖s‖`. -/
theorem IsUniformizer.norm_le_mul_of_lt {ϖ : F} (hϖ : IsUniformizer ϖ) {s t : F} (hs : s ≠ 0)
    (h : ‖t‖ < ‖s‖) : ‖t‖ ≤ ‖ϖ‖ * ‖s‖ := by
  have hs' := norm_pos_iff.2 hs
  have := hϖ.norm.2.2 (t / s) (by rw [norm_div]; exact (div_lt_one hs').2 h)
  rwa [norm_div, div_le_iff₀ hs'] at this

end LuoDatum

namespace SpecialLattice

variable {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U} (S : SpecialLattice Q)

/-- The hyperbolic system of `S` in W1's indexing by `ℤ`, for `q(·,·) = bform Q`:
`w_i = v_{i−1}` and `w_{−i} = 2 v'_{i−1}` for `1 ≤ i ≤ n` (and `0` elsewhere). -/
def wZ (i : ℤ) : U :=
  if h : 0 < i ∧ i.toNat - 1 < S.n then S.v ⟨i.toNat - 1, h.2⟩
  else if h' : i < 0 ∧ (-i).toNat - 1 < S.n then (2 : F) • S.v' ⟨(-i).toNat - 1, h'.2⟩ else 0

omit [PAdicField F] in
theorem wZ_pos (k : Fin S.n) : S.wZ ((k : ℕ) + 1) = S.v k := by
  have h : 0 < ((k : ℕ) + 1 : ℤ) ∧ (((k : ℕ) + 1 : ℤ)).toNat - 1 < S.n := by omega
  rw [wZ, dite_eq_left h]
  congr 1

omit [PAdicField F] in
theorem wZ_neg (k : Fin S.n) : S.wZ (-((k : ℕ) + 1 : ℤ)) = (2 : F) • S.v' k := by
  have h : ¬ (0 < -((k : ℕ) + 1 : ℤ) ∧ (-((k : ℕ) + 1 : ℤ)).toNat - 1 < S.n) := by omega
  have h' : -((k : ℕ) + 1 : ℤ) < 0 ∧ (-(-((k : ℕ) + 1 : ℤ))).toNat - 1 < S.n := by omega
  rw [wZ, dite_eq_right h, dite_eq_left h']
  congr 2

end SpecialLattice

open LuoDatum in
/-- **A `SpecialLattice` is a special lattice in the sense of `LuoDatum.IsSpecialLattice`**, for any
uniformizer `ϖ` (W1 §7.1 with `q(·,·) = polar Q` versus `q(·,·) = bform Q`): take
`w_i = v_{i−1}`, `w_{−i} = 2 v'_{i−1}`, the same `V_an`, and `c` with `|ϖ|^c = r / ‖2‖`. -/
theorem SpecialLattice.isSpecialLattice {U : Type*} [AddCommGroup U] [Module F U]
    {Q : QuadraticForm F U} (S : SpecialLattice Q) {ϖ : F} (hϖ : IsUniformizer ϖ) :
    IsSpecialLattice Q ϖ S.R := by
  obtain ⟨h0, h1, hmax⟩ := hϖ.norm
  obtain ⟨a, ha0, hra⟩ := S.exists_norm_eq
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hbf : ∀ x y : U, bform Q x y = ⅟(2 : F) * QuadraticMap.polar Q x y :=
    fun x y => QuadraticMap.associated_apply F Q x y
  have hr0 : 0 < S.r := hra ▸ norm_pos_iff.2 ha0
  have hi2 : (⅟(2 : F)) ≠ 0 := by rw [invOf_eq_inv]; exact inv_ne_zero h2
  set t : F := ⅟(2 : F) * a with ht_def
  have ht0 : t ≠ 0 := mul_ne_zero hi2 ha0
  obtain ⟨c, hc⟩ := exists_norm_eq_zpow h0 h1 hmax ht0
  have hϖ0 : ϖ ≠ 0 := norm_pos_iff.1 h0
  -- `|ϖ|_F^c = |t|_F`, `‖ϖ^c‖ = ‖t‖`
  have hnc : ‖ϖ ^ c‖ = ‖t‖ := by rw [norm_zpow, hc]
  have hac : absF ϖ ^ c = absF t := by
    rw [← absF_zpow]; exact absF_eq_of_norm_eq ht0 hnc
  have hn2 : ‖⅟(2 : F)‖ * ‖(2 : F)‖ = 1 := by rw [← norm_mul, invOf_mul_self, norm_one]
  have hcw : ϖ ^ c * 2 ≠ 0 := mul_ne_zero (zpow_ne_zero c hϖ0) h2
  have hn2c : ‖ϖ ^ c * 2‖ = S.r := by
    rw [norm_mul, hnc, ht_def, norm_mul, ← hra]
    linear_combination ‖a‖ * hn2
  -- `val_F(½ Q v) ≥ c` iff `‖Q v‖ ≤ r`
  have hQle : ∀ y : U, absF (⅟(2 : F) * Q y) ≤ absF ϖ ^ c ↔ ‖Q y‖ ≤ S.r := by
    intro y
    rw [hac, absF_le_absF_iff, ht_def, norm_mul, norm_mul, ← hra]
    exact mul_le_mul_iff_of_pos_left (norm_pos_iff.2 hi2)
  have hQeq : ∀ y : U, ‖Q y‖ = S.r → absF (⅟(2 : F) * Q y) = absF ϖ ^ c := by
    intro y hy
    rw [hac]
    refine absF_eq_of_norm_eq ht0 ?_
    rw [ht_def, norm_mul, norm_mul, hy, hra]
  -- the sums over `w_{−i}`
  have hsum : ∀ b : Fin S.n → F, ∑ i, b i • (ϖ ^ c • S.wZ (-((i : ℕ) + 1 : ℤ))) =
      ∑ i, (b i * (ϖ ^ c * 2)) • S.v' i := by
    intro b
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.wZ_neg, smul_smul, smul_smul, mul_assoc]
  have hsumv : ∀ a : Fin S.n → F, ∑ i, a i • S.wZ ((i : ℕ) + 1) = ∑ i, a i • S.v i := by
    intro a
    exact Finset.sum_congr rfl fun i _ => by rw [S.wZ_pos]
  have habs : ∀ k : Fin S.n, |((k : ℕ) : ℤ) + 1| = (k : ℕ) + 1 := fun k => abs_of_pos (by omega)
  refine ⟨S.Van, S.n, S.wZ, c, S.aniso, ?_, ?_, ?_, ?_, ?_⟩
  · -- `bform(w_i, w_j) = δ_{i,−j}`
    intro i j hi1 hi2' hj1 hj2
    obtain ⟨k, rfl | rfl⟩ := exists_fin_of_one_le_abs hi1 hi2' <;>
    obtain ⟨l, rfl | rfl⟩ := exists_fin_of_one_le_abs hj1 hj2
    · rw [S.wZ_pos, S.wZ_pos, hbf, S.polar_v_v, mul_zero,
        ite_eq_right (by omega)]
    · rw [S.wZ_pos, S.wZ_neg, LinearMap.map_smul, hbf, smul_eq_mul,
        ← mul_assoc, mul_invOf_self, one_mul, S.polar_v_v']
      by_cases h : k = l
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right]; intro h'; exact h (Fin.ext (by omega))
    · rw [S.wZ_neg, S.wZ_pos, LinearMap.map_smul₂, hbf, smul_eq_mul,
        ← mul_assoc, mul_invOf_self, one_mul, S.polar_v'_v]
      by_cases h : l = k
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right]; intro h'; exact h (Fin.ext (by omega))
    · rw [S.wZ_neg, S.wZ_neg, LinearMap.map_smul₂, LinearMap.map_smul,
        hbf, S.polar_v'_v', ite_eq_right (by omega)]
      simp
  · -- `w_i ⊥ V_an`
    intro i hi1 hi2' y hy
    rw [mem_hypOrth] at hy
    obtain ⟨k, rfl | rfl⟩ := exists_fin_of_one_le_abs hi1 hi2'
    · rw [S.wZ_pos, hbf, (hy k).1, mul_zero]
    · rw [S.wZ_neg, LinearMap.map_smul₂, hbf, (hy k).2, mul_zero,
        smul_zero]
  · -- `V = Z ⊕ V_an`
    refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2 ⟨_, ?_, _, S.sub_sum_mem_Van x,
      add_sub_cancel _ _⟩
    refine add_mem (sum_mem fun k _ => Submodule.smul_mem _ _ ?_)
      (sum_mem fun k _ => Submodule.smul_mem _ _ ?_)
    · rw [← S.wZ_pos]
      exact Submodule.subset_span ⟨_, ⟨by rw [habs]; omega, by rw [habs]; omega⟩, rfl⟩
    · have : S.v' k = ⅟(2 : F) • S.wZ (-((k : ℕ) + 1 : ℤ)) := by
        rw [S.wZ_neg, smul_smul, invOf_mul_self, one_smul]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
      · rw [abs_neg, habs]; omega
      · rw [abs_neg, habs]; omega
  · -- `c` is a value of `val_F ∘ q` on `V_an`
    intro hne
    obtain ⟨y, hy, hQy⟩ := S.attained hne
    exact ⟨y, hy, hQeq y hQy⟩
  · -- the lattice
    ext x
    constructor
    · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
      refine ⟨a, fun i => b i * (ϖ ^ c * 2)⁻¹, y, fun i => ?_, fun i => ?_, hy, (hQle y).2 hQy, ?_⟩
      · rw [← absF_one (F := F), absF_le_absF_iff, norm_one]; exact ha i
      · rw [← absF_one (F := F), absF_le_absF_iff, norm_mul, norm_inv, hn2c, norm_one]
        rw [mul_inv_le_iff₀ hr0, one_mul]; exact hb i
      · rw [hsum, hsumv]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [inv_mul_cancel_right₀ hcw]
    · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
      refine ⟨a, fun i => b i * (ϖ ^ c * 2), y, fun i => ?_, fun i => ?_, hy, (hQle y).1 hQy, ?_⟩
      · have := absF_le_absF_iff.1 (show absF (a i) ≤ absF 1 by rw [absF_one]; exact ha i)
        rwa [norm_one] at this
      · rw [norm_mul, hn2c]
        have := absF_le_absF_iff.1 (show absF (b i) ≤ absF 1 by rw [absF_one]; exact hb i)
        rw [norm_one] at this
        exact mul_le_of_le_one_left S.r_nonneg this
      · rw [hsum, hsumv]

/-! ## Special lattices: from `IsSpecialLattice` to `SpecialLattice` -/

section Converse

variable {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}

/-- `i ∈ {j ∈ [−n, n] : j ≠ 0}` iff `1 ≤ |i| ≤ n`. -/
theorem mem_Icc_filter_ne_zero_iff {n : ℕ} {j : ℤ} :
    j ∈ (Finset.Icc (-(n : ℤ)) n).filter (· ≠ 0) ↔ 1 ≤ |j| ∧ |j| ≤ n := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Int.one_le_abs h3, abs_le.2 ⟨h1, h2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨abs_le.1 h2, fun h => by rw [h, abs_zero] at h1; omega⟩

/-- **Coordinates in a hyperbolic system**: if `bform(w_i, w_j) = δ_{i,−j}` for
`1 ≤ |i|, |j| ≤ n`, every `z` in the span of the `w_i` is `Σ_j bform(w_{−j}, z) w_j`. -/
theorem eq_sum_bform_of_mem_span_hyp {n : ℕ} {w : ℤ → U}
    (hgram : ∀ i j : ℤ, 1 ≤ |i| → |i| ≤ n → 1 ≤ |j| → |j| ≤ n →
      bform Q (w i) (w j) = if i + j = 0 then 1 else 0)
    {z : U} (hz : z ∈ Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ n})) :
    z = ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (· ≠ 0), bform Q (w (-j)) z • w j := by
  classical
  have hgram' : ∀ i j : ℤ, 1 ≤ |i| → |i| ≤ n → 1 ≤ |j| → |j| ≤ n →
      bform Q (w (-j)) (w i) = if i = j then 1 else 0 := by
    intro i j hi1 hi2' hj1 hj2
    rw [hgram _ _ (by rwa [abs_neg]) (by rwa [abs_neg]) hi1 hi2']
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    rw [Finset.sum_eq_single i]
    · rw [hgram' i i hi.1 hi.2 hi.1 hi.2]; simp
    · intro j hj hji
      have hj' := mem_Icc_filter_ne_zero_iff.1 hj
      rw [hgram' i j hi.1 hi.2 hj'.1 hj'.2, ite_eq_right (Ne.symm hji), zero_smul]
    · intro hi'; exact absurd (mem_Icc_filter_ne_zero_iff.2 hi) hi'
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul]
  | smul a x _ hx =>
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_smul]

/-- **A special lattice in the sense of `LuoDatum.IsSpecialLattice` is a `SpecialLattice`**
(W1 §7.1, with `q(·,·) = bform Q` versus `q(·,·) = polar Q`): for a hyperbolic system `(w_i)`, an
anisotropic `U_an` and `c`, take `v_i = w_{i+1}`, `v'_i = ½ w_{-(i+1)}`, and `r = ‖2 ϖ^c‖`.  The
polar-orthogonal of the system is `U_an` (`U = Z ⊕ U_an`).  Converse of
`SpecialLattice.isSpecialLattice`. -/
theorem LuoDatum.IsSpecialLattice.exists_specialLattice {ϖ : F} (hϖ : ϖ ≠ 0) {R : Set U}
    (h : IsSpecialLattice Q ϖ R) : ∃ S : SpecialLattice Q, S.R = R := by
  classical
  obtain ⟨Uan, n, w, c, hUan, hgram, horth, hspan, hatt, rfl⟩ := h
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hpol : ∀ x y : U, QuadraticMap.polar Q x y = 2 * bform Q x y :=
    fun x y => polar_eq_two_mul_bform Q x y
  have hi2 : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
  set v : Fin n → U := fun i => w ((i : ℕ) + 1) with hv
  set v' : Fin n → U := fun i => ⅟(2 : F) • w (-((i : ℕ) + 1 : ℤ)) with hv'
  have habs : ∀ k : Fin n, |((k : ℕ) : ℤ) + 1| = (k : ℕ) + 1 := fun k => abs_of_pos (by omega)
  have hS1 : ∀ k : Fin n, 1 ≤ |((k : ℕ) : ℤ) + 1| ∧ |((k : ℕ) : ℤ) + 1| ≤ n := fun k => by
    rw [habs]; omega
  have hS2 : ∀ k : Fin n, 1 ≤ |-(((k : ℕ) : ℤ) + 1)| ∧ |-(((k : ℕ) : ℤ) + 1)| ≤ n := fun k => by
    rw [abs_neg, habs]; omega
  have pvv' : ∀ i j, QuadraticMap.polar Q (v i) (v' j) = if i = j then 1 else 0 := by
    intro i j
    simp only [hv, hv', hpol, map_smul, smul_eq_mul]
    rw [hgram _ _ (hS1 i).1 (hS1 i).2 (hS2 j).1 (hS2 j).2, ← mul_assoc, hi2, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right]; intro h; exact hij (Fin.ext (by omega))
  have pvv : ∀ i j, QuadraticMap.polar Q (v i) (v j) = 0 := by
    intro i j
    simp only [hv, hpol]
    rw [hgram _ _ (hS1 i).1 (hS1 i).2 (hS1 j).1 (hS1 j).2, ite_eq_right (by omega), mul_zero]
  have pv'v' : ∀ i j, QuadraticMap.polar Q (v' i) (v' j) = 0 := by
    intro i j
    simp only [hv', hpol, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hgram _ _ (hS2 i).1 (hS2 i).2 (hS2 j).1 (hS2 j).2, ite_eq_right (by omega)]
    simp
  -- `x ∈ hypOrth` iff `bform(w_j, x) = 0` for all `j`
  have hmem : ∀ x : U, x ∈ hypOrth Q v v' ↔
      ∀ j : ℤ, 1 ≤ |j| → |j| ≤ n → bform Q (w j) x = 0 := by
    intro x
    rw [mem_hypOrth]
    constructor
    · intro hx j hj1 hj2
      obtain ⟨k, rfl | rfl⟩ := exists_fin_of_one_le_abs hj1 hj2
      · have := (hx k).1
        simp only [hv, hpol, mul_eq_zero, h2, false_or] at this
        exact this
      · have := (hx k).2
        simp only [hv', hpol, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, h2,
          false_or] at this
        exact this.resolve_left (by rw [invOf_eq_inv]; exact inv_ne_zero h2)
    · intro hx k
      refine ⟨?_, ?_⟩
      · simp only [hv, hpol]; rw [hx _ (hS1 k).1 (hS1 k).2, mul_zero]
      · simp only [hv', hpol, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hx _ (hS2 k).1 (hS2 k).2]; simp
  set T : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter (· ≠ 0) with hT
  have hTmem : ∀ j, j ∈ T ↔ 1 ≤ |j| ∧ |j| ≤ n := fun j => mem_Icc_filter_ne_zero_iff
  have hexp : ∀ z ∈ Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ n}),
      z = ∑ j ∈ T, bform Q (w (-j)) z • w j := fun z hz => eq_sum_bform_of_mem_span_hyp hgram hz
  have hVan : hypOrth Q v v' = Uan := by
    ext x
    rw [hmem]
    constructor
    · intro hx
      have hx' : x ∈ Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ n}) ⊔ Uan := by
        rw [hspan]; trivial
      obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.1 hx'
      have hz0 : z = 0 := by
        rw [hexp z hz]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := (hTmem j).1 hj
        have h1 := hx (-j) (by rw [abs_neg]; exact hj'.1) (by rw [abs_neg]; exact hj'.2)
        rw [map_add, horth (-j) (by rw [abs_neg]; exact hj'.1) (by rw [abs_neg]; exact hj'.2) u hu,
          add_zero] at h1
        rw [h1, zero_smul]
      rw [hz0, zero_add]; exact hu
    · intro hx j hj1 hj2
      exact horth j hj1 hj2 x hx
  -- the norms
  have hc0 : ϖ ^ c * 2 ≠ 0 := mul_ne_zero (zpow_ne_zero c hϖ) h2
  have hn2 : ‖⅟(2 : F)‖ * ‖(2 : F)‖ = 1 := by rw [← norm_mul, invOf_mul_self, norm_one]
  have hn2pos : 0 < ‖(2 : F)‖ := norm_pos_iff.2 h2
  have hQle : ∀ y : U, absF (⅟(2 : F) * Q y) ≤ absF ϖ ^ c ↔ ‖Q y‖ ≤ ‖ϖ ^ c * 2‖ := by
    intro y
    rw [← absF_zpow, absF_le_absF_iff, norm_mul, norm_mul]
    constructor
    · intro hle
      have := mul_le_mul_of_nonneg_right hle hn2pos.le
      rwa [mul_comm ‖⅟(2 : F)‖, mul_assoc, hn2, mul_one] at this
    · intro hle
      have := mul_le_mul_of_nonneg_left hle (norm_nonneg (⅟(2 : F)))
      rw [mul_comm ‖ϖ ^ c‖, ← mul_assoc, hn2, one_mul] at this
      exact this
  have hQeq : ∀ y : U, absF (⅟(2 : F) * Q y) = absF ϖ ^ c → ‖Q y‖ = ‖ϖ ^ c * 2‖ := by
    intro y hy
    have h1 : ‖⅟(2 : F) * Q y‖ = ‖ϖ ^ c‖ := by
      rw [← absF_zpow] at hy
      exact le_antisymm (absF_le_absF_iff.1 hy.le) (absF_le_absF_iff.1 hy.ge)
    rw [norm_mul] at h1
    rw [norm_mul, ← h1, mul_comm ‖⅟(2 : F)‖, mul_assoc, hn2, mul_one]
  refine ⟨⟨n, v, v', pvv', pvv, pv'v', fun x hx => hUan x (hVan ▸ hx), ‖ϖ ^ c * 2‖,
    ⟨_, hc0, rfl⟩, fun hne => ?_⟩, ?_⟩
  · rw [hVan] at hne ⊢
    obtain ⟨y, hy, hQy⟩ := hatt hne
    exact ⟨y, hy, hQeq y hQy⟩
  · have hsum : ∀ b : Fin n → F, ∑ i, b i • (ϖ ^ c • w (-((i : ℕ) + 1 : ℤ))) =
        ∑ i, (b i * (ϖ ^ c * 2)) • v' i := by
      intro b
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hv', smul_smul]
      congr 1
      rw [mul_assoc, mul_assoc, hi2, mul_one]
    ext x
    simp only [SpecialLattice.R, SpecialLattice.Van, hVan, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
      refine ⟨a, fun i => b i * (ϖ ^ c * 2)⁻¹, y, fun i => (absF_le_one_iff _).2 (ha i), fun i => ?_, hy,
        (hQle y).2 hQy, ?_⟩
      · rw [absF_le_one_iff, norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.2 hc0), one_mul]
        exact hb i
      · rw [hsum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [inv_mul_cancel_right₀ hc0]
    · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
      refine ⟨a, fun i => b i * (ϖ ^ c * 2), y, fun i => (absF_le_one_iff _).1 (ha i), fun i => ?_, hy,
        (hQle y).1 hQy, ?_⟩
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((absF_le_one_iff _).1 (hb i))
      · rw [hsum]

end Converse

end GSpinGGP
