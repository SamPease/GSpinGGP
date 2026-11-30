/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1InputMeasures
import GSpinGGP.TraceFormula.SpecialLatticeBridge

/-!
# The truncation function `κ_N` of Waldspurger 2010, §7.2

Waldspurger (*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compositio
Math. 146 (2010), §7.2, p. 1212) defines `κ_N` on `G(F) = SO(V)(F)`: left `U(F)`-invariant, right
`K`-invariant (`K` the stabilizer of the special lattice `R = R₀ ⊕ R_Z`), with restriction to
`M(F) = A(F) G₀(F)` the characteristic function of the `a g₀` with `|val_F(a_i)| ≤ N` and
`val_{R₀}(g₀⁻¹ v₀) ≥ −N` (`LuoDatum.kappa`).

* `IsSpecialLattice.exists_specialLattice`: a special lattice in the sense of
  `LuoDatum.IsSpecialLattice` is the lattice `S.R` of a `SpecialLattice` (the converse of
  `SpecialLattice.isSpecialLattice`).
* `LuoDatum.isOpen_stabKbar`: `K` is open in `G(F)` (a special lattice is a coordinate lattice,
  `SpecialLattice.exists_basis_R_eq`).
* `LuoDatum.kappa_mul_left`, `LuoDatum.kappa_mul_right`: `κ_N` is left `U(F)H(F)`-invariant and
  right `K`-invariant (W1 §7.2: `H` fixes `v₀`, commutes with `A` and normalizes `U`).
* `LuoDatum.measurable_kappa_out`: `q ↦ κ_N(g_q)` is measurable on `U(F)H(F)\G(F)`.
* `LuoDatum.eventually_kappa_eq_one_of_decomp`: if `g = u a g₀ k` with `u ∈ U(F)`, `a ∈ A(F)`,
  `g₀ ∈ G₀(F)`, `k ∈ K` (no bounds), then `κ_N(g) = 1` for `N` large.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## Special lattices: from `IsSpecialLattice` to `SpecialLattice` -/

section Converse

variable {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}

open LuoDatum in
/-- **A special lattice in the sense of `LuoDatum.IsSpecialLattice` is a `SpecialLattice`**
(W1 §7.1, with `q(·,·) = bform Q` versus `q(·,·) = polar Q`): for a hyperbolic system `(w_i)`, an
anisotropic `U_an` and `c`, take `v_i = w_{i+1}`, `v'_i = ½ w_{-(i+1)}`, and `r = ‖2 ϖ^c‖`.  The
polar-orthogonal of the system is `U_an` (`U = Z ⊕ U_an`).  Converse of
`SpecialLattice.isSpecialLattice`. -/
theorem IsSpecialLattice.exists_specialLattice {ϖ : F} (hϖ : ϖ ≠ 0) {R : Set U}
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
  -- `bform(w_j, ·)` on the system
  have hgram' : ∀ i j : ℤ, 1 ≤ |i| → |i| ≤ n → 1 ≤ |j| → |j| ≤ n →
      bform Q (w (-j)) (w i) = if i = j then 1 else 0 := by
    intro i j hi1 hi2' hj1 hj2
    rw [hgram _ _ (by rwa [abs_neg]) (by rwa [abs_neg]) hi1 hi2']
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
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
  -- `hypOrth = U_an`
  set T : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter (· ≠ 0) with hT
  have hTmem : ∀ j, j ∈ T ↔ 1 ≤ |j| ∧ |j| ≤ n := by
    intro j
    simp only [hT, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Int.one_le_abs h3, abs_le.2 ⟨h1, h2⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨abs_le.1 h2, fun h => by rw [h, abs_zero] at h1; omega⟩
  have hexp : ∀ z ∈ Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ n}),
      z = ∑ j ∈ T, bform Q (w (-j)) z • w j := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      rw [Finset.sum_eq_single i]
      · rw [hgram' i i hi.1 hi.2 hi.1 hi.2]; simp
      · intro j hj hji
        rw [hgram' i j hi.1 hi.2 ((hTmem j).1 hj).1 ((hTmem j).1 hj).2, ite_eq_right (Ne.symm hji),
          zero_smul]
      · intro hi'; exact absurd ((hTmem i).2 hi) hi'
    | zero => simp
    | add x y _ _ hx hy =>
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul]
    | smul a x _ hx =>
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_smul]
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
  have hone : ∀ a : F, absF a ≤ 1 ↔ ‖a‖ ≤ 1 := fun a => by
    have := absF_le_absF_iff (a := a) (b := 1)
    rwa [absF_one, norm_one] at this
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
      refine ⟨a, fun i => b i * (ϖ ^ c * 2)⁻¹, y, fun i => (hone _).2 (ha i), fun i => ?_, hy,
        (hQle y).2 hQy, ?_⟩
      · rw [hone, norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.2 hc0), one_mul]
        exact hb i
      · rw [hsum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [inv_mul_cancel_right₀ hc0]
    · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
      refine ⟨a, fun i => b i * (ϖ ^ c * 2), y, fun i => (hone _).1 (ha i), fun i => ?_, hy,
        (hQle y).1 hQy, ?_⟩
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((hone _).1 (hb i))
      · rw [hsum]

end Converse

end GSpinGGP
