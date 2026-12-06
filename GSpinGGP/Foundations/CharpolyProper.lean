/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CharpolyContinuous
import GSpinGGP.Foundations.CharpolyScale
import GSpinGGP.Foundations.LocalGroups

/-!
# Bounded characteristic polynomials on a space of semisimple elements

For `F` a non-discrete locally compact normed field:

* `isCompact_setOf_norm_le_of_homogeneous`: if `f_1, …, f_r` are continuous functions on a proper
  normed `F`-space, `f_i(cx) = c^{k_i} f_i(x)` with `k_i ≥ 1`, and `0` is their only common zero,
  then `{x | |f_i(x)| ≤ R for all i}` is compact.
* `isCompact_setOf_charpoly_coeff_le`: for a linear map `φ : E → A` into a finite-dimensional
  algebra, injective on a subspace `P` of `E` and with `φ(X)` semisimple for every `X ∈ P`, the
  `X ∈ P` at which the non-leading coefficients of the characteristic polynomial of `L_{φ(X)}` are
  bounded by `R` form a compact set. (The only semisimple `φ(X)` with characteristic polynomial
  `T^n` is `0`.)
-/

noncomputable section

open Polynomial Topology

namespace GSpinGGP

/-- **The coefficients of `χ_{cf}`**: `c^{n−i}` times those of `χ_f`, `n = dim V`, `i ≤ n`. -/
theorem LinearMap.coeff_charpoly_smul {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) {c : K} (hc : c ≠ 0) {i : ℕ}
    (hi : i ≤ Module.finrank K V) :
    (c • f).charpoly.coeff i = c ^ (Module.finrank K V - i) * f.charpoly.coeff i := by
  have h := LinearMap.charpoly_units_smul f (Units.mk0 c hc)
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val] at h
  rw [h, coeff_C_mul, comp_C_mul_X_coeff, inv_pow, pow_sub₀ _ hc hi]
  ring

variable {F : Type*} [NontriviallyNormedField F]

/-- **Bounded values of homogeneous functions with no common zero but `0` form a compact set**:
on a proper normed `F`-space, continuous `f_i` with `f_i(cx) = c^{k_i} f_i(x)` (`c ≠ 0`, `k_i ≥ 1`)
and `⋂_i f_i⁻¹(0) = {0}`. The minimum `m > 0` of `∑_i |f_i|` on a shell `|c₀|⁻¹ ≤ ‖y‖ ≤ 1`
bounds `‖x‖ ≤ max(1, rR/m)` (rescaling `x` into the shell). -/
theorem isCompact_setOf_norm_le_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace F E] [ProperSpace E] {ι : Type*} [Finite ι] (f : ι → E → F)
    (hf : ∀ i, Continuous (f i)) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hhom : ∀ i (c : F), c ≠ 0 → ∀ x, f i (c • x) = c ^ k i * f i x)
    (h0 : ∀ x, (∀ i, f i x = 0) → x = 0) (R : ℝ) :
    IsCompact {x | ∀ i, ‖f i x‖ ≤ R} := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm F
  set S : Set E := Metric.closedBall 0 1 ∩ {y | ‖c‖⁻¹ ≤ ‖y‖}
  have hS : IsCompact S :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  set g : E → ℝ := fun y => ∑ i, ‖f i y‖
  have hg : Continuous g := continuous_finsetSum _ fun i _ => (hf i).norm
  have hclosed : IsClosed {x | ∀ i, ‖f i x‖ ≤ R} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hf i).norm continuous_const
  have hshell : ∀ x : E, x ≠ 0 → ∃ d : F, d ≠ 0 ∧ d • x ∈ S ∧ ‖x‖ ≤ ‖d‖⁻¹ := fun x hx => by
    obtain ⟨d, hd0, h1, h2, -⟩ := rescale_to_shell hc one_pos hx
    refine ⟨d, hd0, ⟨by rw [mem_closedBall_zero_iff]; exact h1.le, by simpa [one_div] using h2⟩,
      ?_⟩
    rw [norm_smul] at h1
    have hd : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    rw [le_inv_comm₀ (norm_nonneg x |>.lt_of_ne' (norm_ne_zero_iff.mpr hx)) hd]
    · rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hx)]
      linarith [mul_comm ‖d‖ ‖x‖]
  suffices ∃ M, ∀ x, (∀ i, ‖f i x‖ ≤ R) → ‖x‖ ≤ M by
    obtain ⟨M, hM⟩ := this
    exact (isCompact_closedBall (0 : E) M).of_isClosed_subset hclosed fun x hx => by
      rw [mem_closedBall_zero_iff]; exact hM x hx
  by_cases hSne : S.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hS.exists_isMinOn hSne hg.continuousOn
    have hy0 : y₀ ≠ 0 := by
      intro h
      have := hy₀.2
      simp only [h, norm_zero, Set.mem_ofPred_eq] at this
      exact absurd this (not_le.mpr (inv_pos.mpr (one_pos.trans hc)))
    have hm : 0 < g y₀ := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => norm_nonneg _) fun he => ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (f i y₀))).mp he.symm
      exact hy0 (h0 _ fun i => norm_eq_zero.mp (hz i (Finset.mem_univ _)))
    refine ⟨max 1 (Fintype.card ι * R / g y₀), fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨d, hd0, hdS, hxd⟩ := hshell x hx0
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hmx : g y₀ ≤ g (d • x) := hmin hdS
    rcases le_or_gt ‖d‖ 1 with hd1 | hd1
    · have hgd : g (d • x) ≤ ‖d‖ * (Fintype.card ι * R) := by
        simp only [g, hhom _ d hd0, norm_mul, norm_pow]
        calc ∑ i, ‖d‖ ^ k i * ‖f i x‖ ≤ ∑ _i : ι, ‖d‖ * R :=
              Finset.sum_le_sum fun i _ => mul_le_mul
                (pow_le_of_le_one (norm_nonneg _) hd1 (by have := hk i; omega)) (hx i)
                (norm_nonneg _) hdpos.le
          _ = ‖d‖ * (Fintype.card ι * R) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      refine le_max_of_le_right (hxd.trans ?_)
      rw [le_div_iff₀ hm]
      calc ‖d‖⁻¹ * g y₀ ≤ ‖d‖⁻¹ * (‖d‖ * (Fintype.card ι * R)) := by
            gcongr; exact hmx.trans hgd
        _ = Fintype.card ι * R := by field_simp
    · exact le_max_of_le_left (hxd.trans (inv_le_one_of_one_le₀ hd1.le))
  · refine ⟨0, fun x _ => ?_⟩
    by_contra hx
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    obtain ⟨d, -, hdS, -⟩ := hshell x hx0
    exact hSne ⟨_, hdS⟩

variable [IsTopologicalRing F] [ProperSpace F]

/-- **Bounded characteristic polynomials on a space of semisimple elements form a compact set**:
for `φ : E → A` linear into a finite-dimensional `F`-algebra, injective on a subspace `P` of `E`,
with `L_{φ(X)}` semisimple for `X ∈ P`, the `X ∈ P` at which the coefficients of `T^i`, `i < dim A`,
of the characteristic polynomial of `L_{φ(X)}` have norm `≤ R` form a compact subset of `E`.
The coefficient of `T^i` is homogeneous of degree `dim A − i ≥ 1`, and all of them vanish only at
`X = 0` (`L_{φ(X)}` would be nilpotent and semisimple); `isCompact_setOf_norm_le_of_homogeneous`
in coordinates on `P`. -/
theorem isCompact_setOf_charpoly_coeff_le {E A : Type*} [AddCommGroup E] [Module F E]
    [TopologicalSpace E] [IsModuleTopology F E] [FiniteDimensional F E] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
    (P : Submodule F E) (φ : E →ₗ[F] A) (hφ : ∀ X ∈ P, φ X = 0 → X = 0)
    (hss : ∀ X ∈ P, IsSS F (φ X)) (R : ℝ) :
    IsCompact {X | X ∈ P ∧ ∀ i < Module.finrank F A,
      ‖(LinearMap.mulLeft F (φ X)).charpoly.coeff i‖ ≤ R} := by
  classical
  have := IsModuleTopology.toContinuousAdd F E
  have := IsModuleTopology.toContinuousAdd F A
  set n := Module.finrank F P
  set N := Module.finrank F A
  let b := Module.finBasis F P
  let L : (Fin n → F) →ₗ[F] E := P.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hLc : Continuous L := IsModuleTopology.continuous_of_linearMap L
  have hLP : ∀ y, L y ∈ P := fun y => (b.equivFun.symm y).property
  let f : Fin N → (Fin n → F) → F := fun i y => (LinearMap.mulLeft F (φ (L y))).charpoly.coeff i
  have hf : ∀ i, Continuous (f i) := fun i =>
    continuous_charpoly_coeff_of_continuous (LinearMap.id : A →ₗ[F] A) Function.injective_id
      (fun y => LinearMap.mulLeft F (φ (L y)))
      (fun v => IsModuleTopology.continuous_of_linearMap
        ((LinearMap.mulRight F v) ∘ₗ φ ∘ₗ L)) i
  have hhom : ∀ i (c : F), c ≠ 0 → ∀ y, f i (c • y) = c ^ (N - (i : ℕ)) * f i y := by
    intro i c hc y
    have : LinearMap.mulLeft F (φ (L (c • y))) = c • LinearMap.mulLeft F (φ (L y)) :=
      LinearMap.ext fun v => by simp
    simp only [f, this]
    exact LinearMap.coeff_charpoly_smul _ hc i.isLt.le
  have h0 : ∀ y, (∀ i, f i y = 0) → y = 0 := by
    intro y hy
    have hchar : (LinearMap.mulLeft F (φ (L y))).charpoly = X ^ N := by
      ext j
      rcases lt_trichotomy j N with hj | rfl | hj
      · have h := hy ⟨j, hj⟩
        simp only [f] at h
        simp [h, coeff_X_pow, hj.ne]
      · rw [coeff_X_pow_self]
        have hd : (LinearMap.mulLeft F (φ (L y))).charpoly.natDegree = N :=
          LinearMap.charpoly_natDegree _
        rw [← hd]
        exact (LinearMap.mulLeft F (φ (L y))).charpoly_monic.coeff_natDegree
      · rw [coeff_X_pow, ite_eq_right_iff.mpr fun h => absurd h hj.ne',
          coeff_eq_zero_of_natDegree_lt]
        rwa [LinearMap.charpoly_natDegree]
    have hnil := (LinearMap.isNilpotent_iff_charpoly _).mpr hchar
    have h1 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil (hss _ (hLP y))
    have hφ0 : φ (L y) = 0 := by
      simpa using congrArg (fun g : Module.End F A => g 1) h1
    have hL0 := hφ _ (hLP y) hφ0
    have : b.equivFun.symm y = 0 := Subtype.ext hL0
    exact b.equivFun.symm.injective (this.trans (map_zero _).symm)
  have hK := isCompact_setOf_norm_le_of_homogeneous f hf (fun i => N - (i : ℕ))
    (fun i => by have := i.isLt; omega) hhom h0 R
  convert hK.image hLc using 1
  ext X
  constructor
  · rintro ⟨hX, hXR⟩
    refine ⟨b.equivFun ⟨X, hX⟩, fun i => ?_, by simp [L]⟩
    have : L (b.equivFun ⟨X, hX⟩) = X := by simp [L]
    simp only [f, this]
    exact hXR i i.isLt
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hLP y, fun i hi => hy ⟨i, hi⟩⟩

end GSpinGGP
