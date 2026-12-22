/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LieRegularNilpotent
import GSpinGGP.Foundations.SoCentralizerRank
import GSpinGGP.GGP.RegularNilpotent

/-!
# Regular nilpotent partition in `so(V)` over an algebraically closed field

Proves `GSpinGGP.jantzen_regularNil_partition` (Jantzen, *Nilpotent orbits in representation
theory*, Progr. Math. 228, Birkhäuser 2004, §6.3, p. 64; §7.7, p. 78).

Over an algebraically closed field of characteristic `0`, the quadratic form of `Φ` is quasi-split
(`isQuasiSplitQF_of_isAlgClosed`), so `exists_isSplitFamily_of_quasiSplit` supplies a split family
of size `2k + 1` with `n ≤ 2k + 2` and an explicit regular nilpotent `E = toMatrix (adV (regNil))`
satisfying `E^(2k) ≠ 0` and `E^(2k + 1) = 0` (`adV_regNil_pow`). Regularity of `E` follows from
`finrank_soCent_regNil_le` and `jantzen_finrank_soCentMat_ge`; by minimality `X` is regular too, so
`pow_toEnd_eq_zero_iff_of_isCentralizerRegular` shows `X^j = 0 ↔ E^j = 0` for every `j`.
-/

noncomputable section

open Module Matrix LieModule

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- Over an algebraically closed field of characteristic `≠ 2`, every nondegenerate quadratic form
is quasi-split (its anisotropic kernel has dimension at most `1`). -/
theorem isQuasiSplitQF_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] [Invertible (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : IsNondeg Q) : IsQuasiSplitQF Q := by
  obtain ⟨ka, Qa, hani, ⟨_⟩, hdim⟩ := witt_decomposition Q hQ
  have hka : ka ≤ 1 := by
    by_contra h
    exact QuadraticForm.not_anisotropic_of_isSepClosed Qa (by simp; omega) hani
  unfold IsQuasiSplitQF
  omega

/-- On a split family `w_{-k}, …, w_k`, the action `adV Q (regNil Q w ν k)` has nonzero
`(2k)`-th power and vanishing `(2k + 1)`-th power. -/
theorem adV_regNil_pow {K : Type*} [Field K] [Invertible (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : IsNondeg Q) {w : ℤ → V} {ν : K} {k : ℕ}
    (hw : IsSplitFamily Q w ν k) (hν : ν ≠ 0) :
    adV Q (regNil Q w ν k) ^ (2 * k) ≠ 0 ∧ adV Q (regNil Q w ν k) ^ (2 * k + 1) = 0 := by
  set N := adV Q (regNil Q w ν k) with hN
  have hw0 : ∀ l : ℤ, |l| ≤ k → w l ≠ 0 := fun l hl h => by
    have := hw l (-l) hl (by rwa [abs_neg])
    simp [h] at this
    exact hν this.symm
  constructor
  · intro h
    obtain ⟨ε, hε, he⟩ := adV_regNil_pow_w hw hν (j := 2 * k) le_rfl
    rw [← hN, h, LinearMap.zero_apply] at he
    exact smul_ne_zero hε (hw0 _ (by rw [abs_le]; constructor <;> push_cast <;> omega)) he.symm
  · have hstep : ∀ (j : ℕ) (l : ℤ), |l| ≤ k → (k : ℤ) < l + j → (N ^ j) (w l) = 0 := by
      intro j
      induction j with
      | zero => intro l hl h; rw [abs_le] at hl; simp at h; omega
      | succ j ih =>
        intro l hl h
        rw [pow_succ, mul_apply_eq_comp, hN, adV_regNil_w hw hν hl, ← hN, map_smul]
        rw [abs_le] at hl
        by_cases hlk : l < k
        · rw [ih (l + 1) (by rw [abs_le]; constructor <;> omega) (by push_cast at h; omega),
            smul_zero]
        · rw [ite_eq_right (by omega), ite_eq_right hlk, zero_smul]
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← span_sup_orthogonal_isSplitFamily hw hν hQ,
      sup_le_iff]
    constructor
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hstep _ _ (by rw [abs_le]; constructor <;> omega) (by push_cast; omega)
    · intro v hv
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, hN, adV_regNil_of_orthogonal, map_zero]
      intro j hj
      rw [abs_le] at hj
      refine hv _ (Submodule.subset_span ⟨⟨(j + k).toNat, by omega⟩, ?_⟩)
      simp only
      congr 1
      omega

/-- **Regular nilpotent elements of `so(V)` have partition `[n]` (`n` odd) or `[n − 1, 1]`
(`n` even)** (Jantzen 2004, §6.3, p. 64; §7.7, p. 78).

Proved here from Tau Ceti's Jacobson–Morozov theorem, conjugacy of `sl₂` triples to dominant
neutral elements, and the `2ρ^∨` characterization of regular nilpotents, comparing `X` directly in
`so(Φ)` with the explicit regular nilpotent `adV Q (regNil Q w ν k)` from a maximal split family of
the quasi-split form `Φ`. -/
theorem jantzen_regularNil_partition {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 3 ≤ n) (Φ : Matrix (Fin n) (Fin n) K) (hΦ : Φ.transpose = Φ) (hdet : Φ.det ≠ 0)
    (X : Matrix (Fin n) (Fin n) K) (hX : X ∈ skewAdjointMatricesSubmodule Φ)
    (hnil : IsNilpotent X)
    (hreg : ∀ Y ∈ skewAdjointMatricesSubmodule Φ, IsNilpotent Y →
      finrank K (soCentMat Φ X) ≤ finrank K (soCentMat Φ Y)) :
    (Odd n → X ^ (n - 1) ≠ 0) ∧ (Even n → X ^ (n - 2) ≠ 0 ∧ X ^ (n - 1) = 0) := by
  have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero (α := K))
  -- Step 1: Build the nondegenerate quasi-split quadratic form `Q` of `Φ` and a maximal split
  -- family `w_{-k}, …, w_k` (`2k + 1 ≤ n ≤ 2k + 2`), giving `N = adV Q (regNil Q w ν k)`.
  let Q : QuadraticForm K (Fin n → K) := Φ.toBilin'.toQuadraticMap
  have hbQ : bform Q = Φ.toBilin' :=
    QuadraticMap.associated_left_inverse K (Matrix.isSymm_toBilin'_iff_isSymm.mpr hΦ).eq
  have hQ : IsNondeg Q := by
    rw [IsNondeg, hbQ]
    exact Matrix.nondegenerate_toBilin'_iff.mpr (Matrix.nondegenerate_iff_det_ne_zero.mpr hdet)
  obtain ⟨w, ν, k, hν, hw, hk⟩ := exists_isSplitFamily_of_quasiSplit hQ
    (isQuasiSplitQF_of_isAlgClosed hQ) (by simp; omega)
  have hli := (linearIndependent_isSplitFamily hw hν).fintype_card_le_finrank
  have hc := finrank_soCent_regNil_le hQ hw hν hk
  simp only [Fintype.card_fin, finrank_fintype_fun_eq_card] at hli hc hk
  obtain ⟨hp1, hp2⟩ := adV_regNil_pow hQ hw hν
  -- Step 2: Express `N` as a matrix `E ∈ so(Φ)` and verify `dim so(Φ)_E ≤ n / 2` and nilpotence.
  set N := adV Q (regNil Q w ν k)
  let E := LinearMap.toMatrixAlgEquiv' N
  have hE : ∀ j, E ^ j = 0 ↔ N ^ j = 0 := fun j => by
    rw [← map_pow, map_eq_zero_iff _ LinearMap.toMatrixAlgEquiv'.injective]
  have hJ : LinearMap.toMatrix₂ (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) (bform Q) = Φ := by
    ext a b; simp [hbQ, Matrix.toBilin'_apply']
  have hcent := soCentMat_toMatrix (Pi.basisFun K (Fin n)) Q N
  rw [hJ] at hcent
  have hEc : finrank K (soCentMat Φ E) ≤ n / 2 := by
    change finrank K (soCentMat Φ (LinearMap.toMatrix (Pi.basisFun K _) (Pi.basisFun K _) N)) ≤ _
    rw [hcent, LinearEquiv.finrank_map_eq]
    exact hc.trans (by omega)
  have hEm : E ∈ skewAdjointMatricesSubmodule Φ := by
    have : E ∈ soCentMat Φ E := by
      change LinearMap.toMatrix (Pi.basisFun K _) (Pi.basisFun K _) N ∈
        soCentMat Φ (LinearMap.toMatrix (Pi.basisFun K _) (Pi.basisFun K _) N)
      rw [hcent]
      exact Submodule.mem_map_of_mem (mem_soCent.2 ⟨bform_adV regNil_mem_gspin, rfl⟩)
    exact (Submodule.mem_inf.mp this).1
  have hEn : IsNilpotent E := ⟨2 * k + 1, (hE _).2 hp2⟩
  -- Step 3: Both `E` and `X` are nonzero centralizer-regular `ad`-nilpotent elements of the
  -- Killing Lie algebra `L = skewAdjointMatricesLieSubalgebra Φ`.
  let L := skewAdjointMatricesLieSubalgebra Φ
  have : LieAlgebra.HasTrivialRadical K L :=
    TauCeti.hasTrivialRadical_skewAdjointMatricesLieSubalgebra K hΦ
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit) (by simpa using hn)
  have hregL : ∀ Z : L, finrank K (soCentMat Φ (Z : Matrix (Fin n) (Fin n) K)) ≤ n / 2 →
      LieAlgebra.IsCentralizerRegular K Z := fun Z hZ => by
    rw [LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le]
    intro Y
    rw [← (soCentMatEquivKerAd Φ Z).finrank_eq, ← (soCentMatEquivKerAd Φ Y).finrank_eq]
    exact hZ.trans (jantzen_finrank_soCentMat_ge hn Φ hΦ hdet Y Y.property)
  have hE0 : E ≠ 0 := fun h => hp1 ((hE _).1 (by rw [h, zero_pow (by omega)]))
  have hX0 : X ≠ 0 := by
    intro h
    have h1 := hregL ⟨X, hX⟩ ((hreg E hEm hEn).trans hEc)
    rw [show (⟨X, hX⟩ : L) = 0 from Subtype.ext h, LieAlgebra.isCentralizerRegular_zero_iff] at h1
    have : Subsingleton L := (LieAlgebra.IsKilling.isLieAbelian_iff_subsingleton K L).mp h1
    exact hE0 (congrArg Subtype.val (Subsingleton.elim (⟨E, hEm⟩ : L) 0))
  -- Step 4: Match vanishing powers of `X` and `N` and read off the odd/even exponents.
  have hpow : ∀ j, X ^ j = 0 ↔ N ^ j = 0 := fun j => by
    have h := pow_toEnd_eq_zero_iff_of_isCentralizerRegular (M := Fin n → K)
      ((isNilpotent_iff_isNilpotent_ad_of_isKilling (⟨X, hX⟩ : L)).1 hnil)
      ((isNilpotent_iff_isNilpotent_ad_of_isKilling (⟨E, hEm⟩ : L)).1 hEn)
      (hregL ⟨X, hX⟩ ((hreg E hEm hEn).trans hEc)) (hregL ⟨E, hEm⟩ hEc)
      (fun h => hX0 (congrArg Subtype.val h)) (fun h => hE0 (congrArg Subtype.val h)) j
    have hr : ∀ Z : L, toEnd K L (Fin n → K) Z ^ j = 0 ↔
        (Z : Matrix (Fin n) (Fin n) K) ^ j = 0 := fun Z => by
      rw [show toEnd K L (Fin n → K) Z = Matrix.toLinAlgEquiv' (Z : Matrix (Fin n) (Fin n) K)
            from rfl,
        ← map_pow, map_eq_zero_iff _ (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective]
    rw [hr, hr] at h
    exact h.trans (hE j)
  refine ⟨fun ho => ?_, fun he => ?_⟩
  · obtain ⟨c, hc⟩ := ho
    rw [show n - 1 = 2 * k by omega, Ne, hpow]
    exact hp1
  · obtain ⟨c, hc⟩ := he
    rw [show n - 2 = 2 * k by omega, show n - 1 = 2 * k + 1 by omega, Ne, hpow, hpow]
    exact ⟨hp1, hp2⟩

end GSpinGGP
