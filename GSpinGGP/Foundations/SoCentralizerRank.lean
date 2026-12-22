/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SoCentralizer
import TauCeti.Algebra.Lie.Killing.Regular
import TauCeti.Algebra.Lie.Orthogonal.Killing
import TauCeti.Algebra.Lie.Orthogonal.TypeB.DiagonalCartan
import TauCeti.Algebra.Lie.Orthogonal.TypeB.Killing
import TauCeti.Algebra.Lie.Orthogonal.TypeD.DiagonalCartan
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Weights.Rank
import TauCeti.LinearAlgebra.QuadraticForm.SepClosed

/-!
# Centralizer dimension lower bound in `so(V)` over an algebraically closed field

Proves `GSpinGGP.jantzen_finrank_soCentMat_ge` (Jantzen, *Nilpotent orbits in representation
theory*, Progr. Math. 228, Birkhäuser 2004, §7.13 / §7.11) from Tau Ceti's rank lower bound on
centralizers of Killing Lie algebras (`LieAlgebra.rank_le_finrank_ker_ad`), nondegeneracy of the
Killing form of orthogonal Lie algebras
(`TauCeti.hasTrivialRadical_skewAdjointMatricesLieSubalgebra`, `TauCeti.isKilling_typeB`), and the
diagonal Cartan subalgebras of the split orthogonal Lie algebras of types `B` and `D`
(`TauCeti.typeBDiagonalCartan`, `TauCeti.typeDDiagonalCartan`).
-/

noncomputable section

open Module Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section SkewAdjointTransport

/-- The matrix centralizer `soCentMat J X` is linearly equivalent to `ker (ad X)` inside
`skewAdjointMatricesLieSubalgebra J`. -/
def soCentMatEquivKerAd {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι R) (X : skewAdjointMatricesLieSubalgebra J) :
    soCentMat J (X : Matrix ι ι R) ≃ₗ[R]
      LinearMap.ker (LieAlgebra.ad R (skewAdjointMatricesLieSubalgebra J) X) where
  toFun B := ⟨⟨B.val, (Submodule.mem_inf.mp B.property).1⟩, by
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply]
    apply Subtype.ext
    change (X : Matrix ι ι R) * B.val - B.val * (X : Matrix ι ι R) = 0
    have hcomm : (X : Matrix ι ι R) * B.val = B.val * (X : Matrix ι ι R) :=
      (Submodule.mem_inf.mp B.property).2 (X : Matrix ι ι R) rfl
    exact sub_eq_zero.mpr hcomm⟩
  invFun B := ⟨(B.val : Matrix ι ι R), Submodule.mem_inf.mpr ⟨B.val.property, by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    have h0 : (X : Matrix ι ι R) * (B.val : Matrix ι ι R) -
        (B.val : Matrix ι ι R) * (X : Matrix ι ι R) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp B.property)
    exact sub_eq_zero.mp h0⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over an algebraically closed field of characteristic `≠ 2`, any two nondegenerate symmetric
matrices of the same size admit an algebra equivalence between their matrix algebras carrying one
skew-adjoint submodule onto the other. -/
theorem exists_algEquiv_skewAdjoint_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (Φ : Matrix m m K) (hΦ : Φ.IsSymm) (hΦdet : Φ.det ≠ 0)
    (J : Matrix l l K) (hJ : J.IsSymm) (hJdet : J.det ≠ 0)
    (hcard : Fintype.card m = Fintype.card l) :
    ∃ ψ : Matrix m m K ≃ₐ[K] Matrix l l K,
      ∀ A : Matrix m m K,
        A ∈ skewAdjointMatricesSubmodule Φ ↔ ψ A ∈ skewAdjointMatricesSubmodule J := by
  let BΦ : LinearMap.BilinForm K (m → K) := Φ.toBilin'
  let BJ : LinearMap.BilinForm K (l → K) := J.toBilin'
  have hBΦ_symm : BΦ.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hΦ
  have hBJ_symm : BJ.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hJ
  have hBΦ_nd : BΦ.Nondegenerate :=
    Matrix.nondegenerate_toBilin'_iff.mpr (Matrix.nondegenerate_iff_det_ne_zero.mpr hΦdet)
  have hBJ_nd : BJ.Nondegenerate :=
    Matrix.nondegenerate_toBilin'_iff.mpr (Matrix.nondegenerate_iff_det_ne_zero.mpr hJdet)
  have hQΦ : BΦ.toQuadraticMap.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff hBΦ_symm).mpr hBΦ_nd
  have hQJ : BJ.toQuadraticMap.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff hBJ_symm).mpr hBJ_nd
  have hdim : finrank K (m → K) = finrank K (l → K) := by
    simp [Module.finrank_fintype_fun_eq_card, hcard]
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_finrank_eq_of_isSepClosed
    BΦ.toQuadraticMap BJ.toQuadraticMap hQΦ hQJ hdim
  let Le : (m → K) ≃ₗ[K] (l → K) := e.toLinearEquiv
  have hcompl : ∀ u v : m → K, BJ (Le u) (Le v) = BΦ u v := fun u v => by
    have h2 : (2 : K) * BJ (Le u) (Le v) = (2 : K) * BΦ u v := by
      have hp : QuadraticMap.polar BJ.toQuadraticMap (Le u) (Le v) =
          QuadraticMap.polar BΦ.toQuadraticMap u v := by
        simp only [QuadraticMap.polar, ← map_add]
        have he : ∀ x, BJ.toQuadraticMap (Le x) = BΦ.toQuadraticMap x := e.map_app
        rw [he, he, he]
      have hpolΦ := LinearMap.congr_fun₂
        (LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip
          (LinearMap.BilinForm.isSymm_iff_flip.mp hBΦ_symm)) u v
      have hpolJ := LinearMap.congr_fun₂
        (LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip
          (LinearMap.BilinForm.isSymm_iff_flip.mp hBJ_symm)) (Le u) (Le v)
      simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.smul_apply,
        smul_eq_mul] at hpolΦ hpolJ
      rw [← hpolJ, ← hpolΦ, hp]
    exact mul_left_cancel₀ (Invertible.ne_zero (2 : K)) h2
  let ψ : Matrix m m K ≃ₐ[K] Matrix l l K :=
    (Matrix.toLinAlgEquiv' (R := K) (n := m)).trans
      ((Le.conjAlgEquiv K).trans (Matrix.toLinAlgEquiv' (R := K) (n := l)).symm)
  refine ⟨ψ, fun A => ?_⟩
  have h1 : A ∈ skewAdjointMatricesSubmodule Φ ↔
      Matrix.toLinAlgEquiv' A ∈ skewAdjointLieSubalgebra BΦ := by
    have hG : BΦ.toMatrix (Pi.basisFun K m) = Φ := by
      ext i j; simp [BΦ, Matrix.toBilin'_apply']
    have := TauCeti.mem_skewAdjointMatricesLieSubalgebra_toMatrix_iff (Pi.basisFun K m) BΦ
      hG (Matrix.toLinAlgEquiv' A)
    have hto : LinearMap.toMatrix (Pi.basisFun K m) (Pi.basisFun K m) (Matrix.toLinAlgEquiv' A) =
        A := by
      rw [LinearMap.toMatrix_eq_toMatrix']
      exact Matrix.toMatrix'_mulVecLin A
    rw [hto] at this
    exact this
  have h2 : ψ A ∈ skewAdjointMatricesSubmodule J ↔
      Le.conjAlgEquiv K (Matrix.toLinAlgEquiv' A) ∈ skewAdjointLieSubalgebra BJ := by
    have hG : BJ.toMatrix (Pi.basisFun K l) = J := by
      ext i j; simp [BJ, Matrix.toBilin'_apply']
    have := TauCeti.mem_skewAdjointMatricesLieSubalgebra_toMatrix_iff (Pi.basisFun K l) BJ
      hG (Le.conjAlgEquiv K (Matrix.toLinAlgEquiv' A))
    have hto : LinearMap.toMatrix (Pi.basisFun K l) (Pi.basisFun K l)
        (Le.conjAlgEquiv K (Matrix.toLinAlgEquiv' A)) = ψ A := by
      rw [LinearMap.toMatrix_eq_toMatrix']; rfl
    rw [hto] at this
    exact this
  rw [h1, h2]
  simp only [skewAdjointLieSubalgebra]
  constructor
  · intro h u v
    have := h (Le.symm u) (Le.symm v)
    simpa [LinearEquiv.conjAlgEquiv_apply, ← hcompl] using this
  · intro h u v
    have := h (Le u) (Le v)
    simpa [LinearEquiv.conjAlgEquiv_apply, hcompl] using this

/-- An algebra equivalence carrying `Φ`-skew matrices onto `J`-skew matrices preserves the
dimension of `soCentMat`. -/
theorem finrank_soCentMat_eq_of_algEquiv {K : Type*} [Field K] {m l : Type*} [Fintype m]
    [DecidableEq m] [Fintype l] [DecidableEq l] {Φ : Matrix m m K} {J : Matrix l l K}
    (ψ : Matrix m m K ≃ₐ[K] Matrix l l K)
    (hψ : ∀ A, A ∈ skewAdjointMatricesSubmodule Φ ↔ ψ A ∈ skewAdjointMatricesSubmodule J)
    (X : Matrix m m K) :
    finrank K (soCentMat Φ X) = finrank K (soCentMat J (ψ X)) := by
  have hmap : (soCentMat Φ X).map ψ.toLinearMap = soCentMat J (ψ X) := by
    ext B
    rw [Submodule.mem_map_equiv]
    simp only [soCentMat, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
      Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    change (ψ.symm B ∈ skewAdjointMatricesSubmodule Φ ∧ X * ψ.symm B = ψ.symm B * X) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(hψ _).mp h1 |> fun h => by simpa using h, ?_⟩
      have := congrArg ψ h2
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨(hψ _).mpr (by simpa using h1), ?_⟩
      have := congrArg ψ.symm h2
      simpa using this
  rw [← hmap, LinearEquiv.finrank_map_eq]

end SkewAdjointTransport

section CentralizerBound

/-- Over an algebraically closed field of characteristic `0`, every centralizer in the split odd
orthogonal Lie algebra `typeB (Fin k) K` has dimension at least `k`. -/
theorem finrank_soCentMat_JB_ge {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (k : ℕ)
    (X : Matrix (Unit ⊕ Fin k ⊕ Fin k) (Unit ⊕ Fin k ⊕ Fin k) K)
    (hX : X ∈ skewAdjointMatricesSubmodule (LieAlgebra.Orthogonal.JB (Fin k) K)) :
    k ≤ finrank K (soCentMat (LieAlgebra.Orthogonal.JB (Fin k) K) X) := by
  let L := LieAlgebra.Orthogonal.typeB (Fin k) K
  let H := TauCeti.typeBDiagonalCartan K (Fin k)
  let x : L := ⟨X, hX⟩
  rw [(soCentMatEquivKerAd (LieAlgebra.Orthogonal.JB (Fin k) K) x).finrank_eq]
  have hrank : LieAlgebra.rank K L = k := by
    rw [H.rank_eq_finrank_cartan, TauCeti.finrank_typeBDiagonalCartan, Fintype.card_fin]
  calc k = LieAlgebra.rank K L := hrank.symm
    _ ≤ finrank K (LinearMap.ker (LieAlgebra.ad K L x)) := LieAlgebra.rank_le_finrank_ker_ad K x

/-- Over an algebraically closed field of characteristic `0`, every centralizer in the split even
orthogonal Lie algebra `typeD (Fin k) K` (`2 ≤ k`) has dimension at least `k`. -/
theorem finrank_soCentMat_JD_ge {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (X : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K)
    (hX : X ∈ skewAdjointMatricesSubmodule (LieAlgebra.Orthogonal.JD (Fin k) K)) :
    k ≤ finrank K (soCentMat (LieAlgebra.Orthogonal.JD (Fin k) K) X) := by
  let L := LieAlgebra.Orthogonal.typeD (Fin k) K
  let H := TauCeti.typeDDiagonalCartan K (Fin k)
  have : LieAlgebra.HasTrivialRadical K L :=
    TauCeti.hasTrivialRadical_skewAdjointMatricesLieSubalgebra K
      LieAlgebra.Orthogonal.isSymm_JD LieAlgebra.Orthogonal.isUnit_JD (by simp; omega)
  let x : L := ⟨X, hX⟩
  rw [(soCentMatEquivKerAd (LieAlgebra.Orthogonal.JD (Fin k) K) x).finrank_eq]
  have hrank : LieAlgebra.rank K L = k := by
    rw [H.rank_eq_finrank_cartan, TauCeti.finrank_typeDDiagonalCartan, Fintype.card_fin]
  calc k = LieAlgebra.rank K L := hrank.symm
    _ ≤ finrank K (LinearMap.ker (LieAlgebra.ad K L x)) := LieAlgebra.rank_le_finrank_ker_ad K x

/-- **Centralizers in `so(V)` have dimension at least the rank** (Jantzen 2004, §7.13,
Proposition, p. 84; §7.11, Remark, pp. 81–82; §6.3–6.4, pp. 64–65).

Now proved from Tau Ceti: over an algebraically closed field of characteristic `0`, `Φ` is
congruent to the split form `JB` (`n = 2k + 1`) or `JD` (`n = 2k`), transporting `so(Φ)` to
`LieAlgebra.Orthogonal.typeB (Fin k) K` or `typeD (Fin k) K`; both are Killing Lie algebras for
`n ≥ 3` whose diagonal Cartan subalgebras have dimension `k = ⌊n/2⌋`, so
`LieAlgebra.rank_le_finrank_ker_ad` gives `n / 2 ≤ dim so(Φ)_X`. -/
theorem jantzen_finrank_soCentMat_ge {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 3 ≤ n) (Φ : Matrix (Fin n) (Fin n) K) (hΦ : Φ.transpose = Φ) (hdet : Φ.det ≠ 0)
    (X : Matrix (Fin n) (Fin n) K) (hX : X ∈ skewAdjointMatricesSubmodule Φ) :
    n / 2 ≤ finrank K (soCentMat Φ X) := by
  have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero (α := K))
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hcard : Fintype.card (Fin n) = Fintype.card (Fin k ⊕ Fin k) := by
      simp [hk]
    have hJD_det : (LieAlgebra.Orthogonal.JD (Fin k) K).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp LieAlgebra.Orthogonal.isUnit_JD).ne_zero
    obtain ⟨ψ, hψ⟩ := exists_algEquiv_skewAdjoint_of_isAlgClosed Φ hΦ hdet
      (LieAlgebra.Orthogonal.JD (Fin k) K) LieAlgebra.Orthogonal.isSymm_JD hJD_det hcard
    rw [finrank_soCentMat_eq_of_algEquiv ψ hψ X, show n / 2 = k by omega]
    exact finrank_soCentMat_JD_ge (by omega) (ψ X) ((hψ X).mp hX)
  · have hcard : Fintype.card (Fin n) = Fintype.card (Unit ⊕ Fin k ⊕ Fin k) := by
      simp [hk]; omega
    have hJB_det : (LieAlgebra.Orthogonal.JB (Fin k) K).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (LieAlgebra.Orthogonal.isUnit_JB_iff.mpr (isUnit_iff_ne_zero.mpr two_ne_zero))).ne_zero
    obtain ⟨ψ, hψ⟩ := exists_algEquiv_skewAdjoint_of_isAlgClosed Φ hΦ hdet
      (LieAlgebra.Orthogonal.JB (Fin k) K) LieAlgebra.Orthogonal.isSymm_JB hJB_det hcard
    rw [finrank_soCentMat_eq_of_algEquiv ψ hψ X, show n / 2 = k by omega]
    exact finrank_soCentMat_JB_ge k (ψ X) ((hψ X).mp hX)

end CentralizerBound

end GSpinGGP
