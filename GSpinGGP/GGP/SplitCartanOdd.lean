/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Descent
import GSpinGGP.GGP.RegularNilpotent

/-!
# Split Cartan subalgebras of odd-dimensional `GSpin` and `so`

For a nondegenerate odd-dimensional quadratic space `(U, Q)` of dimension `2k + 1` with a split
family `w : ℤ → U`, `ν ≠ 0` (`IsSplitFamily Q w ν k`), the vectors `w_{-k}, …, w_k` form a Witt
basis of `U` (`splitCartanBasis`). The maximal torus `T_qd ⊂ B ⊂ GSpin(U)` stabilizing each line
`K · w_j` (`|j| ≤ k`) has Lie algebra `splitCartanGSpin Q w k ⊂ gspin(U)`, and its traceless part
is `splitCartanSo Q w k ⊂ so(U)`.

This file establishes the algebraic facts needed to connect BP (3.4.6) on `gspin(U)` to the
characteristic-polynomial non-splitting condition on `so(U)`:
* `cliffTraceBilin`: the `GSpin(U)`-invariant symmetric bilinear form `(X, Y) ↦ tr(L_{XY})` on
  `C(U)`, nondegenerate on `gspin(U)` (`restrictForm_cliffTraceBilin_gspin_nondegenerate`) and on
  `soSub(U)` (`restrictForm_cliffTraceBilin_soSub_nondegenerate`), with `K · 1 ⊥ soSub(U)`.
* `splitCartanGSpin`, `splitCartanSo`: the split Cartan subalgebra and its traceless part.
* `commute_of_mem_splitCartanGSpin`: `splitCartanGSpin Q w k` is abelian.
* `splits_charpoly_adV_of_mem_splitCartanGSpin`: every `X ∈ splitCartanGSpin Q w k` acts
  diagonally in the Witt basis `w_{-k..k}`, so `(adV Q X).charpoly.Splits`.
* `not_mem_splitCartanGSpin_conj_of_not_splits_charpoly` and
  `not_mem_splitCartanSo_conj_of_not_splits_charpoly`: if `(adV Q Y).charpoly` does not split over
  `K`, then `Y` is not `GSpin(U)`-conjugate into the split Cartan subalgebra.
* `exists_isSplitFamily_of_odd_of_quasiSplit`: every quasi-split odd-dimensional nondegenerate
  quadratic space `(U, Q)` has a split family with `finrank K U = 2k + 1`.
* `splitCartanGSpin_zero_eq_gspin`: in dimension `1` (`k = 0`), `splitCartanGSpin Q w 0 = gspin Q`.
-/

noncomputable section

open Module Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section CliffTraceBilin

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U] [Module.Finite K U]

/-- The `GSpin(Q)`-invariant symmetric bilinear form `(X, Y) ↦ tr(L_{XY})` on `CliffordAlgebra Q`.
On each factor `C(W) × 0` or `0 × C(V)` of `GGPData.ambient`, this equals `GGPData.bilin`. -/
def cliffTraceBilin (Q : QuadraticForm K U) : LinearMap.BilinForm K (CliffordAlgebra Q) :=
  (LinearMap.mul K (CliffordAlgebra Q)).compr₂
    ((LinearMap.trace K (CliffordAlgebra Q)).comp (Algebra.lmul K (CliffordAlgebra Q)).toLinearMap)

theorem cliffTraceBilin_apply (Q : QuadraticForm K U) (X Y : CliffordAlgebra Q) :
    cliffTraceBilin Q X Y = cliffTrace Q (X * Y) :=
  rfl

theorem cliffTraceBilin_symm (Q : QuadraticForm K U) (X Y : CliffordAlgebra Q) :
    cliffTraceBilin Q X Y = cliffTraceBilin Q Y X :=
  trace_mulLeft_comm Q X Y

/-- `cliffTrace Q` is invariant under any `K`-algebra automorphism of `CliffordAlgebra Q`. -/
theorem cliffTrace_algEquiv (Q : QuadraticForm K U)
    (e : CliffordAlgebra Q ≃ₐ[K] CliffordAlgebra Q) (a : CliffordAlgebra Q) :
    cliffTrace Q (e a) = cliffTrace Q a := by
  have hmul : LinearMap.mulLeft K (e a) =
      e.toLinearMap ∘ₗ LinearMap.mulLeft K a ∘ₗ e.symm.toLinearMap := by
    ext y
    change e a * y = e (a * e.symm y)
    rw [map_mul, e.apply_symm_apply]
  change LinearMap.trace K (CliffordAlgebra Q) (LinearMap.mulLeft K (e a)) =
    LinearMap.trace K (CliffordAlgebra Q) (LinearMap.mulLeft K a)
  rw [hmul]
  exact LinearMap.trace_conj' (LinearMap.mulLeft K a) e.toLinearEquiv

/-- `cliffTraceBilin Q` is invariant under any `K`-algebra automorphism of `CliffordAlgebra Q`. -/
theorem cliffTraceBilin_algEquiv (Q : QuadraticForm K U)
    (e : CliffordAlgebra Q ≃ₐ[K] CliffordAlgebra Q) (X Y : CliffordAlgebra Q) :
    cliffTraceBilin Q (e X) (e Y) = cliffTraceBilin Q X Y := by
  rw [cliffTraceBilin_apply, cliffTraceBilin_apply, ← map_mul]
  exact cliffTrace_algEquiv Q e (X * Y)

/-- `cliffTraceBilin Q` is invariant under conjugation by any unit of `CliffordAlgebra Q`. -/
theorem cliffTraceBilin_conj (Q : QuadraticForm K U) (u : (CliffordAlgebra Q)ˣ)
    (X Y : CliffordAlgebra Q) :
    cliffTraceBilin Q ((u : CliffordAlgebra Q) * X * (↑u⁻¹ : CliffordAlgebra Q))
      ((u : CliffordAlgebra Q) * Y * (↑u⁻¹ : CliffordAlgebra Q)) = cliffTraceBilin Q X Y := by
  let e : CliffordAlgebra Q ≃ₐ[K] CliffordAlgebra Q :=
    { toFun := fun a => (u : CliffordAlgebra Q) * a * (↑u⁻¹ : CliffordAlgebra Q)
      invFun := fun a => (↑u⁻¹ : CliffordAlgebra Q) * a * (u : CliffordAlgebra Q)
      left_inv := fun a => by simp [mul_assoc]
      right_inv := fun a => by simp [mul_assoc]
      map_mul' := fun a b => by simp [mul_assoc]
      map_add' := fun a b => by simp [mul_add, add_mul]
      map_smul' := fun r a => by simp [mul_assoc] }
  exact cliffTraceBilin_algEquiv Q e X Y

variable [Invertible (2 : K)]

omit [Invertible (2 : K)] in
/-- `K · 1` is orthogonal to `soSub Q` under `cliffTraceBilin Q`. -/
theorem cliffTraceBilin_span_one_soSub (Q : QuadraticForm K U) {Z Y : CliffordAlgebra Q}
    (hZ : Z ∈ Submodule.span K {(1 : CliffordAlgebra Q)}) (hY : Y ∈ soSub Q) :
    cliffTraceBilin Q Z Y = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
  rw [cliffTraceBilin_apply, smul_mul_assoc, one_mul]
  change cliffTrace Q (c • Y) = 0
  rw [cliffTrace_smul, hY.2, mul_zero]

/-- `cliffTraceBilin Q` is nondegenerate on `soSub Q`. -/
theorem trace_nondegenerate_soSub {Q : QuadraticForm K U} (hQ : IsNondeg Q)
    {X : CliffordAlgebra Q} (hX : X ∈ soSub Q)
    (h : ∀ Y ∈ soSub Q, cliffTraceBilin Q X Y = 0) : X = 0 := by
  refine trace_nondegenerate_gspin hQ hX.1 fun Y hY => ?_
  have hY' : Y ∈ Submodule.span K {(1 : CliffordAlgebra Q)} ⊔ (soSub Q).toSubmodule := by
    rw [← gspin_eq_span_one_sup_soSub Q]; exact hY
  obtain ⟨z, hz, m, hm, rfl⟩ := Submodule.mem_sup.mp hY'
  change cliffTraceBilin Q X (z + m) = 0
  rw [map_add, cliffTraceBilin_symm Q _ z, cliffTraceBilin_span_one_soSub Q hz hX, zero_add]
  exact h m hm

end CliffTraceBilin

section CliffTraceBilinNormed

variable {F : Type*} [NontriviallyNormedField F] [Invertible (2 : F)]
variable {U : Type*} [AddCommGroup U] [Module F U] [Module.Finite F U]

/-- `cliffTraceBilin Q` restricted to `gspin Q` is nondegenerate. -/
theorem restrictForm_cliffTraceBilin_gspin_nondegenerate {Q : QuadraticForm F U} (hQ : IsNondeg Q) :
    (restrictForm (gspin Q) (cliffTraceBilin Q)).Nondegenerate := by
  have hL : ∀ X : ↥(gspin Q), (∀ Y, restrictForm (gspin Q) (cliffTraceBilin Q) X Y = 0) →
      X = 0 := fun X hX =>
    Subtype.ext (trace_nondegenerate_gspin hQ X.property fun Y hY => hX ⟨Y, hY⟩)
  refine ⟨hL, fun Y hY => hL Y fun X => ?_⟩
  have := hY X
  change cliffTraceBilin Q (X : CliffordAlgebra Q) (Y : CliffordAlgebra Q) = 0 at this
  change cliffTraceBilin Q (Y : CliffordAlgebra Q) (X : CliffordAlgebra Q) = 0
  rwa [cliffTraceBilin_symm]

/-- `cliffTraceBilin Q` restricted to `soSub Q` is nondegenerate. -/
theorem restrictForm_cliffTraceBilin_soSub_nondegenerate {Q : QuadraticForm F U} (hQ : IsNondeg Q) :
    (restrictForm (soSub Q) (cliffTraceBilin Q)).Nondegenerate := by
  have hL : ∀ X : ↥(soSub Q), (∀ Y, restrictForm (soSub Q) (cliffTraceBilin Q) X Y = 0) →
      X = 0 := fun X hX =>
    Subtype.ext (trace_nondegenerate_soSub hQ X.property fun Y hY => hX ⟨Y, hY⟩)
  refine ⟨hL, fun Y hY => hL Y fun X => ?_⟩
  have := hY X
  change cliffTraceBilin Q (X : CliffordAlgebra Q) (Y : CliffordAlgebra Q) = 0 at this
  change cliffTraceBilin Q (Y : CliffordAlgebra Q) (X : CliffordAlgebra Q) = 0
  rwa [cliffTraceBilin_symm]

end CliffTraceBilinNormed

section SplitCartan

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {U : Type*} [AddCommGroup U] [Module K U]

/-- The split Cartan subalgebra `𝔱_qd(K) ⊂ gspin(U)` attached to a split family `w_{-k..k}` on a
`(2k + 1)`-dimensional space `(U, Q)`: elements of `gspin(U)` whose action `adV` on `U` preserves
every coordinate line `K · w_j` (`|j| ≤ k`). -/
def splitCartanGSpin (Q : QuadraticForm K U) (w : ℤ → U) (k : ℕ) : Set (CliffordAlgebra Q) :=
  {X | X ∈ gspin Q ∧ ∀ j : ℤ, |j| ≤ k → ∃ c : K, adV Q X (w j) = c • w j}

/-- The traceless part `𝔱_qd(K) ∩ so(U)` of `splitCartanGSpin Q w k`. -/
def splitCartanSo [Module.Finite K U] (Q : QuadraticForm K U) (w : ℤ → U) (k : ℕ) :
    Set (CliffordAlgebra Q) :=
  {X | X ∈ soSub Q ∧ ∀ j : ℤ, |j| ≤ k → ∃ c : K, adV Q X (w j) = c • w j}

theorem mem_splitCartanGSpin_iff {Q : QuadraticForm K U} {w : ℤ → U} {k : ℕ}
    {X : CliffordAlgebra Q} :
    X ∈ splitCartanGSpin Q w k ↔
      X ∈ gspin Q ∧ ∀ j : ℤ, |j| ≤ k → ∃ c : K, adV Q X (w j) = c • w j :=
  Iff.rfl

theorem mem_splitCartanSo_iff [Module.Finite K U] {Q : QuadraticForm K U} {w : ℤ → U} {k : ℕ}
    {X : CliffordAlgebra Q} :
    X ∈ splitCartanSo Q w k ↔
      X ∈ soSub Q ∧ ∀ j : ℤ, |j| ≤ k → ∃ c : K, adV Q X (w j) = c • w j :=
  Iff.rfl

/-- `adV Q` annihilates scalar multiples of `1`. -/
theorem adV_smul_one (Q : QuadraticForm K U) (a : K) :
    adV Q (a • (1 : CliffordAlgebra Q)) = 0 := by
  ext v
  apply CliffordAlgebra.ι_injective Q
  rw [ι_adV ((gspin Q).smul_mem a (one_mem_gspin Q))]
  simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Adding a central scalar `a • 1` does not change membership in `splitCartanGSpin` for elements
of `soSub Q`. -/
theorem mem_splitCartanGSpin_smul_one_add_iff [Module.Finite K U] {Q : QuadraticForm K U}
    {w : ℤ → U} {k : ℕ} (a : K) {Y : CliffordAlgebra Q} (hY : Y ∈ soSub Q) :
    a • (1 : CliffordAlgebra Q) + Y ∈ splitCartanGSpin Q w k ↔ Y ∈ splitCartanSo Q w k := by
  have had : adV Q (a • (1 : CliffordAlgebra Q) + Y) = adV Q Y := by
    rw [map_add, adV_smul_one, zero_add]
  constructor
  · rintro ⟨-, hdiag⟩
    refine ⟨hY, fun j hj => ?_⟩
    simpa [had] using hdiag j hj
  · rintro ⟨-, hdiag⟩
    refine ⟨add_mem ((gspin Q).smul_mem a (one_mem_gspin Q)) hY.1, fun j hj => ?_⟩
    simpa [had] using hdiag j hj

variable [FiniteDimensional K U]

/-- The Witt basis `i ↦ w (i - k)` of `U` determined by a split family `w_{-k..k}` when
`finrank K U = 2k + 1`. -/
def splitCartanBasis {Q : QuadraticForm K U} {w : ℤ → U} {ν : K} {k : ℕ}
    (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k) (hdim : finrank K U = 2 * k + 1) :
    Basis (Fin (2 * k + 1)) K U :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_isSplitFamily hw hν)
    (by simp [hdim])

omit [FiniteDimensional K U] in
@[simp]
theorem splitCartanBasis_apply {Q : QuadraticForm K U} {w : ℤ → U} {ν : K} {k : ℕ}
    (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k) (hdim : finrank K U = 2 * k + 1)
    (i : Fin (2 * k + 1)) :
    splitCartanBasis hν hw hdim i = w ((i : ℤ) - k) := by
  simp [splitCartanBasis]

/-- `splitCartanGSpin Q w k` is abelian: any two elements commute in `CliffordAlgebra Q`. -/
theorem commute_of_mem_splitCartanGSpin {Q : QuadraticForm K U} (hQ : IsNondeg Q)
    {w : ℤ → U} {ν : K} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k)
    (hdim : finrank K U = 2 * k + 1) {X Y : CliffordAlgebra Q}
    (hX : X ∈ splitCartanGSpin Q w k) (hY : Y ∈ splitCartanGSpin Q w k) :
    Commute X Y := by
  let b := splitCartanBasis hν hw hdim
  have hcomm_adV : adV Q (X * Y - Y * X) = 0 := by
    refine b.ext fun i => ?_
    have hi : |(i : ℤ) - k| ≤ k := abs_le.mpr ⟨by omega, by omega⟩
    obtain ⟨cX, hcX⟩ := hX.2 ((i : ℤ) - k) hi
    obtain ⟨cY, hcY⟩ := hY.2 ((i : ℤ) - k) hi
    rw [splitCartanBasis_apply, adV_commutator hX.1 hY.1, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp,
      hcY, hcX, map_smul, map_smul, hcX, hcY, smul_smul, smul_smul, mul_comm, sub_self,
      LinearMap.zero_apply]
  have hmem : X * Y - Y * X ∈ soSub Q :=
    ⟨(gspin Q).lie_mem hX.1 hY.1, cliffTrace_commutator Q X Y⟩
  obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero hQ hmem.1 hcomm_adV
  have hr0 : r = 0 := eq_zero_of_algebraMap_mem_soSub (hr ▸ hmem)
  rw [hr0, map_zero] at hr
  exact sub_eq_zero.mp hr

/-- Every element of `splitCartanGSpin Q w k` has a split characteristic polynomial under `adV Q`,
because its matrix in the Witt basis `w_{-k..k}` is diagonal. -/
theorem splits_charpoly_adV_of_mem_splitCartanGSpin {Q : QuadraticForm K U}
    {w : ℤ → U} {ν : K} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k)
    (hdim : finrank K U = 2 * k + 1) {X : CliffordAlgebra Q}
    (hX : X ∈ splitCartanGSpin Q w k) :
    (adV Q X).charpoly.Splits := by
  classical
  let b := splitCartanBasis hν hw hdim
  have heig : ∀ i : Fin (2 * k + 1), ∃ c : K, adV Q X (b i) = c • b i := fun i => by
    rw [splitCartanBasis_apply]
    exact hX.2 ((i : ℤ) - k) (abs_le.mpr ⟨by omega, by omega⟩)
  let c : Fin (2 * k + 1) → K := fun i => (heig i).choose
  have hmat : LinearMap.toMatrix b b (adV Q X) = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, (heig j).choose_spec, map_smul, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [c]
    · simp [hij, Ne.symm hij]
  rw [← LinearMap.charpoly_toMatrix (adV Q X) b, hmat, Matrix.charpoly_diagonal]
  exact Finset.univ.prod_induction _ (fun p : K[X] => p.Splits) (fun _ _ ha hb => ha.mul hb)
    Polynomial.Splits.one fun i _ => Polynomial.Splits.X_sub_C (c i)

/-- **Charpoly non-splitting implies non-conjugacy into `splitCartanGSpin`:**
if `(adV Q Y).charpoly` does not split over `K`, then no `GSpin(Q)`-conjugate of `Y` lies in
`splitCartanGSpin Q w k`. -/
theorem not_mem_splitCartanGSpin_conj_of_not_splits_charpoly {Q : QuadraticForm K U}
    {w : ℤ → U} {ν : K} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k)
    (hdim : finrank K U = 2 * k + 1) {Y : CliffordAlgebra Q} (hY : Y ∈ gspin Q)
    (hns : ¬ (adV Q Y).charpoly.Splits) :
    ∀ g ∈ GSpin Q, (g : CliffordAlgebra Q) * Y * (↑g⁻¹ : CliffordAlgebra Q) ∉
      splitCartanGSpin Q w k := by
  intro g hg hmem
  apply hns
  have hsp := splits_charpoly_adV_of_mem_splitCartanGSpin hν hw hdim hmem
  let e : U ≃ₗ[K] U := specP Q ⟨g, hg⟩
  have hconj : adV Q ((g : CliffordAlgebra Q) * Y * (↑g⁻¹ : CliffordAlgebra Q)) =
      e.conj (adV Q Y) := by
    ext v
    change adV Q (((⟨g, hg⟩ : GSpin Q) : (CliffordAlgebra Q)ˣ) * Y *
        ((((⟨g, hg⟩ : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
          CliffordAlgebra Q)) v = e (adV Q Y (e.symm v))
    rw [adV_conj ⟨g, hg⟩ hY]
    have hsymm : e.symm v = specP Q (⟨g, hg⟩ : GSpin Q)⁻¹ v := by
      apply e.injective
      change e (e.symm v) = (specP Q ⟨g, hg⟩) (specP Q (⟨g, hg⟩ : GSpin Q)⁻¹ v)
      rw [e.apply_symm_apply]
      have h1 : (specP Q ⟨g, hg⟩ * specP Q (⟨g, hg⟩ : GSpin Q)⁻¹) v = v := by
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      exact h1.symm
    rw [hsymm]
  rw [hconj, LinearEquiv.charpoly_conj] at hsp
  exact hsp

/-- **Charpoly non-splitting implies non-conjugacy into `splitCartanSo`:**
for `Y ∈ soSub Q`, if `(adV Q Y).charpoly` does not split over `K`, then no `GSpin(Q)`-conjugate
of `Y` lies in `splitCartanSo Q w k`. -/
theorem not_mem_splitCartanSo_conj_of_not_splits_charpoly {Q : QuadraticForm K U}
    {w : ℤ → U} {ν : K} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k)
    (hdim : finrank K U = 2 * k + 1) {Y : CliffordAlgebra Q} (hY : Y ∈ soSub Q)
    (hns : ¬ (adV Q Y).charpoly.Splits) :
    ∀ g ∈ GSpin Q, (g : CliffordAlgebra Q) * Y * (↑g⁻¹ : CliffordAlgebra Q) ∉
      splitCartanSo Q w k :=
  fun g hg hmem =>
    not_mem_splitCartanGSpin_conj_of_not_splits_charpoly hν hw hdim hY.1 hns g hg
      ⟨hmem.1.1, hmem.2⟩

/-- **A quasi-split odd-dimensional quadratic space has a full split family:**
if `Q` is nondegenerate, `Odd (finrank K U)`, and `IsQuasiSplitQF Q`, then there is a split family
`w_{-k..k}` with `ν ≠ 0` and `finrank K U = 2k + 1` (i.e., `Q` is split). -/
theorem exists_isSplitFamily_of_odd_of_quasiSplit {Q : QuadraticForm K U} (hQ : IsNondeg Q)
    (hodd : Odd (finrank K U)) (hqs : IsQuasiSplitQF Q) :
    ∃ (w : ℤ → U) (ν : K) (k : ℕ), ν ≠ 0 ∧ IsSplitFamily Q w ν k ∧ finrank K U = 2 * k + 1 := by
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨w, ν, k, hν, hw, hle⟩ := exists_isSplitFamily_of_quasiSplit hQ hqs (by omega)
  have hge : 2 * k + 1 ≤ finrank K U := by
    have hli := linearIndependent_isSplitFamily hw hν
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  exact ⟨w, ν, k, hν, hw, by omega⟩

omit [FiniteDimensional K U] in
/-- In dimension `1` (`k = 0`), every element of `gspin Q` acts trivially on `U`, so
`splitCartanGSpin Q w 0 = gspin Q`. -/
theorem splitCartanGSpin_zero_eq_gspin {Q : QuadraticForm K U} {w : ℤ → U} {ν : K}
    (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν 0) (hdim : finrank K U = 1) :
    splitCartanGSpin Q w 0 = (gspin Q : Set (CliffordAlgebra Q)) := by
  ext X
  constructor
  · exact fun h => h.1
  · intro hX
    refine ⟨hX, fun j hj => ?_⟩
    have hj0 : j = 0 := by rw [abs_le] at hj; omega
    subst hj0
    let b := splitCartanBasis hν hw (by simpa using hdim)
    have hb0 : b 0 = w 0 := by simp [b]
    have hspan : ∃ c : K, adV Q X (w 0) = c • w 0 := by
      refine ⟨b.repr (adV Q X (w 0)) 0, ?_⟩
      have := b.sum_repr (adV Q X (w 0))
      rw [Fin.sum_univ_one, hb0] at this
      exact this.symm
    exact hspan

end SplitCartan

end GSpinGGP
