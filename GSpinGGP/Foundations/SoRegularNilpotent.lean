/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SoCentralizerRank
import Mathlib.Algebra.Lie.Matrix
import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Sl2.Principal
import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Dominant
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Regular nilpotent partition in `so(V)` over an algebraically closed field

Proves `GSpinGGP.jantzen_regularNil_partition` (Jantzen, *Nilpotent orbits in representation
theory*, Progr. Math. 228, Birkhäuser 2004, §6.3, p. 64; §7.7, p. 78) from Tau Ceti's
Jacobson–Morozov theorem, conjugacy of `sl₂` triples to dominant neutral elements, and the
characterization of regular nilpotent elements via the principal neutral element `2ρ^∨`.

Over an algebraically closed field of characteristic `0`, any nondegenerate symmetric form of rank
`n = 2m + 1 + r` (`m ≥ 1`, `r ∈ {0, 1}`) is equivalent to
`fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)`. The standard irreducible
`sl₂`-module `V(2m)` padded by the `r`-dimensional trivial module supplies an explicit regular
`sl₂` triple `(h₀, e₀, f₀)` (regularity of `e₀` follows from `finrank_soCent_le_of_chain` and
`jantzen_finrank_soCentMat_ge`). Any minimal-centralizer nilpotent `X` conjugates under `Int(L)`
(hence by a matrix unit) to an `sl₂` triple with the same neutral element `h₀`, whose weights lie
in `[-2m, 2m]` with `-2m` attained, giving `X^(2m) ≠ 0` and `X^(2m + 1) = 0`.
-/

noncomputable section

open Module Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section InnerAutAndSl2

/-- Every inner automorphism `g ∈ intLieAlgebra K L` of a Killing Lie subalgebra `L` of
`Matrix ι ι K` (over a field of characteristic `0`) acts on `L` by conjugation by a unit matrix. -/
theorem exists_unit_conj_of_mem_intLieAlgebra {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] {L : LieSubalgebra K (Matrix ι ι K)}
    [LieAlgebra.IsKilling K L] [LieAlgebra ℚ L]
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ TauCeti.intLieAlgebra K L) :
    ∃ u : (Matrix ι ι K)ˣ, ∀ y : L,
      ((g • y : L) : Matrix ι ι K) =
        (u : Matrix ι ι K) * (y : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    -- Generator `exp (ad x)`: use Jacobson–Morozov to see `x` is matrix-nilpotent, then transport
    -- `expAd` along `L.incl` to conjugation by `nilpotentExpUnit`.
    obtain ⟨x, hx, rfl⟩ := hg
    by_cases hx0 : x = 0
    · refine ⟨1, fun y => ?_⟩
      subst hx0
      have h0 : TauCeti.expAd (0 : L) hx.exists_pow_apply_eq_zero y = y :=
        TauCeti.expAd_apply_of_lie_eq_zero hx.exists_pow_apply_eq_zero (zero_lie y)
      simpa using congrArg Subtype.val h0
    · obtain ⟨h, f, t⟩ := TauCeti.exists_isSl2Triple_of_isNilpotent_ad hx hx0
      have hnilEnd : IsNilpotent (LieModule.toEnd K L (ι → K) x) :=
        t.isNilpotent_toEnd_e (M := ι → K)
      have hxmat : IsNilpotent (x : Matrix ι ι K) := by
        have heq : LieModule.toEnd K L (ι → K) x = Matrix.toLinAlgEquiv' (x : Matrix ι ι K) := by
          ext v; rfl
        rw [heq] at hnilEnd
        simpa using hnilEnd.map (Matrix.toLinAlgEquiv' (R := K) (n := ι)).symm.toRingHom
      let u : (Matrix ι ι K)ˣ := TauCeti.nilpotentExpUnit hxmat
      refine ⟨u, fun y => ?_⟩
      change (TauCeti.expAd x hx.exists_pow_apply_eq_zero y : Matrix ι ι K) = _
      have hmap := LieHom.map_expAd L.incl hx.exists_pow_apply_eq_zero
        (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hxmat).exists_pow_apply_eq_zero y
      simpa [u, TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := K) hxmat] using hmap
  | one => exact ⟨1, fun y => by simp⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := ih₁
    obtain ⟨u₂, hu₂⟩ := ih₂
    refine ⟨u₁ * u₂, fun y => ?_⟩
    rw [mul_smul, hu₁, hu₂]
    simp [mul_assoc]
  | inv g _ ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u⁻¹, fun y => ?_⟩
    have h := hu (g⁻¹ • y)
    rw [smul_inv_smul] at h
    calc ((g⁻¹ • y : L) : Matrix ι ι K)
        = (↑u⁻¹ : Matrix ι ι K) * ((u : Matrix ι ι K) * ((g⁻¹ • y : L) : Matrix ι ι K) *
            (↑u⁻¹ : Matrix ι ι K)) * (u : Matrix ι ι K) := by simp [mul_assoc]
      _ = (↑u⁻¹ : Matrix ι ι K) * (y : Matrix ι ι K) * (↑(u⁻¹)⁻¹ : Matrix ι ι K) := by
          rw [← h, inv_inv]

/-- Given a regular `sl₂` triple `(h₀, e₀, f₀)` in a Killing Lie algebra
`L = skewAdjointMatricesLieSubalgebra J` over an algebraically closed field of characteristic `0`,
any nilpotent `X ∈ L` with minimal centralizer dimension among nilpotents in `L` is
matrix-conjugate to the nilpositive element `e` of an `sl₂` triple `(h₀, e, f)`. -/
theorem exists_unit_conj_isSl2Triple_of_regular_triple {K ι : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [Fintype ι] [DecidableEq ι] {J : Matrix ι ι K}
    [LieAlgebra.IsKilling K (skewAdjointMatricesLieSubalgebra J)]
    {h₀ e₀ f₀ : skewAdjointMatricesLieSubalgebra J} (t₀ : IsSl2Triple h₀ e₀ f₀)
    (he₀reg : LieAlgebra.IsCentralizerRegular K e₀)
    (X : skewAdjointMatricesLieSubalgebra J) (hnil : IsNilpotent (X : Matrix ι ι K))
    (hreg : ∀ Y ∈ skewAdjointMatricesSubmodule J, IsNilpotent Y →
      finrank K (soCentMat J (X : Matrix ι ι K)) ≤ finrank K (soCentMat J Y)) :
    ∃ (u : (Matrix ι ι K)ˣ) (e f : skewAdjointMatricesLieSubalgebra J),
      (e : Matrix ι ι K) = (u : Matrix ι ι K) * (X : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K) ∧
      IsSl2Triple h₀ e f := by
  let L := skewAdjointMatricesLieSubalgebra J
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  obtain ⟨H, _, ⟨b⟩⟩ := TauCeti.exists_isCartanSubalgebra_base K L
  -- Step 1: `e₀` is matrix-nilpotent, so minimality of `X` implies `X` is regular and nonzero.
  have he₀nil : IsNilpotent (e₀ : Matrix ι ι K) := by
    have hnilEnd : IsNilpotent (LieModule.toEnd K L (ι → K) e₀) :=
      t₀.isNilpotent_toEnd_e (M := ι → K)
    have heq : LieModule.toEnd K L (ι → K) e₀ = Matrix.toLinAlgEquiv' (e₀ : Matrix ι ι K) := by
      ext v; rfl
    rw [heq] at hnilEnd
    simpa using hnilEnd.map (Matrix.toLinAlgEquiv' (R := K) (n := ι)).symm.toRingHom
  have hXreg : LieAlgebra.IsCentralizerRegular K X := by
    rw [LieAlgebra.isCentralizerRegular_iff_finrank_ker_ad_eq_rank]
    have hle : finrank K (LinearMap.ker (LieAlgebra.ad K L X)) ≤ LieAlgebra.rank K L := by
      rw [← (soCentMatEquivKerAd J X).finrank_eq,
        ← (LieAlgebra.isCentralizerRegular_iff_finrank_ker_ad_eq_rank).mp he₀reg,
        ← (soCentMatEquivKerAd J e₀).finrank_eq]
      exact hreg e₀.val e₀.property he₀nil
    exact le_antisymm hle (LieAlgebra.rank_le_finrank_ker_ad K X)
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, LieAlgebra.isCentralizerRegular_zero_iff] at hXreg
    have : Subsingleton L := (LieAlgebra.IsKilling.isLieAbelian_iff_subsingleton K L).mp hXreg
    exact t₀.h_ne_zero (Subsingleton.elim h₀ 0)
  -- Step 2: Matrix nilpotence of `X` implies `ad X` is nilpotent on `L`.
  have hAdNil : IsNilpotent (LieAlgebra.ad K L X) := by
    obtain ⟨m, hm⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hnil
    refine ⟨m, LinearMap.ext fun y => Subtype.ext ?_⟩
    have hpow : ∀ r : ℕ, ((LieAlgebra.ad K L X ^ r) y : Matrix ι ι K) =
        (LieAlgebra.ad K (Matrix ι ι K) (X : Matrix ι ι K) ^ r) (y : Matrix ι ι K) := fun r => by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change ((⁅X, (LieAlgebra.ad K L X ^ r) y⁆ : L) : Matrix ι ι K) = _
        rw [LieSubalgebra.coe_bracket, ih]; rfl
    rw [hpow m, hm]; rfl
  -- Step 3: Conjugate both `X` and `t₀` to dominant neutral elements; regularity forces both
  -- to equal `2ρ^∨`, so `g₂⁻¹ * g₁ ∈ Int(L)` carries `X` to an `sl₂` triple with neutral `h₀`.
  obtain ⟨g₁, hg₁, h₁, hh₁, f₁, t₁⟩ :=
    TauCeti.exists_mem_intLieAlgebra_isSl2Triple_smul_of_isNilpotent_ad b hAdNil hX0
  have h1_eq : h₁ = TauCeti.twoWeylVector (LieAlgebra.IsKilling.rootSystem H).flip b.flip :=
    (t₁.isCentralizerRegular_e_iff ((b.mem_dominantNeutralElements_iff h₁).mp hh₁).2).mp
      (((TauCeti.intLieAlgebraLieEquiv ⟨g₁, hg₁⟩).isCentralizerRegular_apply_iff (x := X)).mpr
        hXreg)
  obtain ⟨g₂, hg₂, h₂, hh₂, hg₂h, t₂⟩ :=
    t₀.exists_mem_intLieAlgebra_smul_mem_dominantNeutralElements_of_isAlgClosed b
  have h2_eq : h₂ = TauCeti.twoWeylVector (LieAlgebra.IsKilling.rootSystem H).flip b.flip :=
    (t₂.isCentralizerRegular_e_iff ((b.mem_dominantNeutralElements_iff h₂).mp hh₂).2).mp
      (((TauCeti.intLieAlgebraLieEquiv ⟨g₂, hg₂⟩).isCentralizerRegular_apply_iff (x := e₀)).mpr
        he₀reg)
  have hg : g₂⁻¹ * g₁ ∈ TauCeti.intLieAlgebra K L := mul_mem (inv_mem hg₂) hg₁
  have t' : IsSl2Triple h₀ ((g₂⁻¹ * g₁) • X) (g₂⁻¹ • f₁) := by
    have hconj := t₁.smul_of_mem_intLieAlgebra (inv_mem hg₂)
    have hneut : g₂⁻¹ • (h₁ : L) = h₀ := by rw [h1_eq, ← h2_eq, ← hg₂h, inv_smul_smul]
    rwa [hneut, ← mul_smul] at hconj
  obtain ⟨u, hu⟩ := exists_unit_conj_of_mem_intLieAlgebra hg
  exact ⟨u, (g₂⁻¹ * g₁) • X, g₂⁻¹ • f₁, hu X, t'⟩

/-- If a module is spanned by `h`-eigenvectors of integral weights bounded below by `-m`, and
some nonzero generator has weight `-m`, then `e ^ m ≠ 0` on that generator. -/
theorem pow_toEnd_e_ne_zero_of_min_weight {K L M η : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module.IsTorsionFree K M]
    [LieRingModule L M] [LieModule K L M] {h e f : L} (t : IsSl2Triple h e f)
    {v : η → M} (hspan : Submodule.span K (Set.range v) = ⊤)
    {wt : η → ℤ} (hwt : ∀ j, ⁅h, v j⁆ = (wt j : K) • v j)
    {m : ℕ} (hmin : ∀ j, -(m : ℤ) ≤ wt j) {j₀ : η} (hj₀ne : v j₀ ≠ 0) (hj₀ : wt j₀ = -(m : ℤ)) :
    (LieModule.toEnd K L M e ^ m) (v j₀) ≠ 0 := by
  have hfj₀ : ⁅f, v j₀⁆ = 0 := by
    have heig : ⁅h, ⁅f, v j₀⁆⁆ = (((-(m : ℤ) - 2 : ℤ) : K)) • ⁅f, v j₀⁆ := by
      calc ⁅h, ⁅f, v j₀⁆⁆ = ⁅⁅h, f⁆, v j₀⁆ + ⁅f, ⁅h, v j₀⁆⁆ :=
            eq_add_of_sub_eq (lie_lie h f (v j₀)).symm
        _ = ⁅-((2 : K) • f), v j₀⁆ + ⁅f, (wt j₀ : K) • v j₀⁆ := by
            rw [t.lie_lie_smul_f (R := K), hwt j₀]
        _ = (((-(m : ℤ) - 2 : ℤ) : K)) • ⁅f, v j₀⁆ := by
            rw [neg_lie, smul_lie, lie_smul, hj₀]; push_cast; module
    exact (LieModule.toEnd K L M h).eq_zero_of_apply_eq_smul_of_span_eq_top hspan hwt heig
      fun j _ => by have := hmin j; exact_mod_cast (by omega : wt j ≠ -(m : ℤ) - 2)
  have hP : t.symm.HasPrimitiveVectorWith (v j₀) (m : K) :=
    { ne_zero := hj₀ne
      lie_h := by rw [neg_lie, hwt j₀, hj₀, Int.cast_neg, neg_smul, neg_neg, Int.cast_natCast]
      lie_e := hfj₀ }
  exact hP.pow_toEnd_f_ne_zero_of_eq_nat rfl le_rfl

/-- If a module is spanned by `h`-eigenvectors of integral weights in `[-m, m]`, then
`e ^ (m + 1) = 0` on the module. -/
theorem pow_toEnd_e_eq_zero_of_weight_bound {K L M η : Type*} [CommRing K] [IsDomain K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    [Module.IsTorsionFree K M] [LieRingModule L M] [LieModule K L M] {h e f : L}
    (t : IsSl2Triple h e f)
    {v : η → M} (hspan : Submodule.span K (Set.range v) = ⊤)
    {wt : η → ℤ} (hwt : ∀ j, ⁅h, v j⁆ = (wt j : K) • v j)
    {m : ℕ} (hbdd : ∀ j, -(m : ℤ) ≤ wt j ∧ wt j ≤ (m : ℤ)) :
    LieModule.toEnd K L M e ^ (m + 1) = 0 := by
  refine LinearMap.ext_on_range hspan fun j => ?_
  rw [LinearMap.zero_apply]
  have heig : ⁅h, (LieModule.toEnd K L M e ^ (m + 1)) (v j)⁆ =
      (((wt j + 2 * ((m + 1 : ℕ) : ℤ) : ℤ) : K)) •
        (LieModule.toEnd K L M e ^ (m + 1)) (v j) := by
    rw [t.lie_h_pow_toEnd_e (hwt j) (m + 1)]
    congr 1; push_cast; ring
  exact (LieModule.toEnd K L M h).eq_zero_of_apply_eq_smul_of_span_eq_top hspan hwt heig
    fun j' _ => by
      have h1 := (hbdd j).1; have h2 := (hbdd j').2
      exact_mod_cast (by omega : wt j' ≠ wt j + 2 * ((m + 1 : ℕ) : ℤ))

end InnerAutAndSl2

section StandardIrredSl2

/-- Alternating-sign antidiagonal symmetric involution of size `2m + 1`. -/
def antidiagSign (K : Type*) [Ring K] (m : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
  fun i j => if i.val + j.val = 2 * m then (-1 : K) ^ i.val else 0

private theorem neg_one_pow_eq_of_even_add {K : Type*} [Ring K] {a b : ℕ} (h : Even (a + b)) :
    (-1 : K) ^ a = (-1 : K) ^ b := by
  rcases h with ⟨t, ht⟩
  have h1 : (-1 : K) ^ (a + b) = 1 := by rw [ht, ← two_mul, pow_mul]; norm_num
  calc (-1 : K) ^ a = (-1 : K) ^ a * ((-1 : K) ^ b * (-1 : K) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : K) ^ (a + b) * (-1 : K) ^ b := by rw [← mul_assoc, pow_add]
    _ = (-1 : K) ^ b := by rw [h1, one_mul]

private theorem neg_one_pow_add_eq_zero_of_odd_add {K : Type*} [Ring K] {a b : ℕ}
    (h : Odd (a + b)) : (-1 : K) ^ a + (-1 : K) ^ b = 0 := by
  rcases h with ⟨t, ht⟩
  have h1 : (-1 : K) ^ a = -((-1 : K) ^ (a + 1)) := by rw [pow_succ, mul_neg_one, neg_neg]
  rw [h1, neg_one_pow_eq_of_even_add (a := a + 1) (b := b) ⟨t + 1, by omega⟩, neg_add_cancel]

theorem isSymm_antidiagSign (K : Type*) [Ring K] (m : ℕ) : (antidiagSign K m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, antidiagSign]
  by_cases h : i.val + j.val = 2 * m
  · have h' : j.val + i.val = 2 * m := by omega
    simp only [h, h', ↓reduceIte]; exact neg_one_pow_eq_of_even_add ⟨m, by omega⟩
  · have h' : j.val + i.val ≠ 2 * m := by omega
    simp [h, h']

theorem antidiagSign_mul_self (K : Type*) [Ring K] (m : ℕ) :
    antidiagSign K m * antidiagSign K m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.rev]
  · simp only [antidiagSign, Fin.val_rev]
    have h1 : i.val + (2 * m + 1 - (i.val + 1)) = 2 * m := by omega
    simp only [h1, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have h2 : 2 * m + 1 - (i.val + 1) + i.val = 2 * m := by omega
      simp only [h2, ↓reduceIte, ← pow_add]
      rw [show i.val + (2 * m + 1 - (i.val + 1)) = 2 * m by omega, pow_mul]; norm_num
    · rw [ite_eq_right (by omega), mul_zero, ite_eq_right hij]
  · intro k _ hk
    have hne : i.val + k.val ≠ 2 * m := fun h => hk (Fin.ext (by simp [Fin.val_rev]; omega))
    simp [antidiagSign, hne]
  · simp

/-- Diagonal Cartan matrix `diag(2m, 2m - 2, …, -2m)` of the `(2m + 1)`-dimensional `sl₂` module. -/
def irredSl2H (K : Type*) [Ring K] (m : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
  Matrix.diagonal fun i => ((2 * ((m : ℤ) - i.val) : ℤ) : K)

/-- Superdiagonal raising matrix of the `(2m + 1)`-dimensional `sl₂` module. -/
def irredSl2E (K : Type*) [Ring K] (m : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- Subdiagonal lowering matrix of the `(2m + 1)`-dimensional `sl₂` module. -/
def irredSl2F (K : Type*) [Ring K] (m : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
  fun i j => if j.val + 1 = i.val then ((i.val * (2 * m + 1 - i.val) : ℕ) : K) else 0

private theorem mem_skewAdjoint_antidiagSign_iff {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K) :
    M ∈ skewAdjointMatricesSubmodule (antidiagSign K m) ↔
      ∀ i j : Fin (2 * m + 1),
        M j.rev i * (-1 : K) ^ j.val + (-1 : K) ^ i.val * M i.rev j = 0 := by
  rw [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    Matrix.mul_neg, eq_neg_iff_add_eq_zero, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hL : ∑ k : Fin (2 * m + 1), M k i * antidiagSign K m k j =
      M j.rev i * (-1 : K) ^ j.val := by
    rw [Finset.sum_eq_single j.rev]
    · simp only [antidiagSign]
      rw [ite_eq_left (by rw [Fin.val_rev]; omega)]
      rw [neg_one_pow_eq_of_even_add (a := j.rev.val) (b := j.val)
        ⟨m, by rw [Fin.val_rev]; omega⟩]
    · intro k _ hk
      have hne : k.val + j.val ≠ 2 * m := fun h => hk (Fin.ext (by simp [Fin.val_rev]; omega))
      simp [antidiagSign, hne]
    · simp
  have hR : ∑ k : Fin (2 * m + 1), antidiagSign K m i k * M k j =
      (-1 : K) ^ i.val * M i.rev j := by
    rw [Finset.sum_eq_single i.rev]
    · simp only [antidiagSign]
      rw [ite_eq_left (by rw [Fin.val_rev]; omega)]
    · intro k _ hk
      have hne : i.val + k.val ≠ 2 * m := fun h => hk (Fin.ext (by simp [Fin.val_rev]; omega))
      simp [antidiagSign, hne]
    · simp
  rw [hL, hR]

theorem irredSl2H_mem (K : Type*) [CommRing K] (m : ℕ) :
    irredSl2H K m ∈ skewAdjointMatricesSubmodule (antidiagSign K m) := by
  rw [mem_skewAdjoint_antidiagSign_iff]
  intro i j
  by_cases hij : i.rev = j
  · have hji : j.rev = i := by rw [← hij, Fin.rev_rev]
    simp only [irredSl2H, hij, hji, Matrix.diagonal_apply_eq]
    have hsum : i.val + j.val = 2 * m := by
      have := congrArg Fin.val hij; simp [Fin.val_rev] at this; omega
    rw [neg_one_pow_eq_of_even_add (a := i.val) (b := j.val) ⟨m, by omega⟩]
    have hcast : ((i.val : K) + (j.val : K)) = ((2 * m : ℕ) : K) := by rw [← Nat.cast_add, hsum]
    push_cast at hcast ⊢; linear_combination -2 * ((-1 : K) ^ j.val) * hcast
  · have hji : j.rev ≠ i := fun h => hij (by rw [← h, Fin.rev_rev])
    simp [irredSl2H, hij, hji]

theorem irredSl2E_mem (K : Type*) [CommRing K] (m : ℕ) :
    irredSl2E K m ∈ skewAdjointMatricesSubmodule (antidiagSign K m) := by
  rw [mem_skewAdjoint_antidiagSign_iff]
  intro i j
  by_cases h : i.val + j.val = 2 * m + 1
  · have h1 : j.rev.val + 1 = i.val := by rw [Fin.val_rev]; omega
    have h2 : i.rev.val + 1 = j.val := by rw [Fin.val_rev]; omega
    simp only [irredSl2E, h1, h2, ↓reduceIte, one_mul, mul_one]
    rw [add_comm]; exact neg_one_pow_add_eq_zero_of_odd_add ⟨m, h⟩
  · have h1 : j.rev.val + 1 ≠ i.val := by rw [Fin.val_rev]; omega
    have h2 : i.rev.val + 1 ≠ j.val := by rw [Fin.val_rev]; omega
    simp only [irredSl2E, h1, h2, ↓reduceIte, zero_mul, mul_zero, add_zero]

theorem irredSl2F_mem (K : Type*) [CommRing K] (m : ℕ) :
    irredSl2F K m ∈ skewAdjointMatricesSubmodule (antidiagSign K m) := by
  rw [mem_skewAdjoint_antidiagSign_iff]
  intro i j
  by_cases h : i.val + j.val + 1 = 2 * m
  · have h1 : i.val + 1 = j.rev.val := by rw [Fin.val_rev]; omega
    have h2 : j.val + 1 = i.rev.val := by rw [Fin.val_rev]; omega
    simp only [irredSl2F, h1, h2, ↓reduceIte]
    have hc : j.rev.val * (2 * m + 1 - j.rev.val) = i.rev.val * (2 * m + 1 - i.rev.val) := by
      have a1 : j.rev.val = i.val + 1 := h1.symm
      have a2 : i.rev.val = j.val + 1 := h2.symm
      have a3 : 2 * m + 1 - (i.val + 1) = j.val + 1 := by omega
      have a4 : 2 * m + 1 - (j.val + 1) = i.val + 1 := by omega
      rw [a1, a2, a3, a4, mul_comm]
    rw [hc, mul_comm ((-1 : K) ^ i.val), ← mul_add,
      add_comm ((-1 : K) ^ j.val), neg_one_pow_add_eq_zero_of_odd_add ⟨m - 1, by omega⟩, mul_zero]
  · have h1 : i.val + 1 ≠ j.rev.val := by rw [Fin.val_rev]; omega
    have h2 : j.val + 1 ≠ i.rev.val := by rw [Fin.val_rev]; omega
    simp only [irredSl2F, h1, h2, ↓reduceIte, zero_mul, mul_zero, add_zero]

theorem irredSl2_brackets {K : Type*} [CommRing K] (m : ℕ) :
    irredSl2H K m * irredSl2E K m - irredSl2E K m * irredSl2H K m = (2 : K) • irredSl2E K m ∧
    irredSl2H K m * irredSl2F K m - irredSl2F K m * irredSl2H K m = -((2 : K) • irredSl2F K m) ∧
    irredSl2E K m * irredSl2F K m - irredSl2F K m * irredSl2E K m = irredSl2H K m := by
  refine ⟨?_, ?_, ?_⟩
  · -- `[H, E] = 2 E`
    ext i j
    simp only [Matrix.sub_apply, irredSl2H, Matrix.diagonal_mul, Matrix.mul_diagonal, irredSl2E,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · have : (j.val : K) = (i.val : K) + 1 := by rw [← h, Nat.cast_add, Nat.cast_one]
      push_cast; rw [this]; ring
    · ring
  · -- `[H, F] = -2 F`
    ext i j
    simp only [Matrix.sub_apply, irredSl2H, Matrix.diagonal_mul, Matrix.mul_diagonal, irredSl2F,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · have : (i.val : K) = (j.val : K) + 1 := by rw [← h, Nat.cast_add, Nat.cast_one]
      push_cast; rw [this]; ring
    · ring
  · -- `[E, F] = H`
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, irredSl2E, irredSl2F, irredSl2H,
      Matrix.diagonal_apply]
    have hEF : ∑ k : Fin (2 * m + 1),
        (if i.val + 1 = k.val then (1 : K) else 0) *
        (if j.val + 1 = k.val then ((k.val * (2 * m + 1 - k.val) : ℕ) : K) else 0) =
        if i = j then (((i.val + 1) * (2 * m - i.val) : ℕ) : K) else 0 := by
      by_cases hi : i.val + 1 < 2 * m + 1
      · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · by_cases hij : i = j
          · subst hij; simp [Nat.add_sub_add_right]
          · have hne : j.val + 1 ≠ i.val + 1 := fun h => hij (Fin.ext (by omega))
            simp only [↓reduceIte, hne, hij, mul_zero]
        · intro k _ hk; have hne : i.val + 1 ≠ k.val := fun h => hk (Fin.ext h.symm); simp [hne]
        · simp
      · rw [Finset.sum_eq_zero]
        · by_cases hij : i = j
          · subst hij; rw [ite_eq_left rfl, show 2 * m - i.val = 0 by omega]; simp
          · simp [hij]
        · intro k _; have hne : i.val + 1 ≠ k.val := by omega
          simp [hne]
    have hFE : ∑ k : Fin (2 * m + 1),
        (if k.val + 1 = i.val then ((i.val * (2 * m + 1 - i.val) : ℕ) : K) else 0) *
        (if k.val + 1 = j.val then (1 : K) else 0) =
        if i = j then ((i.val * (2 * m + 1 - i.val) : ℕ) : K) else 0 := by
      by_cases hi : 0 < i.val
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have h1 : i.val - 1 + 1 = i.val := by omega
          by_cases hij : i = j
          · subst hij; simp [h1]
          · have hne : i.val - 1 + 1 ≠ j.val := fun h => hij (Fin.ext (by omega))
            rw [ite_eq_left h1, ite_eq_right hne, ite_eq_right hij, mul_zero]
        · intro k _ hk
          have hne : k.val + 1 ≠ i.val := fun h => hk (Fin.ext (by dsimp only; omega))
          simp [hne]
        · simp
      · rw [Finset.sum_eq_zero]
        · by_cases hij : i = j
          · subst hij; rw [ite_eq_left rfl, show i.val = 0 by omega]; simp
          · simp [hij]
        · intro k _; have hne : k.val + 1 ≠ i.val := by omega
          simp [hne]
    rw [hEF, hFE]
    split_ifs with hij
    · have hle1 : i.val ≤ 2 * m := by omega
      have hle2 : i.val ≤ 2 * m + 1 := by omega
      push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; ring
    · ring

end StandardIrredSl2

section RegularNilPartition

/-- The centralizer of `fromBlocks (irredSl2E K m) 0 0 0` in
`so(fromBlocks (antidiagSign K m) 0 0 1)` on `Fin (2m + 1) ⊕ Fin r` (`r ≤ 1`) has dimension at
most `m + r`, by `finrank_soCent_le_of_chain`. -/
private theorem finrank_soCentMat_blockE_le {K : Type*} [Field K] [Invertible (2 : K)]
    {m r : ℕ} (hr : r ≤ 1) :
    let J := Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)
    let E := Matrix.fromBlocks (irredSl2E K m) 0 0 (0 : Matrix (Fin r) (Fin r) K)
    finrank K (soCentMat J E) ≤ m + r := by
  intro J E
  have hJsymm : J.IsSymm := by
    simp [J, Matrix.IsSymm, Matrix.fromBlocks_transpose, (isSymm_antidiagSign K m).eq]
  have hJmul : J * J = 1 := by
    simp [J, Matrix.fromBlocks_multiply, antidiagSign_mul_self, Matrix.fromBlocks_one]
  -- Step 1: Identify `bform Q` with `J.toBilin'` and check nondegeneracy and `N`-skew-adjointness.
  let Q : QuadraticForm K (Fin (2 * m + 1) ⊕ Fin r → K) := J.toBilin'.toQuadraticMap
  have hbQ : bform Q = J.toBilin' :=
    QuadraticMap.associated_left_inverse K (Matrix.isSymm_toBilin'_iff_isSymm.mpr hJsymm).eq
  have hQ : IsNondeg Q := by
    rw [IsNondeg, hbQ]
    exact Matrix.nondegenerate_toBilin'_iff.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mpr
        ((Matrix.isUnit_iff_isUnit_det J).mp ⟨⟨J, J, hJmul, hJmul⟩, rfl⟩).ne_zero)
  let N : Module.End K (Fin (2 * m + 1) ⊕ Fin r → K) := Matrix.mulVecLin E
  have hEmem : E ∈ skewAdjointMatricesSubmodule J := by
    rw [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
    have hE := (mem_skewAdjointMatricesSubmodule _ _).mp (irredSl2E_mem K m)
    rw [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hE
    simp [J, E, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, hE]
  have hN : ∀ u w, bform Q (N u) w = -bform Q u (N w) := by
    have hG : (bform Q).toMatrix (Pi.basisFun K _) = J := by
      ext a b; simp [hbQ, Matrix.toBilin'_apply']
    have hmem := (TauCeti.mem_skewAdjointMatricesLieSubalgebra_toMatrix_iff
      (Pi.basisFun K _) (bform Q) hG N).mp (by
        rwa [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin])
    exact fun u w => by simpa [skewAdjointLieSubalgebra] using hmem u w
  -- Step 2: Jordan chain `e_{2m} ↦ e_{2m - 1} ↦ … ↦ e_0` of length `2m + 1`.
  let v₀ : Fin (2 * m + 1) ⊕ Fin r → K := Pi.single (.inl ⟨2 * m, by omega⟩) 1
  have hpow : ∀ k : ℕ, (hk : k < 2 * m + 1) →
      (N ^ k) v₀ = Pi.single (.inl ⟨2 * m - k, by omega⟩) 1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
      ext (i | i)
      · simp only [N, E, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
          Matrix.fromBlocks_apply₁₁, irredSl2E, Pi.single_apply, Sum.inl.injEq, Fin.ext_iff]
        split_ifs with h1 h2 <;> first | rfl | omega
      · simp [N, E]
  have hli : LinearIndependent K fun i : Fin (2 * m + 1) => (N ^ (i : ℕ)) v₀ := by
    have heq : (fun i : Fin (2 * m + 1) => (N ^ (i : ℕ)) v₀) =
        (Pi.basisFun K (Fin (2 * m + 1) ⊕ Fin r)) ∘
          (fun i : Fin (2 * m + 1) => Sum.inl i.rev) := by
      funext i
      rw [Function.comp_apply, Pi.basisFun_apply, hpow i.val i.isLt]
      congr 2; ext; simp [Fin.val_rev]
    rw [heq]
    exact (Pi.basisFun K (Fin (2 * m + 1) ⊕ Fin r)).linearIndependent.comp _
      (fun a b h => Fin.rev_injective (Sum.inl.inj h))
  -- Step 3: Compute `U^⊥` (supported on `Sum.inr`, dimension `≤ r ≤ 1`) and apply the chain bound.
  let U := Submodule.span K (Set.range fun i : Fin (2 * m + 1) => (N ^ (i : ℕ)) v₀)
  have hU_mem : ∀ i : Fin (2 * m + 1), Pi.single (.inl i) (1 : K) ∈ U := fun i => by
    refine Submodule.subset_span ⟨i.rev, ?_⟩
    dsimp only; rw [hpow i.rev.val i.rev.isLt]; congr 2; ext; simp [Fin.val_rev]; omega
  have hU_ortho : ∀ w : Fin (2 * m + 1) ⊕ Fin r → K,
      w ∈ (bform Q).orthogonal U ↔ ∀ i : Fin (2 * m + 1), w (.inl i) = 0 := by
    intro w
    constructor
    · intro hw i
      have h0 := hw _ (hU_mem i.rev)
      rw [hbQ, Matrix.toBilin'_apply', single_one_dotProduct] at h0
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] at h0
      rw [Finset.sum_eq_single i] at h0
      · simp only [antidiagSign] at h0
        rw [ite_eq_left (by rw [Fin.val_rev]; omega)] at h0
        exact (mul_eq_zero.mp h0).resolve_left (isUnit_neg_one.pow _).ne_zero
      · intro k _ hk
        have hne : i.rev.val + k.val ≠ 2 * m := fun h =>
          hk (Fin.ext (by rw [Fin.val_rev] at h; omega))
        simp only [antidiagSign, hne, ↓reduceIte, zero_mul]
      · simp
    · intro hw u hu
      refine Submodule.span_induction (p := fun u _ => bform Q u w = 0) ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
        (fun c x _ hx => by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hu
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [hpow k.val k.isLt, hbQ, Matrix.toBilin'_apply', single_one_dotProduct]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, J, hw]
  have hsup : U ⊔ (bform Q).orthogonal U = ⊤ := by
    rw [eq_top_iff]; intro v _
    let vL : Fin (2 * m + 1) ⊕ Fin r → K := fun | .inl i => v (.inl i) | .inr _ => 0
    let vR : Fin (2 * m + 1) ⊕ Fin r → K := fun | .inl _ => 0 | .inr j => v (.inr j)
    have hvL : vL ∈ U := by
      have : vL = ∑ i : Fin (2 * m + 1), v (.inl i) • Pi.single (.inl i) (1 : K) := by
        ext (i | i) <;> simp [vL, Pi.single_apply]
      rw [this]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hU_mem i)
    have hvR : vR ∈ (bform Q).orthogonal U := (hU_ortho vR).mpr fun _ => rfl
    have hadd : v = vL + vR := by ext (i | i) <;> simp [vL, vR]
    rw [hadd]; exact Submodule.add_mem_sup hvL hvR
  have hperp : finrank K ((bform Q).orthogonal U) ≤ 1 := by
    let π : (bform Q).orthogonal U →ₗ[K] (Fin r → K) :=
      { toFun := fun w j => w.val (.inr j), map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro w hw
      apply Subtype.ext; ext (i | j)
      · exact (hU_ortho w.val).mp w.property i
      · exact congrFun hw j
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp [hr])
  have hle := finrank_soCent_le_of_chain hQ hN v₀ (2 * m + 1) hli hsup hperp
  have hmat := soCentMat_toMatrix (Pi.basisFun K (Fin (2 * m + 1) ⊕ Fin r)) Q N
  have hJeq : LinearMap.toMatrix₂ (Pi.basisFun K _) (Pi.basisFun K _) (bform Q) = J := by
    ext a b; simp [hbQ, Matrix.toBilin'_apply']
  have hEeq : LinearMap.toMatrix (Pi.basisFun K _) (Pi.basisFun K _) N = E := by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
  rw [hJeq, hEeq] at hmat
  rw [hmat, LinearEquiv.finrank_map_eq]
  simpa [Module.finrank_fintype_fun_eq_card, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show 2 * m + 1 + r - (m + 1) = m + r by omega] using hle

/-- The block form `fromBlocks (antidiagSign K m) 0 0 1` on `Fin (2m + 1) ⊕ Fin r` (`1 ≤ m`,
`r ≤ 1`) carries a regular `sl₂` triple whose neutral element is `diag(2m, 2m - 2, …, -2m, 0)`. -/
private theorem exists_regular_sl2Triple_block {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {m r : ℕ} (hm : 1 ≤ m) (hr : r ≤ 1) :
    let J := Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)
    let L := skewAdjointMatricesLieSubalgebra J
    ∃ (h₀ e₀ f₀ : L),
      (h₀ : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K) =
        Matrix.diagonal (fun j => match j with
          | .inl i => ((2 * ((m : ℤ) - i.val) : ℤ) : K)
          | .inr _ => 0) ∧
      IsSl2Triple h₀ e₀ f₀ ∧ LieAlgebra.IsCentralizerRegular K e₀ := by
  intro J L
  have hJsymm : J.IsSymm := by
    simp [J, Matrix.IsSymm, Matrix.fromBlocks_transpose, (isSymm_antidiagSign K m).eq]
  have hJmul : J * J = 1 := by
    simp [J, Matrix.fromBlocks_multiply, antidiagSign_mul_self, Matrix.fromBlocks_one]
  have hJunit : IsUnit J := ⟨⟨J, J, hJmul, hJmul⟩, rfl⟩
  have hmem_block : ∀ M ∈ skewAdjointMatricesSubmodule (antidiagSign K m),
      Matrix.fromBlocks M 0 0 (0 : Matrix (Fin r) (Fin r) K) ∈ skewAdjointMatricesSubmodule J := by
    intro M hM
    rw [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM ⊢
    simp [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, hM]
  let h₀ : L := ⟨Matrix.fromBlocks (irredSl2H K m) 0 0 0, hmem_block _ (irredSl2H_mem K m)⟩
  let e₀ : L := ⟨Matrix.fromBlocks (irredSl2E K m) 0 0 0, hmem_block _ (irredSl2E_mem K m)⟩
  let f₀ : L := ⟨Matrix.fromBlocks (irredSl2F K m) 0 0 0, hmem_block _ (irredSl2F_mem K m)⟩
  -- Step 1: Verify `(h₀, e₀, f₀)` is an `sl₂` triple.
  have ht₀ : IsSl2Triple h₀ e₀ f₀ := by
    have ⟨hb1, hb2, hb3⟩ := irredSl2_brackets (K := K) m
    refine
      { h_ne_zero := fun h0 => ?_
        lie_e_f := ?_
        lie_h_e_nsmul := ?_
        lie_h_f_nsmul := ?_ }
    · have := congrFun (congrFun (congrArg Subtype.val h0) (.inl ⟨0, by omega⟩))
        (.inl ⟨0, by omega⟩)
      simp only [h₀, Matrix.fromBlocks_apply₁₁, irredSl2H, Matrix.diagonal_apply_eq,
        ZeroMemClass.coe_zero, Matrix.zero_apply, Nat.cast_zero, sub_zero,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
      have : (2 * m : ℕ) = 0 := by exact_mod_cast this
      omega
    · apply Subtype.ext
      change Matrix.fromBlocks (irredSl2E K m) 0 0 0 * Matrix.fromBlocks (irredSl2F K m) 0 0 0 -
        Matrix.fromBlocks (irredSl2F K m) 0 0 0 * Matrix.fromBlocks (irredSl2E K m) 0 0 0 =
        Matrix.fromBlocks (irredSl2H K m) 0 0 0
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp [← sub_eq_add_neg, hb3]
    · apply Subtype.ext
      change Matrix.fromBlocks (irredSl2H K m) 0 0 0 * Matrix.fromBlocks (irredSl2E K m) 0 0 0 -
        Matrix.fromBlocks (irredSl2E K m) 0 0 0 * Matrix.fromBlocks (irredSl2H K m) 0 0 0 =
        (2 : ℕ) • Matrix.fromBlocks (irredSl2E K m) 0 0 0
      rw [← Nat.cast_smul_eq_nsmul K, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
      simp [← sub_eq_add_neg, hb1]
    · apply Subtype.ext
      change Matrix.fromBlocks (irredSl2H K m) 0 0 0 * Matrix.fromBlocks (irredSl2F K m) 0 0 0 -
        Matrix.fromBlocks (irredSl2F K m) 0 0 0 * Matrix.fromBlocks (irredSl2H K m) 0 0 0 =
        -((2 : ℕ) • Matrix.fromBlocks (irredSl2F K m) 0 0 0)
      rw [← Nat.cast_smul_eq_nsmul K, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_neg]
      simp [← sub_eq_add_neg, hb2]
  -- Step 2: Regularity of `e₀`: `dim ker (ad e₀) ≤ m + r ≤ dim ker (ad Y)`.
  have he₀reg : LieAlgebra.IsCentralizerRegular K e₀ := by
    rw [LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le]
    intro Y
    rw [← (soCentMatEquivKerAd J e₀).finrank_eq, ← (soCentMatEquivKerAd J Y).finrank_eq]
    have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero (α := K))
    have hle : finrank K (soCentMat J e₀.val) ≤ m + r := finrank_soCentMat_blockE_le hr
    have hdetJ : J.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hJunit).ne_zero
    let eFin : Fin (2 * m + 1) ⊕ Fin r ≃ Fin (2 * m + 1 + r) := finSumFinEquiv
    let J' : Matrix (Fin (2 * m + 1 + r)) (Fin (2 * m + 1 + r)) K := J.reindex eFin eFin
    have hJ'symm : J'.IsSymm := by
      ext a b; simpa [J', Matrix.reindex_apply] using congrFun (congrFun hJsymm.eq (eFin.symm a))
        (eFin.symm b)
    have hJ'det : J'.det ≠ 0 := by simpa [J', Matrix.det_reindex_self] using hdetJ
    obtain ⟨ψ, hψ⟩ := exists_algEquiv_skewAdjoint_of_isAlgClosed J hJsymm hdetJ J' hJ'symm hJ'det
      (by simp)
    have hge := jantzen_finrank_soCentMat_ge (by omega) J' hJ'symm hJ'det (ψ Y.val)
      ((hψ Y.val).mp Y.property)
    rw [← finrank_soCentMat_eq_of_algEquiv ψ hψ Y.val,
      show (2 * m + 1 + r) / 2 = m + r by omega] at hge
    exact hle.trans hge
  refine ⟨h₀, e₀, f₀, ?_, ht₀, he₀reg⟩
  ext (i | i) (j | j) <;> simp [h₀, irredSl2H, Matrix.diagonal_apply]

/-- Unified regular nilpotent power theorem for `J = fromBlocks (antidiagSign K m) 0 0 1` on
`Fin (2m + 1) ⊕ Fin r` (`1 ≤ m`, `r ≤ 1`): every nilpotent `X` of minimal centralizer dimension
satisfies `X^(2m) ≠ 0` and `X^(2m + 1) = 0`. -/
theorem block_regularNil_pow {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {m r : ℕ} (hm : 1 ≤ m) (hr : r ≤ 1)
    (X : skewAdjointMatricesLieSubalgebra
      (Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)))
    (hnil : IsNilpotent (X : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K))
    (hreg : ∀ Y ∈ skewAdjointMatricesSubmodule
        (Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)),
      IsNilpotent Y →
      finrank K (soCentMat
          (Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K))
          (X : Matrix _ _ K)) ≤
        finrank K (soCentMat
          (Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)) Y)) :
    (X : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K) ^ (2 * m) ≠ 0 ∧
      (X : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K) ^ (2 * m + 1) = 0 := by
  let J := Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)
  let L := skewAdjointMatricesLieSubalgebra J
  have hJsymm : J.IsSymm := by
    simp [J, Matrix.IsSymm, Matrix.fromBlocks_transpose, (isSymm_antidiagSign K m).eq]
  have hJmul : J * J = 1 := by
    simp [J, Matrix.fromBlocks_multiply, antidiagSign_mul_self, Matrix.fromBlocks_one]
  have : LieAlgebra.HasTrivialRadical K L :=
    TauCeti.hasTrivialRadical_skewAdjointMatricesLieSubalgebra K hJsymm ⟨⟨J, J, hJmul, hJmul⟩, rfl⟩
      (by simp; omega)
  -- Step 1: Conjugate `X` to an `sl₂` triple with neutral element `h₀ = diag(2m, …, -2m, 0)`.
  obtain ⟨h₀, e₀, f₀, hh_diag, ht₀, he₀reg⟩ := exists_regular_sl2Triple_block (K := K) hm hr
  obtain ⟨u, e, f, he_conj, t⟩ :=
    exists_unit_conj_isSl2Triple_of_regular_triple ht₀ he₀reg X hnil hreg
  -- Step 2: Read off the `h₀`-weights on the standard basis (`[-2m, 2m]`, attaining `-2m`).
  let v : (Fin (2 * m + 1) ⊕ Fin r) → (Fin (2 * m + 1) ⊕ Fin r → K) := fun j => Pi.single j 1
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    have hv : v = Pi.basisFun K (Fin (2 * m + 1) ⊕ Fin r) :=
      funext fun j => (Pi.basisFun_apply K _ j).symm
    rw [hv]
    exact (Pi.basisFun K (Fin (2 * m + 1) ⊕ Fin r)).span_eq
  let wt : Fin (2 * m + 1) ⊕ Fin r → ℤ := fun j =>
    match j with
    | .inl i => 2 * ((m : ℤ) - i.val)
    | .inr _ => 0
  have hwt : ∀ j, ⁅h₀, v j⁆ = (wt j : K) • v j := fun j => by
    rw [LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply, hh_diag]
    rcases j with i | i
    · rw [Matrix.diagonal_mulVec_single]; ext (a | a) <;> simp [v, wt, Pi.single_apply]
    · rw [Matrix.diagonal_mulVec_single]; ext (a | a) <;> simp [v, wt, Pi.single_apply]
  have hbdd : ∀ j, -((2 * m : ℕ) : ℤ) ≤ wt j ∧ wt j ≤ ((2 * m : ℕ) : ℤ) := fun j => by
    rcases j with i | i <;> dsimp only [wt] <;> omega
  let j₀ : Fin (2 * m + 1) ⊕ Fin r := .inl ⟨2 * m, by omega⟩
  have hj₀ : wt j₀ = -((2 * m : ℕ) : ℤ) := by dsimp only [wt, j₀]; omega
  have hj₀ne : v j₀ ≠ 0 := fun h => by have := congrFun h j₀; simp [v] at this
  have htoEnd_pow : ∀ k : ℕ, LieModule.toEnd K L (Fin (2 * m + 1) ⊕ Fin r → K) e ^ k =
      Matrix.toLinAlgEquiv' (e.val ^ k) := fun k => by
    rw [map_pow]; congr 1
  -- Step 3: Deduce `X^(2m) ≠ 0` and `X^(2m + 1) = 0` from the weight bounds.
  constructor
  · intro hXpow
    apply pow_toEnd_e_ne_zero_of_min_weight t hspan hwt (fun j => (hbdd j).1) hj₀ne hj₀
    have he_pow : e.val ^ (2 * m) = 0 := by
      rw [he_conj, Units.conj_pow, hXpow, mul_zero, zero_mul]
    rw [htoEnd_pow, he_pow, map_zero, LinearMap.zero_apply]
  · have hzero := pow_toEnd_e_eq_zero_of_weight_bound t hspan hwt hbdd
    rw [htoEnd_pow] at hzero
    have he_pow : e.val ^ (2 * m + 1) = 0 :=
      (Matrix.toLinAlgEquiv' (R := K) (n := Fin (2 * m + 1) ⊕ Fin r)).injective
        (by simpa using hzero)
    rw [he_conj, Units.conj_pow] at he_pow
    calc X.val ^ (2 * m + 1)
        = (↑u⁻¹ : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K) *
            ((u : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K) *
              X.val ^ (2 * m + 1) *
              (↑u⁻¹ : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K)) *
            (u : Matrix (Fin (2 * m + 1) ⊕ Fin r) (Fin (2 * m + 1) ⊕ Fin r) K) := by
          simp [mul_assoc]
      _ = 0 := by rw [he_pow, mul_zero, zero_mul]

/-- **Regular nilpotent elements of `so(V)` have partition `[n]` (`n` odd) or `[n − 1, 1]`
(`n` even)** (Jantzen 2004, §6.3, p. 64; §7.7, p. 78).

Now proved from Tau Ceti: over an algebraically closed field of characteristic `0`, `Φ` is
congruent to `fromBlocks (antidiagSign K m) 0 0 1` on `Fin (2m + 1) ⊕ Fin r` (`n = 2m + 1 + r`,
`r ∈ {0, 1}`). Both a minimal-centralizer nilpotent `X` and the explicit regular `sl₂` triple from
the irreducible `sl₂`-module `V(2m)` padded by `r` trivial coordinates conjugate under `Int(L)` to
the same dominant neutral element `2ρ^∨`, giving `X^(2m) ≠ 0` and `X^(2m + 1) = 0`. -/
theorem jantzen_regularNil_partition {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 3 ≤ n) (Φ : Matrix (Fin n) (Fin n) K) (hΦ : Φ.transpose = Φ) (hdet : Φ.det ≠ 0)
    (X : Matrix (Fin n) (Fin n) K) (hX : X ∈ skewAdjointMatricesSubmodule Φ)
    (hnil : IsNilpotent X)
    (hreg : ∀ Y ∈ skewAdjointMatricesSubmodule Φ, IsNilpotent Y →
      finrank K (soCentMat Φ X) ≤ finrank K (soCentMat Φ Y)) :
    (Odd n → X ^ (n - 1) ≠ 0) ∧ (Even n → X ^ (n - 2) ≠ 0 ∧ X ^ (n - 1) = 0) := by
  have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero (α := K))
  let m := (n - 1) / 2
  let r := (n - 1) % 2
  have hmr : 2 * m + 1 + r = n := by omega
  let J := Matrix.fromBlocks (antidiagSign K m) 0 0 (1 : Matrix (Fin r) (Fin r) K)
  have hJsymm : J.IsSymm := by
    simp [J, Matrix.IsSymm, Matrix.fromBlocks_transpose, (isSymm_antidiagSign K m).eq]
  have hJmul : J * J = 1 := by
    simp [J, Matrix.fromBlocks_multiply, antidiagSign_mul_self, Matrix.fromBlocks_one]
  have hJdet : J.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨J, J, hJmul, hJmul⟩, rfl⟩).ne_zero
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_skewAdjoint_of_isAlgClosed Φ hΦ hdet J hJsymm hJdet
    (by simp [hmr])
  have hreg' : ∀ Y ∈ skewAdjointMatricesSubmodule J, IsNilpotent Y →
      finrank K (soCentMat J (ψ X)) ≤ finrank K (soCentMat J Y) := fun Y hY hYnil => by
    rw [← finrank_soCentMat_eq_of_algEquiv ψ hψ X]
    have hY' := (hψ (ψ.symm Y)).mpr (by simpa using hY)
    have hfin := finrank_soCentMat_eq_of_algEquiv ψ hψ (ψ.symm Y)
    rw [AlgEquiv.apply_symm_apply] at hfin
    rw [← hfin]
    exact hreg (ψ.symm Y) hY' (hYnil.map ψ.symm.toRingHom)
  have ⟨hne, heq⟩ := block_regularNil_pow (m := m) (r := r) (by omega) (by omega)
    ⟨ψ X, (hψ X).mp hX⟩ (hnil.map ψ.toRingHom) hreg'
  constructor
  · rintro ⟨k, hk⟩
    rw [show n - 1 = 2 * m by omega]
    intro h0
    apply hne
    change (ψ X) ^ (2 * m) = 0
    rw [← map_pow, h0, map_zero]
  · rintro ⟨k, hk⟩
    rw [show n - 2 = 2 * m by omega, show n - 1 = 2 * m + 1 by omega]
    refine ⟨fun h0 => hne ?_, ?_⟩
    · change (ψ X) ^ (2 * m) = 0
      rw [← map_pow, h0, map_zero]
    · exact ψ.injective (by rw [map_pow, map_zero]; exact heq)

end RegularNilPartition

end GSpinGGP
