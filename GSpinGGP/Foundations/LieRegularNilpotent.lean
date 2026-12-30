/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Matrix
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Sl2.Principal
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Dominant
import TauCeti.RepresentationTheory.Lie.AdNilpotent
import TauCeti.RepresentationTheory.Lie.InnerTwist

/-!
# Vanishing powers of regular nilpotent elements in Killing Lie algebras

General Lie-theoretic lemmas showing that any two nonzero centralizer-regular `ad`-nilpotent
elements of a finite-dimensional Killing Lie algebra over an algebraically closed field of
characteristic `0` have the same vanishing powers on every finite-dimensional representation:

* `pow_toEnd_smul_eq_zero_iff`: inner automorphisms (`TauCeti.intLieAlgebra`) preserve vanishing
  powers of `toEnd K L M x` (from `TauCeti.exists_linearEquiv_intertwine_of_mem_intLieAlgebra`).
* `isNilpotent_iff_isNilpotent_ad_of_isKilling`: in a Killing Lie subalgebra of matrices,
  matrix-nilpotence is equivalent to `ad`-nilpotence
  (`LieHom.isNilpotent_apply_iff_isNilpotent_ad`).
* `pow_toEnd_eq_zero_of_same_h`: `sl₂` triples with the same neutral element have nilpositive
  elements with the same vanishing powers on every finite-dimensional module.
* `pow_toEnd_eq_zero_iff_of_isCentralizerRegular`: combines Jacobson–Morozov conjugacy to dominant
  neutral elements and the `2ρ^∨` characterization of regular nilpotents.
-/

noncomputable section

open Module Matrix LieAlgebra LieModule TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- Inner automorphisms of a Killing Lie algebra preserve vanishing powers of `toEnd K L M x`
on every finite-dimensional module. -/
theorem pow_toEnd_smul_eq_zero_iff {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra ℚ L] [IsKilling K L] [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ intLieAlgebra K L) (x : L) (n : ℕ) :
    toEnd K L M (g • x) ^ n = 0 ↔ toEnd K L M x ^ n = 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_intertwine_of_mem_intLieAlgebra (M := M)
    (fun _ hx ↦ TauCeti.isNilpotent_toEnd_of_isNilpotent_ad hx) hg
  have h : φ.conjAlgEquiv K (toEnd K L M x) = toEnd K L M (g • x) := by
    ext m
    simp [LinearEquiv.conjAlgEquiv_apply, hφ]
  rw [← h, ← map_pow, map_eq_zero_iff _ (φ.conjAlgEquiv K).injective]

/-- In a Killing Lie subalgebra of matrices over a field of characteristic `0`, matrix-nilpotence
is equivalent to `ad`-nilpotence. -/
theorem isNilpotent_iff_isNilpotent_ad_of_isKilling {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] {L : LieSubalgebra K (Matrix ι ι K)} [IsKilling K L] (x : L) :
    IsNilpotent (x : Matrix ι ι K) ↔ IsNilpotent (ad K L x) := by
  rw [← LieHom.isNilpotent_apply_iff_isNilpotent_ad
    ((Matrix.toLinAlgEquiv' (R := K) (n := ι)).toAlgHom.toLieHom.comp L.incl)
    ((Matrix.toLinAlgEquiv' (R := K) (n := ι)).injective.comp Subtype.val_injective)]
  exact (IsNilpotent.map_iff (f := Matrix.toLinAlgEquiv' (R := K) (n := ι))
    (Matrix.toLinAlgEquiv' (R := K) (n := ι)).injective).symm

/-- For `sl₂` triples with the same neutral element, the nilpositive elements have the same
vanishing powers on every finite-dimensional module. -/
theorem pow_toEnd_eq_zero_of_same_h {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {h e f e' f' : L} (t : IsSl2Triple h e f) (t' : IsSl2Triple h e' f')
    {m : ℕ} (hm : toEnd K L M e ^ m = 0) : toEnd K L M e' ^ m = 0 := by
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← iSup_eigenspace_toEnd_eq_top (M := M) t]
  refine iSup_le fun c v hv => ?_
  rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply] at hv
  by_contra hne
  rw [LinearMap.mem_ker] at hne
  have hv0 : v ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  obtain ⟨a, P⟩ := t.symm.exists_hasPrimitiveVectorWith_pow_toEnd_e (K := K) (μ := -c)
    (by rw [neg_lie, hv, neg_smul]) hv0
  obtain ⟨b, P'⟩ := t.exists_hasPrimitiveVectorWith_pow_toEnd_e (K := K)
    (t'.lie_h_pow_toEnd_e hv m) hne
  obtain ⟨N, hN⟩ := P.exists_nat
  obtain ⟨N', hN'⟩ := P'.exists_nat
  have hsum : N + N' = 2 * m + 2 * a + 2 * b := by
    have : (N : K) + N' = ((2 * m + 2 * a + 2 * b : ℕ) : K) := by
      rw [← hN, ← hN']; push_cast; ring
    exact_mod_cast this
  rcases le_or_gt m N with h1 | h1
  · exact P.pow_toEnd_f_ne_zero_of_eq_nat hN h1 (by rw [hm, LinearMap.zero_apply])
  · rw [hN'] at P'
    have hz : toEnd K L M e ^ N' = 0 := pow_eq_zero_of_le (by omega) hm
    have hself := pow_toEnd_e_pow_toEnd_f_self_nat P'
    rw [hz, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul K] at hself
    exact smul_ne_zero (by exact_mod_cast (by positivity : N'.factorial * N'.factorial ≠ 0))
      P'.ne_zero hself.symm

/-- Over an algebraically closed field of characteristic `0`, any two nonzero centralizer-regular
`ad`-nilpotent elements of a finite-dimensional Killing Lie algebra have the same vanishing
powers on every finite-dimensional module. -/
theorem pow_toEnd_eq_zero_iff_of_isCentralizerRegular {K L M : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    {x y : L} (hx : IsNilpotent (ad K L x)) (hy : IsNilpotent (ad K L y))
    (hxr : IsCentralizerRegular K x) (hyr : IsCentralizerRegular K y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (m : ℕ) :
    toEnd K L M x ^ m = 0 ↔ toEnd K L M y ^ m = 0 := by
  let _ : LieAlgebra ℚ L := ratLieAlgebra K L
  obtain ⟨H, _, ⟨b⟩⟩ := exists_isCartanSubalgebra_base K L
  have key : ∀ z : L, IsNilpotent (ad K L z) → IsCentralizerRegular K z → z ≠ 0 →
      ∃ g ∈ intLieAlgebra K L, ∃ f, IsSl2Triple
        ((twoWeylVector (IsKilling.rootSystem H).flip b.flip : H) : L) (g • z) f :=
    fun z hz hzr hz0 => by
      obtain ⟨g, hg, h, hh, f, t⟩ :=
        exists_mem_intLieAlgebra_isSl2Triple_smul_of_isNilpotent_ad b hz hz0
      obtain rfl :=
        (t.isCentralizerRegular_e_iff ((b.mem_dominantNeutralElements_iff h).mp hh).2).mp
          (((intLieAlgebraLieEquiv ⟨g, hg⟩).isCentralizerRegular_apply_iff (x := z)).mpr hzr)
      exact ⟨g, hg, f, t⟩
  obtain ⟨g₁, hg₁, f₁, t₁⟩ := key x hx hxr hx0
  obtain ⟨g₂, hg₂, f₂, t₂⟩ := key y hy hyr hy0
  exact (pow_toEnd_smul_eq_zero_iff hg₁ x m).symm.trans
    (Iff.trans ⟨pow_toEnd_eq_zero_of_same_h t₁ t₂, pow_toEnd_eq_zero_of_same_h t₂ t₁⟩
      (pow_toEnd_smul_eq_zero_iff hg₂ y m))

end GSpinGGP
