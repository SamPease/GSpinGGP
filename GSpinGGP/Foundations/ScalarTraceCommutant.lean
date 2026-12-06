/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The scalar trace on the commutant of a sub-Clifford algebra

For an isometry `f : Q' → Q` and an even `X ∈ C(Q)` commuting with every `ι(f m')`, the scalar
trace factors: `τ(X · C(f)(w)) = τ(X) · τ'(w)` for all `w ∈ C(Q')`, when `M'` has an orthogonal
basis (`scalarTrace_mul_map_of_commute`).

On a basis vector `e_s` (`s ≠ ∅`) both sides vanish. Write `e_s = ι(b a) e_t` with `a = min s`.
If `|s|` is odd, the grade involution fixes `X` and negates `C(f)(e_s)`. If `|s|` is even, then
`v = ι(f(b a))` anticommutes with `y = C(f)(e_t)` and `X` commutes with `y`, so
`τ(X v y) = τ(y X v) = τ(X y v) = -τ(X v y)`.

The hypothesis that `X` is even cannot be dropped: if `dim M'` is odd, the volume element of
`M'` is central in `C(Q')`, but its square has nonzero scalar trace.
-/

namespace CliffordAlgebra

variable {R : Type*} {M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [Invertible (2 : R)] {Q : QuadraticForm R M} {Q' : QuadraticForm R M'}
  {I : Type*} [LinearOrder I]

omit [Invertible (2 : R)] in
/-- The grade involution commutes with the map induced by an isometry. -/
theorem involute_map (f : Q' →qᵢ Q) (w : CliffordAlgebra Q') :
    involute (map f w) = map f (involute w) := by
  have h : (involute : CliffordAlgebra Q →ₐ[R] _).comp (map f) =
      (map f).comp (involute : CliffordAlgebra Q' →ₐ[R] _) :=
    hom_ext (LinearMap.ext fun m => by simp)
  exact congr($h w)

/-- **The scalar trace factors on the commutant of `C(f)(C(Q'))`**: for an isometry
`f : Q' → Q`, an orthogonal basis `b` of `M'`, and an even `X ∈ C(Q)` commuting with every
`ι(f m')`, `τ(X · C(f)(w)) = τ(X) · τ'(w)`. -/
theorem scalarTrace_mul_map_of_commute (f : Q' →qᵢ Q) {b : Module.Basis I R M'}
    (hb : (QuadraticMap.associated Q').IsOrthoᵢ b) {X : CliffordAlgebra Q}
    (hX : X ∈ evenOdd Q 0) (hc : ∀ m', Commute X (ι Q (f m'))) (w : CliffordAlgebra Q') :
    scalarTrace Q (X * map f w) = scalarTrace Q X * scalarTrace Q' w := by
  have hcm : ∀ y, Commute X (map f y) := fun y => by
    induction y using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | ι m => rw [map_apply_ι]; exact hc m
    | mul a c ha hc' => rw [map_mul]; exact ha.mul_right hc'
    | add a c ha hc' => rw [map_add]; exact ha.add_right hc'
  have key : ∀ s : Finset I, s.Nonempty → scalarTrace Q (X * map f (basis Q' b s)) = 0 := by
    intro s hs
    rcases Nat.even_or_odd s.card with he | ho
    · -- even `|s|`: `e_s = ι(b a) e_t` with `|t|` odd
      set a := s.min' hs
      set t := s.erase a
      have hat : ∀ x ∈ t, a < x := fun x hx =>
        lt_of_le_of_ne (s.min'_le x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm
      have hst : s = insert a t := (Finset.insert_erase (s.min'_mem hs)).symm
      have htodd : Odd t.card := by
        have := Finset.card_erase_add_one (s.min'_mem hs)
        rcases Nat.even_or_odd t.card with h | h
        · exact absurd (this ▸ h.add_one) (Nat.not_odd_iff_even.mpr he)
        · exact h
      have hanot : a ∉ t := Finset.notMem_erase a s
      have hes : basis Q' b s = ι Q' (b a) * basis Q' b t := by
        rw [hst]; exact basis_insert_of_forall_lt hb hat
      have hanti : basis Q' b t * ι Q' (b a) = -(ι Q' (b a) * basis Q' b t) := by
        rw [basis_mul_ι_of_notMem hb hanot, htodd.neg_one_pow, neg_one_smul]
      set v := ι Q (f (b a))
      set y := map f (basis Q' b t)
      have hyv : y * v = -(v * y) := by
        have := congrArg (map f) hanti
        rwa [map_mul, map_neg, map_mul, map_apply_ι] at this
      have h1 : scalarTrace Q (X * (v * y)) = -scalarTrace Q (X * (v * y)) := by
        calc scalarTrace Q (X * (v * y)) = scalarTrace Q (y * (X * v)) := by
              rw [← mul_assoc, scalarTrace_mul_comm]
          _ = scalarTrace Q (X * (y * v)) := by
              rw [← mul_assoc, ← (hcm _).eq, mul_assoc]
          _ = -scalarTrace Q (X * (v * y)) := by rw [hyv, mul_neg, map_neg]
      have h2 : scalarTrace Q (X * (v * y)) = 0 := by
        have h3 : (2 : R) * scalarTrace Q (X * (v * y)) = 0 := by
          rw [two_mul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
        have := congrArg (⅟2 * ·) h3
        simpa [← mul_assoc] using this
      have e : map f (ι Q' (b a) * basis Q' b t) = v * y := by
        rw [map_mul, map_apply_ι]
      rw [hes, e]
      exact h2
    · -- odd `|s|`: the grade involution negates `X · C(f)(e_s)`
      have hinv : involute (X * map f (basis Q' b s)) = -(X * map f (basis Q' b s)) := by
        rw [map_mul, involute_eq_of_mem_even hX, involute_map, involute_basis hb, ho.neg_one_pow,
          neg_one_smul, map_neg, mul_neg]
      have h1 := scalarTrace_involute (Q := Q) (X * map f (basis Q' b s))
      rw [hinv, map_neg] at h1
      have h3 : (2 : R) * scalarTrace Q (X * map f (basis Q' b s)) = 0 := by
        rw [two_mul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
      have := congrArg (⅟2 * ·) h3
      simpa [← mul_assoc] using this
  -- both sides are linear in `w`; compare on the basis
  have hL : (scalarTrace Q ∘ₗ LinearMap.mulLeft R X ∘ₗ (map f).toLinearMap) =
      scalarTrace Q X • scalarTrace Q' := by
    refine (basis Q' b).ext fun s => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [basis_eq_prod_map_sort hb]; simp
    · rw [key s hs, ← basis_repr_empty b (basis Q' b s), Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Finset.ne_empty_iff_nonempty.mpr hs).symm, mul_zero]
  exact congr($hL w)

/-- `scalarTrace_mul_map_of_commute` over a field of characteristic not `2`, for `M'`
finite-dimensional: an orthogonal basis of `M'` exists (`LinearMap.BilinForm.exists_orthogonal_basis`). -/
theorem scalarTrace_mul_map_of_commute_of_finiteDimensional {K V V' : Type*} [Field K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V'] {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} (f : Q' →qᵢ Q)
    {X : CliffordAlgebra Q} (hX : X ∈ evenOdd Q 0) (hc : ∀ m', Commute X (ι Q (f m')))
    (w : CliffordAlgebra Q') :
    scalarTrace Q (X * map f w) = scalarTrace Q X * scalarTrace Q' w := by
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm (S := K) Q')
  exact scalarTrace_mul_map_of_commute f hb hX hc w

end CliffordAlgebra
