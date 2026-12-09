/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin
import GSpinGGP.Foundations.NearCentralizer

/-!
# `GSpin(V)` near a semisimple element

* `exists_reverse_mul_eq_algebraMap`, `sq_eq_one_of_conj_eq_mul_scalarGSpin`: `ḡ g` is a scalar
  for `g ∈ GSpin(V)` (`ḡ` the reversal), so `g u g⁻¹ = c u` with `c ∈ K^×` forces `c = ±1`.
* `exists_isOpen_centralizer_le_of_isSS`: for `x ∈ GSpin(V)(F)` semisimple, an open set
  `S ∋ x`, stable under conjugation by `Z(x)` and under the scalars, with `Z(y) ⊆ Z(x)` for
  every `y ∈ S ∩ Z(x)` (`exists_isOpen_centralizer_le` in `C(V)`);
  `exists_nhds_centralizer_le_of_isSS` is the neighbourhood form.
* `isSS_ι`: an anisotropic vector is semisimple in `C(V)`.
-/

noncomputable section

open Filter Topology Module CliffordAlgebra

namespace GSpinGGP

/-! ## 1. The reversal norm on `GSpin(V)` -/

section Norm

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  [Module.Finite K V]

/-- **`ḡ g` is a scalar** for `g ∈ GSpin(V)`, `ḡ` the reversal: it is even and commutes with
`ι(V)`, since `g ι(v) g⁻¹ = ι(P(g) v)` and its reversal `ḡ⁻¹ ι(v) ḡ = ι(P(g) v)` give
`ḡ g ι(v) = ḡ ι(P(g)v) g = ι(v) ḡ g`. -/
theorem exists_reverse_mul_eq_algebraMap {Q : QuadraticForm K V} (hQ : IsNondeg Q) (g : GSpin Q) :
    ∃ r : K, reverse ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap K _ r := by
  set a : CliffordAlgebra Q := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set b : CliffordAlgebra Q := (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
    CliffordAlgebra Q)
  have hba : b * a = 1 := Units.inv_mul _
  have h0 : a ∈ evenOdd Q 0 := mem_evenOdd_zero_of_mem_GSpin g
  refine eq_algebraMap_of_commute_ι hQ ?_ fun v => ?_
  · have := SetLike.mul_mem_graded ((reverse_mem_evenOdd_iff Q).mpr h0) h0
    simpa using this
  · have h1 : ι Q (specP Q g v) = a * ι Q v * b := ι_specP g v
    have h2 : ι Q (specP Q g v) = reverse b * ι Q v * reverse a := by
      rw [← reverse_ι, h1, reverse.map_mul, reverse.map_mul, reverse_ι, mul_assoc]
    have h3 : a * ι Q v = ι Q (specP Q g v) * a := by
      rw [h1, mul_assoc _ b a, hba, mul_one]
    have hrev : reverse a * reverse b = 1 := by
      rw [← reverse.map_mul, hba, reverse.map_one]
    calc ι Q v * (reverse a * a) = (reverse a * reverse b) * ι Q v * (reverse a * a) := by
          rw [hrev, one_mul]
      _ = reverse a * (reverse b * ι Q v * reverse a) * a := by noncomm_ring
      _ = reverse a * a * ι Q v := by rw [← h2, mul_assoc, ← h3, mul_assoc]

/-- **Conjugation can only change a sign**: if `g u g⁻¹ = c u` in `GSpin(V)` with `c ∈ K^×`, then
`c² = 1` (compare `w̄ w` on both sides: `ḡ g`, `ḡ⁻¹ g⁻¹` are inverse scalars, so
`(g u g⁻¹)‾ (g u g⁻¹) = ū u`, while `(c u)‾ (c u) = c² ū u`, and `ū u ≠ 0`). -/
theorem sq_eq_one_of_conj_eq_mul_scalarGSpin {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    {u g : GSpin Q} {c : Kˣ} (h : g * u * g⁻¹ = u * scalarGSpin Q c) : (c : K) ^ 2 = 1 := by
  set a : CliffordAlgebra Q := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set b : CliffordAlgebra Q := (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set U : CliffordAlgebra Q := ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  have hab : a * b = 1 := by
    show (((g * g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1
    simp
  obtain ⟨r, hr⟩ := exists_reverse_mul_eq_algebraMap hQ g
  obtain ⟨r', hr'⟩ := exists_reverse_mul_eq_algebraMap hQ g⁻¹
  obtain ⟨s, hs⟩ := exists_reverse_mul_eq_algebraMap hQ u
  change reverse a * a = _ at hr
  change reverse b * b = _ at hr'
  change reverse U * U = _ at hs
  have hh : a * U * b = U * algebraMap K _ (c : K) := by
    have := congrArg (fun w : GSpin Q => ((w : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) h
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    exact this
  -- `r r' = 1`
  have hrr : algebraMap K (CliffordAlgebra Q) (r * r') = 1 := by
    have e : reverse (a * b) * (a * b) = 1 := by rw [hab, reverse.map_one, one_mul]
    rw [reverse.map_mul, show reverse b * reverse a * (a * b) = reverse b * (reverse a * a) * b by
      noncomm_ring, hr, ← Algebra.commutes, mul_assoc, hr', ← map_mul] at e
    exact e
  have e1 : reverse (a * U * b) * (a * U * b) = algebraMap K _ s := by
    rw [reverse.map_mul, reverse.map_mul,
      show reverse b * (reverse U * reverse a) * (a * U * b) =
        reverse b * (reverse U * (reverse a * a) * U) * b by noncomm_ring, hr,
      show reverse U * algebraMap K _ r * U = algebraMap K _ r * (reverse U * U) by
        rw [← Algebra.commutes, mul_assoc], hs, ← map_mul, ← Algebra.commutes, mul_assoc, hr',
      ← map_mul]
    have hrr' : r * r' = 1 := (algebraMap K (CliffordAlgebra Q)).injective (by rw [hrr, map_one])
    congr 1
    linear_combination s * hrr'
  have e2 : reverse (U * algebraMap K _ (c : K)) * (U * algebraMap K _ (c : K)) =
      algebraMap K _ ((c : K) ^ 2 * s) := by
    rw [reverse.map_mul, reverse.commutes,
      show algebraMap K _ (c : K) * reverse U * (U * algebraMap K _ (c : K)) =
        algebraMap K _ (c : K) * (reverse U * U) * algebraMap K _ (c : K) by noncomm_ring, hs,
      ← map_mul, ← map_mul, sq]
    ring_nf
  rw [hh, e2] at e1
  have hinj := (algebraMap K (CliffordAlgebra Q)).injective
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    have hU : reverse U = 0 := by
      have := congrArg (· * ((u⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ).val) hs
      simpa [U, mul_assoc] using this
    have : U = 0 := by rw [← reverse_reverse U, hU, map_zero]
    exact (u : (CliffordAlgebra Q)ˣ).ne_zero this
  have := hinj e1
  exact (mul_eq_right₀ hs0).mp this

/-- **Conjugation modulo the split centre is a sign**: if `g u g⁻¹ = a u` with `a` in the split
centre `A_{GSpin(V)}(K)` (`splitCentralGSpin`), then `g u g⁻¹ = ε u` with `ε = ±1`.  If `V` is a
hyperbolic plane, `GSpin(V)` is commutative (`isComm_GSpin_of_isHypPlane`) and `ε = 1`; otherwise
`a` is a scalar `c` and `c² = 1` (`sq_eq_one_of_conj_eq_mul_scalarGSpin`). -/
theorem exists_sign_of_conj_eq_splitCentral_mul {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    {u g a : GSpin Q} (ha : a ∈ splitCentralGSpin Q) (h : g * u * g⁻¹ = a * u) :
    ∃ ε : Kˣ, (ε = 1 ∨ ε = -1) ∧ g * u * g⁻¹ = scalarGSpin Q ε * u := by
  classical
  by_cases hP : IsHypPlane Q
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [map_one, one_mul, isComm_GSpin_of_isHypPlane hP g u, mul_inv_cancel_right]
  · have ha' : a ∈ (scalarGSpin Q).range := by
      unfold splitCentralGSpin at ha; rwa [ite_eq_right_of_eq_false _ _ (eq_false hP)] at ha
    obtain ⟨c, rfl⟩ := ha'
    have h' : g * u * g⁻¹ = u * scalarGSpin Q c := by
      rw [h, (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center Q c) u).symm]
    refine ⟨c, ?_, h⟩
    exact (sq_eq_one_iff.mp (sq_eq_one_of_conj_eq_mul_scalarGSpin hQ h')).imp Units.ext
      fun e => Units.ext (by simpa using e)

end Norm

/-! ## 2. Centralizers near a semisimple element -/

section Cent

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **An explicit domain for `Z(y) ⊆ Z(x)` in `GSpin(V)`**: for `x` semisimple there is an open
set `S ∋ x`, stable under conjugation by `Z(x)` and under multiplication by scalars, such that
every `y ∈ S` commuting with `x` has `Z(y) ⊆ Z(x)` (`exists_isOpen_centralizer_le` in `C(V)`,
pulled back along `GSpin(V) → C(V)`). -/
theorem exists_isOpen_centralizer_le_of_isSS {Q : QuadraticForm F V} (x : GSpin Q)
    (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    ∃ S : Set (GSpin Q), IsOpen S ∧ x ∈ S ∧
      (∀ y ∈ S, ∀ h : GSpin Q, h * x = x * h → h * y * h⁻¹ ∈ S) ∧
      (∀ y ∈ S, ∀ c : Fˣ, y * scalarGSpin Q c ∈ S) ∧
      ∀ y ∈ S, y * x = x * y → ∀ g : GSpin Q, g * y = y * g → g * x = x * g := by
  set D : GSpin Q → CliffordAlgebra Q := fun t => ((t : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
    with hDdef
  have hDc : Continuous D := Units.continuous_val.comp continuous_subtypeVal
  have hDmul : ∀ a b, D (a * b) = D a * D b := fun _ _ => rfl
  have hDcomm : ∀ a b : GSpin Q, a * b = b * a → D a * D b = D b * D a := fun a b h => by
    rw [← hDmul, ← hDmul, h]
  obtain ⟨S₀, hS₀o, hxS₀, hconj, hsmul, hmain⟩ := exists_isOpen_centralizer_le (𝕜 := F) hss
  refine ⟨D ⁻¹' S₀, hS₀o.preimage hDc, hxS₀, fun y hy h hh => ?_, fun y hy c => ?_,
    fun y hy hyx g hg => ?_⟩
  · have e : D (h * y * h⁻¹) = D h * D y * D h⁻¹ := rfl
    show D (h * y * h⁻¹) ∈ S₀
    rw [e]
    refine hconj _ hy _ _ ?_ ?_ (hDcomm h x hh)
    · rw [← hDmul, inv_mul_cancel]; rfl
    · rw [← hDmul, mul_inv_cancel]; rfl
  · have e : D (y * scalarGSpin Q c) = (c : F) • D y := by
      rw [← coe_scalarGSpin_mul]
      exact congrArg D (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center Q c) y)
    show D (y * scalarGSpin Q c) ∈ S₀
    rw [e]
    exact hsmul _ hy _ c.ne_zero
  · exact Subtype.ext (Units.ext (hmain (D y) hy (hDcomm y x hyx) (D g) (hDcomm g y hg)).eq)

/-- **Centralizers near a semisimple element of `GSpin(V)`**: for `y ∈ Z(x)` near `x`,
`Z(y) ⊆ Z(x)` in `GSpin(V)` (`exists_isOpen_centralizer_le_of_isSS`). -/
theorem exists_nhds_centralizer_le_of_isSS {Q : QuadraticForm F V} (x : GSpin Q)
    (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, y * x = x * y → ∀ g : GSpin Q, g * y = y * g → g * x = x * g := by
  obtain ⟨S, hSo, hxS, -, -, hmain⟩ := exists_isOpen_centralizer_le_of_isSS x hss
  exact ⟨S, hSo.mem_nhds hxS, hmain⟩

end Cent

section AnisotropicSS

variable {F : Type*} [NontriviallyNormedField F] [Invertible (2 : F)] {V : Type*}
  [AddCommGroup V] [Module F V]

open Polynomial in
/-- **An anisotropic vector is semisimple in `C(V)`**: `(ι w)² = q(w) ≠ 0`, so `L_{ι w}` is
annihilated by the separable polynomial `X² − q(w)`. -/
theorem isSS_ι {Q : QuadraticForm F V} {w : V} (hw : Q w ≠ 0) : IsSS F (ι Q w) := by
  unfold IsSS
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 2 - C (Q w))
    (Polynomial.separable_X_pow_sub_C (Q w)
      (by exact_mod_cast Invertible.ne_zero (2 : F)) hw).squarefree ?_
  ext y
  simp [pow_two, ← mul_assoc, ι_sq_scalar, Algebra.smul_def]

end AnisotropicSS

end GSpinGGP
