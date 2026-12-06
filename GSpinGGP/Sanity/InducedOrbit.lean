/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.InducedOrbit

/-!
# Sanity check: the openness clause of `IsInducedFrom`

`IsInducedFrom 𝔲 O O'` asks for a nonempty open piece of `O' + 𝔲` inside `O`, not merely a
point of `O ∩ (O' + 𝔲)`.  On `A = ℝ` with `𝔲 = ℝ` and `O' = {0}` (so `O' + 𝔲 = ℝ`):

* `not_isInducedFrom_univ_zero`: `O = {0}` is *not* induced, although it meets `O' + 𝔲`
  (a point of `ℝ` is not open);
* `isInducedFrom_univ_ne_zero`: `O = ℝ ∖ {0}` is induced (it is open, dense and nonempty).

This is the expected behaviour for the module topology of a vector space over a nondiscrete
field; for the discrete topology both would hold.

For `isInducedFrom_iff_eq_of_witness`:

* `witness_hypotheses_trivial_flag`: its hypotheses hold for the trivial flag (`M = G`, `𝔲 = 0`);
* `isInducedFrom_iff_gl2_diag`: an instance with a proper Levi, `A = M₂(F)`, `𝔪` the diagonal
  matrices, `𝔲 = F·E₁₂`, `O` the nonzero nilpotent matrices.  Both hypotheses are checked, the
  open set for `hE` being `{X | X₀₁ ≠ 0}`, and the theorem gives `[O : O'] = 1` iff `O'` is the
  zero orbit.
-/

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP.InducedOrbitSanity

theorem singleton_zero_add_univ : ({0} : Set ℝ) + Set.univ = Set.univ := by
  rw [Set.singleton_add]
  simp

/-- `{0}` is not induced from `{0}` along `𝔲 = ℝ`: an open set inside `{0}` containing a point
would make `{0}` open in `ℝ`. -/
theorem not_isInducedFrom_univ_zero : ¬ IsInducedFrom (Set.univ : Set ℝ) {0} {0} := by
  rintro ⟨U, hU, ⟨x, hx⟩, hsub⟩
  rw [singleton_zero_add_univ, Set.inter_univ] at hx hsub
  have hx0 : x = 0 := hsub hx
  subst hx0
  have hU0 : U = {0} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hx)
  exact not_isOpen_singleton (0 : ℝ) (hU0 ▸ hU)

/-- `ℝ ∖ {0}` is induced from `{0}` along `𝔲 = ℝ`: take `U = ℝ ∖ {0}` itself. -/
theorem isInducedFrom_univ_ne_zero :
    IsInducedFrom (Set.univ : Set ℝ) {x | x ≠ 0} {0} := by
  refine ⟨{x | x ≠ 0}, isOpen_ne, ⟨1, ?_⟩, ?_⟩
  · rw [singleton_zero_add_univ, Set.inter_univ]
    exact one_ne_zero
  · rw [singleton_zero_add_univ, Set.inter_univ]

/-- **The trivial flag satisfies the two hypotheses of `isInducedFrom_iff_eq_of_witness`**
(`M = G`, `𝔪 = 𝔤`, `𝔲 = 0`, `O` a regular orbit): existence with `O₁ = O`, and uniqueness since two
elements of one `G`-orbit are `G`-conjugate.  There that theorem returns `[O : O'] = 1 ↔ O' = O`,
as `isInducedFrom_nilOrbit_zero_iff` does directly. -/
theorem witness_hypotheses_trivial_flag {F A : Type*} [NontriviallyNormedField F]
    [TopologicalSpace A] [Ring A] [Algebra F A] {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {O₀ : NilOrbit G 𝔤} (hO₀ : O₀ ∈ NilReg G 𝔤) :
    (∃ O₁ ∈ NilReg G 𝔤, IsInducedFrom {0} (Subtype.val '' nilOrbitSet O₀)
      (Subtype.val '' nilOrbitSet O₁)) ∧
    (∀ Y ∈ 𝔤, ∀ Y' ∈ 𝔤, ∀ N ∈ ({0} : Set A), ∀ N' ∈ ({0} : Set A),
      Y + N ∈ Subtype.val '' nilOrbitSet O₀ → Y' + N' ∈ Subtype.val '' nilOrbitSet O₀ →
      ∃ m ∈ G, (m : A) * Y * ((m⁻¹ : Aˣ) : A) = Y') := by
  refine ⟨⟨O₀, hO₀, (isInducedFrom_nilOrbit_zero_iff O₀ O₀).2 rfl⟩, ?_⟩
  rintro Y - Y' - N rfl N' rfl ⟨Z, ⟨hn, hZ⟩, hZY⟩ ⟨Z', ⟨hn', hZ'⟩, hZY'⟩
  rw [add_zero] at hZY hZY'
  obtain ⟨m, hm, hmZ⟩ := Quotient.exact (hZ.trans hZ'.symm)
  exact ⟨m, hm, by rw [← hZY, ← hZY']; exact hmZ⟩


section GL2

variable {F : Type*} [NontriviallyNormedField F]

/-- The diagonal entries of `(diag(a) + c E₁₂)ⁿ` are `aᵢⁿ`, its `(1,0)` entry is `0`. -/
theorem diag_add_single_pow_apply (a : Fin 2 → F) (c : F) (n : ℕ) :
    ((Matrix.diagonal a + Matrix.single 0 1 c : Matrix (Fin 2) (Fin 2) F) ^ n) 1 0 = 0 ∧
      ((Matrix.diagonal a + Matrix.single 0 1 c : Matrix (Fin 2) (Fin 2) F) ^ n) 0 0 = a 0 ^ n ∧
      ((Matrix.diagonal a + Matrix.single 0 1 c : Matrix (Fin 2) (Fin 2) F) ^ n) 1 1 = a 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h10, h00, h11⟩ := ih
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, h10, h00, h11,
      Matrix.diagonal_apply]

/-- A nilpotent `diag(a) + c E₁₂` has `diag(a) = 0`. -/
theorem diagonal_eq_zero_of_isNilpotent {a : Fin 2 → F} {c : F}
    (h : IsNilpotent (Matrix.diagonal a + Matrix.single 0 1 c : Matrix (Fin 2) (Fin 2) F)) :
    Matrix.diagonal a = 0 := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨-, h0, h1⟩ := diag_add_single_pow_apply a c n
  rw [hn] at h0 h1
  have ha : a = 0 := funext fun i => by
    fin_cases i
    · exact (pow_eq_zero_iff'.mp h0.symm).1
    · exact (pow_eq_zero_iff'.mp h1.symm).1
  simp [ha]

/-- **`isInducedFrom_iff_eq_of_witness` on `M₂(F)` with a proper Levi**: `𝔪` the diagonal
matrices, `M` any subgroup of `GL₂(F)` (e.g. the diagonal torus), `𝔲 = F·E₁₂`, `O` the nonzero
nilpotent matrices.  The only nilpotent orbit of `𝔪` is `0`; it is regular as `𝔪` is abelian.
`hE`: `{X | X₀₁ ≠ 0}` is open and meets `0 + 𝔲` inside `O`.  `hU`: a nilpotent `Y + N` with `Y`
diagonal and `N ∈ 𝔲` has `Y = 0`.  Witness `0 + E₁₂`.  Conclusion: `[O : O'] = 1` iff `O'` is the
zero orbit. -/
theorem isInducedFrom_iff_gl2_diag (M : Subgroup (Matrix (Fin 2) (Fin 2) F)ˣ) :
    ∃ O₀ : NilOrbit M (lieSubalgebraOfSubalgebra F (Matrix (Fin 2) (Fin 2) F)
        (Matrix.diagonalAlgHom (n := Fin 2) (α := F) F).range),
      (0 : Matrix (Fin 2) (Fin 2) F) ∈ Subtype.val '' nilOrbitSet O₀ ∧ O₀ ∈ NilReg M _ ∧
      ∀ O', IsInducedFrom {X : Matrix (Fin 2) (Fin 2) F | ∃ c : F, X = Matrix.single 0 1 c}
        {X | IsNilpotent X ∧ X ≠ 0} (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  set 𝔡 := lieSubalgebraOfSubalgebra F (Matrix (Fin 2) (Fin 2) F)
    (Matrix.diagonalAlgHom (n := Fin 2) (α := F) F).range
  have hmem : ∀ X, X ∈ 𝔡 → ∃ a, Matrix.diagonal a = X := fun X hX => by
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 (show X ∈ (Matrix.diagonalAlgHom (n := Fin 2)
      (α := F) F).range from hX)
    exact ⟨a, rfl⟩
  have hnil : ∀ X ∈ 𝔡, IsNilpotent X → X = 0 := fun X hX hn => by
    obtain ⟨a, rfl⟩ := hmem X hX
    exact diagonal_eq_zero_of_isNilpotent (c := 0) (by rwa [Matrix.single_zero, add_zero])
  have hcomm : ∀ X ∈ 𝔡, ∀ Y ∈ 𝔡, Y * X = X * Y := fun X hX Y hY => by
    obtain ⟨a, rfl⟩ := hmem X hX
    obtain ⟨b, rfl⟩ := hmem Y hY
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  have hcent : ∀ X ∈ 𝔡, lieCentralizer 𝔡 X = 𝔡 := fun X hX => le_antisymm inf_le_left
    fun Y hY => mem_lieCentralizer.2 ⟨hY, (hcomm X hX Y hY).symm⟩
  set O₀ : NilOrbit M 𝔡 := Quotient.mk _ ⟨0, 𝔡.zero_mem, IsNilpotent.zero⟩
  have hO₀ : (0 : Matrix (Fin 2) (Fin 2) F) ∈ Subtype.val '' nilOrbitSet O₀ :=
    ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
  have hS : Subtype.val '' nilOrbitSet O₀ = {0} := Set.Subset.antisymm
    (by rintro _ ⟨X, ⟨hn, -⟩, rfl⟩; exact hnil X X.2 hn) (Set.singleton_subset_iff.2 hO₀)
  have hreg : O₀ ∈ NilReg M 𝔡 := by
    refine ⟨(Quotient.out O₀).2.1, (Quotient.out O₀).2.2, ?_⟩
    have hr : lieRank 𝔡 = Module.finrank F 𝔡 := by
      unfold lieRank
      have : ∀ X : ↥𝔡, Module.finrank F ↥(lieCentralizer 𝔡 (X : Matrix (Fin 2) (Fin 2) F)) =
          Module.finrank F ↥𝔡 := fun X => by rw [hcent _ X.2]
      simp only [this]
      exact ciInf_const
    rw [hcent _ (Quotient.out O₀).2.1, hr]
  have hsingle : ∀ c : F, IsNilpotent (Matrix.single 0 1 c : Matrix (Fin 2) (Fin 2) F) :=
    fun c => ⟨2, by rw [pow_two]; simp⟩
  have hE : ∃ O₁ ∈ NilReg M 𝔡, IsInducedFrom {X : Matrix (Fin 2) (Fin 2) F | ∃ c : F,
      X = Matrix.single 0 1 c} {X | IsNilpotent X ∧ X ≠ 0} (Subtype.val '' nilOrbitSet O₁) := by
    refine ⟨O₀, hreg, {X | X 0 1 ≠ 0}, isOpen_ne_fun (continuous_id.matrix_elem 0 1)
      continuous_const, ⟨Matrix.single 0 1 1, ?_, ?_⟩, ?_⟩
    · show (Matrix.single 0 1 (1 : F) : Matrix (Fin 2) (Fin 2) F) 0 1 ≠ 0
      rw [Matrix.single_apply_same]; exact one_ne_zero
    · rw [hS, Set.singleton_add]; exact ⟨_, ⟨1, rfl⟩, zero_add _⟩
    · rintro _ ⟨hU, hX⟩
      rw [hS, Set.singleton_add] at hX
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hX
      simp only [zero_add] at hU ⊢
      exact ⟨hsingle c, fun h => hU (show (Matrix.single 0 1 c : Matrix (Fin 2) (Fin 2) F) 0 1 = 0
        by rw [h]; rfl)⟩
  have hU : ∀ Y ∈ 𝔡, ∀ Y' ∈ 𝔡, ∀ N ∈ {X : Matrix (Fin 2) (Fin 2) F | ∃ c : F,
      X = Matrix.single 0 1 c}, ∀ N' ∈ {X : Matrix (Fin 2) (Fin 2) F | ∃ c : F,
      X = Matrix.single 0 1 c}, Y + N ∈ {X | IsNilpotent X ∧ X ≠ 0} →
      Y' + N' ∈ {X | IsNilpotent X ∧ X ≠ 0} →
      ∃ m ∈ M, (m : Matrix (Fin 2) (Fin 2) F) * Y * ((m⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) :
        Matrix (Fin 2) (Fin 2) F) = Y' := by
    rintro Y hY Y' hY' _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ ⟨hn, -⟩ ⟨hn', -⟩
    obtain ⟨a, rfl⟩ := hmem Y hY
    obtain ⟨a', rfl⟩ := hmem Y' hY'
    rw [diagonal_eq_zero_of_isNilpotent hn, diagonal_eq_zero_of_isNilpotent hn']
    exact ⟨1, M.one_mem, by simp⟩
  obtain ⟨-, hiff⟩ := isInducedFrom_iff_eq_of_witness hE hU hO₀ ⟨1, rfl⟩
    (⟨by rw [zero_add]; exact hsingle 1, by
      rw [zero_add]; intro h; simpa [Matrix.single_apply_same] using congrFun (congrFun h 0) 1⟩ :
      (0 : Matrix (Fin 2) (Fin 2) F) + Matrix.single 0 1 1 ∈ {X | IsNilpotent X ∧ X ≠ 0})
  exact ⟨O₀, hO₀, hreg, hiff⟩

end GL2

end GSpinGGP.InducedOrbitSanity
