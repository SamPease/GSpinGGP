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
elements of one `G`-orbit are `G`-conjugate.  So that theorem is not vacuous; there it returns
`[O : O'] = 1 ↔ O' = O`, as `isInducedFrom_nilOrbit_zero_iff` does directly. -/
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

end GSpinGGP.InducedOrbitSanity
