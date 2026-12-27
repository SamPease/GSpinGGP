/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Recovering coefficients from finitely many values

Let `f_i : S → K`, `i ∈ ι` (`ι` finite), be functions on a set `S`, and `i₀ ∈ ι` a coordinate that
is determined by the values: `∑ a_i f_i = 0` on `S` forces `a_{i₀} = 0` (true for every `i₀` when the
`f_i` are linearly independent). Then `a_{i₀}` is a fixed linear combination of the values of
`∑ a_i f_i` at finitely many points of `S`.

* `exists_finset_coord_eq_sum_eval`: `a_{i₀} = ∑_{s ∈ σ} β_s ∑_i a_i f_i(s)` for all `a`.
* `exists_bound_coord_of_eval`: over a normed field, `‖a_{i₀}‖ ≤ C · M` whenever
  `‖∑_i a_i f_i(s)‖ ≤ M` at the finitely many points `s ∈ σ`.

For an arbitrary family `f_i`, `i ∈ ι`, lying in the span of finitely many functions `φ_k`, there
are finitely many indices `v_j` and, for each `j`, finitely many points `σ_j ⊆ S` with weights
`β_j` such that `f_i = ∑_j (∑_{t ∈ σ_j} β_j(t) f_i(t)) · f_{v_j}` for every `i`: the `f_{v_j}` form
a basis of the span of the family (`exists_linearIndependent'`), and each coordinate in that basis
is a combination of finitely many values (`exists_finset_coord_eq_sum_eval`).

* `exists_eval_basis_of_mem_span`;
* `exists_trilinear_eval_basis_of_mem_span`: applied twice, it splits a function of three variables
  into a finite sum of products of one-variable slices.

Used to bound one germ by finitely many values of a local expansion (Thesis Prop 12.1.1(i), proof
of (12.1.2)), and for the finite decomposition of the descended quasi-characters near a point of
the descent (Thesis Prop 12.1.1(i), proof of (12.1.6); Beuzart-Plessis, Astérisque 418, proof of
Prop 11.2.1).
-/

open Module

namespace GSpinGGP

variable {K S ι : Type*} [Field K] [Fintype ι]

/-- **One coefficient is a combination of finitely many values.** Let `f_i : S → K`, `i ∈ ι` finite,
and `i₀ ∈ ι` be such that `∑_i a_i f_i = 0` on `S` forces `a_{i₀} = 0` (e.g. the `f_i` are linearly
independent). Then there are a finite set `σ ⊆ S` and weights `β` with
`a_{i₀} = ∑_{s ∈ σ} β_s ∑_i a_i f_i(s)` for every `a : ι → K`: the coordinate functional `a ↦ a_{i₀}`
vanishes on the common kernel of the evaluations, so it lies in their span
(`FiniteDimensional.mem_span_of_iInf_ker_le_ker`). -/
theorem exists_finset_coord_eq_sum_eval (f : ι → S → K) (i₀ : ι)
    (hf : ∀ a : ι → K, (∀ s, ∑ i, a i * f i s = 0) → a i₀ = 0) :
    ∃ (σ : Finset S) (β : S → K), ∀ a : ι → K, a i₀ = ∑ s ∈ σ, β s * ∑ i, a i * f i s := by
  classical
  let Φ : S → (ι → K) →ₗ[K] K := fun s => ∑ i, f i s • LinearMap.proj i
  have hmem : (LinearMap.proj i₀ : (ι → K) →ₗ[K] K) ∈ Submodule.span K (Set.range Φ) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun a ha => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at ha
      exact hf a fun s => by simpa [Φ, mul_comm] using ha s
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine ⟨c.support, c, fun a => ?_⟩
  have := congrArg (fun φ : (ι → K) →ₗ[K] K => φ a) hc
  simp only [LinearMap.proj_apply] at this
  rw [← this, Finsupp.sum, LinearMap.sum_apply]
  simp [Φ, mul_comm]

/-- **Bounding one coefficient by finitely many values.** Over a normed field, under the
hypotheses of `exists_finset_coord_eq_sum_eval` there are a finite set `σ ⊆ S` and a constant `C`
such that `‖a_{i₀}‖ ≤ C · M` whenever `‖∑_i a_i f_i(s)‖ ≤ M` for all `s ∈ σ`. -/
theorem exists_bound_coord_of_eval {K : Type*} [NormedField K] (f : ι → S → K) (i₀ : ι)
    (hf : ∀ a : ι → K, (∀ s, ∑ i, a i * f i s = 0) → a i₀ = 0) :
    ∃ (σ : Finset S) (C : ℝ), 0 ≤ C ∧ ∀ (a : ι → K) (M : ℝ),
      (∀ s ∈ σ, ‖∑ i, a i * f i s‖ ≤ M) → ‖a i₀‖ ≤ C * M := by
  obtain ⟨σ, β, hβ⟩ := exists_finset_coord_eq_sum_eval f i₀ hf
  refine ⟨σ, ∑ s ∈ σ, ‖β s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun a M hM => ?_⟩
  rw [hβ a, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg _)

section Basis

open Submodule

variable {K S ι κ : Type*} [Field K] [Finite κ]

/-- **A family in the span of finitely many functions is spanned by finitely many of its members,
with coordinates given by finitely many values.** If every `f_i : S → K` lies in the span of the
finite family `φ`, there are `v : Fin k → ι`, finite sets `σ_j ⊆ S` and weights `β_j` with
`f_i(s) = ∑_j (∑_{t ∈ σ_j} β_j(t) f_i(t)) f_{v_j}(s)` for all `i` and `s`. -/
theorem exists_eval_basis_of_mem_span (f : ι → S → K) (φ : κ → S → K)
    (hf : ∀ i, f i ∈ span K (Set.range φ)) :
    ∃ (k : ℕ) (v : Fin k → ι) (σ : Fin k → Finset S) (β : Fin k → S → K),
      ∀ i s, f i s = ∑ j, (∑ t ∈ σ j, β j t * f i t) * f (v j) s := by
  classical
  obtain ⟨μ, a, -, hspan, hli⟩ := exists_linearIndependent' K f
  set M := span K (Set.range φ)
  -- the independent subfamily is finite: it lies in the finite-dimensional space `M`
  let g : μ → M := fun m => ⟨f (a m), hf (a m)⟩
  have hg : LinearIndependent K g := LinearIndependent.of_comp M.subtype hli
  have : FiniteDimensional K M := FiniteDimensional.span_of_finite K (Set.finite_range φ)
  have : Finite μ := hg.finite_of_isNoetherian
  let e : Fin (Nat.card μ) ≃ μ := (Finite.equivFin μ).symm
  set v : Fin (Nat.card μ) → ι := a ∘ e
  have hv : LinearIndependent K (f ∘ v) := hli.comp e e.injective
  have hcoord : ∀ j, ∃ (σ : Finset S) (β : S → K), ∀ c : Fin (Nat.card μ) → K,
      c j = ∑ s ∈ σ, β s * ∑ l, c l * (f ∘ v) l s := fun j =>
    exists_finset_coord_eq_sum_eval (f ∘ v) j fun c hc => by
      have h0 : ∑ l, c l • (f ∘ v) l = 0 := funext fun s => by simpa using hc s
      exact Fintype.linearIndependent_iff.mp hv c h0 j
  choose σ β hσβ using hcoord
  refine ⟨Nat.card μ, v, σ, β, fun i s => ?_⟩
  have hmem : f i ∈ span K (Set.range (f ∘ v)) := by
    have hr : Set.range (f ∘ v) = Set.range (f ∘ a) := e.surjective.range_comp (f ∘ a)
    rw [hr, hspan]
    exact subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := K)).1 hmem
  have hfi : ∀ t, f i t = ∑ l, c l * (f ∘ v) l t := fun t => by
    rw [← hc]; simp
  rw [hfi s]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hσβ j c]
  simp only [hfi]
  rfl

/-- **Splitting a function of three variables.** If the slices `x ↦ F(x, y, z)` lie in the span of
finitely many functions and so do the slices `y ↦ F(x, y, z)`, then `F(x, y, z)` is a finite sum of
products of an `x`-slice, a linear combination of finitely many `y`-slices and a linear combination
of finitely many `z`-slices (`exists_eval_basis_of_mem_span`, first for `x` against `(y, z)`, then
for `y` against `z`).  Pure linear algebra, over any field. -/
theorem exists_trilinear_eval_basis_of_mem_span
    {K X Y Z κ₁ κ₂ : Type*} [Field K] [Finite κ₁]
    [Finite κ₂] (F : X → Y → Z → K) (φ₁ : κ₁ → X → K) (φ₂ : κ₂ → Y → K)
    (h₁ : ∀ y z, (fun x => F x y z) ∈ span K (Set.range φ₁))
    (h₂ : ∀ x z, (fun y => F x y z) ∈ span K (Set.range φ₂)) :
    ∃ (n : ℕ) (y₀ : Fin n → Y) (z₀ : Fin n → Z)
      (σ₁ : Fin n → Finset X) (β₁ : Fin n → X → K) (z₁ : Fin n → Z)
      (σ₂ : Fin n → Finset (X × Y)) (β₂ : Fin n → X × Y → K),
      ∀ x y z, F x y z = ∑ i : Fin n,
        F x (y₀ i) (z₀ i) *
          (∑ a ∈ σ₁ i, β₁ i a * F a y (z₁ i)) *
          (∑ p ∈ σ₂ i, β₂ i p * F p.1 p.2 z) := by
  classical
  -- Step 1: separate `x` from `(y, z)`
  obtain ⟨k, v, σ, β, hβ⟩ :=
    exists_eval_basis_of_mem_span (fun p : Y × Z => fun x => F x p.1 p.2) φ₁
      (fun p => h₁ p.1 p.2)
  -- Step 2: for each `j : Fin k`, separate `y` from `z` in `G j y z = ∑ a ∈ σ j, β j a * F a y z`
  let G : Fin k → Y → Z → K := fun j y z => ∑ a ∈ σ j, β j a * F a y z
  have hG : ∀ j z, (fun y => G j y z) ∈ span K (Set.range φ₂) := fun j z => by
    have hfun : (fun y => G j y z) = ∑ a ∈ σ j, β j a • (fun y => F a y z) := by
      funext y; simp [G, Finset.sum_apply, smul_eq_mul]
    rw [hfun]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h₂ a z)
  choose m w τ γ hγ using fun j : Fin k =>
    exists_eval_basis_of_mem_span (fun z : Z => fun y : Y => G j y z) φ₂ (hG j)
  let e : (Σ j : Fin k, Fin (m j)) ≃ Fin (∑ j, m j) := finSigmaFinEquiv
  refine ⟨∑ j, m j, fun i => (v (e.symm i).1).1, fun i => (v (e.symm i).1).2,
    fun i => σ (e.symm i).1, fun i => β (e.symm i).1, fun i => w (e.symm i).1 (e.symm i).2,
    fun i => σ (e.symm i).1 ×ˢ τ (e.symm i).1 (e.symm i).2,
    fun i p => γ (e.symm i).1 (e.symm i).2 p.2 * β (e.symm i).1 p.1, fun x y z => ?_⟩
  have h1 := hβ (y, z) x
  dsimp only at h1
  refine h1.trans (Eq.trans ?_ (e.symm.sum_comp fun i => F x (v i.1).1 (v i.1).2 *
    (∑ a ∈ σ i.1, β i.1 a * F a y (w i.1 i.2)) *
    ∑ p ∈ σ i.1 ×ˢ τ i.1 i.2, γ i.1 i.2 p.2 * β i.1 p.1 * F p.1 p.2 z).symm)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := hγ j z y
  change G j y z * F x (v j).1 (v j).2 = _
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsum : ∑ p ∈ σ j ×ˢ τ j l, γ j l p.2 * β j p.1 * F p.1 p.2 z =
      ∑ b ∈ τ j l, γ j l b * G j b z := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum]
  dsimp only [G]
  ring

end Basis

end GSpinGGP
