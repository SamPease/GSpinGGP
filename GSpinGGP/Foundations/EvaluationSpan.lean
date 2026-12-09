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

* `exists_eval_basis_of_mem_span`.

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

end Basis

end GSpinGGP
