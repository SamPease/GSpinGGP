/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.EvaluationSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic

/-!
# A family in a finite-dimensional space of functions, through finitely many values

Let `f_i : S → K`, `i ∈ ι` (`ι` arbitrary), be functions lying in the span of finitely many
functions `φ_k`. Then there are finitely many indices `v_j` and, for each `j`, finitely many points
`σ_j ⊆ S` with weights `β_j` such that every `f_i` is

  `f_i = ∑_j (∑_{t ∈ σ_j} β_j(t) f_i(t)) · f_{v_j}`:

the `f_{v_j}` form a basis of the span of the family (`exists_linearIndependent'`), and each
coordinate in that basis is a combination of finitely many values
(`exists_finset_coord_eq_sum_eval`).

* `exists_eval_basis_of_mem_span`.

Used for the finite decomposition of the descended quasi-characters near a point of the descent
(Thesis Prop 12.1.1(i), proof of (12.1.6); Beuzart-Plessis, Astérisque 418, proof of Prop 11.2.1).
-/

open Module Submodule

namespace GSpinGGP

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

end GSpinGGP
