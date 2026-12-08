/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups

/-!
# Finite sums of tensors with linearly independent factors

A finite sum `∑ᵢ aᵢ(x) bᵢ(y)` of products of functions can be rewritten as `∑ₖ a'ₖ(x) b'ₖ(y)` with
the `b'ₖ` linearly independent and taken from the `bᵢ`, and each `a'ₖ` a linear combination of
the `aᵢ` (`exists_sum_mul_linearIndependent_right`). With linearly independent `b'ₖ`, a relation
`∑ₖ cₖ b'ₖ = 0` forces every `cₖ = 0`: this is how a condition on the slices
`x ↦ ∑ᵢ aᵢ(x) bᵢ(y)` passes to the factors.

Test functions (`IsTestFn`) form a `ℂ`-submodule (`testFnSubmodule`), so linear combinations of
test functions are test functions; their restrictions along closed embeddings, for instance to
an affine slice `X + U` of a closed subspace, are test functions
(`IsTestFn.comp_isClosedEmbedding`, `IsTestFn.comp_add`) and so integrable for any measure that is
finite on compacts.
-/

open Function Set MeasureTheory Topology

namespace GSpinGGP

section TestFn

variable (X : Type*) [TopologicalSpace X]

/-- **The test functions on `X` form a `ℂ`-submodule** of `X → ℂ`: locally constant functions
with compact support are closed under sums and scalar multiples. -/
def testFnSubmodule : Submodule ℂ (X → ℂ) where
  carrier := {f | IsTestFn f}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' := fun c _ hf =>
    ⟨hf.1.comp ((c • ·) : ℂ → ℂ), hf.2.comp_left (g := ((c • ·) : ℂ → ℂ)) (smul_zero c)⟩

variable {X}

theorem mem_testFnSubmodule {f : X → ℂ} : f ∈ testFnSubmodule X ↔ IsTestFn f := Iff.rfl

/-- A linear combination of test functions is a test function. -/
theorem isTestFn_of_mem_span {s : Set (X → ℂ)} (hs : ∀ f ∈ s, IsTestFn f) {f : X → ℂ}
    (hf : f ∈ Submodule.span ℂ s) : IsTestFn f :=
  (Submodule.span_le (p := testFnSubmodule X)).2 hs hf

/-- **Restriction of a test function along a closed embedding** is a test function. -/
theorem IsTestFn.comp_isClosedEmbedding {Y : Type*} [TopologicalSpace Y] {f : X → ℂ}
    (hf : IsTestFn f) {g : Y → X} (hg : IsClosedEmbedding g) : IsTestFn (f ∘ g) :=
  ⟨hf.1.comp_continuous hg.continuous, hf.2.comp_isClosedEmbedding hg⟩

/-- **Restriction of a test function to an affine slice** `X + U`: for closed subsets `S`, `U` of a
topological additive group `A`, a test function `f` on `S` and a map `g : U → S` with
`g(N) = X + N`, `f ∘ g` is a test function on `U`. -/
theorem IsTestFn.comp_add {A : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    {S U : Set A} (hS : IsClosed S) (hU : IsClosed U) {f : S → ℂ} (hf : IsTestFn f) (x : A)
    {g : U → S} (hg : ∀ N, (g N : A) = x + N) : IsTestFn (f ∘ g) := by
  have hcomp : IsClosedEmbedding ((Subtype.val : S → A) ∘ g) := by
    have : (Subtype.val : S → A) ∘ g = (Homeomorph.addLeft x) ∘ (Subtype.val : U → A) :=
      funext fun N => hg N
    rw [this]
    exact (Homeomorph.addLeft x).isClosedEmbedding.comp hU.isClosedEmbedding_subtypeVal
  exact hf.comp_isClosedEmbedding
    ((IsClosedEmbedding.of_comp_iff hS.isClosedEmbedding_subtypeVal).1 hcomp)

/-- A test function is integrable for every measure that is finite on compacts. -/
theorem IsTestFn.integrable [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℂ}
    (hf : IsTestFn f) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : Integrable f μ :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

end TestFn

section Indep

variable {X Y R : Type*} [Field R]

/-- **Rewriting a finite sum of tensors with linearly independent right factors**:
`∑ᵢ aᵢ(x) bᵢ(y) = ∑ₖ a'ₖ(x) b'ₖ(y)` with `(b'ₖ)` linearly independent, every `b'ₖ` one of the
`bᵢ`, and every `a'ₖ` in the span of the `aᵢ`. (Choose a basis of the span of the `bᵢ` among
the `bᵢ`, `exists_linearIndependent`, and expand each `bᵢ` in it.) -/
theorem exists_sum_mul_linearIndependent_right {n : ℕ} (a : Fin n → X → R) (b : Fin n → Y → R) :
    ∃ (m : ℕ) (a' : Fin m → X → R) (b' : Fin m → Y → R),
      LinearIndependent R b' ∧ (∀ k, ∃ i, b' k = b i) ∧
      (∀ k, a' k ∈ Submodule.span R (range a)) ∧
      ∀ x y, ∑ i, a i x * b i y = ∑ k, a' k x * b' k y := by
  classical
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent R (range b)
  have hfin : s.Finite := (finite_range b).subset hsub
  have : Fintype s := hfin.fintype
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let B := Module.Basis.span hli
  have hmem : ∀ i, b i ∈ Submodule.span R (range (Subtype.val : s → Y → R)) := fun i => by
    rw [Subtype.range_coe, hspan]; exact Submodule.subset_span (mem_range_self i)
  -- coordinates of `bᵢ` in the basis `s`
  let c : Fin n → Fin (Fintype.card s) → R := fun i k => B.repr ⟨b i, hmem i⟩ (e k)
  have hb : ∀ i, b i = ∑ k, c i k • ((e k : Y → R)) := fun i => by
    have h : ∑ j, B.repr ⟨b i, hmem i⟩ j • ((B j : _) : Y → R) = b i := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (B.sum_repr ⟨b i, hmem i⟩)
    rw [← h, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.Basis.span_apply]
  refine ⟨Fintype.card s, fun k => ∑ i, c i k • a i, fun k => (e k : Y → R),
    hli.comp e e.injective, fun k => ?_, fun k => ?_, fun x y => ?_⟩
  · obtain ⟨i, hi⟩ := hsub (e k).2
    exact ⟨i, hi.symm⟩
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · calc ∑ i, a i x * b i y = ∑ i, ∑ k, a i x * (c i k * (e k : Y → R) y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hb i, Finset.sum_apply, Finset.mul_sum]
          simp only [Pi.smul_apply, smul_eq_mul]
      _ = ∑ k, (∑ i, c i k • a i) x * (e k : Y → R) y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring

/-- **Rewriting a finite sum of tensors with linearly independent left factors** (the mirror of
`exists_sum_mul_linearIndependent_right`). -/
theorem exists_sum_mul_linearIndependent_left {n : ℕ} (a : Fin n → X → R) (b : Fin n → Y → R) :
    ∃ (m : ℕ) (a' : Fin m → X → R) (b' : Fin m → Y → R),
      LinearIndependent R a' ∧ (∀ k, ∃ i, a' k = a i) ∧
      (∀ k, b' k ∈ Submodule.span R (range b)) ∧
      ∀ x y, ∑ i, a i x * b i y = ∑ k, a' k x * b' k y := by
  obtain ⟨m, b', a', hli, hfrom, hspan, hsum⟩ := exists_sum_mul_linearIndependent_right b a
  refine ⟨m, a', b', hli, hfrom, hspan, fun x y => ?_⟩
  have := hsum y x
  simp only [mul_comm (b _ y), mul_comm (b' _ y)] at this
  exact this

/-- **Vanishing of coefficients against a linearly independent family**: if
`∑ₖ cₖ b'ₖ(y) = 0` for every `y`, with `(b'ₖ)` linearly independent, then every `cₖ = 0`. -/
theorem eq_zero_of_sum_mul_eq_zero {m : ℕ} {b' : Fin m → Y → R} (hli : LinearIndependent R b')
    {c : Fin m → R} (h : ∀ y, ∑ k, c k * b' k y = 0) (k : Fin m) : c k = 0 := by
  refine Fintype.linearIndependent_iff.1 hli c ?_ k
  funext y
  rw [Finset.sum_apply]
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h y

end Indep

end GSpinGGP
