/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Rational functions regular at a point

Let `A` be an algebra of functions `X → K` (the "polynomial functions" on `X`) and `x₀ : X`.

* `IsRegularAt A x₀ f`: `f = p / q` with `p, q ∈ A`, `q x₀ ≠ 0`, wherever `q ≠ 0`. This is closed
  under the ring operations, and under inversion when `f x₀ ≠ 0`.
* `genericAt A x₀`: the filter of the sets containing `{q ≠ 0}` for some `q ∈ A` with
  `q x₀ ≠ 0`, i.e. the principal open neighbourhoods of `x₀`.
* `IsRegularVecAt A x₀ v`: the same for a map `v : X → V` to a vector space, tested on linear
  functionals.

This allows an argument "the construction divides only by functions which are nonzero at `x₀`,
hence it works off the zero set of one polynomial" to be run without computing the polynomial.
Everything is algebraic, over an arbitrary field.
-/

namespace GSpinGGP

variable {K X : Type*} [Field K]

/-- `f` is a quotient `p / q` of functions of `A` with `q x₀ ≠ 0`, wherever `q ≠ 0`. -/
def IsRegularAt (A : Subalgebra K (X → K)) (x₀ : X) (f : X → K) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, q x₀ ≠ 0 ∧ ∀ x, q x ≠ 0 → f x = p x / q x

/-- The filter of the sets containing `{q ≠ 0}` for some `q ∈ A` with `q x₀ ≠ 0`. -/
def genericAt (A : Subalgebra K (X → K)) (x₀ : X) : Filter X where
  sets := {S | ∃ q ∈ A, q x₀ ≠ 0 ∧ ∀ x, q x ≠ 0 → x ∈ S}
  univ_sets := ⟨1, one_mem A, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨q, hq, h0, h⟩ hST => ⟨q, hq, h0, fun x hx => hST (h x hx)⟩
  inter_sets := fun ⟨q, hq, h0, h⟩ ⟨q', hq', h0', h'⟩ =>
    ⟨q * q', mul_mem hq hq', mul_ne_zero h0 h0', fun x hx =>
      ⟨h x (left_ne_zero_of_mul hx), h' x (right_ne_zero_of_mul hx)⟩⟩

variable {A : Subalgebra K (X → K)} {x₀ : X} {f g : X → K}

theorem mem_genericAt {S : Set X} :
    S ∈ genericAt A x₀ ↔ ∃ q ∈ A, q x₀ ≠ 0 ∧ ∀ x, q x ≠ 0 → x ∈ S := Iff.rfl

/-- A generic condition holds at the base point. -/
theorem mem_of_mem_genericAt {S : Set X} (h : S ∈ genericAt A x₀) : x₀ ∈ S := by
  obtain ⟨q, -, h0, h⟩ := h
  exact h x₀ h0

namespace IsRegularAt

theorem of_mem (hf : f ∈ A) : IsRegularAt A x₀ f :=
  ⟨f, hf, 1, one_mem A, one_ne_zero, fun x _ => by simp⟩

theorem const (c : K) : IsRegularAt A x₀ fun _ => c :=
  of_mem (A.algebraMap_mem c)

theorem congr' (hf : IsRegularAt A x₀ f) (h : ∀ᶠ x in genericAt A x₀, f x = g x) :
    IsRegularAt A x₀ g := by
  obtain ⟨p, hp, q, hq, h0, hf⟩ := hf
  obtain ⟨s, hs, hs0, h⟩ := h
  refine ⟨p * s, mul_mem hp hs, q * s, mul_mem hq hs, mul_ne_zero h0 hs0, fun x hx => ?_⟩
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  rw [← h x h2, hf x h1, Pi.mul_apply, Pi.mul_apply, mul_div_mul_right _ _ h2]

theorem add (hf : IsRegularAt A x₀ f) (hg : IsRegularAt A x₀ g) :
    IsRegularAt A x₀ fun x => f x + g x := by
  obtain ⟨p, hp, q, hq, h0, hf⟩ := hf
  obtain ⟨p', hp', q', hq', h0', hg⟩ := hg
  refine ⟨p * q' + q * p', add_mem (mul_mem hp hq') (mul_mem hq hp'), q * q', mul_mem hq hq',
    mul_ne_zero h0 h0', fun x hx => ?_⟩
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  beta_reduce
  rw [hf x h1, hg x h2]
  exact div_add_div _ _ h1 h2

theorem mul (hf : IsRegularAt A x₀ f) (hg : IsRegularAt A x₀ g) :
    IsRegularAt A x₀ fun x => f x * g x := by
  obtain ⟨p, hp, q, hq, h0, hf⟩ := hf
  obtain ⟨p', hp', q', hq', h0', hg⟩ := hg
  refine ⟨p * p', mul_mem hp hp', q * q', mul_mem hq hq', mul_ne_zero h0 h0', fun x hx => ?_⟩
  beta_reduce
  rw [hf x (left_ne_zero_of_mul hx), hg x (right_ne_zero_of_mul hx)]
  exact div_mul_div_comm _ _ _ _

theorem neg (hf : IsRegularAt A x₀ f) : IsRegularAt A x₀ fun x => -f x := by
  simpa using (const (-1)).mul hf

theorem sub (hf : IsRegularAt A x₀ f) (hg : IsRegularAt A x₀ g) :
    IsRegularAt A x₀ fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → K} (hf : ∀ i ∈ s, IsRegularAt A x₀ (f i)) :
    IsRegularAt A x₀ fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A regular function which is nonzero at `x₀` is generically nonzero. -/
theorem eventually_ne_zero (hf : IsRegularAt A x₀ f) (h : f x₀ ≠ 0) :
    ∀ᶠ x in genericAt A x₀, f x ≠ 0 := by
  obtain ⟨p, hp, q, hq, h0, hf⟩ := hf
  refine ⟨p * q, mul_mem hp hq, mul_ne_zero ?_ h0, fun x hx => ?_⟩
  · rw [hf x₀ h0] at h
    exact (div_ne_zero_iff.1 h).1
  · rw [Set.mem_ofPred_eq, hf x (right_ne_zero_of_mul hx)]
    exact div_ne_zero (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)

theorem inv (hf : IsRegularAt A x₀ f) (h : f x₀ ≠ 0) : IsRegularAt A x₀ fun x => (f x)⁻¹ := by
  obtain ⟨p, hp, q, hq, h0, hf⟩ := hf
  refine ⟨q * q, mul_mem hq hq, p * q, mul_mem hp hq, mul_ne_zero ?_ h0, fun x hx => ?_⟩
  · rw [hf x₀ h0] at h
    exact (div_ne_zero_iff.1 h).1
  · have h2 := right_ne_zero_of_mul hx
    beta_reduce
    rw [hf x h2, inv_div, Pi.mul_apply, Pi.mul_apply, mul_div_mul_right _ _ h2]

/-- Pullback along a map `T : Y → X` through which the generators of `A` become regular. -/
theorem comp_of_adjoin {Y : Type*} {B : Subalgebra K (Y → K)} {y₀ : Y} {S : Set (X → K)}
    {T : Y → X} (hS : ∀ s ∈ S, IsRegularAt B y₀ (s ∘ T)) (hf : f ∈ Algebra.adjoin K S) :
    IsRegularAt B y₀ (f ∘ T) := by
  induction hf using Algebra.adjoin_induction with
  | mem s hs => exact hS s hs
  | algebraMap c => exact const c
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

end IsRegularAt

section Vector

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A map `v : X → V` to a vector space is regular at `x₀` if `φ ∘ v` is, for every linear
functional `φ`. -/
def IsRegularVecAt (A : Subalgebra K (X → K)) (x₀ : X) (v : X → V) : Prop :=
  ∀ φ : Module.Dual K V, IsRegularAt A x₀ fun x => φ (v x)

namespace IsRegularVecAt

variable {v w : X → V}

theorem const (a : V) : IsRegularVecAt A x₀ fun _ => a := fun φ => .const (φ a)

theorem congr' (hv : IsRegularVecAt A x₀ v) (h : ∀ᶠ x in genericAt A x₀, v x = w x) :
    IsRegularVecAt A x₀ w :=
  fun φ => (hv φ).congr' (h.mono fun x hx => by rw [hx])

theorem add (hv : IsRegularVecAt A x₀ v) (hw : IsRegularVecAt A x₀ w) :
    IsRegularVecAt A x₀ fun x => v x + w x :=
  fun φ => by simpa only [map_add] using (hv φ).add (hw φ)

theorem sub (hv : IsRegularVecAt A x₀ v) (hw : IsRegularVecAt A x₀ w) :
    IsRegularVecAt A x₀ fun x => v x - w x :=
  fun φ => by simpa only [map_sub] using (hv φ).sub (hw φ)

theorem smul (hf : IsRegularAt A x₀ f) (hv : IsRegularVecAt A x₀ v) :
    IsRegularVecAt A x₀ fun x => f x • v x :=
  fun φ => by simpa only [map_smul, smul_eq_mul] using hf.mul (hv φ)

/-- `x ↦ T x (v x)` is regular if `v` is and `x ↦ T x a` is for every fixed vector `a`. -/
theorem apply {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V]
    {T : X → V →ₗ[K] V'} (hT : ∀ a, IsRegularVecAt A x₀ fun x => T x a)
    (hv : IsRegularVecAt A x₀ v) : IsRegularVecAt A x₀ fun x => T x (v x) := by
  intro φ
  let b := Module.finBasis K V
  have e : (fun x => φ (T x (v x))) =
      fun x => ∑ i, b.coord i (v x) * φ (T x (b i)) := by
    funext x
    conv_lhs => rw [← b.sum_repr (v x)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [e]
  exact .sum _ fun i _ => (hv (b.coord i)).mul (hT (b i) φ)

/-- A bilinear form of two regular vectors is regular. -/
theorem bilin [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) (hv : IsRegularVecAt A x₀ v)
    (hw : IsRegularVecAt A x₀ w) : IsRegularAt A x₀ fun x => B (v x) (w x) :=
  apply (T := fun x => B (v x)) (fun a => fun φ => by
    simpa using ((hv (φ.comp (B.flip a))))) hw LinearMap.id

end IsRegularVecAt

end Vector

end GSpinGGP
