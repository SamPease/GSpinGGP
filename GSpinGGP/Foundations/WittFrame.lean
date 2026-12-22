/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Representation

/-!
# A hyperbolic system with anisotropic orthogonal

Every finite-dimensional quadratic space with trivial radical has a *hyperbolic system*
`e i, f i` (`polar(eᵢ, eⱼ) = polar(fᵢ, fⱼ) = 0`, `polar(eᵢ, fⱼ) = δᵢⱼ`) whose `polar`-orthogonal is
anisotropic (`QuadraticForm.exists_hypSystem_anisotropic`): the vector form of the Witt
decomposition (Lam, *Introduction to Quadratic Forms over Fields*, Ch. I §4).  By induction on the
dimension: if `Q` is isotropic, a hyperbolic pair `x, y` (Tau Ceti's
`QuadraticForm.exists_isotropic_pair_of_radical_eq_bot`) splits off, and its orthogonal again has
trivial radical, as every vector is `v = w + polar(v, y) x + polar(v, x) y` with `w ⊥ x, y`.
-/

noncomputable section

open Module QuadraticMap

namespace QuadraticForm

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **A hyperbolic system with anisotropic orthogonal** (Witt decomposition, vector form; Lam,
Ch. I §4): a finite-dimensional quadratic form with trivial radical has a family of hyperbolic
pairs `e i, f i` (isotropic vectors with `polar(eᵢ, fⱼ) = δᵢⱼ`, `polar(eᵢ, eⱼ) = polar(fᵢ, fⱼ) = 0`)
such that the only isotropic vector `polar`-orthogonal to all of them is `0`. -/
theorem exists_hypSystem_anisotropic [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : Q.radical = ⊥) :
    ∃ (p : ℕ) (e f : Fin p → V), (∀ i, Q (e i) = 0 ∧ Q (f i) = 0) ∧
      (∀ i j, polar Q (e i) (e j) = 0) ∧
      (∀ i j, polar Q (f i) (f j) = 0) ∧ (∀ i j, polar Q (e i) (f j) = if i = j then 1 else 0) ∧
      ∀ x, (∀ i, polar Q x (e i) = 0 ∧ polar Q x (f i) = 0) → Q x = 0 → x = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, finrank K V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  by_cases ha : Q.Anisotropic
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun x _ hx => ha x hx⟩
  obtain ⟨x, y, hx0, hxQ, hyQ, hxy⟩ := exists_isotropic_pair_of_radical_eq_bot hQ ha
  have hpxx : polar Q x x = 0 := by rw [polar_self, hxQ, smul_zero]
  have hpyy : polar Q y y = 0 := by rw [polar_self, hyQ, smul_zero]
  have hyx : polar Q y x = 1 := by rw [polar_comm]; exact hxy
  -- the orthogonal of the pair
  let W : Submodule K V := LinearMap.ker ((polarBilin Q).flip x) ⊓
    LinearMap.ker ((polarBilin Q).flip y)
  have hmemW : ∀ v, v ∈ W ↔ polar Q v x = 0 ∧ polar Q v y = 0 := fun v => by
    simp [W, polarBilin_apply_apply, polar_comm Q _ v]
  -- every vector splits
  have hsplit : ∀ v, v - (polar Q v y • x + polar Q v x • y) ∈ W := fun v => by
    rw [hmemW]
    simp only [polar_sub_left, polar_add_left, polar_smul_left, smul_eq_mul, hpxx, hpyy, hxy,
      hyx]
    constructor <;> ring
  have hxW : x ∉ W := fun h => by
    have := ((hmemW x).1 h).2
    rw [hxy] at this
    exact one_ne_zero this
  have hlt : finrank K W < n := by
    have hne : W ≠ ⊤ := by
      intro h; apply hxW; rw [h]; exact Submodule.mem_top
    rw [← hn]
    exact Submodule.finrank_lt hne
  have hrad : (Q.restrict W).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [mem_radical_iff'] at hw
    have hpw : ∀ u : W, polar Q w u = 0 := fun u => by
      have h := hw.2 u
      simp only [QuadraticMap.restrict_apply, Submodule.coe_add] at h
      rw [polar, h]
      have : (Q.restrict W) w = 0 := hw.1
      simp only [QuadraticMap.restrict_apply] at this
      rw [this]; ring
    have hwx := ((hmemW w).1 w.prop)
    have hglob : (w : V) ∈ Q.radical := by
      rw [mem_radical_iff']
      refine ⟨by simpa using hw.1, fun v => ?_⟩
      have h1 := hpw ⟨_, hsplit v⟩
      simp only [polar_sub_right, polar_add_right, polar_smul_right, smul_eq_mul, hwx.1, hwx.2,
        mul_zero, add_zero, sub_zero] at h1
      rw [QuadraticMap.map_add Q, h1, add_zero]
      simpa using hw.1
    rw [hQ] at hglob
    exact Subtype.ext (by simpa using hglob)
  obtain ⟨p, e', f', hiso, hee, hff, hef, hW⟩ := ih _ hlt (Q.restrict W) hrad rfl
  have hpW : ∀ a b : W, polar (Q.restrict W) a b = polar Q a b := fun a b => rfl
  refine ⟨p + 1, Fin.cons x fun i => (e' i : V), Fin.cons y fun i => (f' i : V), ?_, ?_, ?_, ?_,
    ?_⟩
  · intro i
    refine Fin.cases ⟨hxQ, hyQ⟩ (fun i => ?_) i
    simpa using hiso i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · exact hpxx
    · rw [polar_comm]; exact ((hmemW _).1 (e' j).prop).1
    · exact ((hmemW _).1 (e' i).prop).1
    · rw [← hpW]; exact hee i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · exact hpyy
    · rw [polar_comm]; exact ((hmemW _).1 (f' j).prop).2
    · exact ((hmemW _).1 (f' i).prop).2
    · rw [← hpW]; exact hff i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · simpa using hxy
    · rw [polar_comm, ((hmemW _).1 (f' j).prop).1]
      simp [(Fin.succ_ne_zero j).symm]
    · rw [((hmemW _).1 (e' i).prop).2]
      simp [Fin.succ_ne_zero i]
    · rw [← hpW, hef i j]
      simp [Fin.succ_inj]
  · intro z hz hzQ
    have hz0 := hz 0
    simp only [Fin.cons_zero] at hz0
    have hzW : z ∈ W := (hmemW z).2 hz0
    have := hW ⟨z, hzW⟩ (fun i => by
      have h := hz i.succ
      simp only [Fin.cons_succ] at h
      exact h) hzQ
    simpa using congrArg Subtype.val this

end QuadraticForm
