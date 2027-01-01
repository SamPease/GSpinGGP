/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.PAdicSquareClass
import GSpinGGP.GGP.CentralizerSign
import GSpinGGP.GGP.FrameFlag

/-!
# Diagonal elements of a hyperbolic frame and the Levi subgroup

Let `a ∈ GSpin(V)` be diagonal in a hyperbolic frame (`IsHypFrame.IsDiag`) and `M` the Levi subgroup
of the frame.

* `IsHypFrame.exists_isDiag`: every family of parameters is that of a diagonal element.
* `IsHypFrame.exists_nhds_commute_of_isDiag`: the elements of `M` close to `1` commute with every
  diagonal element.
-/

noncomputable section

open Topology Module QuadraticMap

namespace GSpinGGP

namespace IsHypFrame

section Algebra

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {W : Submodule K V} {n : ℕ} {e f : Fin n → V}

/-- Products of diagonal elements are diagonal. -/
theorem IsDiag.mul {a a' : GSpin Q} {t t' : Fin n → Kˣ} (ha : IsDiag Q W e f a t)
    (ha' : IsDiag Q W e f a' t') : IsDiag Q W e f (a * a') (t * t') := by
  refine ⟨fun w hw => by rw [map_mul, mul_apply_eq_comp, ha'.1 w hw, ha.1 w hw], fun i => ?_⟩
  simp only [map_mul, mul_apply_eq_comp, (ha'.2 i).1, (ha'.2 i).2, map_smul, (ha.2 i).1,
    (ha.2 i).2, smul_smul, Pi.mul_apply, Units.val_mul, mul_inv, mul_comm, and_self]

/-- Two diagonal elements with the same parameters have the same image in `SO(V)`. -/
theorem IsDiag.specP_eq (hF : IsHypFrame Q W e f) {a a' : GSpin Q} {t : Fin n → Kˣ}
    (ha : IsDiag Q W e f a t) (ha' : IsDiag Q W e f a' t) : specP Q a = specP Q a' :=
  LinearEquiv.toLinearMap_injective (hF.eq_of_scale ha.1 ha.2 ha'.1 ha'.2)

/-- Every family of parameters is that of a diagonal element of `GSpin(V)`. -/
theorem exists_isDiag [FiniteDimensional K V] (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q)
    (t : Fin n → Kˣ) : ∃ a : GSpin Q, IsDiag Q W e f a t := by
  let S : Submonoid (Fin n → Kˣ) :=
    { carrier := {t | ∃ a : GSpin Q, IsDiag Q W e f a t}
      one_mem' := ⟨1, isDiag_one⟩
      mul_mem' := fun ⟨_, ha⟩ ⟨_, ha'⟩ => ⟨_, ha.mul ha'⟩ }
  refine Submonoid.pi_mem_of_mulSingle_mem (H := S) t fun i => ?_
  have h : (hF.pairTorus i (t i) : V ≃ₗ[K] V) ∈ SOGrp Q := by
    rw [SOGrp_eq_specialOrthogonalGroup]
    exact TauCeti.QuadraticMap.hyperbolicPairTorus_mem_specialOrthogonalGroup _ _ _ _
  rw [← range_specP_eq_SOGrp hQ] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [IsDiag, ha]; exact hF.pairTorus_scale i (t i)⟩

end Algebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {V : Type*} [AddCommGroup V]
  [Module F V] [FiniteDimensional F V]
  {Q : QuadraticForm F V} {W : Submodule F V} {n : ℕ} {e f : Fin n → V}

/-- **The elements of the Levi subgroup close to `1` commute with every diagonal element**, with one
neighbourhood of `1` for all diagonal elements.  A diagonal element `a` commutes with the Levi
subgroup up to a sign (`CentralizerSign.exists_conj_eq_smul`).  As `F^×/F^{×2}` is finite, `a` and
`g b²` have the same image in `SO(V)`, with `b` diagonal and `g` in a finite set of diagonal
elements; the sign of `b²` is `1`, and that of `g` is a continuous function on the Levi subgroup.
For `F = ℝ`, `ℂ` the group `F^×/F^{×2}` is finite as well. -/
theorem exists_nhds_commute_of_isDiag (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q) :
    ∃ U ∈ 𝓝 (1 : GSpin Q), ∀ (a : GSpin Q) (t : Fin n → Fˣ), IsDiag Q W e f a t →
      ∀ y ∈ flagLevi (Q := Q) hF.frameBasis (wt n (finrank F W)), y ∈ U → Commute a y := by
  -- representatives `ε` of `(F^×/F^{×2})^n` and lifts of the corresponding diagonal elements
  have : Finite (Fˣ ⧸ Subgroup.square Fˣ) := finite_squareClassGroup_of_pAdicField F
  let ε : (Fin n → Fˣ ⧸ Subgroup.square Fˣ) → Fin n → Fˣ := fun c i => (c i).out
  choose g hg using fun c => hF.exists_isDiag hQ (ε c)
  -- `g y g⁻¹ y⁻¹ ≠ -1` for `y` close to `1`
  have h1 : ∀ c, ∀ᶠ y in 𝓝 (1 : GSpin Q),
      g c * y * (g c)⁻¹ * y⁻¹ = scalarGSpin Q (-1) → scalarGSpin Q (-1) = 1 := fun c => by
    by_cases h : scalarGSpin Q (-1 : Fˣ) = 1
    · exact .of_forall fun _ _ => h
    have hc : Continuous fun y : GSpin Q => g c * y * (g c)⁻¹ * y⁻¹ := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (x := 1) (y := scalarGSpin Q (-1 : Fˣ)) (by
      simpa using Ne.symm h)] with y hy h' using absurd h' hy
  refine ⟨_, Filter.eventually_all.2 h1, fun a t ha y hy hyU => ?_⟩
  let c : Fin n → Fˣ ⧸ Subgroup.square Fˣ := fun i => t i
  have h2 : ∀ i, ∃ s : Fˣ, t i = ε c i * s ^ 2 := fun i => by
    obtain ⟨s, hs⟩ := Subgroup.mem_square.1 (QuotientGroup.eq.1 (c i).out_eq')
    exact ⟨s, by rw [pow_two, ← hs]; simp [ε]⟩
  choose s hs using h2
  obtain ⟨b, hb⟩ := hF.exists_isDiag hQ s
  have hP : specP Q a = specP Q (g c) * specP Q b ^ 2 := by
    rw [← map_pow, ← map_mul, pow_two]
    refine ha.specP_eq hF ?_
    rw [show t = ε c * (s * s) from funext fun i => by rw [hs i, pow_two]; rfl]
    exact (hg c).mul (hb.mul hb)
  -- the representative `g c` commutes with `y`
  have h3 : Commute (g c) y := by
    obtain ⟨z, hz2, hz⟩ := CentralizerSign.exists_conj_eq_smul hQ ((hg c).commute_specP hF hy).symm
    have hz1 : scalarGSpin Q z = 1 := by
      rcases Units.eq_or_eq_neg_of_sq_eq_sq z 1 (by rw [hz2, one_pow]) with rfl | rfl
      · exact map_one _
      · exact hyU c (by rw [hz, mul_inv_cancel_right])
    rw [hz1, one_mul] at hz
    exact mul_inv_eq_iff_eq_mul.1 hz
  exact (CentralizerSign.signTrivial_of_lift hQ h3).mul
    (CentralizerSign.signTrivial_sq hQ (hb.commute_specP hF hy).symm)
    ⟨b ^ 2, map_pow _ _ _⟩ a hP

end IsHypFrame

end GSpinGGP
