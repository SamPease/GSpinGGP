/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsometryGradingBound
import GSpinGGP.TraceFormula.RegularCentralizer
import GSpinGGP.GGP.LatticeK

/-!
# The minimal Levi subgroup `M(x)` of a regular semisimple element

For `x ∈ G_reg(F)`, `G = GSpin(W) × GSpin(V)`, the split gradings of `P(x_W)` and `P(x_V)`
(`exists_isIsometryGrading`) give a reduced Levi datum `L` with `x ∈ L.M` and `G_x(F)` compact
modulo `A_M(F)` (`exists_isMx_aux`; Beuzart-Plessis, Astérisque 418, §5.2; Waldspurger, Compos.
Math. 146 (2010), §2.3).  This is `ReducedLeviDatum.exists_isMx` (`TraceFormula/ThetaFBP.lean`).

* `x ∈ M`: `P(x)` preserves the weight spaces of the gradings.
* Reduced: the weight-`0` spaces carry no `P(x)`-stable isotropic line, and `P(x)` has
  determinant `1` on them (determinant duality of the other weight spaces), so they are not
  hyperbolic planes (`not_isHypPlane_wtSpan_zero`).
* Compactness: for `g ∈ G_x(F)` there is `a ∈ A_M(F) ∩ G_x(F)` (the square of a cocharacter lift,
  `exists_wtScalar_normalize`) with `P(a g)` normalized on one vector of each positive weight
  space; then `P(a g)` is bounded (`exists_norm_le_of_isIsometryGrading`), and the bounded part of
  `G(F)` is compact modulo the central scalars (`exists_isCompact_lift`).
-/

noncomputable section

open Module Submodule Set Filter Topology

namespace GSpinGGP

section Diag

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {ι : Type*} {b : Basis ι F V} {wt : ι → ℤ}

/-- An element acting on each basis vector `bⱼ` by `t(wtⱼ)` acts on the weight space `V_w` by
`t(w)`. -/
theorem apply_of_mem_wtSpan_of_diag {f : V →ₗ[F] V} {t : ℤ → F}
    (hf : ∀ j, f (b j) = t (wt j) • b j) {w : ℤ} {v : V} (hv : v ∈ wtSpan b wt w) :
    f v = t w • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, hj, rfl⟩ := hv
    rw [hf, show wt j = w from hj]
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
  | smul c x _ h => rw [map_smul, h, smul_comm]

omit [AddCommGroup V] [Module F V] in
/-- A homogeneous vector lies in its weight space. -/
theorem mem_wtSpan_of_isHomog {V : Type*} [AddCommGroup V] [Module F V] {b : Basis ι F V}
    {x : V} {w : ℤ} (hx : IsHomog b wt x w) : x ∈ wtSpan b wt w :=
  b.mem_span_image.2 fun i hi => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hi) (hx i h)

/-- `∑ᵢ f(wtᵢ) = 0` for an odd `f` when the weights `w` and `−w` have the same multiplicity. -/
theorem sum_odd_wt_eq_zero {ι : Type*} [Fintype ι] {wt : ι → ℤ}
    (hcard : ∀ w, Fintype.card {i // wt i = -w} = Fintype.card {i // wt i = w}) (f : ℤ → ℤ)
    (hf : ∀ w, f (-w) = -f w) : ∑ i, f (wt i) = 0 := by
  classical
  have hcard' : ∀ w, (Finset.univ.filter fun i => wt i = -w).card =
      (Finset.univ.filter fun i => wt i = w).card := fun w => by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, hcard]
  have hf0 : f 0 = 0 := by have := hf 0; rw [neg_zero] at this; omega
  rw [Finset.sum_comp]
  refine Finset.sum_involution (fun w _ => -w) (fun w _ => ?_) (fun w _ hne => ?_)
    (fun w hw => ?_) (fun w _ => neg_neg w)
  · rw [hcard', hf, smul_neg, add_neg_cancel]
  · intro h
    have : w = 0 := by omega
    subst this
    exact hne (by rw [hf0, smul_zero])
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw
    have hpos : 0 < (Finset.univ.filter fun i => wt i = -w).card := by
      rw [hcard']
      exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩

end Diag

section Normalize

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
variable {Q : QuadraticForm F V}
variable {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ} {n : ℕ}

/-- **Normalizing an element of the centralizer by the split centre**: for a split grading of
`P(x₀)`, there is `R` such that every `y` commuting with `x₀` and preserving the weight spaces has
`a ∈ wtScalar` commuting with `x₀` with `glMaxNorm (P(a y)) ≤ R`.  Here `a = T²`, `T` a lift of
the cocharacter `ϖ^{m(w)}` on `V_w` (`m` odd), chosen so that `P(a y) e_w` has norm in
`[‖ϖ‖², 1)` for a fixed vector `e_w` of each positive weight space
(`exists_norm_le_of_isIsometryGrading`); `T x₀ T⁻¹ = ±x₀`, so `T²` commutes with `x₀`. -/
theorem exists_wtScalar_normalize (hQ : IsNondeg Q) (x0 : GSpin Q)
    (hg : IsIsometryGrading Q (specP Q x0 : Module.End F V) ⊤ b wt n) :
    ∃ R : ℝ, ∀ y : GSpin Q, Commute y x0 →
      (∀ w, ∀ v ∈ wtSpan b wt w, specP Q y v ∈ wtSpan b wt w) →
      ∃ a ∈ wtScalar Q b wt, Commute a x0 ∧ glMaxNorm (specP Q (a * y)) ≤ R := by
  classical
  have hwg : IsWtGrading Q b wt n := ⟨hg.orth, hg.sum_wt, hg.wt_le, hg.exists_wt_eq⟩
  have hcard := fun w => (hwg.isFlagSplitting_flag hQ).card_wt_neg hQ w
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one F
  have hϖne : ϖ ≠ 0 := norm_pos_iff.1 hϖ0
  set ρ : ℝ := ‖ϖ‖ ^ 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρdef]; nlinarith
  let e : ℤ → V := fun w => if h : ∃ i, wt i = w then b h.choose else 0
  have he' : ∀ w : ℤ, 0 < w → w ≤ n → e w ∈ wtSpan b wt w ∧ e w ≠ 0 := by
    intro w h1 h2
    have hex : ∃ i, wt i = w := hg.exists_wt_eq w h1 h2
    simp only [e, dif_pos hex]
    exact ⟨Submodule.subset_span ⟨hex.choose, hex.choose_spec, rfl⟩, b.ne_zero _⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_isIsometryGrading hQ hg e (fun w h1 h2 => (he' w h1 h2).1)
    hρ0
  obtain ⟨K, hK0, hK⟩ := exists_norm_inv_le (Q := Q) hQ
  refine ⟨max 1 (max C (K * C)), fun y hyx hyP => ?_⟩
  -- the scaling exponents
  have hm : ∀ w : ℤ, ∃ m : ℤ, 0 < w → w ≤ n → ρ ^ m * ‖specP Q y (e w)‖ ∈ Ico ρ 1 := by
    intro w
    by_cases hw : 0 < w ∧ w ≤ n
    · have hr : 0 < ‖specP Q y (e w)‖ :=
        norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (he' w hw.1 hw.2).2)
      obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hr (one_lt_inv_iff₀.2 ⟨hρ0, hρ1⟩)
      refine ⟨k + 1, fun _ _ => ⟨?_, ?_⟩⟩
      · rw [inv_zpow'] at hk1
        calc ρ = ρ ^ (k + 1) * ρ ^ (-k) := by
              rw [← zpow_add₀ hρ0.ne']; simp
          _ ≤ ρ ^ (k + 1) * ‖specP Q y (e w)‖ := by gcongr
      · rw [inv_zpow'] at hk2
        calc ρ ^ (k + 1) * ‖specP Q y (e w)‖ < ρ ^ (k + 1) * ρ ^ (-(k + 1)) := by gcongr
          _ = 1 := by rw [← zpow_add₀ hρ0.ne']; simp
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose M hM using hm
  let mf : ℤ → ℤ := fun w => if 0 < w then M w else if w < 0 then -M (-w) else 0
  have hmf : ∀ w, mf (-w) = -mf w := by
    intro w
    rcases lt_trichotomy w 0 with h | h | h
    · simp only [mf, if_neg (show ¬ 0 < w by omega), if_pos h, if_pos (show 0 < -w by omega)]
      ring
    · subst h; simp [mf]
    · simp only [mf, if_pos h, if_neg (show ¬ 0 < -w by omega), if_pos (show -w < 0 by omega),
        neg_neg]
  have horth' : ∀ i j, mf (wt i) + mf (wt j) ≠ 0 → bform Q (b i) (b j) = 0 := fun i j h =>
    hg.orth i j fun h' => h (by rw [show wt j = -wt i by omega, hmf]; ring)
  have hsum' : ∑ j, mf (wt j) = 0 := sum_odd_wt_eq_zero hcard mf hmf
  obtain ⟨T, hT⟩ := exists_cochar_lift_of_orth hQ horth' hsum' hϖne
  have hTw : ∀ w, ∀ v ∈ wtSpan b wt w, specP Q T v = ϖ ^ mf w • v := fun w v hv =>
    apply_of_mem_wtSpan_of_diag (f := (specP Q T : V →ₗ[F] V)) (t := fun w => ϖ ^ mf w) hT hv
  have haw : ∀ w, ∀ v ∈ wtSpan b wt w, specP Q (T * T) v = (ϖ ^ mf w * ϖ ^ mf w) • v := by
    intro w v hv
    rw [map_mul, mul_apply_eq_comp, hTw w v hv, map_smul, hTw w v hv, smul_smul]
  have haS : T * T ∈ wtScalar Q b wt :=
    ⟨fun w => ϖ ^ mf w * ϖ ^ mf w, by simp [mf], fun j =>
      haw _ _ (Submodule.subset_span ⟨j, rfl, rfl⟩)⟩
  -- `T²` commutes with `x₀`
  have hx0w : ∀ w, ∀ v ∈ wtSpan b wt w, specP Q x0 v ∈ wtSpan b wt w := fun w v hv => hg.invt w hv
  have hTs : Commute (specP Q T) (specP Q x0) := by
    refine LinearEquiv.toLinearMap_injective (b.ext fun j => ?_)
    have hbj : b j ∈ wtSpan b wt (wt j) := Submodule.subset_span ⟨j, rfl, rfl⟩
    change specP Q T (specP Q x0 (b j)) = specP Q x0 (specP Q T (b j))
    rw [hTw _ _ (hx0w _ _ hbj), hTw _ _ hbj, map_smul]
  obtain ⟨c, hc2, hcT⟩ := CentralizerSign.exists_conj_eq_smul hQ hTs
  have hax : Commute (T * T) x0 := by
    have h1 : T * x0 = scalarGSpin Q c * x0 * T := by
      rw [← hcT]; group
    have h2 : scalarGSpin Q c * scalarGSpin Q c = 1 := by
      rw [← map_mul, ← sq, hc2, map_one]
    change T * T * x0 = x0 * (T * T)
    calc T * T * x0 = T * (scalarGSpin Q c * x0 * T) := by rw [mul_assoc, h1]
      _ = scalarGSpin Q c * (T * x0) * T := by
          rw [← mul_assoc, ← mul_assoc, ← (scalarGSpin_commute Q c T).eq]; group
      _ = x0 * (T * T) := by
          rw [h1, ← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc]
  refine ⟨T * T, haS, hax, ?_⟩
  -- the bound
  set h := specP Q (T * T * y) with hhdef
  have hcomm : ∀ v, h (specP Q x0 v) = specP Q x0 (h v) := fun v => by
    have := congrArg (fun g => specP Q g v) ((hax.mul_left hyx).eq)
    simp only [map_mul, mul_apply_eq_comp] at this
    simp only [hhdef, map_mul, mul_apply_eq_comp]
    exact this
  have hpres : ∀ w, ∀ v ∈ wtSpan b wt w, h v ∈ wtSpan b wt w := fun w v hv => by
    rw [hhdef, map_mul, mul_apply_eq_comp, haw w _ (hyP w v hv)]
    exact Submodule.smul_mem _ _ (hyP w v hv)
  have hnorm : ∀ w : ℤ, 0 < w → w ≤ n → ρ ≤ ‖h (e w)‖ ∧ ‖h (e w)‖ ≤ 1 := by
    intro w h1 h2
    have hv := hyP w _ (he' w h1 h2).1
    have hmw : mf w = M w := if_pos h1
    rw [hhdef, map_mul, mul_apply_eq_comp, haw w _ hv, norm_smul, norm_mul, norm_zpow, hmw,
      ← mul_zpow, ← sq]
    exact ⟨(hM w h1 h2).1, (hM w h1 h2).2.le⟩
  have h1 : ‖LinearMap.toContinuousLinearMap (h : V →ₗ[F] V)‖ ≤ C :=
    hC (LinearMap.toContinuousLinearMap (h : V →ₗ[F] V)) (specP_isometry _) hcomm hpres hnorm
  have h2 := hK h (specP_isometry _)
  unfold glMaxNorm
  refine max_le_max le_rfl (max_le_max h1 ?_)
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hK0)

end Normalize

end GSpinGGP
