/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsometryGrading
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-!
# Isometries commuting with `s` are bounded once normalized on the split part

Let `(V, Q)` be a nondegenerate quadratic space over a locally compact nontrivially normed field
`F`, `s` an endomorphism and `(b, wt, n)` a split grading for `s` (`IsIsometryGrading`), with a
vector `e_w` in each positive weight space `V_w`.  The isometries `h` of `Q` commuting with `s`,
preserving every `V_w` and with `ρ ≤ ‖h e_w‖ ≤ 1` for `1 ≤ w ≤ n` form a bounded set
(`exists_norm_le_of_isIsometryGrading`).

Proof.  Otherwise there are such `h_k` with `‖h_k‖ → ∞`; rescale to `c_k h_k` of norm in a fixed
shell (`c_k → 0`) and pass to a subsequence along which `c_k h_k → v` and `h_k e_w → z_w`, with
`v ≠ 0` and `‖z_w‖ ≥ ρ`.  The limit `v` commutes with `s`, preserves each `V_w`, and
`b(v x, v y) = lim c_k² b(x, y) = 0`.
* On `V_w`, `w > 0`: `v(s^j e_w) = lim c_k s^j (h_k e_w) = 0`, and the `s^j e_w` span the
  irreducible `V_w`.
* On `V_{−w}`: `b(s^j z_w, v y) = lim c_k b(s^j e_w, y) = 0`, the `s^j z_w` span `V_w`, and `V_{−w}`
  pairs only with `V_w`; so `v y = 0` by nondegeneracy.
* On `V_0`: `v(V_0)` is an `s`-stable totally isotropic subspace of `V_0`, hence `0`.
So `v = 0`, a contradiction.  The inverse is then bounded as well, being the adjoint
(`exists_norm_inv_le`).
-/

noncomputable section

open Module Submodule Set Filter Topology

namespace GSpinGGP

section Algebra

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {s : Module.End K V}

omit [Invertible (2 : K)] in
/-- The `s`-orbit of a nonzero vector of an `s`-irreducible invariant subspace spans it. -/
theorem span_orbit_eq_of_irred {X : Submodule K V} (hX : X ∈ s.invtSubmodule)
    (hirr : ∀ Y ∈ s.invtSubmodule, Y ≤ X → Y = ⊥ ∨ Y = X) {u : V} (hu : u ∈ X) (hu0 : u ≠ 0) :
    span K (range fun j : ℕ => (s ^ j) u) = X := by
  have hle : span K (range fun j : ℕ => (s ^ j) u) ≤ X := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    induction j with
    | zero => simpa using hu
    | succ j ih => show (s ^ (j + 1)) u ∈ X; rw [pow_succ']; exact hX ih
  refine ((hirr _ ?_ hle).resolve_left fun h => hu0 ?_)
  · rw [Module.End.mem_invtSubmodule, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨j + 1, ?_⟩
    show (s ^ (j + 1)) u = s ((s ^ j) u)
    rw [pow_succ']; rfl
  · have : u ∈ span K (range fun j : ℕ => (s ^ j) u) :=
      Submodule.subset_span ⟨0, by simp⟩
    rw [h] at this
    exact (Submodule.mem_bot K).1 this

/-- `b(bⱼ, y) = 0` for `y` of weight `u` when `wtⱼ + u ≠ 0`. -/
theorem bform_basis_eq_zero_of_mem_span {ι : Type*} {b : ι → V} {wt : ι → ℤ}
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) {j : ι} {u : ℤ}
    (hju : wt j + u ≠ 0) {y : V} (hy : y ∈ span K (b '' {i | wt i = u})) : bform Q (b j) y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact horth j i (by simp only [mem_ofPred_eq] at hi; rw [hi]; exact hju)
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul c x _ h => rw [map_smul, h, smul_zero]

end Algebra

section Analysis

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
variable [Invertible (2 : F)]
variable {Q : QuadraticForm F V} {s : Module.End F V}

/-- **Boundedness of the normalized centralizer** (see the module docstring). -/
theorem exists_norm_le_of_isIsometryGrading (hQ : (bform Q).Nondegenerate) {ι : Type*}
    [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ} {n : ℕ} (hg : IsIsometryGrading Q s ⊤ b wt n)
    (e : ℤ → V) (he : ∀ w : ℤ, 0 < w → w ≤ n → e w ∈ span F (b '' {i | wt i = w})) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ h : V →L[F] V, (∀ v, Q (h v) = Q v) → (∀ v, h (s v) = s (h v)) →
      (∀ w, ∀ v ∈ span F (b '' {i | wt i = w}), h v ∈ span F (b '' {i | wt i = w})) →
      (∀ w : ℤ, 0 < w → w ≤ n → ρ ≤ ‖h (e w)‖ ∧ ‖h (e w)‖ ≤ 1) → ‖h‖ ≤ C := by
  classical
  haveI : ProperSpace F := .of_locallyCompactSpace F
  haveI : ProperSpace V := FiniteDimensional.proper F V
  haveI : ProperSpace (V →L[F] V) := FiniteDimensional.proper F (V →L[F] V)
  set P : ℤ → Submodule F V := fun w => span F (b '' {i | wt i = w}) with hPdef
  by_contra hcon
  push Not at hcon
  choose H hiso hcomm hpres hnorm hbig using fun k : ℕ => hcon ((k : ℝ) + 1)
  obtain ⟨κ, hκ⟩ := NormedField.exists_one_lt_norm F
  have hH0 : ∀ k, ‖H k‖ ≠ 0 := fun k => ne_of_gt (lt_trans (by positivity) (hbig k))
  choose c hc0 hclt hcge _ using fun k => rescale_to_shell_semi_normed hκ one_pos (hH0 k)
  have hcbound : ∀ k, ‖c k‖ ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have h1 := hclt k
    rw [norm_smul] at h1
    have h2 := hbig k
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (c k)]
  have hctend : Tendsto c atTop (𝓝 0) :=
    squeeze_zero_norm hcbound tendsto_one_div_add_atTop_nhds_zero_nat
  -- the sequence and its compact range
  let X : ℕ → (V →L[F] V) × (Fin n → V) := fun k =>
    (c k • H k, fun w : Fin n => H k (e ((w : ℤ) + 1)))
  have hX : ∀ k, X k ∈ Metric.closedBall (0 : V →L[F] V) 1 ×ˢ Metric.closedBall (0 : Fin n → V) 1 :=
    fun k => ⟨by rw [mem_closedBall_zero_iff]; exact (hclt k).le, by
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w =>
        (hnorm k ((w : ℤ) + 1) (by omega) (by omega)).2⟩
  obtain ⟨⟨v, z⟩, -, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).tendsto_subseq hX
  have hv : Tendsto (fun k => c (φ k) • H (φ k)) atTop (𝓝 v) :=
    (continuous_fst.tendsto _).comp hlim
  have hz : ∀ w : Fin n, Tendsto (fun k => H (φ k) (e ((w : ℤ) + 1))) atTop (𝓝 (z w)) :=
    fun w => ((continuous_apply w).tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
  have hcφ : Tendsto (fun k => c (φ k)) atTop (𝓝 0) := hctend.comp hφ.tendsto_atTop
  have hvx : ∀ x, Tendsto (fun k => (c (φ k) • H (φ k)) x) atTop (𝓝 (v x)) := fun x =>
    ((continuous_eval_const x).tendsto v).comp hv
  have hscont : ∀ j : ℕ, Continuous (s ^ j) := fun j => LinearMap.continuous_of_finiteDimensional _
  -- the bilinear form is continuous
  have hBcont : Continuous fun p : V × V => bform Q p.1 p.2 := by
    haveI : IsModuleTopology F V := isModuleTopologyOfFiniteDimensional
    exact IsModuleTopology.continuous_bilinear_of_finite_left (R := F) (bform Q)
  have hBt : ∀ {f g : ℕ → V} {x y : V}, Tendsto f atTop (𝓝 x) → Tendsto g atTop (𝓝 y) →
      Tendsto (fun k => bform Q (f k) (g k)) atTop (𝓝 (bform Q x y)) := by
    intro f g x y hf hg'
    have h := (hBcont.tendsto (x, y)).comp (hf.prodMk_nhds hg')
    exact h
  have hcommj : ∀ k (j : ℕ) x, H k ((s ^ j) x) = (s ^ j) (H k x) := by
    intro k j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ']; exact (hcomm k _).trans (congrArg s (ih x))
  have hBH : ∀ k x y, bform Q (H k x) (H k y) = bform Q x y := fun k x y =>
    bform_map_map (s := (H k : Module.End F V)) (hiso k) x y
  -- (L1) `v` commutes with `s`
  have hvs : ∀ x, v (s x) = s (v x) := by
    intro x
    refine tendsto_nhds_unique (hvx (s x)) ?_
    have e1 : (fun k => (c (φ k) • H (φ k)) (s x)) = fun k => s ((c (φ k) • H (φ k)) x) :=
      funext fun k => by simp [hcomm, map_smul]
    rw [e1]
    exact ((hscont 1).tendsto _ |>.comp (hvx x) : _)
  -- (L2) `v` preserves the weight spaces
  have hvP : ∀ w, ∀ x ∈ P w, v x ∈ P w := fun w x hx =>
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (hvx x)
      (Eventually.of_forall fun k => (P w).smul_mem _ (hpres _ w x hx))
  -- (L3) `b(v x, v y) = 0`
  have hvB : ∀ x y, bform Q (v x) (v y) = 0 := by
    intro x y
    refine tendsto_nhds_unique (hBt (hvx x) (hvx y)) ?_
    have e1 : (fun k => bform Q ((c (φ k) • H (φ k)) x) ((c (φ k) • H (φ k)) y)) =
        fun k => c (φ k) * c (φ k) * bform Q x y := funext fun k => by
      simp only [ContinuousLinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hBH]
      ring
    rw [e1]
    simpa using (hcφ.mul hcφ).mul_const (bform Q x y)
  -- (L4) `v` kills the `s`-orbits of the `e_w`
  have hve : ∀ (w : Fin n) (j : ℕ), v ((s ^ j) (e ((w : ℤ) + 1))) = 0 := by
    intro w j
    refine tendsto_nhds_unique (hvx _) ?_
    have e1 : (fun k => (c (φ k) • H (φ k)) ((s ^ j) (e ((w : ℤ) + 1)))) =
        fun k => c (φ k) • (s ^ j) (H (φ k) (e ((w : ℤ) + 1))) :=
      funext fun k => by rw [ContinuousLinearMap.smul_apply, hcommj]
    rw [e1]
    simpa using hcφ.smul (((hscont j).tendsto _).comp (hz w))
  -- (L5) `b(s^j z_w, v y) = 0`
  have hvz : ∀ (w : Fin n) (j : ℕ) y, bform Q ((s ^ j) (z w)) (v y) = 0 := by
    intro w j y
    refine tendsto_nhds_unique (hBt (((hscont j).tendsto _).comp (hz w)) (hvx y)) ?_
    have e1 : (fun k => bform Q ((s ^ j) (H (φ k) (e ((w : ℤ) + 1))))
        ((c (φ k) • H (φ k)) y)) = fun k => c (φ k) * bform Q ((s ^ j) (e ((w : ℤ) + 1))) y :=
      funext fun k => by
        rw [ContinuousLinearMap.smul_apply, map_smul, ← hcommj, hBH, smul_eq_mul]
    rw [Function.comp_def, e1]
    simpa using hcφ.mul_const _
  -- nonvanishing of the limits
  have hvne : v ≠ 0 := by
    intro hv0
    have := ge_of_tendsto ((continuous_norm.tendsto v).comp hv)
      (Eventually.of_forall fun k => hcge (φ k))
    rw [hv0, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  have hzP : ∀ w : Fin n, z w ∈ P ((w : ℤ) + 1) := fun w =>
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (hz w)
      (Eventually.of_forall fun k => hpres _ _ _ (he _ (by omega) (by omega)))
  have hzne : ∀ w : Fin n, z w ≠ 0 := by
    intro w hw0
    have := ge_of_tendsto ((continuous_norm.tendsto _).comp (hz w))
      (Eventually.of_forall fun k => (hnorm (φ k) ((w : ℤ) + 1) (by omega) (by omega)).1)
    rw [hw0, norm_zero] at this
    exact absurd this (not_le.2 hρ)
  have hene : ∀ w : Fin n, e ((w : ℤ) + 1) ≠ 0 := by
    intro w hw0
    have := (hnorm 0 ((w : ℤ) + 1) (by omega) (by omega)).1
    rw [hw0, map_zero, norm_zero] at this
    exact absurd this (not_le.2 hρ)
  have horbit : ∀ (w : Fin n) {u : V}, u ∈ P ((w : ℤ) + 1) → u ≠ 0 →
      span F (range fun j : ℕ => (s ^ j) u) = P ((w : ℤ) + 1) := fun w u hu hu0 =>
    span_orbit_eq_of_irred (hg.invt _) (hg.irred _ (by omega)) hu hu0
  -- `v` vanishes on the basis
  have hvb : ∀ i, v (b i) = 0 := by
    intro i
    rcases lt_trichotomy (wt i) 0 with hneg | hzero | hpos
    · -- weight `−w`
      have hle := hg.neg_le i
      set w : Fin n := ⟨(-wt i - 1).toNat, by omega⟩ with hw
      have hww : (w : ℤ) + 1 = -wt i := by simp only [hw]; omega
      have hy := hvP (wt i) (b i) (Submodule.subset_span ⟨i, rfl, rfl⟩)
      refine hQ.1 _ fun x => ?_
      rw [bform_comm]
      have hfun : (bform Q).flip (v (b i)) = 0 := by
        refine b.ext fun j => ?_
        change bform Q (b j) (v (b i)) = 0
        by_cases hj : wt j + wt i = 0
        · have hbj : b j ∈ P ((w : ℤ) + 1) :=
            Submodule.subset_span ⟨j, by simp only [mem_ofPred_eq]; omega, rfl⟩
          rw [← horbit w (hzP w) (hzne w)] at hbj
          refine Submodule.span_induction (p := fun x _ => bform Q x (v (b i)) = 0) ?_ ?_
            ?_ ?_ hbj
          · rintro _ ⟨l, rfl⟩; exact hvz w l (b i)
          · simp
          · intro x y _ _ h1 h2; rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
          · intro a x _ h; rw [map_smul, LinearMap.smul_apply, h, smul_zero]
        · exact bform_basis_eq_zero_of_mem_span hg.orth hj hy
      exact congr($hfun x)
    · -- weight `0`
      have hY : (P 0).map (v : V →ₗ[F] V) = ⊥ := by
        refine hg.aniso _ ?_ ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          refine ⟨s x, hg.invt 0 hx, ?_⟩
          simp only [ContinuousLinearMap.coe_coe]; exact hvs x
        · rintro _ ⟨x, hx, rfl⟩; exact hvP 0 x hx
        · rintro _ ⟨x, -, rfl⟩
          rw [← bform_self]; exact hvB x x
      have : v (b i) ∈ (P 0).map (v : V →ₗ[F] V) :=
        ⟨b i, Submodule.subset_span ⟨i, hzero, rfl⟩, rfl⟩
      rw [hY] at this
      exact (Submodule.mem_bot F).1 this
    · -- weight `w > 0`
      have hle := hg.wt_le i
      set w : Fin n := ⟨(wt i - 1).toNat, by omega⟩ with hw
      have hww : (w : ℤ) + 1 = wt i := by simp only [hw]; omega
      have hbi : b i ∈ P ((w : ℤ) + 1) := Submodule.subset_span ⟨i, hww.symm, rfl⟩
      rw [← horbit w (he _ (by omega) (by omega)) (hene w)] at hbi
      refine Submodule.span_induction (p := fun x _ => v x = 0) ?_ ?_ ?_ ?_ hbi
      · rintro _ ⟨l, rfl⟩; exact hve w l
      · simp
      · intro x y _ _ h1 h2; rw [map_add, h1, h2, add_zero]
      · intro a x _ h; rw [map_smul, h, smul_zero]
  refine hvne (ContinuousLinearMap.coe_injective (b.ext fun i => ?_))
  simpa using hvb i

omit [LocallyCompactSpace F] in
/-- **Inverses of isometries are bounded by the isometries**: the inverse of an isometry `h` is
its adjoint `h⁻¹ x = b^♯⁻¹(b(x, h ·))`, which depends linearly, hence continuously, on `h`. -/
theorem exists_norm_inv_le [CompleteSpace F] (hQ : (bform Q).Nondegenerate) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : V ≃ₗ[F] V, (∀ v, Q (h v) = Q v) →
      ‖LinearMap.toContinuousLinearMap (h.symm : V →ₗ[F] V)‖ ≤
        K * ‖LinearMap.toContinuousLinearMap (h : V →ₗ[F] V)‖ := by
  set D := (bform Q).toDual hQ
  let Φ : (V →ₗ[F] V) →ₗ[F] (V →ₗ[F] V) :=
    LinearMap.llcomp F V (Module.Dual F V) V D.symm.toLinearMap ∘ₗ
      (LinearMap.llcomp F V (Module.Dual F V) (Module.Dual F V)).flip D.toLinearMap ∘ₗ
        Module.Dual.transpose
  have hΦ : ∀ h : V ≃ₗ[F] V, (∀ v, Q (h v) = Q v) → Φ h = h.symm := by
    intro h hh
    refine LinearMap.ext fun x => D.injective (LinearMap.ext fun y => ?_)
    change D (D.symm (Module.Dual.transpose (h : V →ₗ[F] V) (D x))) y = D (h.symm x) y
    rw [LinearEquiv.apply_symm_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def]
    conv_rhs => rw [← bform_map_map (s := (h : Module.End F V)) hh]
    simp
  let Ψ : (V →L[F] V) →ₗ[F] (V →L[F] V) :=
    (LinearMap.toContinuousLinearMap : (V →ₗ[F] V) ≃ₗ[F] (V →L[F] V)).toLinearMap ∘ₗ Φ ∘ₗ
      (LinearMap.toContinuousLinearMap : (V →ₗ[F] V) ≃ₗ[F] (V →L[F] V)).symm.toLinearMap
  refine ⟨‖LinearMap.toContinuousLinearMap Ψ‖, norm_nonneg _, fun h hh => ?_⟩
  have e : LinearMap.toContinuousLinearMap Ψ (LinearMap.toContinuousLinearMap (h : V →ₗ[F] V)) =
      LinearMap.toContinuousLinearMap (h.symm : V →ₗ[F] V) := by
    change LinearMap.toContinuousLinearMap (Φ (LinearMap.toContinuousLinearMap.symm
      (LinearMap.toContinuousLinearMap (h : V →ₗ[F] V)))) = _
    rw [LinearEquiv.symm_apply_apply, hΦ h hh]
  rw [← e]
  exact (LinearMap.toContinuousLinearMap Ψ).le_opNorm _

end Analysis

end GSpinGGP
