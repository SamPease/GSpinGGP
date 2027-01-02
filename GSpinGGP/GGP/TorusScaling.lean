/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.MirabolicTriple

/-!
# The one-parameter torus scaling `λ`

For a GGP datum `(W, V, r, ν)`, `V = W ⊕ ⟨z_r, …, z_{-r}⟩`, the element of the split torus of
`SO(V)` which fixes `W` and multiplies `z_j` by `u^j` multiplies the additive character `λ` of
`H = GSpin(W) ⋉ N` by `u` under conjugation (Thesis §9.1; Beuzart-Plessis, Astérisque 418, proof of
Prop. 7.1.1, p. 160, and Lemma 7.1.2(ii), pp. 161–162).

* `GGPData.IsTorusScaling u S`: `S ∈ GSpin(V)` acts on `V` by this element.
* `GGPData.IsTorusScaling.conj_mem_H`, `GGPData.IsTorusScaling.lam_conj`: `(1, S)` normalizes `H`,
  and `λ(a h a⁻¹) = u λ(h)` for `a = (1, S)`.
* `GGPData.torusScaling : Kˣ →* G`: a one-parameter subgroup `t ↦ a(t)` of such elements, the lift
  to `GSpin(V)` of `diag(t^r, …, t) ∈ GL(⟨z_r, …, z_1⟩)`; `GGPData.lam_conj_torusScaling`.
* `GGPData.flagParabolic`: the parabolic subgroup `P` of `G` stabilizing `Z_•`; it contains `a(t)`.

Everything here holds over any field with `2` invertible, so in the non-archimedean, real and
complex cases alike.
-/

noncomputable section

open Module QuadraticMap

namespace GSpinGGP

namespace GGPData

variable {K : Type*} [Field K] [Invertible (2 : K)] {d : GGPData K}

variable (d) in
/-- `S ∈ GSpin(V)` fixes `W` and multiplies `z_j` by `u^j`, `-r ≤ j ≤ r`.  Unified: any field with
`2` invertible. -/
structure IsTorusScaling (u : Kˣ) (S : GSpin d.QV) : Prop where
  apply_inl : ∀ w, specP d.QV S (w, 0) = (w, 0)
  apply_zV : ∀ j : ℤ, |j| ≤ d.r → specP d.QV S (d.zV j) = ((u ^ j : Kˣ) : K) • d.zV j

namespace IsTorusScaling

variable {u : Kˣ} {S : GSpin d.QV}

theorem inv (hS : d.IsTorusScaling u S) : d.IsTorusScaling u⁻¹ S⁻¹ := by
  have h : ∀ v w, specP d.QV S v = w → specP d.QV S⁻¹ w = v := fun v w hvw => by
    rw [← hvw, ← specP_mul_apply, inv_mul_cancel, map_one]; rfl
  refine ⟨fun w => h _ _ (hS.apply_inl w), fun j hj => h _ _ ?_⟩
  rw [map_smul, hS.apply_zV j hj, smul_smul, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow,
    Units.val_one, one_smul]

/-- `S` preserves the flag `⟨z_r⟩ ⊂ ⋯ ⊂ ⟨z_r, …, z_1⟩`. -/
theorem mem_flagStab (hS : d.IsTorusScaling u S) : S ∈ flagStab d.flag := by
  refine mem_flagStab_iff.2 fun i v hv => ?_
  refine Submodule.span_induction
    (p := fun v _ => specP d.QV S v ∈ d.flag.sub i) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    have hi : (i : ℕ) < d.r + 1 := i.isLt
    have hj := j.isLt
    rw [hS.apply_zV _ (by rw [abs_le]; constructor <;> omega)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- `S` commutes with `GSpin(W)`. -/
theorem commute_incl (hS : d.IsTorusScaling u S) (a : GSpin d.QW) :
    S * d.incl a = d.incl a * S :=
  GSpin.commute_map_of_specP_eq _ _ (fun w => by exact hS.apply_inl w) a

/-- `a = (1, S)` normalizes `H`. -/
theorem conj_mem_H (hS : d.IsTorusScaling u S) {g : ↥d.G} (hg : g ∈ d.H) :
    d.inr S * g * (d.inr S)⁻¹ ∈ d.H :=
  d.inr_conj_mem_H hS.mem_flagStab hS.commute_incl hg

/-- `a = (1, S)` normalizes `H`. -/
theorem inr_mem_normalizer (hS : d.IsTorusScaling u S) :
    d.inr S ∈ Subgroup.normalizer (d.H : Set ↥d.G) := by
  refine Subgroup.mem_normalizer_iff.2 fun h => ⟨hS.conj_mem_H, fun hh => ?_⟩
  have := hS.inv.conj_mem_H hh
  rw [map_inv] at this
  convert this using 1
  group

/-- `λ(a h a⁻¹) = u λ(h)` for `a = (1, S)`: the `i`-th term of `λ` is multiplied by
`u^{i+1} u^{-i}`. -/
theorem lam_conj (hS : d.IsTorusScaling u S) {h k : ↥d.H}
    (hk : (k : ↥d.G) = d.inr S * h * (d.inr S)⁻¹) : d.lam k = u * d.lam h := by
  have hn : d.nPart k = S * d.nPart h * S⁻¹ := by
    rw [hk, d.inr_conj_eq hS.commute_incl, nPart, map_mul d.fst, map_mul d.snd, snd_diag, snd_inr,
      fst_diag, show d.fst (d.inr (S * d.nPart h * S⁻¹)) = 1 from rfl, mul_one, inv_mul_cancel_left]
  unfold lam
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [hn, ← bform_specP S⁻¹, ← specP_mul_apply,
    show S⁻¹ * (S * d.nPart h * S⁻¹) = d.nPart h * S⁻¹ by group, specP_mul_apply,
    hS.inv.apply_zV _ (by rw [abs_le]; constructor <;> omega),
    hS.inv.apply_zV _ (by rw [abs_le]; constructor <;> omega), map_smul, map_smul,
    map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, ← Units.val_mul, ← zpow_add]
  congr 2
  rw [show (i : ℤ) + (-(i : ℤ) - 1) = -1 by ring, zpow_neg_one, inv_inv]

end IsTorusScaling

variable (d)

/-- **The one-parameter subgroup `t ↦ a(t)`** of `G` with `λ(a(t) h a(t)⁻¹) = t λ(h)`
(Thesis §9.1; Beuzart-Plessis, Astérisque 418, §7.1, p. 160): `a(t) = (1, S(t))`, `S(t)` the lift to
`GSpin(V)` of `diag(t^r, …, t) ∈ GL(⟨z_r, …, z_1⟩)`, which fixes `W` and multiplies `z_j` by `t^j`.
An element acting diagonally on the `z_j` and trivially on `W` and `z_0` has this property only if
it acts on `V` as `S(t)`, so `a` is determined up to the centre, which does not change conjugation.
Unified: any field with `2` invertible. -/
def torusScaling : Kˣ →* ↥d.G :=
  d.inr.comp ((glLift d.nondeg_QV d.isHypFrame_flag).comp
    (Matrix.GeneralLinearGroup.diagonal.comp
      (MonoidHom.pi fun k : Fin d.r => powMonoidHom (d.r - (k : ℕ)))))

/-- The second component of `a(t)` fixes `W` and multiplies `z_j` by `t^j`. -/
theorem isTorusScaling_torusScaling (t : Kˣ) :
    d.IsTorusScaling t (glLift d.nondeg_QV d.isHypFrame_flag
      (Matrix.GeneralLinearGroup.diagonal fun k : Fin d.r => t ^ (d.r - (k : ℕ)))) := by
  refine ⟨fun w => specP_glLift_of_mem _ _ _ (d.inl_mem_orthFrame w), fun j hj => ?_⟩
  have hj' := abs_le.1 hj
  rcases lt_trichotomy j 0 with h | rfl | h
  · -- `z_j = 2ν f_{r+j}`
    have hk : ((j + d.r).toNat) < d.r := by omega
    have h2 : (2 * (d.ν : K)) ≠ 0 := mul_ne_zero (Invertible.ne_zero 2) d.ν.ne_zero
    have hz : d.zV j = (2 * (d.ν : K)) • d.flagF ⟨_, hk⟩ := by
      rw [flagF, smul_smul, mul_inv_cancel₀ h2, one_smul]; congr 1; simp only; omega
    rw [hz, map_smul, specP_glLift_f, Finset.sum_eq_single ⟨_, hk⟩ (fun i _ hi => by
      simp [Matrix.GeneralLinearGroup.diagonal, hi.symm]) (by simp), smul_comm]
    have e : t ^ j = (t ^ (d.r - (j + d.r).toNat))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]; congr 1; omega
    rw [e]
    simp [Matrix.GeneralLinearGroup.diagonal]
  · rw [specP_glLift_of_mem _ _ _ d.zV_zero_mem_orthFrame, zpow_zero, Units.val_one, one_smul]
  · -- `z_j = e_{r-j}`
    have hk : ((d.r : ℤ) - j).toNat < d.r := by omega
    have hz : d.zV j = d.flagE ⟨_, hk⟩ := by rw [flagE]; congr 1; simp only; omega
    rw [hz, specP_glLift_e, Finset.sum_eq_single ⟨_, hk⟩ (fun i _ hi => by
      simp [Matrix.GeneralLinearGroup.diagonal, hi]) (by simp)]
    have e : t ^ j = t ^ (d.r - ((d.r : ℤ) - j).toNat) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [e]
    simp [Matrix.GeneralLinearGroup.diagonal]

/-- **`λ(a(t) h a(t)⁻¹) = t λ(h)`** (Thesis §9.1; Beuzart-Plessis, Astérisque 418, §7.1). -/
theorem lam_conj_torusScaling (t : Kˣ) {h k : ↥d.H}
    (hk : (k : ↥d.G) = d.torusScaling t * h * (d.torusScaling t)⁻¹) : d.lam k = t * d.lam h :=
  (d.isTorusScaling_torusScaling t).lam_conj hk

/-- The parabolic subgroup `P = GSpin(W) × P_V` of `G`, `P_V` the stabilizer of the flag `Z_•`
(Thesis §5.2). -/
abbrev flagParabolic : Subgroup ↥d.G :=
  d.whittB ((IsWtGrading.zero d.QW (Pi.basisFun K (Fin d.m))).flag d.nondeg) d.flag

theorem torusScaling_mem_flagParabolic (t : Kˣ) : d.torusScaling t ∈ d.flagParabolic :=
  ⟨by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial,
    (d.isTorusScaling_torusScaling t).mem_flagStab⟩

end GGPData

end GSpinGGP
