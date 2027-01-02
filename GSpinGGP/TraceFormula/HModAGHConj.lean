/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusScaling
import GSpinGGP.TraceFormula.WeakCartan
import GSpinGGP.TraceFormula.XiIntegrableH
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Conjugation on `H/A_{G,H}` by the normalizer of `H`

* `GGPData.conjHmodAGH`: an element `x` of the normalizer of `H(F)` in `G(F)` acts on
  `H(F)/A_{G,H}(F)` by `h ↦ x h x⁻¹`, since `A_{G,H}` is central.
* `GGPData.isTorusScaling_iff`: `S ∈ GSpin(V)` scales `z_j` by `u^j` iff it acts on `V` by the torus
  element `a(τ)`, `τ_k = u^{k+1}`.

The construction is the same over every local field; the binder is that of `HmodAGH`.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- Conjugation by an element of the normalizer of `H(F)` fixes `A_{G,H}(F)`. -/
private theorem map_normalizerConj_AGHinH (x : ↥(Subgroup.normalizer (d.H : Set ↥d.G))) :
    d.AGHinH.map (d.H.normalizerConj x).toMulEquiv.toMonoidHom = d.AGHinH := by
  have hfix : ∀ h ∈ d.AGHinH, d.H.normalizerConj x h = h := fun h hh => Subtype.ext (by
    rw [Subgroup.coe_normalizerConj_apply,
      Subgroup.mem_center_iff.1 (d.AGH_le_center (Subgroup.mem_subgroupOf.1 hh))]
    exact mul_inv_cancel_right _ _)
  ext h
  constructor
  · rintro ⟨h', hh', rfl⟩
    exact (hfix h' hh').symm ▸ hh'
  · exact fun hh => ⟨h, hh, hfix h hh⟩

/-- The automorphism `h ↦ x h x⁻¹` of `H(F)/A_{G,H}(F)`, for `x` in the normalizer of `H(F)`. -/
def conjHmodAGH (x : ↥(Subgroup.normalizer (d.H : Set ↥d.G))) : d.HmodAGH ≃ₜ* d.HmodAGH :=
  (d.H.normalizerConj x).quotientCongr d.AGHinH d.AGHinH (map_normalizerConj_AGHinH x)

theorem conjHmodAGH_mk (x : ↥(Subgroup.normalizer (d.H : Set ↥d.G))) (h : ↥d.H) :
    conjHmodAGH x (QuotientGroup.mk h) = QuotientGroup.mk (d.H.normalizerConj x h) :=
  (d.H.normalizerConj x).quotientCongr_mk d.AGHinH d.AGHinH _ h

/-- `S` scales `z_j` by `u^j` and fixes `W` iff it acts on `V` by the torus element `a(τ)`,
`τ_k = u^{k+1}`. -/
theorem isTorusScaling_iff {u : Fˣ} {S : GSpin d.QV} :
    d.IsTorusScaling u S ↔ specP d.QV S = d.torusZ fun k => u ^ ((k : ℕ) + 1) := by
  have hz : ∀ j : ℤ, |j| ≤ d.r →
      d.torusZ (fun k => u ^ ((k : ℕ) + 1)) (d.zV j) = ((u ^ j : Fˣ) : F) • d.zV j := by
    intro j hj
    rw [d.torusZ_zV _ hj]
    have := abs_le.1 hj
    congr 2
    unfold torusCoeff
    split_ifs with h h'
    · change u ^ _ = _
      rw [← zpow_natCast]; congr 1; simp only at h ⊢; omega
    · change (u ^ _)⁻¹ = _
      rw [← zpow_natCast, ← zpow_neg]; congr 1; simp only at h' ⊢; omega
    · rw [show j = 0 by simp only at h h'; omega, zpow_zero]
  have hw : ∀ w, d.torusZ (fun k => u ^ ((k : ℕ) + 1)) (w, 0) = (w, 0) := fun w => by
    rw [torusZ_apply]
    exact Prod.ext rfl (funext fun _ => mul_zero _)
  refine ⟨fun hS => LinearEquiv.toLinearMap_injective (d.stdBasis.ext fun j => ?_),
    fun hS => ⟨fun w => by rw [hS, hw], fun j hj => by rw [hS, hz j hj]⟩⟩
  change specP d.QV S _ = d.torusZ _ _
  rcases j with j | i
  · rw [stdBasis_inl, hS.apply_inl, hw]
  · have hi : |((i : ℕ) : ℤ) - d.r| ≤ d.r := by rw [abs_le]; omega
    rw [stdBasis_inr, hS.apply_zV _ hi, hz _ hi]

end GGPData

end GSpinGGP
