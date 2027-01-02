/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Basic
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Conjugation on `H/A_{G,H}` by the normalizer of `H`

* `GGPData.conjHmodAGH`: an element `x` of the normalizer of `H(F)` in `G(F)` acts on
  `H(F)/A_{G,H}(F)` by `h ↦ x h x⁻¹`, since `A_{G,H}` is central.

The construction is the same over every local field; the binder is that of `HmodAGH`.
-/

noncomputable section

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

end GGPData

end GSpinGGP
