/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GSpinGGP.Foundations.ModularCharacter

/-!
# Unimodularity of a quotient by a closed central subgroup

`isMulRightInvariant_haar_quotient_of_le_center`: if Haar measure on a locally compact, second
countable group `B` is right invariant and `A ≤ Z(B)` is closed, then Haar measure on `B/A` is
right invariant (used for `G(F)/A_G(F)`, Thesis §7.1).
`eq_smul_haar_of_isMulRightInvariant`: on a group whose Haar measure is right invariant, a right
invariant measure finite on compact sets is a multiple of `Measure.haar`.
-/

open MeasureTheory Topology Filter

noncomputable section

namespace GSpinGGP

section RightInvariance

variable {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B]
  [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

/-- **Unimodularity passes to the quotient by a closed central subgroup** (used for
`G(F)/A_G(F)`, Thesis §7.1).  Let `B` be a locally compact, second countable group whose
Haar measure is right invariant, and `A ≤ Z(B)` closed.  Then Haar measure on `B/A` is right
invariant.

Proof: `Δ_{B/A}(ḃ) = Δ_B(b)` for `b` commuting with `A`
(`TopologicalGroup.IsSES.modularCharacter_eq_of_commute`).  Centrality is essential: in general
`Δ_{B/A}(ḃ)` differs from `Δ_B(b)` by the modulus of conjugation by `b` on `A`. -/
theorem isMulRightInvariant_haar_quotient_of_le_center (A : Subgroup B) [A.Normal]
    (hA : IsClosed (A : Set B)) (hcent : A ≤ Subgroup.center B)
    [MeasurableSpace (B ⧸ A)] [BorelSpace (B ⧸ A)]
    [hB : (Measure.haar : Measure B).IsMulRightInvariant] :
    (Measure.haar : Measure (B ⧸ A)).IsMulRightInvariant := by
  refine Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular Measure.haar fun g => ?_
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective g
  have := (TopologicalGroup.IsSES.ofClosedSubgroup A hA).modularCharacter_eq_of_commute (b := b)
    fun a => (Subgroup.mem_center_iff.mp (hcent a.property) b).symm
  rw [← QuotientGroup.mk'_apply, ← this]
  exact DFunLike.congr_fun (Measure.modularCharacter_eq_one_of_isMulRightInvariant Measure.haar) b

end RightInvariance

open scoped NNReal ENNReal in
/-- A right invariant measure, finite on compact sets, on a unimodular group is a multiple of
`Measure.haar` (uniqueness of Haar measures, applied to the inverse measures). -/
theorem eq_smul_haar_of_isMulRightInvariant {Q : Type*} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q]
    [BorelSpace Q] (m : Measure Q) [m.IsMulRightInvariant] [IsFiniteMeasureOnCompacts m]
    [(Measure.haar : Measure Q).IsMulRightInvariant] :
    ∃ c : ℝ≥0, m = (c : ℝ≥0∞) • (Measure.haar : Measure Q) := by
  obtain ⟨s, e1⟩ : ∃ s : ℝ≥0, m.inv = s • (Measure.haar : Measure Q) :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul m.inv (Measure.haar : Measure Q)⟩
  obtain ⟨t, e2⟩ : ∃ t : ℝ≥0, (Measure.haar : Measure Q).inv = t • (Measure.haar : Measure Q) :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul (Measure.haar : Measure Q).inv
      (Measure.haar : Measure Q)⟩
  refine ⟨s * t, ?_⟩
  calc m = m.inv.inv := (Measure.inv_inv m).symm
    _ = _ := by
      rw [e1]
      change Measure.map Inv.inv (s • (Measure.haar : Measure Q)) = _
      rw [Measure.map_smul]
      · change s • (Measure.haar : Measure Q).inv = _
        rw [e2, smul_smul, ENNReal.smul_def]
      · exact measurable_inv.aemeasurable


end GSpinGGP
