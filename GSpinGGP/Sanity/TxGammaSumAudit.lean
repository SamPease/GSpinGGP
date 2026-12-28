/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.GeomDescentDomainAudit
import GSpinGGP.TraceFormula.TxGammaSum

/-!
# Sanity check for the sum over elliptic maximal tori (`TraceFormula/TxGammaSum.lean`)

On the split space `W = F⁴` (`split4Data`) at `x = 1`, where `T_1 = F^×`, the hypotheses of
`tsum_txGammaClass_eq_tsum_txEllTorusClass` hold for the constant function `φ = 1`
(`tsum_txGammaClass_split4_one`): every element of `T_1` is elliptic regular
(`mem_txEllRegSet_split4_one`).
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

local notation "𝐝" => split4Data (F := F)

/-- `T_1 = F^×` on `split4Data`. -/
theorem exists_eq_scalarGSpin_of_mem_torusOf_one {u : ↥(GSpin (𝐝).QW)}
    (hu : u ∈ (𝐝).torusOf 1) : ∃ c : Fˣ, u = scalarGSpin (𝐝).QW c := by
  have hker : u ∈ (specP (𝐝).QW).ker := (mem_torusOf_one_iff u).1 hu
  rw [ker_specP (𝐝).nondeg] at hker
  obtain ⟨c, hc⟩ := hker
  exact ⟨c, hc.symm⟩

omit [IsUltrametricDist F] in
/-- `W'_u = W'_1 = W` for `u ∈ T_1`. -/
theorem fixedSub_eq_of_mem_torusOf_one {u : ↥(GSpin (𝐝).QW)} (hu : u ∈ (𝐝).torusOf 1) :
    fixedSub u = fixedSub (1 : ↥(GSpin (𝐝).QW)) := by
  ext v
  simp only [GSpinGGP.mem_fixedSub_iff]
  exact ⟨fun _ => by simp, fun _ => hu.2 v (by simp)⟩

/-- `S/F^×` is a point for `S ≤ T_1 = F^×`. -/
theorem subsingleton_torusQuot_of_le_torusOf_one {S : Subgroup ↥(GSpin (𝐝).QW)}
    (hS : S ≤ (𝐝).torusOf 1) : Subsingleton ((𝐝).TorusQuot S) := ⟨fun q₁ q₂ => by
  induction q₁ using QuotientGroup.induction_on with | H a =>
  induction q₂ using QuotientGroup.induction_on with | H b =>
  obtain ⟨c, hc⟩ := exists_eq_scalarGSpin_of_mem_torusOf_one (hS (a⁻¹ * b).2)
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨c, hc.symm⟩)⟩

/-- Every element of `T_1 = F^×` is elliptic regular in `T_1`: it lies in `Γ(G,H)`
(`isGammaElt_iff_mem_txEllRegSet`). -/
theorem mem_txEllRegSet_split4_one (t : ↥((𝐝).torusOf 1)) : t ∈ (𝐝).txEllRegSet 1 := by
  have hcent : ∀ g, Commute g (t : ↥(GSpin (𝐝).QW)) → Commute g 1 := fun g _ => .one_right g
  refine (isGammaElt_iff_mem_txEllRegSet (fixedSub_eq_of_mem_torusOf_one t.2) hcent).1 ?_
  obtain ⟨c, hc⟩ := exists_eq_scalarGSpin_of_mem_torusOf_one t.2
  have hT : (𝐝).torusOf (t : ↥(GSpin (𝐝).QW)) ≤ (𝐝).torusOf 1 := by
    rw [torusOf_eq_inf_centralizer (fixedSub_eq_of_mem_torusOf_one t.2) hcent]
    exact inf_le_left
  have := subsingleton_torusQuot_of_le_torusOf_one hT
  refine ⟨by rw [hc]; exact isSS_algebraMap (c : F), fun a ha b _ => ?_, Finite.compactSpace⟩
  obtain ⟨c₁, rfl⟩ := exists_eq_scalarGSpin_of_mem_torusOf_one (hT ha)
  exact (scalarGSpin_commute (𝐝).QW c₁ _).eq

open Classical in
/-- **The hypotheses of `tsum_txGammaClass_eq_tsum_txEllTorusClass` hold together for a nonzero
function**: on `split4Data` at `x = 1`, `U = T_1 = F^×` and `φ = 1`.  Every element of `T_1` is
elliptic regular (`mem_txEllRegSet_split4_one`). -/
theorem tsum_txGammaClass_split4_one :
    haveI : ∀ S : Subgroup ↥(GSpin (𝐝).QW),
      ((𝐝).scalarsIn S).Normal := (𝐝).scalarsIn_normal
    letI : ∀ S : Subgroup ↥(GSpin (𝐝).QW),
      MeasurableSpace ((𝐝).TorusQuot S) := fun _ => borel _
    haveI : ∀ S : Subgroup ↥(GSpin (𝐝).QW),
      BorelSpace ((𝐝).TorusQuot S) := fun _ => ⟨rfl⟩
    ∑' cl : (𝐝).TxGammaClass 1 ((𝐝).torusOf 1 : Set _),
        (((𝐝).txWeylCard 1 ((𝐝).torusOf 1 : Set _) cl : ℂ))⁻¹ *
        ∫ q : (𝐝).TorusQuot (Quot.out cl).val,
          (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin (𝐝).QW)) ∈
                ((𝐝).torusOf 1 : Set _) ∧
              (𝐝).IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
              (𝐝).torusOf (Quotient.out q : ↥(Quot.out cl).val) =
                (Quot.out cl).val then
            (𝐝).txExt 1 (fun _ => (1 : ℂ)) (Quotient.out q : ↥(Quot.out cl).val)
          else 0) ∂(probHaar _) =
      ∑' c : (𝐝).TxEllTorusClass 1,
        (((𝐝).txWeylCardOf 1 (Quot.out c).val : ℂ))⁻¹ *
        ∫ q : (𝐝).TorusQuot (Quot.out c).val,
          (𝐝).txExt 1 (fun _ => (1 : ℂ)) (Quotient.out q : ↥(Quot.out c).val)
          ∂(probHaar _) := by
  exact tsum_txGammaClass_eq_tsum_txEllTorusClass (d := 𝐝) (x := 1)
    (fun _ _ hu => fixedSub_eq_of_mem_torusOf_one hu) (fun _ _ _ _ _ => Commute.one_right _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun t _ => t.2) (fun t _ => mem_txEllRegSet_split4_one t)

end Sanity

end GSpinGGP
