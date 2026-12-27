/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.TxLocalChartAudit
import GSpinGGP.TraceFormula.TxExpDomain

/-!
# Sanity checks for `IsTxExpDomain` (`TraceFormula/TxExpDomain.lean`)

`exists_isTxExpDomain_split4`: the structure is satisfiable, together with `IsDiagProductDomain` and
`IsDiagScalarDomain`, in a case where `T_x` is not commutative: `W = F⁴` split and `P(x₀) = -1`, so
`T_{x₀} = GSpin(W)` (`torusOf_eq_top_split4`) and `𝔱_{x₀} = gspin(W)` (`lieTx_negX`).  The instance
is not a degenerate one: `ω''` contains `0` and an element that is not a scalar, and `Ω''`
contains `x₀` but not `-x₀`.
-/

noncomputable section

open CliffordAlgebra Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

open GGPData

/-- `𝔱_{x₀} = gspin(W)`. -/
theorem lieTx_negX : (split4Data (F := F)).lieTx negX = gspin (split4Data (F := F)).QW := by
  refine le_antisymm (fun X hX => (mem_lieTx.mp hX).1) fun X hX => mem_lieTx.mpr ⟨hX, ?_, ?_⟩
  · exact (commute_negX_of_mem_evenOdd hX.1).symm.eq
  · intro w hw
    rw [fixedSub_negX, Submodule.mem_bot] at hw
    rw [hw, map_zero]

/-- `𝔱_{x₀}` contains `e₀ e₂`, which is not a scalar: `[e₀ e₂, e₁] = -e₂`. -/
theorem exists_mem_lieTx_negX_not_scalar :
    ∃ Y ∈ (split4Data (F := F)).lieTx negX,
      ∀ c : F, Y ≠ algebraMap F (CliffordAlgebra (split4Data (F := F)).QW) c := by
  let Q := (split4Data (F := F)).QW
  refine ⟨ι Q (Pi.single 0 1) * ι Q (Pi.single 2 1), ?_, fun c hc => ?_⟩
  · rw [lieTx_negX]; exact ι_mul_ι_mem_gspin Q _ _
  have hcomm : ι Q (Pi.single 0 1) * ι Q (Pi.single 2 1) * ι Q (Pi.single 1 1) =
      ι Q (Pi.single 1 1) * (ι Q (Pi.single 0 1) * ι Q (Pi.single 2 1)) := by
    rw [hc]; exact Algebra.commutes c _
  have h21 : ι Q (Pi.single 2 1) * ι Q (Pi.single 1 1) =
      -(ι Q (Pi.single 1 1) * ι Q (Pi.single 2 1)) := by
    rw [ι_mul_ι_comm, show QuadraticMap.polar Q (Pi.single 2 1) (Pi.single 1 1) = 0 by
      rw [show Q = split4Form from rfl, polar_split4Form]; simp, map_zero, zero_sub]
  have h01 : ι Q (Pi.single 0 1) * ι Q (Pi.single 1 1) =
      1 - ι Q (Pi.single 1 1) * ι Q (Pi.single 0 1) := by
    rw [ι_mul_ι_comm, show QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1) = 1 by
      rw [show Q = split4Form from rfl, polar_split4Form]; simp, map_one]
  rw [mul_assoc, h21, mul_neg, ← mul_assoc, h01, sub_mul, one_mul, neg_sub, mul_assoc,
    sub_eq_self] at hcomm
  have h := congrFun (ι_injective Q (hcomm.trans (map_zero (ι Q)).symm)) 2
  simp at h

variable [IsUltrametricDist F]

/-- `IsTxExpDomain` holds at `x₀` for arbitrarily small `ω''`, with a compatible product good
domain; `ω''` is not contained in the scalars, and `Ω''` is not stable under `-1`. -/
theorem exists_isTxExpDomain_split4 {ω₀ : Set (CliffordAlgebra (split4Data (F := F)).QW)}
    (hω₀ : ω₀ ∈ 𝓝 0) :
    ∃ C Ω' Ω'' ω'' U_C,
      (split4Data (F := F)).IsDiagProductDomain isNondeg_fixedSub_negX Set.univ Set.univ Set.univ
        Ω' Ω'' ∧
      (split4Data (F := F)).IsDiagScalarDomain isNondeg_fixedSub_negX C Ω' Ω'' ∧
      (split4Data (F := F)).IsTxExpDomain negX ω₀ C Ω'' ω'' U_C ∧
      0 ∈ ω'' ∧
      (∃ Y ∈ ω'', ∀ c : F, Y ≠ algebraMap F (CliffordAlgebra (split4Data (F := F)).QW) c) ∧
      (⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩ : ↥((split4Data (F := F)).torusOf negX))
        ∈ Ω'' ∧
      (split4Data (F := F)).txScalar negX (-1) *
        ⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩ ∉ Ω'' := by
  let d := split4Data (F := F)
  obtain ⟨C, Ω', Ω'', ω'', U_C, hP, -, hC, -, hE, h0, -⟩ :=
    d.exists_isDiagProductDomain_isTxExpDomain isNondeg_fixedSub_negX isSS_negX univ_mem univ_mem
      univ_mem hω₀ (ω_t := Set.univ) univ_mem fun _ _ _ => Set.mem_univ _
  refine ⟨C, Ω', Ω'', ω'', U_C, hP, hC, hE, h0, ?_, hP.self_mem_right,
    fun h => hC.neg_one_notMem (hC.mem_of_txScalar_mul_mem_right _ _ hP.self_mem_right h)⟩
  -- a small multiple of a non-scalar element of `𝔱_{x₀}`
  obtain ⟨Y, hY, hYc⟩ := exists_mem_lieTx_negX_not_scalar (F := F)
  have : ContinuousSMul F (CliffordAlgebra d.QW) := IsModuleTopology.toContinuousSMul F _
  have hc : Continuous fun r : F => (⟨r • Y, (d.lieTx negX).smul_mem r hY⟩ : ↥(d.lieTx negX)) :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hev : ∀ᶠ r in 𝓝 (0 : F), r • Y ∈ ω'' :=
    hc.continuousAt.preimage_mem_nhds (hE.isTxNbhd.isOpen.mem_nhds
      (by change (0 : F) • Y ∈ ω''; rwa [zero_smul]))
  obtain ⟨r, hr, hr0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : F)}ᶜ))).exists
  refine ⟨r • Y, hr, fun c hc => hYc (r⁻¹ * c) ?_⟩
  rw [map_mul, ← hc, ← Algebra.smul_def, inv_smul_smul₀ hr0]

end Sanity

end GSpinGGP
