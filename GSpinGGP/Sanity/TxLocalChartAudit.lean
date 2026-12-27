/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.TxHarmonicAudit
import GSpinGGP.TraceFormula.TxLocalChart

/-!
# Sanity checks for the local structure of `T_x(F)` (`TraceFormula/TxLocalChart.lean`)

The hypotheses of `GGPData.semisimplePart_mem_and_mem_of_semisimplePart_tx` and
`GGPData.exists_txClopen_forall_eq_conj_mul_expA` hold together in a case where `T_x` is not
commutative: `W = F⁴` split and `P(x₀) = −1`, so `T_{x₀} = GSpin(W)` (`torusOf_eq_top_split4`).

* `exists_isDiagProductDomain_split4`: a product good domain on which the centralizer hypothesis
  holds.
* `exists_txClopen_split4`: the invariant open and closed neighbourhood of `x₀` in `GSpin(W)`.
-/

noncomputable section

open CliffordAlgebra Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

open GGPData

theorem isSS_negX :
    IsSS F (((negX (F := F)) : (CliffordAlgebra (split4Data (F := F)).QW)ˣ) :
      CliffordAlgebra (split4Data (F := F)).QW) := by
  refine isSS_of_isSemisimple_specP_baseChange (split4Data (F := F)).nondeg _ ?_
  have h : (specP (split4Data (F := F)).QW negX : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) =
      -LinearMap.id := LinearMap.ext specP_negX
  rw [h, LinearMap.baseChange_neg, LinearMap.baseChange_id, Module.End.isSemisimple_neg]
  exact Module.End.isSemisimple_id

/-- `W'_{x₀} = 0` is nondegenerate. -/
theorem isNondeg_fixedSub_negX :
    IsNondeg ((split4Data (F := F)).QW.comp (fixedSub (negX (F := F))).subtype) := by
  rw [isNondeg_iff]
  rintro ⟨u, hu⟩ -
  rw [fixedSub_negX, Submodule.mem_bot] at hu
  exact Subtype.ext hu

theorem fixDim_negX : (split4Data (F := F)).fixDim negX = 0 := by
  rw [GGPData.fixDim, fixedSub_negX, finrank_bot]

variable [IsUltrametricDist F]

/-- A product good domain at `x₀` on which every `(k, incl x₀)`, `k ∈ Ω''`, has its centralizer
inside that of `diag x₀`. -/
theorem exists_isDiagProductDomain_split4 :
    ∃ M M' M'' Ω' Ω'', (split4Data (F := F)).IsDiagProductDomain isNondeg_fixedSub_negX
        M M' M'' Ω' Ω'' ∧
      ∀ k ∈ Ω'', ∀ Z : (split4Data (F := F)).ambient,
        Commute Z ((((split4Data (F := F)).centProd isNondeg_fixedSub_negX
          (1, (k, ⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩)) :
            ↥(split4Data (F := F)).G) : (split4Data (F := F)).ambientˣ) :
              (split4Data (F := F)).ambient) →
        Commute Z ((((split4Data (F := F)).diag negX : ↥(split4Data (F := F)).G) :
          (split4Data (F := F)).ambientˣ) : (split4Data (F := F)).ambient) := by
  let d := split4Data (F := F)
  have hW : ¬ IsHypPlane (d.restrictFix negX isNondeg_fixedSub_negX).QW := fun h => by
    have h2 := h.1
    rw [Module.finrank_fin_fun] at h2
    exact absurd (fixDim_negX.symm.trans h2) (by decide)
  have hV : ¬ IsHypPlane (d.restrictFix negX isNondeg_fixedSub_negX).QV := fun h =>
    absurd (fixDim_negX.symm.trans (HypVAux.m_r_of_isHypPlane h).1) (by decide)
  obtain ⟨M, hM, M'', hM'', h⟩ := d.exists_nhds_isDiagProductDomain_hcent_ambient
    isNondeg_fixedSub_negX isSS_negX hW hV
  obtain ⟨Ω', Ω'', hP⟩ := d.exists_isDiagProductDomain isNondeg_fixedSub_negX isSS_negX hM
    univ_mem hM''
  refine ⟨M, _, M'', Ω', Ω'', hP, fun k hk => ?_⟩
  exact ((h _ _ _ hP).2 1 ⟨1, one_mem _, 1, hP.one_mem_left, one_mul 1⟩ k hk _
    hP.self_mem_right).1

/-- The chart of `exists_txClopen_forall_eq_conj_mul_expA` at `s₁ = x₀`, on `T_{x₀} = GSpin(W)`. -/
theorem exists_txClopen_split4 {ω₀ : Set (CliffordAlgebra (split4Data (F := F)).QW)}
    (hω₀ : ω₀ ∈ 𝓝 0) :
    ∃ Ω₁ : Set ↥((split4Data (F := F)).torusOf negX), IsOpen Ω₁ ∧ IsClosed Ω₁ ∧
      (∀ k t, t ∈ Ω₁ → k * t * k⁻¹ ∈ Ω₁) ∧
      ⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩ ∈ Ω₁ ∧
      ∀ t ∈ Ω₁, ∃ k₁ z₁, ∃ Z₁ ∈ ω₀,
        t = k₁ * (⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩ * z₁) * k₁⁻¹ ∧
        ((split4Data (F := F)).txU z₁ : CliffordAlgebra (split4Data (F := F)).QW) =
          expA F Z₁ := by
  obtain ⟨M, M', M'', Ω', Ω'', hP, -⟩ := exists_isDiagProductDomain_split4 (F := F)
  obtain ⟨Ω₁, ho, hc, hinv, -, hx, h⟩ :=
    (split4Data (F := F)).exists_txClopen_forall_eq_conj_mul_expA
      isNondeg_fixedSub_negX isSS_negX hP hP.self_mem_right isSS_negX hω₀
  refine ⟨Ω₁, ho, hc, hinv, hx, fun t ht => ?_⟩
  obtain ⟨k₁, z₁, Z₁, -, ht', hZ, -, hz⟩ := h t ht
  exact ⟨k₁, z₁, Z₁, hZ, ht', hz⟩

end Sanity

end GSpinGGP
