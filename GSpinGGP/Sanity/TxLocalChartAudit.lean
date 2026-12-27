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

* `exists_not_commute_torusOf_split4`: `T_{x₀}` is not commutative.
* `exists_isDiagProductDomain_split4`: a product good domain on which the centralizer hypothesis
  holds.
* `exists_semisimplePart_split4`: the first theorem applies to every `k ∈ Ω''`, an open set
  containing `x₀`.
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

/-- `T_{x₀} = GSpin(W)` is not commutative: `moveE₀` maps the line `F e₀` to `F e₁`, while the lift
`b` of `s_{e₀+2e₁} s_{e₀+e₁}` acts on these lines by `1/2` and by `2`. -/
theorem exists_not_commute_torusOf_split4 :
    ∃ a b : ↥((split4Data (F := F)).torusOf negX), a * b ≠ b * a := by
  let Q := (split4Data (F := F)).QW
  have h1 : Q ![1, 2, 0, 0] ≠ 0 := by simp [Q, split4Data, split4Form_apply]
  have h2 : Q ![1, 1, 0, 0] ≠ 0 := by simp [Q, split4Data, split4Form_apply]
  let b : ↥(GSpin Q) := gspinPair Q h1 h2
  refine ⟨⟨moveE₀, by rw [torusOf_eq_top_split4]; trivial⟩,
    ⟨b, by rw [torusOf_eq_top_split4]; trivial⟩, fun heq => ?_⟩
  have hb : ∀ v, specP Q b v = quadReflection Q ![1, 2, 0, 0] (quadReflection Q ![1, 1, 0, 0] v) :=
    fun v => LinearMap.congr_fun (specP_gspinPair Q h1 h2) v
  have hb0 : specP Q b e₀ = (2 : F)⁻¹ • e₀ := by
    rw [hb]
    funext i
    fin_cases i <;>
      simp [quadReflection_apply, Q, split4Data, polar_split4Form, split4Form_apply, e₀,
        Matrix.vecHead, Matrix.vecTail]
  have hb1 : specP Q b (-Pi.single 1 (1 : F)) = -((2 : F) • Pi.single 1 1) := by
    rw [hb]
    funext i
    fin_cases i <;>
      simp [quadReflection_apply, Q, split4Data, polar_split4Form, split4Form_apply,
        Matrix.vecHead, Matrix.vecTail]
  -- compare the images of `e₀` under `moveE₀ b` and `b moveE₀`
  have hP : specP Q moveE₀ (specP Q b e₀) = specP Q b (specP Q moveE₀ e₀) := by
    have h := congrArg (fun g => specP Q g e₀) (congrArg Subtype.val heq)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul] at h
  rw [hb0, map_smul, specP_moveE₀_e₀, hb1] at hP
  have h12 : (2 : F)⁻¹ = 2 := by simpa using congrFun hP 1
  have h4 : (2 : F) * 2 = 1 := by nth_rw 1 [← h12]; exact inv_mul_cancel₀ two_ne_zero
  exact (show (3 : F) ≠ 0 by norm_num) (by linear_combination h4)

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

/-- `semisimplePart_mem_and_mem_of_semisimplePart_tx` applies to every element of an open set
`Ω'' ∋ x₀` of `T_{x₀} = GSpin(W)`. -/
theorem exists_semisimplePart_split4 :
    ∃ Ω'' : Set ↥((split4Data (F := F)).torusOf negX), IsOpen Ω'' ∧
      ⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩ ∈ Ω'' ∧
      ∀ k ∈ Ω'', ∃ s : ↥((split4Data (F := F)).torusOf negX),
        IsSS F ((split4Data (F := F)).txU s : CliffordAlgebra (split4Data (F := F)).QW) ∧
        (∀ {S : Set ↥((split4Data (F := F)).torusOf negX)}, IsClosed S →
          (∀ h t, t ∈ S → h * t * h⁻¹ ∈ S) → k ∈ S → s ∈ S) ∧
        (∀ {S : Set ↥((split4Data (F := F)).torusOf negX)}, IsOpen S →
          (∀ h t, t ∈ S → h * t * h⁻¹ ∈ S) → s ∈ S → k ∈ S) := by
  obtain ⟨_, _, _, _, Ω'', hP, hcent⟩ := exists_isDiagProductDomain_split4 (F := F)
  refine ⟨Ω'', hP.isOpen_right, hP.self_mem_right, fun k hk => ?_⟩
  obtain ⟨s, hs, N, hN, hNnil, hkN⟩ := (split4Data (F := F)).exists_eq_mul_expA_nilpotent_tx k
  obtain ⟨hNT, hNs⟩ := mem_lieCentralizer.mp hN
  exact ⟨s, hs, (split4Data (F := F)).semisimplePart_mem_and_mem_of_semisimplePart_tx
    isNondeg_fixedSub_negX isSS_negX hs (mem_lieCentralizer.mpr ⟨hNT.1, hNs⟩) hNnil hkN
    (hcent k hk)⟩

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
