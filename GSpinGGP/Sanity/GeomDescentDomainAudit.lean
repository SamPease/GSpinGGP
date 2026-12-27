/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.TxExpDomainAudit
import GSpinGGP.TraceFormula.DiagNbhdLevi
import GSpinGGP.TraceFormula.GeomDescentDomain

/-!
# Sanity checks for `IsGeomDescentDomain` (`TraceFormula/GeomDescentDomain.lean`)

Non-vacuity and non-degeneracy of `GGPData.IsGeomDescentDomain` and
`GGPData.exists_nhds_isGeomDescentDomain_sat` on the split space `W = F⁴` (`split4Data`):

* `exists_isGeomDescentDomain_split4_negX`: at `x₀` with `P(x₀) = −1`, where
  `T_{x₀} = GSpin(W)` is non-commutative (`torusOf_eq_top_split4`), the saturated triple
  `(A_{G'_{x₀}} Ω', F^× Ω'', A_G Ω_{x₀}^G)` satisfies `IsGeomDescentDomain`, contains `x₀` and
  `diag x₀`, and `F^× Ω''` contains elements of `T_{x₀}(F)` that are not scalar multiples of `x₀`.
  The descent identity `IsGeomDescentDomain.mGeomS_descent` applies directly to this triple
  (`mGeomS_descent_split4_negX`).
* `exists_isGeomDescentDomain_split4_one`: at `x = 1`, where `dim W'_1 = 4` and `T_1 = F^×`,
  the saturated triple `(A_{G'_1} Ω', F^× Ω'', A_G Ω_1^G)` satisfies `IsGeomDescentDomain` while
  `F^× Ω''` is **not** open in `Z(1) = GSpin(W)`, demonstrating (together with
  `IsDescentDomain.isGeomDescentDomain`) that `IsGeomDescentDomain` is strictly weaker than
  `IsDescentDomain`.
* `exists_isGeomDescentDomain_split4_mid`: at `x_mid` acting by `+1` on `span{e₀, e₁}` and `−1` on
  `span{e₂, e₃}`, where both factors are nontrivial (`dim W'_{x_mid} = 2` and `x_mid ∉ F^×`),
  the saturated triple satisfies `IsGeomDescentDomain`.
-/

noncomputable section

open CliffordAlgebra Filter Topology MeasureTheory
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

open GGPData

/-- `W = F⁴` (`split4Data`) is not a hyperbolic plane. -/
theorem not_isHypPlane_split4_W : ¬ IsHypPlane (split4Data (F := F)).QW := fun h => by
  have h2 := h.1
  rw [Module.finrank_fin_fun] at h2
  change 4 = 2 at h2
  omega

variable [IsUltrametricDist F]

/-- Every neighbourhood of `1` in `GSpin(F⁴)` contains an element that is not a scalar:
`expA F (r • (e₀ e₂)) = 1 + r • (e₀ e₂)` for small `r ≠ 0`, since `(e₀ e₂)² = 0`. -/
private theorem exists_mem_not_scalar_of_mem_nhds_one
    {U : Set ↥(GSpin (split4Data (F := F)).QW)}
    (hU : U ∈ 𝓝 (1 : ↥(GSpin (split4Data (F := F)).QW))) :
    ∃ g ∈ U, ∀ c : Fˣ, g ≠ scalarGSpin (split4Data (F := F)).QW c := by
  -- Step 1: `Y = e₀ e₂ ∈ gspin(Q)` has square zero and is not a scalar (`mul_e0_e2_ne_algebraMap`)
  let Q := (split4Data (F := F)).QW
  let Y : CliffordAlgebra Q := ι Q (Pi.single 0 1) * ι Q (Pi.single 2 1)
  have hY : Y ∈ gspin Q := ι_mul_ι_mem_gspin Q _ _
  have hYsq : Y * Y = 0 := by
    have h0 : ι Q (Pi.single 0 1) * ι Q (Pi.single 0 1) = 0 := by
      rw [ι_sq_scalar]; simp [Q, split4Data, split4Form_apply]
    have h2 : ι Q (Pi.single 2 1) * ι Q (Pi.single 2 1) = 0 := by
      rw [ι_sq_scalar]; simp [Q, split4Data, split4Form_apply]
    have h20 : ι Q (Pi.single 2 1) * ι Q (Pi.single 0 1) =
        -(ι Q (Pi.single 0 1) * ι Q (Pi.single 2 1)) := by
      rw [ι_mul_ι_comm, show QuadraticMap.polar Q (Pi.single 2 1) (Pi.single 0 1) = 0 by
        rw [show Q = split4Form from rfl, polar_split4Form]; simp, map_zero, zero_sub]
    calc Y * Y = ι Q (Pi.single 0 1) * (ι Q (Pi.single 2 1) * ι Q (Pi.single 0 1)) *
            ι Q (Pi.single 2 1) := by simp only [Y, mul_assoc]
      _ = -(ι Q (Pi.single 0 1) * ι Q (Pi.single 0 1) *
            (ι Q (Pi.single 2 1) * ι Q (Pi.single 2 1))) := by rw [h20]; noncomm_ring
      _ = 0 := by rw [h0, h2]; simp
  -- Step 2: `expA F (r • Y) = 1 + r • Y` and lies in `GSpin(Q)` for small `r`
  obtain ⟨U₁, hU₁, hG⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) Q
  have : ContinuousSMul F (CliffordAlgebra Q) := IsModuleTopology.toContinuousSMul F _
  have : IsTopologicalRing (CliffordAlgebra Q) :=
    isTopologicalRing_of_moduleTopology F (CliffordAlgebra Q)
  -- `r ↦ 1 + r • Y` is continuous into `C(Q)` and equals `expA F (r • Y)`
  have hexp : ∀ r : F, expA F (r • Y) = 1 + r • Y := fun r => by
    have hsq : (r • Y) ^ 2 = 0 := by rw [pow_two, smul_mul_smul_comm, hYsq, smul_zero]
    have hnil : IsNilpotent (r • Y) := ⟨2, hsq⟩
    rw [expA_eq_exp_of_isNilpotent hnil, IsNilpotent.exp_eq_sum hsq]
    simp [Finset.sum_range_succ, Nat.factorial]
  -- Step 3: pull `U` back to `C(Q)` and choose small `r ≠ 0` with `1 + r • Y ∈ U`
  have hemb :
      IsEmbedding (fun g : ↥(GSpin Q) => ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :=
    (isEmbedding_units_val F).comp IsEmbedding.subtypeVal
  obtain ⟨V, hVo, hVU⟩ := hemb.isOpen_iff.mp (isOpen_interior (s := U))
  have h1V : (1 : CliffordAlgebra Q) ∈ V := by
    have h1 : (1 : ↥(GSpin Q)) ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
    exact (Set.ext_iff.mp hVU 1).mpr h1
  have hsmul : Continuous fun r : F => r • Y :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  have hcont1 : Continuous fun r : F => (1 : CliffordAlgebra Q) + r • Y :=
    (continuous_const_add (1 : CliffordAlgebra Q)).comp hsmul
  have hevV : ∀ᶠ r in 𝓝 (0 : F), (1 : CliffordAlgebra Q) + r • Y ∈ V :=
    (hcont1.tendsto' (0 : F) (1 : CliffordAlgebra Q) (by simp)).eventually (hVo.mem_nhds h1V)
  have hevU₁ : ∀ᶠ r in 𝓝 (0 : F), r • Y ∈ U₁ :=
    (hsmul.tendsto' (0 : F) (0 : CliffordAlgebra Q) (zero_smul F Y)).eventually hU₁
  obtain ⟨r, ⟨hrV, hrU₁⟩, hr0⟩ :=
    (((hevV.and hevU₁).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : F)}ᶜ))).exists
  obtain ⟨g, hg⟩ := hG (r • Y) hrU₁ ((gspin Q).smul_mem r hY)
  have hgU : g ∈ U := by
    have hgint : g ∈ interior U := (Set.ext_iff.mp hVU g).mp (by
      rw [Set.mem_preimage, hg, hexp r]; exact hrV)
    exact interior_subset hgint
  -- Step 4: `1 + r • Y` is not a scalar for `r ≠ 0`
  refine ⟨g, hgU, fun c hc => ?_⟩
  have hval : (1 : CliffordAlgebra Q) + r • Y = algebraMap F (CliffordAlgebra Q) (c : F) := by
    rw [← hexp r, ← hg, hc]; rfl
  have hrY : r • Y = algebraMap F (CliffordAlgebra Q) ((c : F) - 1) := by
    rw [map_sub, map_one, ← hval, add_sub_cancel_left]
  refine mul_e0_e2_ne_algebraMap (r⁻¹ * ((c : F) - 1)) ?_
  rw [map_mul, ← Algebra.smul_def, ← hrY, inv_smul_smul₀ hr0]

/-- **`IsGeomDescentDomain` holds on `split4Data` at `x₀` (`P(x₀) = −1`)**, with `T_{x₀} = GSpin(W)`
non-commutative, `x₀ ∈ F^× · Ω''`, `diag x₀ ∈ Ω`, and `F^× · Ω''` containing an element that is not
a scalar multiple of `x₀`.  Depends on `waldspurger_goodNbhd`. -/
theorem exists_isGeomDescentDomain_split4_negX :
    ∃ (Ω' : Set ↥((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).G)
      (Ω'' : Set ↥((split4Data (F := F)).torusOf negX)),
      (split4Data (F := F)).IsGeomDescentDomain isNondeg_fixedSub_negX
        ((((split4Data (F := F)).restrictFix negX isNondeg_fixedSub_negX).AG : Set _) * Ω')
        ((split4Data (F := F)).txSat negX Ω'')
        (((split4Data (F := F)).AG : Set _) *
          (split4Data (F := F)).conjSat
            ((split4Data (F := F)).centProdSet isNondeg_fixedSub_negX Ω' Ω'')) ∧
      negX ∈ (split4Data (F := F)).txSat negX Ω'' ∧
      (split4Data (F := F)).diag negX ∈
        ((split4Data (F := F)).AG : Set _) *
          (split4Data (F := F)).conjSat
            ((split4Data (F := F)).centProdSet isNondeg_fixedSub_negX Ω' Ω'') ∧
      ∃ u ∈ (split4Data (F := F)).txSat negX Ω'',
        ∀ c : Fˣ, u ≠ scalarGSpin (split4Data (F := F)).QW c * negX := by
  let d := split4Data (F := F)
  obtain ⟨M', hM', M'', hM'', hsat⟩ :=
    d.exists_nhds_isGeomDescentDomain_sat isNondeg_fixedSub_negX isSS_negX not_isHypPlane_split4_W
  obtain ⟨C, Ω', Ω'', hP, hs, hc, hdiag⟩ :=
    d.exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag
      (hx := isNondeg_fixedSub_negX) isSS_negX univ_mem hM' hM''
  have hG := hsat hP hs hc hdiag
  refine ⟨Ω', Ω'', hG, coe_mem_txSat hP.self_mem_right,
    ⟨1, d.AG.one_mem, d.diag negX, subset_conjSat _ hP.diag_mem, one_mul _⟩, ?_⟩
  -- `Ω''` is open in `T_{x₀} = GSpin(W)` around `x₀`, so `x₀⁻¹ · Ω''` is a neighbourhood of `1`
  let φ : ↥(GSpin d.QW) → ↥(d.torusOf negX) := fun g =>
    ⟨negX * g, by rw [torusOf_eq_top_split4]; trivial⟩
  have hφc : Continuous φ := (continuous_const.mul continuous_id).subtype_mk _
  have hU : φ ⁻¹' Ω'' ∈ 𝓝 (1 : ↥(GSpin d.QW)) :=
    (hP.isOpen_right.preimage hφc).mem_nhds (by
      change (⟨negX * 1, _⟩ : ↥(d.torusOf negX)) ∈ Ω''
      simpa using hP.self_mem_right)
  obtain ⟨g, hg, hgns⟩ := exists_mem_not_scalar_of_mem_nhds_one hU
  refine ⟨negX * g, coe_mem_txSat (t := φ g) hg, fun c h => hgns c ?_⟩
  have hcomm := (scalarGSpin_commute d.QW c negX).eq
  rw [hcomm] at h
  exact mul_left_cancel h

open Classical in
/-- `IsGeomDescentDomain.mGeomS_descent` applies directly to the `split4Data` instance at `x₀`. -/
theorem mGeomS_descent_split4_negX (ψ : NontrivialAddChar F)
    {χ : CentralCharOn (split4Data (F := F))} {θ : ↥(split4Data (F := F)).G → ℂ}
    (hθ : θ ∈ QC (split4Data (F := F)) χ) {s : ℝ} (hs : 0 < s) :
    let d := split4Data (F := F)
    ∃ (ω' : Set ↥(d.restrictFix negX isNondeg_fixedSub_negX).G)
      (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G),
      d.IsGeomDescentDomain isNondeg_fixedSub_negX ω' U Ω ∧
      negX ∈ U ∧ d.diag negX ∈ Ω ∧
      ((∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
        mGeomS ψ d θ s =
          ((Nat.card (d.pmQuot negX) : ℂ))⁻¹ *
            ((deltaGGP d negX ^ (s - 1 / 2) : ℝ) : ℂ) *
            ∑' cl : d.TxGammaClass negX U,
              ((d.txWeylCard negX U cl : ℂ))⁻¹ *
                haveI : (d.scalarsIn (Quot.out cl).val).Normal := d.scalarsIn_normal _
                letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
                haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
                ∫ q : d.TorusQuot (Quot.out cl).val,
                  (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
                      d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
                      d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
                    (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) :
                      ↥d.G) : d.ambientˣ)) : ℂ)
                  else 0) *
                    mGeomS ψ (d.restrictFix negX isNondeg_fixedSub_negX)
                      (ω'.indicator fun g' =>
                        θ (d.fixEmbed isNondeg_fixedSub_negX g' *
                          d.diag (Quotient.out q : ↥(Quot.out cl).val))) s
                  ∂(probHaar (d.TorusQuot (Quot.out cl).val))) := by
  obtain ⟨Ω', Ω'', hG, hxU, hxΩ, -⟩ := exists_isGeomDescentDomain_split4_negX (F := F)
  exact ⟨_, _, _, hG, hxU, hxΩ, fun hθ0 => hG.mGeomS_descent ψ isSS_negX hθ hθ0 hs⟩

/-- **`IsGeomDescentDomain` is strictly weaker than `IsDescentDomain`**: on `split4Data` at
`x = 1` (`dim W'_1 = 4`, `T_1 = F^×`), the saturated triple `(A_{G'_1} Ω', F^× Ω'', A_G Ω_1^G)`
satisfies `IsGeomDescentDomain`, while `F^× Ω''` is not open in `Z(1) = GSpin(W)`. -/
theorem exists_isGeomDescentDomain_split4_one :
    let d := split4Data (F := F)
    let hx1 := isNondeg_fixedSub_of_isSS d.nondeg 1 (isSS_one F)
    ∃ (Ω' : Set ↥(d.restrictFix 1 hx1).G) (Ω'' : Set ↥(d.torusOf 1)),
      d.IsGeomDescentDomain hx1
        (((d.restrictFix 1 hx1).AG : Set _) * Ω')
        (d.txSat 1 Ω'')
        ((d.AG : Set _) * d.conjSat (d.centProdSet hx1 Ω' Ω'')) ∧
      (1 : ↥(GSpin d.QW)) ∈ d.txSat 1 Ω'' ∧
      ¬ IsOpen (Subtype.val ⁻¹' d.txSat 1 Ω'' :
        Set ↥(Subgroup.centralizer {(1 : ↥(GSpin d.QW))})) := by
  let d := split4Data (F := F)
  let hx1 := isNondeg_fixedSub_of_isSS d.nondeg 1 (isSS_one F)
  have h1ss : IsSS F (((1 : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    isSS_one F
  obtain ⟨M', hM', M'', hM'', hsat⟩ :=
    d.exists_nhds_isGeomDescentDomain_sat hx1 h1ss not_isHypPlane_split4_W
  obtain ⟨C, Ω', Ω'', hP, hs, hc, hdiag⟩ :=
    d.exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag (hx := hx1) h1ss
      univ_mem hM' hM''
  refine ⟨Ω', Ω'', hsat hP hs hc hdiag, coe_mem_txSat hP.self_mem_right, fun hopen => ?_⟩
  let φ : ↥(GSpin d.QW) → ↥(Subgroup.centralizer {(1 : ↥(GSpin d.QW))}) :=
    fun g => ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr (by simp)⟩
  have hφc : Continuous φ := continuous_id.subtype_mk _
  have hU : d.txSat 1 Ω'' ∈ 𝓝 (1 : ↥(GSpin d.QW)) :=
    (hopen.preimage hφc).mem_nhds (coe_mem_txSat hP.self_mem_right)
  obtain ⟨g, hg, hgns⟩ := exists_mem_not_scalar_of_mem_nhds_one hU
  have hgT : g ∈ d.torusOf 1 := mem_torusOf_of_mem_txSat hg
  obtain ⟨c, hc⟩ : g ∈ (scalarGSpin d.QW).range := by
    rw [← ker_specP d.nondeg]
    exact (mem_torusOf_one_iff g).1 hgT
  exact hgns c hc.symm

/-! ## Both factors nontrivial: `dim W'_x = 2` on `W = F⁴` -/

omit [IsUltrametricDist F] in
/-- Lift of `s_{e₂ + e₃} s_{e₂ − e₃}` to `GSpin(F⁴)`: acts as `+1` on `span{e₀, e₁}` and `−1` on
`span{e₂, e₃}`. -/
private theorem exists_midX :
    ∃ x : ↥(GSpin (split4Data (F := F)).QW),
      ∀ v : Fin 4 → F, specP (split4Data (F := F)).QW x v = ![v 0, v 1, -v 2, -v 3] := by
  let Q := (split4Data (F := F)).QW
  have h1 : Q ![0, 0, 1, 1] ≠ 0 := by simp [Q, split4Data, split4Form_apply]
  have h2 : Q ![0, 0, 1, -1] ≠ 0 := by simp [Q, split4Data, split4Form_apply]
  refine ⟨gspinPair Q h1 h2, fun v => ?_⟩
  have h := LinearMap.congr_fun (specP_gspinPair Q h1 h2) v
  change (specP Q (gspinPair Q h1 h2) : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) v = _ at h
  rw [show specP Q (gspinPair Q h1 h2) v =
      quadReflection Q ![0, 0, 1, 1] (quadReflection Q ![0, 0, 1, -1] v) from h]
  funext i
  fin_cases i <;>
    simp [quadReflection_apply, Q, split4Data, polar_split4Form, split4Form_apply,
      Matrix.vecHead, Matrix.vecTail]

omit [IsUltrametricDist F] in
private theorem isSS_of_specP_midX {x : ↥(GSpin (split4Data (F := F)).QW)}
    (hspec : ∀ v : Fin 4 → F, specP (split4Data (F := F)).QW x v = ![v 0, v 1, -v 2, -v 3]) :
    IsSS F ((x : (CliffordAlgebra (split4Data (F := F)).QW)ˣ) :
      CliffordAlgebra (split4Data (F := F)).QW) := by
  refine isSS_of_isSemisimple_specP_baseChange (split4Data (F := F)).nondeg _ ?_
  set P : (Fin 4 → F) →ₗ[F] (Fin 4 → F) := (specP (split4Data (F := F)).QW x).toLinearMap
  have hsq : P ^ 2 = 1 := LinearMap.ext fun v => funext fun i => by
    change P (P v) i = v i
    have h1 : P v = ![v 0, v 1, -v 2, -v 3] := hspec v
    have h2 : P (P v) = ![P v 0, P v 1, -P v 2, -P v 3] := hspec (P v)
    rw [h2, h1]
    fin_cases i <;> simp
  let K := AlgebraicClosure F
  have hpoly : Polynomial.aeval (P.baseChange K)
      ((Polynomial.X - 1) * (Polynomial.X + 1) : Polynomial K) = 0 := by
    rw [map_mul, map_sub, map_add, map_one, Polynomial.aeval_X]
    have hsq' : P.baseChange K ^ 2 = 1 := by
      rw [← LinearMap.baseChange_pow, hsq, LinearMap.baseChange_one]
    calc (P.baseChange K - 1) * (P.baseChange K + 1)
        = P.baseChange K ^ 2 - 1 := by noncomm_ring
      _ = 0 := by rw [hsq', sub_self]
  have hsep : ((Polynomial.X - 1) * (Polynomial.X + 1) : Polynomial K).Separable := by
    have h1 : (Polynomial.X - 1 : Polynomial K).Separable := by
      simpa using Polynomial.separable_X_sub_C (x := (1 : K))
    have h2 : (Polynomial.X + 1 : Polynomial K).Separable := by
      simpa [sub_neg_eq_add] using Polynomial.separable_X_sub_C (x := (-1 : K))
    refine h1.mul h2 ⟨-Polynomial.C (2 : K)⁻¹, Polynomial.C (2 : K)⁻¹, ?_⟩
    have h20 : (2 : K) ≠ 0 := two_ne_zero
    calc -Polynomial.C (2 : K)⁻¹ * (Polynomial.X - 1) +
            Polynomial.C (2 : K)⁻¹ * (Polynomial.X + 1)
        = Polynomial.C (2 : K)⁻¹ * Polynomial.C (2 : K) := by
            rw [map_ofNat]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h20, map_one]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree hpoly

/-- **`IsGeomDescentDomain` with both factors nontrivial**: on `split4Data`, there is `x` with
`dim W'_x = 2` (so `0 < dim W'_x < 4`) and `x ∉ F^×` such that the saturated triple satisfies
`IsGeomDescentDomain` and `x ∈ F^× · Ω''`. -/
theorem exists_isGeomDescentDomain_split4_mid :
    let d := split4Data (F := F)
    ∃ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
      (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x)),
      d.IsGeomDescentDomain hx
        (((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
        (d.txSat x Ω'')
        ((d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'')) ∧
      Module.finrank F ↥(fixedSub x) = 2 ∧
      x ∈ d.txSat x Ω'' ∧
      (∀ c : Fˣ, x ≠ scalarGSpin d.QW c) := by
  let d := split4Data (F := F)
  obtain ⟨x, hspec⟩ := exists_midX (F := F)
  have hss := isSS_of_specP_midX hspec
  have hx := isNondeg_fixedSub_of_isSS d.nondeg x hss
  obtain ⟨M', hM', M'', hM'', hsat⟩ :=
    d.exists_nhds_isGeomDescentDomain_sat hx hss not_isHypPlane_split4_W
  obtain ⟨C, Ω', Ω'', hP, hs, hc, hdiag⟩ :=
    d.exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag (hx := hx) hss
      univ_mem hM' hM''
  refine ⟨x, hx, Ω', Ω'', hsat hP hs hc hdiag, ?_, coe_mem_txSat hP.self_mem_right,
    fun c hc => ?_⟩
  · -- `fixedSub x ≃ₗ[F] (Fin 2 → F)` via `(v₀, v₁) ↦ ![v₀, v₁, 0, 0]`
    let e : (Fin 2 → F) ≃ₗ[F] ↥(fixedSub x) :=
      { toFun := fun w => ⟨![w 0, w 1, 0, 0], by
          rw [mem_fixedSub_iff]
          change specP d.QW x ![w 0, w 1, 0, 0] = ![w 0, w 1, 0, 0]
          rw [hspec]; funext i; fin_cases i <;> simp⟩
        map_add' := fun a b => Subtype.ext (by funext i; fin_cases i <;> simp)
        map_smul' := fun r a => Subtype.ext (by funext i; fin_cases i <;> simp)
        invFun := fun v => ![v.1 0, v.1 1]
        left_inv := fun w => by funext i; fin_cases i <;> simp
        right_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [mem_fixedSub_iff] at hv
          have h : specP d.QW x v = v := hv
          rw [hspec] at h
          have h2 : -v 2 = v 2 := congrFun h 2
          have h3 : -v 3 = v 3 := congrFun h 3
          have hv2 : v 2 = 0 := self_eq_neg.mp h2.symm
          have hv3 : v 3 = 0 := self_eq_neg.mp h3.symm
          funext i; fin_cases i <;> simp [hv2, hv3]) }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  · have hP := congrArg (fun g => specP d.QW g (Pi.single 2 (1 : F))) hc
    rw [hspec, specP_scalarGSpin_eq_one] at hP
    have h2 := congrFun hP 2
    simp at h2
    exact one_ne_zero (self_eq_neg.mp h2.symm)

end Sanity

end GSpinGGP
