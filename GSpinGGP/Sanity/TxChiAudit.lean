/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.TxHarmonic
import GSpinGGP.Sanity.TxHarmonicAudit
import GSpinGGP.TraceFormula.TxChiKernel
import GSpinGGP.TraceFormula.TxChiLift

/-!
# Sanity checks for the harmonic analysis on `T_x` with central character

At `x = 1`, on every datum: `T_1(F) = F^×`, so `T_1(F)/F^×` is a point and every function on
`T_1(F)` is strongly cuspidal.  For `χ = 1` and `f₁ = f₂ = 1`, with `m` the mass of the point:

* `txThetaEll_one`: `θ_1 = m > 0`; `txKernelChi_one`: the kernel is the constant `m`.
* `one_mem_txScuspTestFn_one`, `coe_mem_txSat_one`: the hypotheses of `txKernelChi_spec` hold, so
  the theorem applies; `txEllInt_one`: it gives `m²` for the elliptic integral, which is not `0`.
* `txChiProj_indicator_one`: the average of `1_{Ω''}` over `F^×` is `vol(C) > 0`, so `txChiProj` and
  `txCutVol` are not degenerate.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

namespace Sanity

open GGPData AxiomRedTeam.TxHarmonicCheck

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  (d : GGPData F)

private theorem compactSpace_one : CompactSpace (d.TorusQuot (d.torusOf 1)) :=
  have := torusQuot_one_subsingleton (d := d)
  Finite.compactSpace

theorem txQuotMeasure_one_univ_pos : 0 < (d.txQuotMeasure 1).real Set.univ :=
  have := compactSpace_one d
  ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
    isCompact_univ.measure_lt_top.ne

/-- `θ_1 = m`. -/
theorem txThetaEll_one (t : ↥(d.torusOf 1)) :
    d.txThetaEll 1 (fun _ => 1) t = ((d.txQuotMeasure 1).real Set.univ : ℂ) := by
  have e : d.txOrbitFn 1 (fun _ => 1) t = fun _ => 1 := by
    funext q
    induction q using QuotientGroup.induction_on with | H y => rfl
  rw [txThetaEll, e, integral_const, Complex.real_smul, mul_one]

/-- The kernel of `f₁ = f₂ = 1` is the constant `m`. -/
theorem txKernelChi_one (q : d.TorusQuot (d.torusOf 1)) :
    d.txKernelChi 1 (fun _ => 1) (fun _ => 1) q = ((d.txQuotMeasure 1).real Set.univ : ℂ) := by
  simp [txKernelChi]

/-- `1 ∈ TxScuspTestFn 1 1`. -/
theorem one_mem_txScuspTestFn_one {η : Fˣ →* Circle} (hη : ∀ c, η c = 1) :
    (fun _ => 1 : ↥(d.torusOf 1) → ℂ) ∈ d.TxScuspTestFn 1 η := by
  refine ⟨IsLocallyConstant.const 1, fun c t => by simp [hη], ⟨{1}, isCompact_singleton,
    fun t _ => ?_⟩, isTxStronglyCuspidal_one d _⟩
  have ht : t ∈ d.scalarsIn (d.torusOf 1) := by
    rw [scalarsIn_torusOf_one_eq_top]; exact Subgroup.mem_top t
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ht
  exact ⟨t, ⟨c, Subtype.ext hc⟩, 1, rfl, mul_one t⟩

/-- `F^× Ω'' = T_1(F)` if `1 ∈ Ω''`. -/
theorem coe_mem_txSat_one {Ω'' : Set ↥(d.torusOf 1)} (h1 : 1 ∈ Ω'') (t : ↥(d.torusOf 1)) :
    (t : ↥(GSpin d.QW)) ∈ d.txSat 1 Ω'' := by
  have ht : t ∈ d.scalarsIn (d.torusOf 1) := by
    rw [scalarsIn_torusOf_one_eq_top]; exact Subgroup.mem_top t
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ht
  exact ⟨c, 1, h1, by rw [← hc]; simp⟩

/-- **`txKernelChi_spec` at `x = 1`, `χ = 1`, `f₁ = f₂ = 1`** gives `m² ≠ 0` for the elliptic
integral. -/
theorem txEllInt_one :
    d.txEllInt 1 (d.txThetaEll 1 fun _ => 1) (d.txThetaEll 1 fun _ => 1) =
      ((d.txQuotMeasure 1).real Set.univ : ℂ) ^ 2 ∧
    d.txEllInt 1 (d.txThetaEll 1 fun _ => 1) (d.txThetaEll 1 fun _ => 1) ≠ 0 := by
  have hx := isNondeg_fixedSub_of_isSS d.nondeg 1 (isSS_one_W d)
  obtain ⟨C, Ω', Ω'', hp, -, hc⟩ :=
    d.exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain hx (isSS_one_W d)
      Filter.univ_mem Filter.univ_mem Filter.univ_mem
  have h := (txKernelChi_spec (χ := CentralCharOn.one d) (isSS_one_W d) (hell_one d) hp hc
    (one_mem_txScuspTestFn_one d fun _ => rfl) (one_mem_txScuspTestFn_one d fun _ => rfl)
    fun t _ => coe_mem_txSat_one d hp.self_mem_right t).2.2
  simp only [txKernelChi_one, integral_const, Complex.real_smul] at h
  rw [← h, ← sq]
  exact ⟨rfl, pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (txQuotMeasure_one_univ_pos d).ne')⟩

/-- **The average of `1_{Ω''}` over `F^×`** is `vol(C) > 0` at `x = 1`, `η = 1`. -/
theorem txChiProj_indicator_one {hx : IsNondeg (d.QW.comp (fixedSub 1).subtype)}
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix 1 hx).G} {N'' : Set ↥(d.torusOf 1)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix 1 hx).G} {Ω'' : Set ↥(d.torusOf 1)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (t : ↥(d.torusOf 1)) :
    d.txChiProj 1 1 (Ω''.indicator fun _ => 1) t = (d.txCutVol 1 C : ℂ) ∧ 0 < d.txCutVol 1 C := by
  refine ⟨?_, txCutVol_pos hc.isOpen_scalars hc.isCompact_scalars⟩
  have h := hc.integral_indicator_mul (φ := fun _ => (1 : ℂ)) (fun _ _ => rfl)
    (fun t _ => coe_mem_txSat_one d hp.self_mem_right t) t
  rw [Complex.real_smul, mul_one] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun a => ?_)
  change (1 : ℂ) * Ω''.indicator _ (a * t) = _
  rw [one_mul, scalarsIn_commute]

end Sanity

end GSpinGGP
