/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.HarmonicAnalysis.XiConjugate
import GSpinGGP.HarmonicAnalysis.XiExpBound
import GSpinGGP.TraceFormula.XiIntegrableH

/-!
# `Ξ^G` on the second factor, and exponential bounds for `Ξ^G`

* `GGPData.exists_xiHC_inr_le`: `Ξ^G(1, v) ≤ C Ξ^{GSpin(V)}(v)`, for `Ξ^{GSpin(V)}` defined by the
  minimal parabolic subgroup and the compact subgroup that are the projections of those of `G`.
* `GGPData.exists_xiHC_mul_le_exp`: `Ξ^G(g g')` and `Ξ^G(g' g)` are at most `C e^{α σ(g')} Ξ^G(g)`.

The arguments are the same over the three fields; the binder `[PAdicField F]` is that of `Ξ^G`.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `GSpin(V)(F)` is unimodular. -/
instance isMulRightInvariant_haar_GSpin_QV :
    (Measure.haar : Measure (GSpin d.QV)).IsMulRightInvariant :=
  Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one fun v => by
    have h := Measure.modularCharacter_continuousMulEquiv d.pairEquiv (1, v)
    rwa [Measure.modularCharacter_prod, map_one, one_mul, d.modularCharacter_G, eq_comm] at h

namespace IwasawaDatum

variable (IW : d.IwasawaDatum)

/-- The projection to `GSpin(V)` of the Iwasawa decomposition of `G`. -/
def sndDecomp : IwasawaDecomp (GSpin d.QV) where
  P := flagStab IW.FV
  K := IW.K.map d.snd
  isClosed_P := isClosed_flagStab IW.FV
  isCompact_K := IW.isCompact_K.image d.continuous_snd
  mul_eq v := by
    obtain ⟨p, hp, k, hk, h⟩ := IW.mul_eq (d.inr v)
    exact ⟨d.snd p, hp.2, d.snd k, ⟨k, hk, rfl⟩, by rw [← map_mul, ← h]; rfl⟩

/-- `P₀ = P_W × P_V`. -/
private def prodEquivP0 : (↥(flagStab IW.FW) × ↥(flagStab IW.FV)) ≃ₜ* ↥IW.toIwasawaDecomp.P where
  toFun p := ⟨d.pair (p.1, p.2), p.1.2, p.2.2⟩
  invFun x := (⟨d.fst x, x.2.1⟩, ⟨d.snd x, x.2.2⟩)
  left_inv _ := rfl
  right_inv x := Subtype.ext (d.pair_fst_snd x)
  map_mul' p q := Subtype.ext (map_mul d.pair (p.1.1, p.2.1) (q.1.1, q.2.1))
  continuous_toFun := (d.continuous_pair.comp ((continuous_subtypeVal.comp
    _root_.continuous_fst).prodMk (continuous_subtypeVal.comp
      _root_.continuous_snd))).subtype_mk _
  continuous_invFun := ((d.continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
    ((d.continuous_snd.comp continuous_subtypeVal).subtype_mk _)

/-- `δ_{P₀}(1, p) = δ_{P_V}(p)`. -/
private theorem delta_inr (p : ↥(flagStab IW.FV)) :
    IW.toIwasawaDecomp.delta ⟨d.inr p, one_mem (flagStab IW.FW), p.2⟩ = IW.sndDecomp.delta p := by
  have : LocallyCompactSpace ↥(flagStab IW.FW) := (isClosed_flagStab IW.FW).locallyCompactSpace
  have : LocallyCompactSpace ↥(flagStab IW.FV) := (isClosed_flagStab IW.FV).locallyCompactSpace
  have h := Measure.modularCharacter_continuousMulEquiv IW.prodEquivP0 (1, p)
  rw [Measure.modularCharacter_prod, map_one, one_mul] at h
  exact congrArg NNReal.toReal h

end IwasawaDatum

/-- **`Ξ^G(1, v) ≤ C Ξ^{GSpin(V)}(v)`.** -/
theorem exists_xiHC_inr_le (IW : d.IwasawaDatum) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, IW.xiHC (d.inr v) ≤ C * IW.sndDecomp.xi v := by
  set I := IW.toIwasawaDecomp
  set J := IW.sndDecomp
  -- `ρ_G` is bounded on the compact set `fst(K) × snd(K)`
  have hS : IsCompact ((fun x : ↥d.G × ↥d.G => d.pair (d.fst x.1, d.snd x.2)) ''
      ((IW.K : Set ↥d.G) ×ˢ (IW.K : Set ↥d.G))) :=
    (IW.isCompact_K.prod IW.isCompact_K).image (d.continuous_pair.comp
      ((d.continuous_fst.comp _root_.continuous_fst).prodMk
        (d.continuous_snd.comp _root_.continuous_snd)))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn I.continuous_rho.continuousOn
  have hpt : ∀ (k : ↥IW.K) (v : GSpin d.QV), √(I.rho ((k : ↥d.G) * d.inr v)) ≤
      √M * √(J.rho (d.snd k * v)) := fun k v => by
    obtain ⟨k', hk', hk''⟩ := (J.iwK (d.snd k * v)).2
    set p := J.iwP (d.snd k * v)
    have h1 : (k : ↥d.G) * d.inr v = d.inr p * d.pair (d.fst k, d.snd k') := by
      refine d.G_ext ?_ ?_
      · change d.fst k * 1 = 1 * d.fst k
        rw [mul_one, one_mul]
      · change d.snd k * v = p * d.snd k'
        rw [hk'', J.iwP_mul_iwK]
    have h2 : I.rho ((k : ↥d.G) * d.inr v) = J.rho (d.snd k * v) *
        I.rho (d.pair (d.fst k, d.snd k')) := by
      rw [h1]
      refine (I.rho_mul_left ⟨d.inr p, one_mem (flagStab IW.FW), p.2⟩ _).trans ?_
      rw [IW.delta_inr p]; rfl
    rw [h2, Real.sqrt_mul (J.rho_pos _).le, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact (le_abs_self _).trans (hM _ ⟨(k, k'), ⟨k.2, hk'⟩, rfl⟩)
  refine ⟨√M + 1, by positivity, fun v => ?_⟩
  have hc : Continuous fun x : GSpin d.QV => √(J.rho (x * v)) :=
    Real.continuous_sqrt.comp (J.continuous_rho.comp (continuous_id.mul continuous_const))
  have h3 := I.average_K_comp J d.snd d.continuous_snd rfl hc
  have h4 := integral_mono (I.integrable_sqrt_rho_mul (d.inr v))
    ((((hc.comp d.continuous_snd).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul √M) fun k => hpt k v
  rw [integral_const_mul] at h4
  have h5 : IW.xiHC (d.inr v) ≤ √M * J.xi v := by
    refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
    rw [mul_left_comm]
    exact congrArg (√M * ·) h3.symm
  exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) (J.xi_nonneg v))

/-- **`Ξ^G` moves by at most an exponential**: `Ξ^G(g g'), Ξ^G(g' g) ≤ C e^{α σ(g')} Ξ^G(g)`. -/
theorem exists_xiHC_mul_le_exp (IW : d.IwasawaDatum) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ g g' : ↥d.G,
      IW.xiHC (g * g') ≤ C * Real.exp (α * d.logNormG g') * IW.xiHC g ∧
      IW.xiHC (g' * g) ≤ C * Real.exp (α * d.logNormG g') * IW.xiHC g :=
  IW.toIwasawaDecomp.exists_xi_mul_le_exp (F := F)

end GGPData

end GSpinGGP
