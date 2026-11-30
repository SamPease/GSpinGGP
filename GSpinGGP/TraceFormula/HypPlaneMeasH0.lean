/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneKernel

/-!
# The measure `dX` on `𝔥⁰` and the measures of Waldspurger 2010 §7.2

Pieces of the identification of `ad_* dX` on `𝔥⁰ ≅ so(W) × 𝔲` with `dY dN` (`W` a hyperbolic
plane):

* `W1Input.μUH_eq_map_prod`, `W1Input.μUH_mul`: `d(uh) = du dh` as measures, and on products.
* `GGPData.eventually_toSOV_eq_expA`: `P(e^X) = e^{ad X_V}` near `0`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}
  {ψ : NontrivialAddChar F}

/-- **`d(uh) = du dh` as measures**: `μUH` is the push-forward of `μU ⊗ μH` under
`(u, h) ↦ u h`.  Both are Haar measures (`isHaarMeasure_map_prod`), so they differ by a scalar,
which is `1` because they integrate a continuous compactly supported function with nonzero
integral alike (`μUH_prod`). -/
theorem W1Input.μUH_eq_map_prod (I : L.W1Input ψ) (e : ↥L.Ubar × ↥L.Hbar' ≃ₜ ↥L.UHbar)
    (he : ∀ p, e p =
      Subgroup.inclusion L.Ubar_le_UHbar p.1 * Subgroup.inclusion L.Hbar'_le_UHbar p.2) :
    I.μUH = (I.μU.prod I.μH).map e := by
  haveI := I.μUH_haar
  haveI := I.μU_haar
  haveI := I.μH_haar
  set μ₁ := (I.μU.prod I.μH).map e with hμ₁
  haveI := L.isHaarMeasure_map_prod I.μU I.μH e he
  -- integrals of compactly supported continuous functions agree
  have hint : ∀ φ : ↥L.UHbar → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ x ∂I.μUH = ∫ x, φ x ∂μ₁ := by
    intro φ hφ hφc
    rw [I.μUH_prod φ hφ hφc, hμ₁, e.measurableEmbedding.integral_map,
      integral_prod (fun x => φ (e x))
        ((hφ.comp e.continuous).integrable_of_hasCompactSupport (hφc.comp_homeomorph e))]
    simp only [he]
  -- a bump function at `1`
  obtain ⟨φ, hφ1, -, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : ↥L.UHbar))) isClosed_empty (Set.disjoint_empty _)
  have hpos : 0 < ∫ x, φ x ∂μ₁ :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) hφc
      (fun x => (hφ01 x).1) (by rw [hφ1 rfl]; exact one_ne_zero)
  have hc := Measure.haarScalarFactor_eq_integral_div I.μUH μ₁ φ.continuous hφc hpos.ne'
  rw [hint φ φ.continuous hφc, div_self hpos.ne'] at hc
  rw [Measure.isMulLeftInvariant_eq_smul I.μUH μ₁, NNReal.coe_eq_one.mp hc, one_smul]

/-- **`d(uh) = du dh` on products**: for all `SU ⊆ U(F)` and `SH ⊆ H(F)`, the set `SU · SH` has
`μUH`-measure `μU(SU) μH(SH)` (`μUH_eq_map_prod`; `(u, h) ↦ u h` is a homeomorphism). -/
theorem W1Input.μUH_mul (I : L.W1Input ψ) (SU : Set ↥L.Ubar) (SH : Set ↥L.Hbar') :
    I.μUH {s | ∃ u ∈ SU, ∃ h ∈ SH,
      s = Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h} =
      I.μU SU * I.μH SH := by
  haveI := I.μU_haar
  haveI := I.μH_haar
  obtain ⟨e, he⟩ := L.exists_homeomorph_Ubar_prod_Hbar'
  have hE : {s | ∃ u ∈ SU, ∃ h ∈ SH,
      s = Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h} =
      e.symm ⁻¹' (SU ×ˢ SH) := by
    ext s
    constructor
    · rintro ⟨u, hu, h, hh, rfl⟩
      rw [Set.mem_preimage, ← he (u, h), Homeomorph.symm_apply_apply]
      exact ⟨hu, hh⟩
    · intro hs
      refine ⟨(e.symm s).1, hs.1, (e.symm s).2, hs.2, ?_⟩
      rw [← he, Homeomorph.apply_symm_apply]
  rw [hE, I.μUH_eq_map_prod e he,
    show (I.μU.prod I.μH).map e = (I.μU.prod I.μH).map e.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply]
  have hpre : ⇑e.toMeasurableEquiv ⁻¹' (⇑e.symm ⁻¹' (SU ×ˢ SH)) = SU ×ˢ SH := by
    ext p; simp
  rw [hpre, Measure.prod_prod]

end LuoDatum

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **`P(e^X) = e^{ad X_V}` on `SO(V)` near `0`**: for `X ∈ 𝔤` near `0` and `g = e^X ∈ G(F)`,
`toSOV g = e^{ad X_V}` (the `V`-component of `eventually_toGbarU_eq_expA_toSOLin`). -/
theorem eventually_toSOV_eq_expA :
    ∀ᶠ X in 𝓝 (0 : d.ambient), X ∈ d.lie → ∀ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = expA F X →
        (((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) =
          expA F (adV d.QV X.2 : d.luoOf.EndV) := by
  haveI : IsModuleTopology F (Module.End F d.luoOf.V) := ⟨rfl⟩
  have hs := eventually_map_expA (F := F) (A := d.luoOf.Amb) d.luoOf.sndA.toLinearMap
    (fun X n => map_pow d.luoOf.sndA X n)
  have hc : Continuous d.toSOLin := IsModuleTopology.continuous_of_linearMap _
  have e0 := (hc.tendsto' 0 0 (map_zero _)).eventually hs
  filter_upwards [e0, d.eventually_toGbarU_eq_expA_toSOLin] with X h0 h1 hX g hg
  have k := congrArg d.luoOf.sndA (h1 hX g hg)
  rw [show d.luoOf.sndA (expA F (d.toSOLin X)) = _ from h0] at k
  exact k

end GGPData

end GSpinGGP
