/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneKernel

/-!
# The measure `dX` on `𝔥⁰` and the measures of Waldspurger 2010 §7.2

Pieces of the identification of `ad_* dX` on `𝔥⁰ ≅ so(W) × 𝔲` with `dY dN` (`W` a hyperbolic
plane):

* `W1Input.μUH_mul_compactOpen`: `d(uh) = du dh` on products of compact open sets.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}
  {ψ : NontrivialAddChar F}

/-- **`d(uh) = du dh` on products of compact open sets**: for compact open `SU ⊆ U(F)` and
`SH ⊆ H(F)`, the set `SU · SH ⊆ U(F)H(F)` has measure `μU(SU) μH(SH)` (`μUH_prod` applied to its
indicator, which is continuous; `(u, h) ↦ u h` is injective, `exists_homeomorph_Ubar_prod_Hbar'`). -/
theorem W1Input.μUH_mul_compactOpen (I : L.W1Input ψ) {SU : Set ↥L.Ubar} {SH : Set ↥L.Hbar'}
    (hSUc : IsCompact SU) (hSUo : IsOpen SU) (hSHc : IsCompact SH) (hSHo : IsOpen SH) :
    I.μUH {s | ∃ u ∈ SU, ∃ h ∈ SH,
      s = Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h} =
      I.μU SU * I.μH SH := by
  classical
  haveI := I.μUH_haar
  haveI := I.μU_haar
  haveI := I.μH_haar
  obtain ⟨e, he⟩ := L.exists_homeomorph_Ubar_prod_Hbar'
  set E : Set ↥L.UHbar := {s | ∃ u ∈ SU, ∃ h ∈ SH,
    s = Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h} with hEdef
  have hEe : E = e '' (SU ×ˢ SH) := by
    ext s
    constructor
    · rintro ⟨u, hu, h, hh, rfl⟩; exact ⟨(u, h), ⟨hu, hh⟩, he _⟩
    · rintro ⟨⟨u, h⟩, ⟨hu, hh⟩, rfl⟩; exact ⟨u, hu, h, hh, he _⟩
  have hEc : IsCompact E := by rw [hEe]; exact (hSUc.prod hSHc).image e.continuous
  have hEo : IsOpen E := by rw [hEe]; exact e.isOpenMap _ (hSUo.prod hSHo)
  have hEcl : IsClopen E := ⟨hEc.isClosed, hEo⟩
  set φ : ↥L.UHbar → ℝ := E.indicator 1 with hφ
  have hφc : Continuous φ := hEcl.continuous_indicator continuous_const
  have hφs : HasCompactSupport φ :=
    HasCompactSupport.intro hEc fun s hs => Set.indicator_of_notMem hs _
  have hprod := I.μUH_prod φ hφc hφs
  have hmem : ∀ u h, Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h
      ∈ E ↔ u ∈ SU ∧ h ∈ SH := by
    intro u h
    rw [hEe, ← he (u, h), e.injective.mem_set_image]
    rfl
  have hin : ∀ u h, φ (Subgroup.inclusion L.Ubar_le_UHbar u *
      Subgroup.inclusion L.Hbar'_le_UHbar h) =
      SU.indicator (1 : ↥L.Ubar → ℝ) u * SH.indicator (1 : ↥L.Hbar' → ℝ) h := by
    intro u h
    by_cases hu : u ∈ SU <;> by_cases hh : h ∈ SH <;>
      simp [hφ, Set.indicator, hmem, hu, hh]
  simp_rw [hin] at hprod
  rw [hφ, integral_indicator_one hEo.measurableSet] at hprod
  simp_rw [integral_const_mul] at hprod
  rw [integral_indicator_one hSHo.measurableSet, integral_mul_const,
    integral_indicator_one hSUo.measurableSet] at hprod
  have h1 : I.μUH E ≠ ⊤ := hEc.measure_lt_top.ne
  have h2 : I.μU SU ≠ ⊤ := hSUc.measure_lt_top.ne
  have h3 : I.μH SH ≠ ⊤ := hSHc.measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_toReal h3,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp only [measureReal_def] at hprod
  rw [hprod]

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
