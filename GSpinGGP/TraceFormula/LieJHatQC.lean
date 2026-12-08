/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.BPJHatQuasiCharacter
import GSpinGGP.TraceFormula.LieDecomp
import GSpinGGP.TraceFormula.LieEndStep

/-!
# `ĵ(O, ·)` is a quasi-character on `𝔤⁰(F)` (discharging `GGPData.JHatQC`)

This file derives `GGPData.JHatQC` (the quasi-character hypothesis of `GGPData.end_step_of_jHat`
in `TraceFormula/LieEndStep.lean`) from `bp_prop_4_1_1_i_jHat` on the full Lie algebra
`𝔤 = gspin(W) × gspin(V)` (`Literature/BPJHatQuasiCharacter.lean`).

Every step beyond the printed statement of BP Prop 4.1.1(i) on `𝔤` for one fixed character `ψ` is
proved here:
1. **Regular-set congruence (`IsLieQuasiCharacter.congr_regularSet`)**: `IsLieQuasiCharacter`
   depends only on values on `regularSetLie 𝔤` (using `isRegularSS_conj_of_ad` for invariance and
   `exists_nhds_isRegularSS_add` for local expansions), so junk values of `jHat` off the regular
   set play no role.
2. **Passage from `𝔤` to `𝔤⁰` (`GGPData.isLieQuasiCharacter_jHat_lieZero_fixed`)**: for any
   nilpotent orbit `O` of `(Z_G(0), 𝔤⁰)`, `exists_nilOrbitEquiv_lieZero_lie` matches `O` with an
   orbit `E O` of `(Z_G(0), 𝔤)`, `nilOrbitCongr` identifies `(Z_G(0), 𝔤)` with `(G, 𝔤)`,
   `bp_prop_4_1_1_i_jHat` gives `IsLieQuasiCharacter` on `𝔤`, `isLieQuasiCharacter_restLie`
   restricts it to `𝔤⁰`, and `congr_regularSet` bridges the two functions on `𝔤⁰_reg`.
3. **Independence of `ψ` (`GGPData.isLieQuasiCharacter_jHat_lieZero`, `GGPData.jHatQC`)**:
   `isLieQuasiCharacter_lieZero_of_addChar` (`TraceFormula/LieQCAddChar.lean`) upgrades the result
   from `ψ` to every nontrivial additive character `ψ'`.
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Congruence on the regular set and `Z_G(0) = G` -/

/-- `Z_G(0) = G`: every unit commutes with `0`. -/
theorem lieGrpCentralizer_zero {A : Type*} [Ring A] (G : Subgroup Aˣ) :
    lieGrpCentralizer G (0 : A) = G := by
  ext u
  change u ∈ G ∧ (u : A) * 0 = 0 * u ↔ u ∈ G
  simp

/-- **`IsLieQuasiCharacter` depends only on values on `IsRegularSS 𝔤`**: conjugation preserves
`IsRegularSS 𝔤` (`isRegularSS_conj_of_ad`), and in a local expansion at semisimple `X`, shrinking
the neighbourhood via `exists_nhds_isRegularSS_add` ensures `X + Y` is regular semisimple in `𝔤`.
-/
theorem IsLieQuasiCharacter.congr_regularSet {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
    {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
    {ψ : NontrivialAddChar F} {θ₁ θ₂ : ↥𝔤 → ℂ}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (heq : ∀ Y : ↥𝔤, IsRegularSS 𝔤 (Y : A) → θ₁ Y = θ₂ Y)
    (h₁ : IsLieQuasiCharacter G 𝔤 b ψ θ₁) :
    IsLieQuasiCharacter G 𝔤 b ψ θ₂ := by
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩
  · have hYr : IsRegularSS 𝔤 (Y : A) := hY.2
    have hZr : IsRegularSS 𝔤 (Z : A) := by
      rw [hZ]
      exact isRegularSS_conj_of_ad G 𝔤 (fun g' X' hX' => hG g'.val g'.property X' hX') ⟨g, hg⟩ hYr
    rw [← heq Z hZr, ← heq Y hYr]
    exact h₁.1 g hg Y Z hY hZ
  · obtain ⟨c, hfin, ω, hω, hexp⟩ := h₁.2 X hXss
    obtain ⟨U, hU, hreg⟩ := exists_nhds_isRegularSS_add F 𝔤 hXss
    refine ⟨c, hfin, ω ∩ U, inter_mem hω hU, fun Y hY hYc hYr Z hZ => ?_⟩
    have hZr : IsRegularSS 𝔤 (Z : A) := by
      rw [hZ]
      exact hreg Y hY.2 hYc hYr
    rw [← heq Z hZr]
    exact hexp Y hY.1 hYc hYr Z hZ

/-! ## 2. `ĵ(O, ·)` on `𝔤⁰(F)` is a quasi-character for all `O` and all `ψ'` -/

namespace GGPData

variable (d : GGPData F)

/-- For every nilpotent orbit `O` of `(Z_G(0), 𝔤⁰)`, `ĵ_{𝔤⁰, ψ}(O, ·)` is a quasi-character on
`𝔤⁰(F)` for the same character `ψ`, proved from `bp_prop_4_1_1_i_jHat` on `𝔤` via
`exists_nilOrbitEquiv_lieZero_lie` and `isLieQuasiCharacter_restLie`. -/
theorem isLieQuasiCharacter_jHat_lieZero_fixed (ψ : NontrivialAddChar F)
    (O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ
      (fun Y => jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O
        (Y : d.ambient)) := by
  obtain ⟨E, -, hEj⟩ := d.exists_nilOrbitEquiv_lieZero_lie ψ d.lieZero.zero_mem (isSS_zero F)
  have hG0 : lieGrpCentralizer d.G 0 = d.G := lieGrpCentralizer_zero d.G
  have h𝔤0 : lieCentralizer d.lie 0 = d.lie := lieCentralizer_zero d.lie
  let O_full : NilOrbit d.G d.lie := nilOrbitCongr hG0 h𝔤0 (E O)
  have hqc_full : IsLieQuasiCharacter d.G d.lie d.bilin ψ
      (fun Y => jHat d.G d.lie d.bilin ψ O_full (Y : d.ambient)) :=
    bp_prop_4_1_1_i_jHat d ψ O_full
  have hqc_rest : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ
      (d.restLie (fun Y => jHat d.G d.lie d.bilin ψ O_full (Y : d.ambient))) :=
    d.isLieQuasiCharacter_restLie ψ hqc_full
  refine hqc_rest.congr_regularSet (fun g hg _ hY => d.conj_mem_lie0 ⟨g, hg⟩ hY) ?_
  intro Y hYr
  have hY0 : (Y : d.ambient) ∈ lieCentralizer d.lieZero 0 := by
    rw [lieCentralizer_zero]
    exact Y.property
  have hYreg : IsRegularSS (lieCentralizer d.lie 0) (0 + (Y : d.ambient)) := by
    rw [zero_add, lieCentralizer_zero]
    exact d.isRegularSS_lieZero_iff.mp hYr
  change jHat d.G d.lie d.bilin ψ O_full (Y : d.ambient) =
    jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O (Y : d.ambient)
  rw [show jHat d.G d.lie d.bilin ψ O_full (Y : d.ambient) =
      jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0) d.bilin ψ (E O) (Y : d.ambient) from
        jHat_nilOrbitCongr hG0 h𝔤0 d.bilin ψ (E O) (Y : d.ambient)]
  simpa only [zero_add] using hEj O 0 (Y : d.ambient) (zero_mem d.lieCenter) hY0 hYreg

/-- **Every `ĵ_{𝔤⁰, ψ}(O, ·)` is a quasi-character on `𝔤⁰(F)` for every `ψ'`**, proved from
`bp_prop_4_1_1_i_jHat` on `𝔤` and `ψ`-independence (`isLieQuasiCharacter_lieZero_of_addChar`). -/
theorem isLieQuasiCharacter_jHat_lieZero (ψ ψ' : NontrivialAddChar F)
    (O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ'
      (fun Y => jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O
        (Y : d.ambient)) :=
  d.isLieQuasiCharacter_lieZero_of_addChar ψ ψ' (d.isLieQuasiCharacter_jHat_lieZero_fixed ψ O)

/-- **Discharging `GGPData.JHatQC`** (the quasi-character hypothesis of `GGPData.end_step_of_jHat`
in `TraceFormula/LieEndStep.lean`): holds for every datum `d : GGPData F` (no hyperbolic-plane
exclusion is needed). -/
theorem jHatQC (ψ : NontrivialAddChar F) : d.JHatQC ψ :=
  fun O _ ψ' => d.isLieQuasiCharacter_jHat_lieZero ψ ψ' O

end GGPData

end GSpinGGP
