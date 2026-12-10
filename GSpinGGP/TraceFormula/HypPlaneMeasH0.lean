/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneKernel
import GSpinGGP.TraceFormula.W1InputGeneral
import GSpinGGP.TraceFormula.LuoJLieExp

/-!
# The measure `dX` on `𝔥⁰` and the measures of Waldspurger 2010 §7.2

Pieces of the identification of `ad_* dX` on `𝔥⁰ ≅ so(W) × 𝔲` with `dY dN` (`W` a hyperbolic
plane), from the general comparison `map_lieHCLE_eq_prod`:

* `GGPData.exists_toSOV_eq_of_lmulPi_sub_one_le`: every element of `U(F)SO(W)(F)` near `1` is
  `P(e^X)` for a small `X ∈ 𝔥⁰` (the `exp` chart of `H(F)/A_{G,H}(F)`, `exists_expA_chart_H`).
* `GGPData.hbarOfUH`: `H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F) ≅ H̄(F)`, induced by `G → Ḡ`
  (`hbarOfUH_mk`).
* `GGPData.exists_rect_map_toSoWLieU_measH0`: one rectangle `R` with `ad_* dX(R) = (dY dN)(R)`.
* `GGPData.map_toSoWLieU_measH0`: **`ad_* dX = dY dN`**.
* `GGPData.kernelLie_sliceV_eq_Ig`: the Lie side of the kernel identity.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **Points of `U(F)SO(W)(F)` near `1` come from small elements of `𝔥⁰`**: for an isomorphism
`j : H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` induced by `P`, and every neighbourhood `W` of `0` in `𝔥⁰`,
there is `s > 0` such that every `x ∈ U(F)SO(W)(F)` with `‖x − 1‖ ≤ s` is `P(h)` for some
`h = e^X ∈ H(F)` with `X ∈ W`. -/
theorem exists_toSOV_eq_of_lmulPi_sub_one_le (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    {W : Set ↥d.lieH0} (hW : W ∈ 𝓝 (0 : ↥d.lieH0)) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : ↥d.luoOf.UHbar,
      ‖lmulPi F ((((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) - 1)‖ ≤ s →
      ∃ X ∈ W, ∃ h : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) ∧
        (x : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G) := by
  obtain ⟨-, -, Φ, UΦ, hUΦo, hUΦ0, -, hΦn, hΦX, -⟩ := d.exists_expA_chart_H
  have hW' : W ∩ UΦ ∈ 𝓝 (0 : ↥d.lieH0) := inter_mem hW (hUΦo.mem_nhds hUΦ0)
  have hN1 : j '' (Φ '' (W ∩ UΦ)) ∈ 𝓝 (1 : ↥d.luoOf.UHbar) := by
    have := j.toHomeomorph.isOpenMap.image_mem_nhds (hΦn _ hW')
    simpa using this
  obtain ⟨s, hs, hsO⟩ := exists_lmulPi_sub_one_le_subset (F := F) (A := d.luoOf.EndV)
    (f := fun x : ↥d.luoOf.UHbar => ((x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ))
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal) rfl hN1
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨_, ⟨X, hXW, rfl⟩, hxj⟩ := hsO x hx
  obtain ⟨h, hh, hΦ⟩ := hΦX X hXW.2
  refine ⟨X, hXW.1, h, hh, ?_⟩
  rw [← hxj, hΦ, hj]

/-- The isomorphism `H(F)/A_{G,H}(F) ≅ H̄(F)` through `U(F)SO(W)(F)`: `j` followed by the inverse of
`hbarUHEquiv`. -/
def hbarOfUH (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar) : d.HmodAGH ≃ₜ* ↥d.luoOf.Hbar :=
  j.trans d.luoOf.hbarUHEquiv.symm

/-- `hbarOfUH j` is induced by `G → Ḡ` when `j` is induced by `G → SO(V)`. -/
theorem hbarOfUH_mk (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (h : ↥d.H) : ((d.hbarOfUH j (QuotientGroup.mk h) : ↥d.luoOf.Gbar)) = d.toGbar (h : ↥d.G) := by
  have hmem : d.toGbar (h : ↥d.G) ∈ d.luoOf.Hbar :=
    Subgroup.mem_subgroupOf.2 (d.toGbarU_mem_HbarU h.property)
  have key : d.luoOf.hbarUHEquiv ⟨d.toGbar (h : ↥d.G), hmem⟩ = j (QuotientGroup.mk h) :=
    Subtype.ext (by rw [hj]; rfl)
  change ((d.luoOf.hbarUHEquiv.symm (j (QuotientGroup.mk h)) : ↥d.luoOf.Hbar) : ↥d.luoOf.Gbar) = _
  rw [← key, ContinuousMulEquiv.symm_apply_apply]

/-- `ad_* dX` on `so(W) × 𝔲` is the image under `lieHCLE` of `ad_* dX` on `𝔥`. -/
theorem map_toSoWLieU_measH0_eq :
    Measure.map d.toSoWLieU d.measH0 = (d.measH0.map d.toSOHCLE).map d.luoOf.lieHCLE := by
  haveI := t2Space_of_moduleTopology F d.luoOf.EndW
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieU
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.soW.toSubmodule
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieH
  exact (Measure.map_map d.luoOf.lieHCLE.continuous.measurable
    d.toSOHCLE.continuous.measurable).symm

/-- The image of the Haar measure of `H(F)/A_{G,H}(F)` under `j` is the image under
`hbarUHEquiv` of its image under `hbarOfUH j`. -/
theorem map_haar_eq_map_hbarOfUH (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar) :
    Measure.map j (Measure.haar : Measure d.HmodAGH) =
      ((Measure.haar : Measure d.HmodAGH).map (d.hbarOfUH j)).map d.luoOf.hbarUHEquiv := by
  rw [Measure.map_map (map_continuous d.luoOf.hbarUHEquiv).measurable
    (map_continuous (d.hbarOfUH j)).measurable]
  congr 1

/-- **One rectangle with equal measures** (the comparison of `exp` on `𝔥⁰` with `d(uh) = du dh`):
there is a measurable `R ⊆ so(W) × 𝔲` with `0 < (dY dN)(R) < ∞` and `ad_* dX (R) = (dY dN)(R)`.
This is `exists_rect_map_lieHCLE` for `dh` the image of the Haar measure of `H(F)/A_{G,H}(F)` under
`hbarOfUH j` and `dX` the image of `ad_* dX` (`isExpCompatH_map_toSOHCLE`). -/
theorem exists_rect_map_toSoWLieU_measH0 (ψ : NontrivialAddChar F) (I : d.luoOf.W1Input ψ)
    (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) :
    ∃ R : Set (↥d.luoOf.soW × ↥d.luoOf.lieU), MeasurableSet R ∧ (I.μ𝔥.prod I.μ𝔲) R ≠ 0 ∧
      (I.μ𝔥.prod I.μ𝔲) R ≠ ⊤ ∧ Measure.map d.toSoWLieU d.measH0 R = (I.μ𝔥.prod I.μ𝔲) R := by
  have hE := d.isExpCompatH_map_toSOHCLE (d.hbarOfUH j) (d.hbarOfUH_mk j hj)
  have hUH := hμ.trans (d.map_haar_eq_map_hbarOfUH j)
  obtain ⟨R, hRm, hR0, hRtop, hReq⟩ := d.luoOf.exists_rect_map_lieHCLE I hE hUH
  exact ⟨R, hRm, hR0, hRtop, by rw [d.map_toSoWLieU_measH0_eq]; exact hReq⟩

/-- **`dX` on `𝔥⁰` is `dY dN` on `so(W) × 𝔲`** for the measures of a `W1Input` whose measure on
`U(F)SO(W)(F)` is the push-forward of the Haar measure of `H(F)/A_{G,H}(F)` (`map_lieHCLE_eq_prod`
for `dh` the image of that Haar measure under `hbarOfUH j`). -/
theorem map_toSoWLieU_measH0 (ψ : NontrivialAddChar F) (I : d.luoOf.W1Input ψ)
    (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) :
    Measure.map d.toSoWLieU d.measH0 = I.μ𝔥.prod I.μ𝔲 := by
  have hE := d.isExpCompatH_map_toSOHCLE (d.hbarOfUH j) (d.hbarOfUH_mk j hj)
  have hUH := hμ.trans (d.map_haar_eq_map_hbarOfUH j)
  rw [d.map_toSoWLieU_measH0_eq]
  exact d.luoOf.map_lieHCLE_eq_prod I hE hUH

/-- **`K^Lie(F ∘ slice, x) = I(1, F ∘ σ, P(x))`** (`σ(Z) = ad⁻¹(0, Z)`) for the data of a
`W1Input` with `ξ_i = 1` whose measure on `U(F)SO(W)(F)` is the push-forward of the Haar measure
of `H(F)/A_{G,H}(F)` (`kernelLie_sliceV_eq_Ig_of_map`, `map_toSoWLieU_measH0`). -/
theorem kernelLie_sliceV_eq_Ig (ψ : NontrivialAddChar F) (I : d.luoOf.W1Input ψ)
    (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) (hξ : I.ξc = fun _ => 1)
    (Φ : ↥d.lieZero → ℂ)
    (hΦ : IsTestFn fun Z : ↥d.luoOf.soV => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
    (x : ↥d.G) :
    d.kernelLie ψ (fun X => Φ (d.sliceV X)) x =
      I.Ig (fun _ => 1) (fun Z => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) (d.toSOV x) :=
  d.kernelLie_sliceV_eq_Ig_of_map ψ I (d.map_toSoWLieU_measH0 ψ I j hj hμ) hξ Φ hΦ x

end GGPData

end GSpinGGP
