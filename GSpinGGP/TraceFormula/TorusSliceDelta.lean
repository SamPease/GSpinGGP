/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TorusSliceExp
import GSpinGGP.Foundations.GSpinExpAd
import GSpinGGP.Foundations.ExpSubOneDet
import GSpinGGP.Foundations.WeylDiscExp
import GSpinGGP.TraceFormula.LuoTransfer

/-!
# `Δ(e^X) = Δ(X)` and `D^G(e^X) = D^G(X)` near conjugates of `0`

For `X ∈ gspin(W)` conjugate to a small element and `t ∈ GSpin(W)(F)` with `t = e^X`, the factors
`Δ` and `D^G` of the two torus integrands of (12.1.10) agree (Thesis Prop 12.1.1(iv), (6.5.9)):
* `exists_nhds_deltaGGP_eq_deltaLie_of_diagLie_conj`:
  `|det((P(t) − 1)|_{W''_t})|_F = |det(X|_{W''_X})|_F`;
* `exists_nhds_weylDisc_eq_weylDiscLie_of_diagLie_conj`: `D^G(t)` on `𝔤` equals `D^G((X, X))`
  on `𝔤⁰`.

Both sides are conjugation invariant (`deltaGGP_conj`, `deltaLie_conj`), which reduces to `X`
small; then `P(e^X) = e^{ad X}` (`eventually_specP_eq_expA_adV`) and `e^A − 1` has the same image as
`A` and the same determinant on it for small `A` (`eventually_range_expA_sub_one`).
-/

noncomputable section

open Topology Filter CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`Δ(e^X) = Δ(X)`** for `X ∈ gspin(W)` conjugate (by `GSpin(W)(F)`) to an element of a fixed
neighbourhood of `0`, uniformly in the conjugating element. -/
theorem exists_nhds_deltaGGP_eq_deltaLie :
    ∃ U ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ (g : ↥(GSpin d.QW)), ∀ Y ∈ U,
      ∀ X : CliffordAlgebra d.QW, X ∈ gspin d.QW →
      X = ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
        (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
      deltaGGP d t = d.deltaLie X := by
  let _ : TopologicalSpace (Module.End F (Fin d.m → F)) :=
    moduleTopology F (Module.End F (Fin d.m → F))
  have : IsModuleTopology F (Module.End F (Fin d.m → F)) := ⟨rfl⟩
  have h1 := eventually_specP_eq_expA_adV (F := F) d.QW
  have hadc : Continuous (adV d.QW) := IsModuleTopology.continuous_of_linearMap _
  have h2 := (hadc.tendsto' 0 0 (map_zero _)).eventually
    (eventually_range_expA_sub_one (F := F) (V := Fin d.m → F))
  refine ⟨_, h1.and h2, fun g Y hY X hX hXY t ht => ?_⟩
  obtain ⟨hY1, hY2⟩ := hY
  -- `Y = g⁻¹ X g ∈ gspin(W)`
  have hYX : Y = (((g⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X *
      ((((g⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) := by
    rw [hXY, Subgroup.coe_inv, inv_inv]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hYg : Y ∈ gspin d.QW := by
    rw [hYX]
    exact conj_mem_gspin d.QW g⁻¹ hX
  -- `t' = g⁻¹ t g = e^Y`
  set t' : ↥(GSpin d.QW) := g⁻¹ * t * g
  have ht' : ((t' : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F Y := by
    rw [hYX, expA_units_conj, ← ht]
    simp only [t', Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, inv_inv]
  have htt : t = g * t' * g⁻¹ := by simp [t', mul_assoc]
  have hP : ((specP d.QW t' : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) :
      Module.End F (Fin d.m → F)) = expA F (adV d.QW Y) := hY1 hYg t' ht'
  rw [htt, deltaGGP_conj, hXY, d.deltaLie_conj g hYg, deltaGGP_eq]
  change absF (detIm _) = absF (detIm (adV d.QW Y))
  rw [show ((specP d.QW t' : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) : Module.End F (Fin d.m → F)) -
      LinearMap.id = expA F (adV d.QW Y) - 1 by rw [hP]; rfl]
  exact hY2.2

/-- **`Δ(e^X) = Δ(X)` for `(X, X)` conjugate into a small neighbourhood of `0` by `G(F)`** (the
smallness condition of the descent neighbourhoods): the `W`-component of `g Y g⁻¹` is
`g_W Y_W g_W⁻¹`, so `exists_nhds_deltaGGP_eq_deltaLie` applies with the neighbourhood
`{Y : Y_W ∈ U}` of `0` in `C(W) × C(V)`.  Stated in the form of
`exists_nhds_isGammaElt_expA_iff_of_diagLie_conj`. -/
theorem exists_nhds_deltaGGP_eq_deltaLie_of_diagLie_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (T : d.GammaTorus) (X : CliffordAlgebra d.QW),
      X ∈ d.lieTorus T.1 →
      (∃ g : ↥d.G, ∃ Y ∈ ω₀,
        d.diagLie X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
      deltaGGP d t = d.deltaLie X := by
  obtain ⟨U, hU, h⟩ := d.exists_nhds_deltaGGP_eq_deltaLie
  have hfst : Continuous (Prod.fst : d.ambient → CliffordAlgebra d.QW) :=
    IsModuleTopology.continuous_of_linearMap
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
  refine ⟨Prod.fst ⁻¹' U, hfst.continuousAt.preimage_mem_nhds (by simpa using hU),
    fun T X hX ⟨g, Y, hY, hXY⟩ => h (d.fst g) Y.1 hY X hX.1.1 ?_⟩
  have e := congrArg Prod.fst hXY
  rw [show (d.diagLie X).1 = X from rfl] at e
  rw [e, Prod.fst_mul, Prod.fst_mul, val_fst]
  congr 1

/-- **`D^G(e^X) = D^G(X)` for `(X, X)` conjugate into a small neighbourhood of `0` by `G(F)`**,
uniformly in the torus and the conjugating element: the group discriminant of `t = e^X` on all of
`𝔤 = gspin(W) × gspin(V)` (`weylDisc d.lie`) equals the Lie discriminant of `(X, X)` on
`𝔤⁰ = so(W) × so(V)` (`weylDiscLie d.lieZero`).  Both are invariant under `Ad(G)`
(`weylDisc_units_conj`, `weylDiscLie_units_conj`), which reduces to `Y` small, where
`eventually_weylDisc_eq_weylDiscLie` applies; the centre `𝔷` of `𝔤 = 𝔷 ⊕ 𝔤⁰` does not change the
Lie discriminant (`weylDiscLie_eq_of_isCompl_of_central`).  Stated in the form of
`exists_nhds_isGammaElt_expA_iff_of_diagLie_conj`. -/
theorem exists_nhds_weylDisc_eq_weylDiscLie_of_diagLie_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (T : d.GammaTorus) (X : CliffordAlgebra d.QW),
      X ∈ d.lieTorus T.1 →
      (∃ g : ↥d.G, ∃ Y ∈ ω₀,
        d.diagLie X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
      weylDisc d.lie ((d.diag t : ↥d.G) : d.ambientˣ) = weylDiscLie d.lieZero (d.diagLie X) := by
  obtain ⟨U, hU, h⟩ :=
    (eventually_weylDisc_eq_weylDiscLie (F := F) (A := d.ambient) d.lie).exists_mem
  refine ⟨U, hU, fun T X hX ⟨g, Y, hY, hXY⟩ t ht => ?_⟩
  have hX' : d.diagLie X ∈ d.lieZero := d.diagLie_mem_lieZero hX.1
  -- `Y = g⁻¹ (X, X) g ∈ 𝔤`
  have hYX : Y = (((g⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) * d.diagLie X *
      ((((g⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) := by
    rw [hXY, Subgroup.coe_inv, inv_inv]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hYlie : Y ∈ d.lie := by
    rw [hYX]
    exact d.conj_mem_lie g⁻¹ (d.lieZero_le_lie hX')
  -- `(t, t) = g e^Y g⁻¹`
  have hne : expA F X ≠ 0 := by rw [← ht]; exact Units.ne_zero _
  have hdiag : (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (d.diagLie X) := by
    rw [coe_diag_eq_diagLie, ht, d.expA_diagLie hne]
  set u : d.ambientˣ := (g : d.ambientˣ) with hu
  set x₀ : d.ambientˣ := u⁻¹ * ((d.diag t : ↥d.G) : d.ambientˣ) * u with hx₀def
  have hx₀ : (x₀ : d.ambient) = expA F Y := by
    rw [hYX, expA_units_conj, ← hdiag]
    simp only [x₀, Subgroup.coe_inv, inv_inv, Units.val_mul]
    rfl
  have hdx : ((d.diag t : ↥d.G) : d.ambientˣ) = u * x₀ * u⁻¹ := by
    simp only [x₀, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [mul_assoc, mul_inv_cancel, mul_one]
  have hmap : d.lie.toSubmodule.map (conjAd F u).toLinearMap = d.lie.toSubmodule := by
    refine le_antisymm ?_ fun Z hZ => ⟨conjAd F u⁻¹ Z, ?_, ?_⟩
    · rintro _ ⟨Z, hZ, rfl⟩
      exact d.conj_mem_lie g hZ
    · have := d.conj_mem_lie g⁻¹ hZ
      simpa [u] using this
    · change (u : d.ambient) * (((u⁻¹ : d.ambientˣ) : d.ambient) * Z * ((u⁻¹⁻¹ : d.ambientˣ) :
        d.ambient)) * ((u⁻¹ : d.ambientˣ) : d.ambient) = Z
      simp [mul_assoc]
  rw [hdx, weylDisc_units_conj _ u hmap, h Y hY hYlie x₀ hx₀,
    ← weylDiscLie_units_conj _ u hmap hYlie, ← hXY]
  exact weylDiscLie_eq_of_isCompl_of_central d.lieZero_le_lie d.lieCenter_le_lie
    d.lie_eq_center_sup_lie0.symm d.disjoint_lieCenter_lie0
    (fun z hz y => d.commute_of_mem_lieCenter hz y) hX'

end GGPData

end GSpinGGP
