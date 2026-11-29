/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TorusSliceExp
import GSpinGGP.Foundations.GSpinExpAd
import GSpinGGP.Foundations.ExpSubOneDet

/-!
# `Δ(e^X) = Δ(X)` near conjugates of `0`

For `X ∈ gspin(W)` conjugate to a small element and `t ∈ GSpin(W)(F)` with `t = e^X`, the factors
`Δ` of the two torus integrands of (12.1.10) agree (Thesis Prop 12.1.1(iv), (6.5.9)):
`|det((P(t) − 1)|_{W''_t})|_F = |det(X|_{W''_X})|_F`
(`exists_nhds_deltaGGP_eq_deltaLie_of_diagLie_conj`).

Both sides are conjugation invariant (`deltaGGP_conj`, `deltaLie_conj`), which reduces to `X`
small; then `P(e^X) = e^{ad X}` (`eventually_specP_eq_expA_adV`) and `e^A − 1` has the same image as
`A` and the same determinant on it for small `A` (`eventually_range_expA_sub_one`).
-/

noncomputable section

open Topology Filter CliffordAlgebra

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

end GGPData

end GSpinGGP
