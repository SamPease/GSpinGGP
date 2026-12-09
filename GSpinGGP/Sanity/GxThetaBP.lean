/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaBP
import GSpinGGP.TraceFormula.ThetaFGlobal

/-!
# Check of `thetaGxBP` at the central point `x = 1`

At `x = 1`, `G_x = Z_G(diag 1) = G` (`centralizer_diag_one`), and Beuzart-Plessis' `θ^{G_x}_φ` is
his `θ_φ` of `G`.  `thetaGxBP`, with the compact subgroup `K` of an `IwasawaK` of `G`
(`gxIwasawaKOne`) and the measure `Measure.haar` of `G(F)` carried to `G_1(F)` (`gxOneEquiv`), is
`thetaFBP L K φ y` at every `y` with `L.IsMx y` and for every `φ` (`thetaGxBP_one_eq_thetaFBP`);
for `K` special and `φ ∈ C_c^∞(G(F))` strongly cuspidal it is `thetaF d φ y`
(`thetaGxBP_one_eq_thetaF`).  The proof transports the Weil measure `μ / d_c t` on `G_y(F)\G_1(F)`
to `G_y(F)\G(F)` (`IsWeilMeasure.map`), where it is `orbQuotMeasure` (uniqueness), and compares
the weights (`vMGx_eq_vM`).  So the definitions reduce to the ones of `G` where `G_x = G`, with
the same sign, weight, measure and integrand.

The value is not vacuous there: `IsMx` presentations exist at every regular `y` (`exists_isMx`),
and special `GoodK` exist for them (`exists_specialK`).
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP.GxThetaBPCheck

open GGPData GGPData.ReducedLeviDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

theorem mem_centralizer_diag_one (g : ↥d.G) : g ∈ Subgroup.centralizer {d.diag 1} := by
  rw [Subgroup.mem_centralizer_singleton_iff, map_one]
  exact Commute.one_right g

/-- `G_1 = G`. -/
theorem centralizer_diag_one : Subgroup.centralizer {d.diag 1} = ⊤ :=
  eq_top_iff.2 fun g _ => mem_centralizer_diag_one d g

/-- `G_1(F) ≅ G(F)` as topological groups. -/
def gxOneEquiv : ↥(Subgroup.centralizer {d.diag 1}) ≃ₜ* ↥d.G where
  toFun g := g
  invFun g := ⟨g, mem_centralizer_diag_one d g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

/-- The compact subgroup of an `IwasawaK` of `G`, as a `GxIwasawaK` at `x = 1`. -/
def gxIwasawaKOne (L : d.ReducedLeviDatum) (K : d.IwasawaK L.toFlagLeviDatum) :
    d.GxIwasawaK 1 L.M where
  K := K.K
  le_centralizer g _ := mem_centralizer_diag_one d g
  isCompact := K.isCompact
  mul_eq P hP g _ := K.mul_eq P hP g

/-- **At `x = 1`, `thetaGxBP` is `thetaFBP`**, for every `φ`, at every `y` with `L.IsMx y`, with
`K_x = K` and `μ = Measure.haar` of `G(F)` carried to `G_1(F)`. -/
theorem thetaGxBP_one_eq_thetaFBP (L : d.ReducedLeviDatum) (K : d.IwasawaK L.toFlagLeviDatum)
    (φ : ↥d.G → ℂ) {y : ↥d.G} (hy : L.IsMx y) :
    L.thetaGxBP (gxIwasawaKOne d L K)
        ((Measure.haar : Measure ↥d.G).map (gxOneEquiv d).symm) φ y =
      L.thetaFBP K φ y := by
  classical
  have h : d.centG y ≤ Subgroup.centralizer {d.diag 1} := fun g _ =>
    mem_centralizer_diag_one d g
  set ν := L.dcMeasure y
  have hdc := L.isDcMeasure_dcMeasure hy.exists_isDcMeasure
  have : ν.IsHaarMeasure := hdc.1
  have : ν.IsMulRightInvariant := isMulRightInvariant_of_mem_regularSet hy.regular ν
  set μ := (Measure.haar : Measure ↥d.G).map (gxOneEquiv d).symm
  set ι := centGIncl (x := 1) h
  set ι' := (d.centG y).subtype
  set eS : ↥(d.centG y) ≃ₜ* ↥(d.centG y) := ContinuousMulEquiv.refl _
  set eΓ := gxOneEquiv d
  have hcomm : ∀ s, ι' (eS s) = eΓ (ι s) := fun _ => rfl
  have hcomm' : ∀ s, ι (eS.symm s) = eΓ.symm (ι' s) := fun _ => rfl
  have hνS : ν.map eS = ν := by
    change ν.map id = ν
    exact Measure.map_id
  have hνS' : ν.map eS.symm = ν := by
    change ν.map id = ν
    exact Measure.map_id
  -- the Weil measure `μ / ν` exists (transported from `G_y(F)\G(F)`), so `gxOrbQuot` is one
  have hW0 := (d.orbQuotMeasure_spec ν).map eS.symm eΓ.symm hcomm'
  rw [hνS'] at hW0
  have hex : ∃ m, IsWeilMeasure ι μ ν m := ⟨_, hW0⟩
  have hm : IsWeilMeasure ι μ ν (gxOrbQuot μ h ν) := by
    unfold gxOrbQuot
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  -- transported to `G_y(F)\G(F)`, it is `orbQuotMeasure`
  have hW1 := hm.map eS eΓ hcomm
  have hμΓ : μ.map eΓ = Measure.haar := by
    ext s hs
    have h1 : Measurable eΓ := eΓ.continuous.measurable
    have h2 : Measurable eΓ.symm := eΓ.symm.continuous.measurable
    rw [Measure.map_apply h1 hs, Measure.map_apply h2 (h1 hs)]
    congr 1
  rw [hμΓ, hνS] at hW1
  have hq := d.orbQuotMeasure_eq ν hW1
  unfold ReducedLeviDatum.thetaGxBP
  rw [dite_eq_left_of_eq_true (eq_true h), thetaFBP_eq_integral]
  congr 1
  rw [hq, integral_map_mapHomeomorph eS.toMulEquiv eΓ hcomm _ _
    fun s g => weightedIntegrand_mul_left hy.centG_le φ s.2 g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  beta_reduce
  rw [vMGx_eq_vM (gxIwasawaKOne d L K) K le_rfl (mem_centralizer_diag_one d _)]
  rfl

/-- **At `x = 1`, `thetaGxBP` is `thetaF`**, for `φ ∈ C_c^∞(G(F))` strongly cuspidal, `y`
regular with `L.IsMx y` and `K` special (`thetaF_eq_thetaFBP`). -/
theorem thetaGxBP_one_eq_thetaF {φ : ↥d.G → ℂ} (hφ : φ ∈ testFunctions ↥d.G)
    (hcusp : IsStronglyCuspidalInline d φ) {L : d.ReducedLeviDatum}
    {K : d.GoodK L.toFlagLeviDatum} {y : ↥d.G} (hy : L.IsMx y) (hK : K.IsSpecial) :
    L.thetaGxBP (gxIwasawaKOne d L K.toIwasawaK)
        ((Measure.haar : Measure ↥d.G).map (gxOneEquiv d).symm) φ y =
      thetaF d φ y := by
  rw [thetaGxBP_one_eq_thetaFBP d L K.toIwasawaK φ hy,
    thetaF_eq_thetaFBP hφ hcusp hy.regular hy hK]

end GSpinGGP.GxThetaBPCheck
