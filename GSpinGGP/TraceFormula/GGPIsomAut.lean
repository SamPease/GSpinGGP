/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.GGP.LeviPresentation
import GSpinGGP.Foundations.OrthogonalExp
import GSpinGGP.GGP.QuadClassify

/-!
# Transport of Haar measure, strong cuspidality, and `θ_f` under `d.isomAut φW φV`

A pair of orthogonal automorphisms `φW : O(W)`, `φV : O(V)` induces the topological group
automorphism `d.isomAut φW φV` of `G = GSpin(W) × GSpin(V)` (`GGP/GSpinIsomAut.lean`; outer in
general for even dimension, acting as conjugation by `GPin(W) × GPin(V)`).

This file develops the harmonic-analytic transport on `G(F)` along `d.isomAut φW φV`:
* `detChar_isomAut`, `hcMap_isomAut_of_not_isHypPlane`, `hcMap_isomAut_eq_one_iff`: invariance of
  the spinor norm and Harish-Chandra map under `GSpin.isomAut`.
* `map_isomAut_haar`: `d.isomAut φW φV` preserves `Measure.haar` on `G(F)`.  Proof: `(φW², φV²)`
  has determinant `1` (`det_comp_self_eq_one_of_isOrthogonal`), hence lifts to an element of `G(F)`
  (`gspin_specP_surjective_SO`), so `(d.isomAut φW φV)²` is inner conjugation, which preserves
  Haar measure (`map_conjG_haar`); since `mulEquivHaarChar ≥ 0`, its modulus is `1`.
* `isStronglyCuspidal_comp_isomAut`, `comp_isomAut_mem_scuspTestFn`: `d.isomAut φW φV` carries
  parabolic subgroups to parabolic subgroups (`IsotropicFlag.map`), preserving strong cuspidality
  and (off hyperbolic planes) `ScuspTestFn d χ`.
* `FlagLeviDatum.mapIsom`, `ReducedLeviDatum.mapIsom`, `ReducedLeviDatum.isMx_mapIsom`,
  `ReducedLeviDatum.thetaFBP_mapIsom`: transport of Levi presentations, `IsMx`, `v_M` (via
  `vM_eq_of_mulEquiv`, `GGP/LeviPresentation.lean`), `d_c t` (via `dcMeasure_map_of_equiv`,
  `TraceFormula/ThetaFBP.lean`), and `thetaFBP`.
* `thetaF_comp_isomAut_of_cusp` and `thetaF_comp_isomAut`: for strongly cuspidal `f ∈ C_c^∞(G(F))`
  (via `waldspurger2010_lemme_5_3`, `thetaF_eq_thetaFBP`), and for `f ∈ ScuspTestFn d χ` off
  hyperbolic planes (via the cutoff `agCutoff`, `TraceFormula/ThetaF.lean`),
  `thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`.
-/

noncomputable section

open MeasureTheory Topology Module
open scoped Pointwise NNReal ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section SpinorNormTransport

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [TopologicalSpace V] [IsModuleTopology F V]
variable {Q : QuadraticForm F V}

omit [TopologicalSpace V] [IsModuleTopology F V] in
theorem detChar_isomAut (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    detChar Q (GSpin.isomAut hQ φ g) = detChar Q g :=
  Units.ext (Algebra.norm_eq_of_algEquiv (CliffordAlgebra.equivOfIsometry φ) _)

end SpinorNormTransport

section HCMapTransport

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [TopologicalSpace V] [IsModuleTopology F V]
variable {Q : QuadraticForm F V}

omit [TopologicalSpace V] [IsModuleTopology F V] in
/-- Off a hyperbolic plane, `hcMap Q` is invariant under `GSpin.isomAut`. -/
theorem hcMap_isomAut_of_not_isHypPlane (hQ : IsNondeg Q) (hnh : ¬ IsHypPlane Q)
    (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    hcMap Q (GSpin.isomAut hQ φ g) = hcMap Q g := by
  simp only [hcMap, MonoidHom.prod_apply, MonoidHom.comp_apply, gspinChar₁, gspinChar₂,
    dite_eq_right hnh, detChar_isomAut, MonoidHom.one_apply]

omit [TopologicalSpace V] [IsModuleTopology F V] in
/-- `GSpin.isomAut` preserves `ker (hcMap Q)` (including on a hyperbolic plane). -/
theorem hcMap_isomAut_eq_one_iff (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) (g : GSpin Q) :
    hcMap Q (GSpin.isomAut hQ φ g) = 1 ↔ hcMap Q g = 1 := by
  by_cases hnh : IsHypPlane Q
  · have hchar : ∀ u : GSpin Q, hcMap Q u = 1 ↔
        ∃ C : Set (GSpin Q), IsCompact C ∧ ∀ k : ℤ, u ^ k ∈ C := fun u => by
      refine ⟨fun hu => ?_, fun ⟨C, hC, hk⟩ => hcMap_eq_one_of_zpow_mem_compact Q hC hk⟩
      refine ⟨(splitCentralGSpin Q : Set (GSpin Q)) ∩ hcMap Q ⁻¹' {1},
        isCompact_splitCentral_inter_ker_hcMap Q, fun k => ⟨?_, ?_⟩⟩
      · simp [splitCentralGSpin, hnh]
      · change hcMap Q (u ^ k) = 1; rw [map_zpow, hu, one_zpow]
    rw [hchar, hchar]
    let α := GSpin.isomAut hQ φ
    constructor
    · rintro ⟨C, hC, hk⟩
      refine ⟨α.symm '' C, hC.image α.symm.continuous, fun k =>
        ⟨α g ^ k, hk k, by rw [← map_zpow, α.symm_apply_apply]⟩⟩
    · rintro ⟨C, hC, hk⟩
      refine ⟨α '' C, hC.image α.continuous, fun k =>
        ⟨g ^ k, hk k, map_zpow α g k⟩⟩
  · rw [hcMap_isomAut_of_not_isHypPlane hQ hnh]

end HCMapTransport

namespace GGPData

section PAdicTransport

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F)

/-- The restriction of `d.isomAut φW φV` to `centG g ≃ₜ* centG (d.isomAut φW φV g)`. -/
def centIsomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    ↥(d.centG g) ≃ₜ* ↥(d.centG (d.isomAut φW φV g)) :=
  (d.isomAut φW φV).ofSubgroups _ _ (Subgroup.ext fun c => by
    rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    constructor <;> intro h
    · change c * _ = _ * c
      simpa using congrArg (d.isomAut φW φV) h
    · exact (d.isomAut φW φV).injective (by simpa using h.eq))

@[simp] theorem coe_centIsomAut (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV)
    (g : ↥d.G) (c : ↥(d.centG g)) :
    ((d.centIsomAut φW φV g c : ↥(d.centG (d.isomAut φW φV g))) : ↥d.G) =
      d.isomAut φW φV c.val :=
  ContinuousMulEquiv.coe_ofSubgroups_apply _ _ c

/-- **`d.isomAut φW φV` preserves `Measure.haar` on `G(F)`**: its square is inner conjugation
(`det_comp_self_eq_one_of_isOrthogonal`, `gspin_specP_surjective_SO`), which preserves Haar
measure (`map_conjG_haar`), so its Haar modulus is `1`. -/
theorem map_isomAut_haar (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    (Measure.haar : Measure ↥d.G).map (d.isomAut φW φV) = Measure.haar := by
  obtain ⟨hW, hhW⟩ := gspin_specP_surjective_SO d.QW d.nondeg (φW.trans φW).toLinearEquiv
    (φW.trans φW).map_app
    (det_comp_self_eq_one_of_isOrthogonal d.nondeg (fun u v => bform_isometry φW.toIsometry u v))
  obtain ⟨hV, hhV⟩ := gspin_specP_surjective_SO d.QV d.nondeg_QV (φV.trans φV).toLinearEquiv
    (φV.trans φV).map_app
    (det_comp_self_eq_one_of_isOrthogonal d.nondeg_QV (fun u v => bform_isometry φV.toIsometry u v))
  let α := d.isomAut φW φV
  let h := d.pair (hW, hV)
  have hsq : α.trans α = d.conjG h := by
    refine ContinuousMulEquiv.ext fun g => d.G_ext ?_ ?_
    · simp only [ContinuousMulEquiv.trans_apply, fst_isomAut, conjG_apply, map_mul, map_inv,
        fst_pair, h, α]
      exact isomMulEquiv_comp_self_eq_conj d.nondeg φW hhW (d.fst g)
    · simp only [ContinuousMulEquiv.trans_apply, snd_isomAut, conjG_apply, map_mul, map_inv,
        snd_pair, h, α]
      exact isomMulEquiv_comp_self_eq_conj d.nondeg_QV φV hhV (d.snd g)
  have hmod_sq : mulEquivHaarChar α * mulEquivHaarChar α = 1 := by
    rw [← mulEquivHaarChar_trans, hsq]
    exact mulEquivHaarChar_eq_one_of_map_eq _ (d.map_conjG_haar h)
  have hmod : mulEquivHaarChar α = 1 :=
    (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by rw [sq]; exact hmod_sq)
  have hsmul := mulEquivHaarChar_smul_map (Measure.haar : Measure ↥d.G) α
  rwa [hmod, one_smul] at hsmul

/-- `d.isomAut φW φV` preserves `IsStronglyCuspidal` on `G(F)`. -/
theorem isStronglyCuspidal_comp_isomAut (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : IsStronglyCuspidal d f) :
    IsStronglyCuspidal d (f ∘ d.isomAut φW φV) := by
  intro FW FV hprop p hp
  have hprop' : d.IsProperFlagPair (FW.map φW) (FV.map φV) :=
    (d.isProperFlagPair_map_iff φW φV FW FV).2 hprop
  have hp' : d.isomAut φW φV p ∈ d.whittB (FW.map φW) (FV.map φV) :=
    (d.isomAut_mem_whittB_map_iff φW φV FW FV p).2 hp
  obtain ⟨hint', hzero'⟩ := hf (FW.map φW) (FV.map φV) hprop' _ hp'
  have : SecondCountableTopology ↥(d.whittU FW FV) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥(d.whittU (FW.map φW) (FV.map φV)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := d.isomAutWhittU φW φV FW FV
  let g' : ↥(d.whittU (FW.map φW) (FV.map φV)) → ℂ :=
    fun u' => f (d.isomAut φW φV p * u'.val)
  have hcomp : (fun u : ↥(d.whittU FW FV) => (f ∘ d.isomAut φW φV) (p * u.val)) =
      fun u => g' (e u) := funext fun u => by
    simp only [g', e, Function.comp_apply, map_mul, isomAutWhittU,
      ContinuousMulEquiv.coe_ofSubgroups_apply]
  change Integrable (fun u : ↥(d.whittU FW FV) => (f ∘ d.isomAut φW φV) (p * u.val)) Measure.haar ∧
    ∫ u : ↥(d.whittU FW FV), (f ∘ d.isomAut φW φV) (p * u.val) ∂Measure.haar = 0
  rw [hcomp]
  refine ⟨(integrable_comp_cme_iff e g').2 hint', ?_⟩
  rw [integral_comp_cme e g', hzero', smul_zero]

private theorem isStronglyCuspidalInline_comp_isomAut (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : IsStronglyCuspidalInline d f) :
    IsStronglyCuspidalInline d (f ∘ d.isomAut φW φV) := by
  intro FW FV hprop p hp
  have hprop' : d.IsProperFlagPair (FW.map φW) (FV.map φV) :=
    (d.isProperFlagPair_map_iff φW φV FW FV).2 hprop
  have hp' : d.isomAut φW φV p ∈ d.whittB (FW.map φW) (FV.map φV) :=
    (d.isomAut_mem_whittB_map_iff φW φV FW FV p).2 hp
  have : SecondCountableTopology ↥(d.whittU FW FV) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥(d.whittU (FW.map φW) (FV.map φV)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := d.isomAutWhittU φW φV FW FV
  let g' : ↥(d.whittU (FW.map φW) (FV.map φV)) → ℂ :=
    fun u' => f (d.isomAut φW φV p * u'.val)
  have hcomp : (fun u : ↥(d.whittU FW FV) => (f ∘ d.isomAut φW φV) (p * u.val)) =
      fun u => g' (e u) := funext fun u => by
    simp only [g', e, Function.comp_apply, map_mul, isomAutWhittU,
      ContinuousMulEquiv.coe_ofSubgroups_apply]
  rw [hcomp, integral_comp_cme e g', hf (FW.map φW) (FV.map φV) hprop' _ hp', smul_zero]

/-- `d.isomAut φW φV` preserves `testFunctions ↥d.G`. -/
theorem comp_isomAut_mem_testFunctions (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) :
    f ∘ d.isomAut φW φV ∈ testFunctions ↥d.G :=
  ⟨hf.1.comp_continuous (d.isomAut φW φV).continuous,
    hf.2.comp_homeomorph (d.isomAut φW φV).toHomeomorph⟩

/-- Off hyperbolic planes, `d.isomAut φW φV` preserves `ScuspTestFn d χ`. -/
theorem comp_isomAut_mem_scuspTestFn (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {χ : CentralCharOn d}
    {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ) :
    f ∘ d.isomAut φW φV ∈ ScuspTestFn d χ := by
  obtain ⟨hlc, heq, ⟨C, hC, hsupp⟩, hsc⟩ := hf
  refine ⟨hlc.comp_continuous (d.isomAut φW φV).continuous, ?_, ?_,
    d.isStronglyCuspidal_comp_isomAut φW φV hsc⟩
  · intro a g
    simp only [Function.comp_apply, map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV a.property]
    exact heq a (d.isomAut φW φV g)
  · refine ⟨(d.isomAut φW φV).symm '' C, hC.image (d.isomAut φW φV).symm.continuous, fun g hg => ?_⟩
    obtain ⟨a, ha, c, hc, hac⟩ := hsupp hg
    refine ⟨a, ha, (d.isomAut φW φV).symm c, ⟨c, hc, rfl⟩, ?_⟩
    apply (d.isomAut φW φV).injective
    rw [map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV ha,
      ContinuousMulEquiv.apply_symm_apply]
    exact hac

/-- **Image of a flag Levi datum under `(φW, φV)`** (generalizing `FlagLeviDatum.conjV`). -/
def FlagLeviDatum.mapIsom {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.FlagLeviDatum where
  FW := L.FW.map φW
  FV := L.FV.map φV
  ιW := L.ιW
  ιV := L.ιV
  bW := L.bW.map φW.toLinearEquiv
  wtW := L.wtW
  bV := L.bV.map φV.toLinearEquiv
  wtV := L.wtV
  hsW := L.hsW.map φW
  hsV := L.hsV.map φV

theorem FlagLeviDatum.isomAut_mem_M_mapIsom_iff {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    d.isomAut φW φV g ∈ (L.mapIsom φW φV).M ↔ g ∈ L.M :=
  and_congr (isomMulEquiv_mem_flagLevi_map_iff d.nondeg φW L.bW L.wtW (d.fst g))
    (isomMulEquiv_mem_flagLevi_map_iff d.nondeg_QV φV L.bV L.wtV (d.snd g))

private theorem FlagLeviDatum.mapIsom_symm_mapIsom_M {d : GGPData F} (L : d.FlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    ((L.mapIsom φW φV).mapIsom φW.symm φV.symm).M = L.M := by
  ext x
  have h1 := (L.mapIsom φW φV).isomAut_mem_M_mapIsom_iff φW.symm φV.symm (d.isomAut φW φV x)
  have h2 := L.isomAut_mem_M_mapIsom_iff φW φV x
  have hsym : d.isomAut φW.symm φV.symm (d.isomAut φW φV x) = x :=
    (d.isomAut φW φV).symm_apply_apply x
  rw [hsym] at h1
  exact h1.trans h2

/-- **Image of a reduced Levi datum under `(φW, φV)`**. -/
def ReducedLeviDatum.mapIsom {d : GGPData F} (L : d.ReducedLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) : d.ReducedLeviDatum where
  toFlagLeviDatum := L.toFlagLeviDatum.mapIsom φW φV
  reducedW := by
    change ¬ IsHypPlane (d.QW.comp (wtSpan (L.bW.map φW.toLinearEquiv) L.wtW 0).subtype)
    rw [wtSpan_map L.bW L.wtW φW.toLinearEquiv 0]
    exact (isHypPlane_iff_of_isometryEquiv (φW.submoduleMap (wtSpan L.bW L.wtW 0))).not.1 L.reducedW
  reducedV := by
    change ¬ IsHypPlane (d.QV.comp (wtSpan (L.bV.map φV.toLinearEquiv) L.wtV 0).subtype)
    rw [wtSpan_map L.bV L.wtV φV.toLinearEquiv 0]
    exact (isHypPlane_iff_of_isometryEquiv (φV.submoduleMap (wtSpan L.bV L.wtV 0))).not.1 L.reducedV

namespace ReducedLeviDatum

variable {d}

private theorem isomAut_mem_AMF_mapIsom_iff (L : d.ReducedLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    d.isomAut φW φV g ∈ (L.mapIsom φW φV).AMF ↔ g ∈ L.AMF := by
  rw [(L.mapIsom φW φV).mem_AMF_iff, L.mem_AMF_iff, fst_isomAut, snd_isomAut]
  exact and_congr (isomMulEquiv_mem_wtScalar_map_iff d.nondeg φW L.bW L.wtW (d.fst g))
    (isomMulEquiv_mem_wtScalar_map_iff d.nondeg_QV φV L.bV L.wtV (d.snd g))

private def AGxMapIsom (L : d.ReducedLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    ↥(L.AGx g) ≃ₜ* ↥((L.mapIsom φW φV).AGx (d.isomAut φW φV g)) :=
  (d.centIsomAut φW φV g).ofSubgroups _ _ (Subgroup.ext fun c => by
    rw [Subgroup.mem_map_equiv, mem_AGx, mem_AGx]
    change (((d.centIsomAut φW φV g).symm c : ↥(d.centG g)) : ↥d.G) ∈ L.AMF ↔
      c.val ∈ (L.mapIsom φW φV).AMF
    have hval : (((d.centIsomAut φW φV g).symm c : ↥(d.centG g)) : ↥d.G) =
        (d.isomAut φW φV).symm c.val := ContinuousMulEquiv.coe_ofSubgroups_symm_apply _ _ c
    rw [hval]
    have h := (L.isomAut_mem_AMF_mapIsom_iff φW φV ((d.isomAut φW φV).symm c.val)).symm
    rwa [(d.isomAut φW φV).apply_symm_apply] at h)

/-- `L.mapIsom φW φV` is `M(α(g))` whenever `L` is `M(g)`. -/
theorem isMx_mapIsom {L : d.ReducedLeviDatum}
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {g : ↥d.G} (hL : L.IsMx g) :
    (L.mapIsom φW φV).IsMx (d.isomAut φW φV g) := by
  let L' := L.mapIsom φW φV
  refine ⟨(d.isomAut_mem_regularSet_iff φW φV g).2 hL.regular,
    (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV g).2 hL.mem, ?_⟩
  let eG := d.centIsomAut φW φV g
  let eA := L.AGxMapIsom φW φV g
  have hι : ∀ a, (L'.AGx (d.isomAut φW φV g)).subtype (eA a) = eG ((L.AGx g).subtype a) :=
    fun a => ContinuousMulEquiv.coe_ofSubgroups_apply _ _ a
  let ē := CosetSpace.mapHomeomorph (L.AGx g).subtype (L'.AGx (d.isomAut φW φV g)).subtype
    eA.toMulEquiv eG hι
  have := hL.compact
  exact ē.compactSpace

private theorem HM_mapIsom (L : d.ReducedLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (m : ↥L.M) :
    (L.mapIsom φW φV).HM
        ⟨d.isomAut φW φV m.val,
          (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV m.val).2 m.property⟩ =
      L.HM m := by
  funext c
  rcases c with (i | ⟨⟩) | (i | ⟨⟩)
  · simp only [HM, char, MonoidHom.comp_apply]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (wtDet_isomMulEquiv d.nondeg φW L.bW L.wtW ((i : ℤ) + 1) ⟨d.fst m.val, m.property.1⟩)
  · simp only [HM, char, MonoidHom.comp_apply, Subgroup.coe_subtype, fst_isomAut]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (detChar_isomAut d.nondeg φW (d.fst m.val))
  · simp only [HM, char, MonoidHom.comp_apply]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (wtDet_isomMulEquiv d.nondeg_QV φV L.bV L.wtV ((i : ℤ) + 1) ⟨d.snd m.val, m.property.2⟩)
  · simp only [HM, char, MonoidHom.comp_apply, Subgroup.coe_subtype, snd_isomAut]
    exact congrArg (fun u : Fˣ => Real.log ‖(u : F)‖)
      (detChar_isomAut d.nondeg_QV φV (d.snd m.val))

private theorem isLevi_mapIsom {L : d.FlagLeviDatum} (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) :
    d.IsLevi (FW.map φW) (FV.map φV) (L.mapIsom φW φV).M where
  isClosed := (L.mapIsom φW φV).isLevi.isClosed
  le g hg := by
    let α := d.isomAut φW φV
    have hg' : α.symm g ∈ L.M :=
      (L.isomAut_mem_M_mapIsom_iff φW φV _).1 (by rw [α.apply_symm_apply]; exact hg)
    have hmem := (d.isomAut_mem_whittB_map_iff φW φV FW FV _).2 (hL.le hg')
    rwa [α.apply_symm_apply] at hmem
  isComplement' := by
    let α := d.isomAut φW φV
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hm hu
      have hm0 : α.symm x.val ∈ L.M :=
        (L.isomAut_mem_M_mapIsom_iff φW φV _).1 (by rw [α.apply_symm_apply]; exact hm)
      have hu0 : α.symm x.val ∈ d.whittU FW FV :=
        (d.isomAut_mem_whittU_map_iff φW φV FW FV _).1 (by rw [α.apply_symm_apply]; exact hu)
      have h1 : (⟨α.symm x.val, hL.le hm0⟩ : ↥(d.whittB FW FV)) = 1 :=
        Subgroup.disjoint_def.1 hL.isComplement'.disjoint hm0 hu0
      exact Subtype.ext (by
        have hval : α.symm x.val = 1 := congrArg Subtype.val h1
        rw [← α.apply_symm_apply x.val, hval, map_one]; rfl)
    · refine Set.eq_univ_iff_forall.2 fun p => ?_
      have hp0 : α.symm p.val ∈ d.whittB FW FV :=
        (d.isomAut_mem_whittB_map_iff φW φV FW FV _).1 (by
          rw [α.apply_symm_apply]; exact p.property)
      obtain ⟨⟨m, u⟩, hmu⟩ := hL.isComplement'.2 (⟨α.symm p.val, hp0⟩ : ↥(d.whittB FW FV))
      refine Set.mem_mul.2
        ⟨⟨α m.val.val, (d.isomAut_mem_whittB_map_iff φW φV FW FV _).2 m.val.property⟩,
        (L.isomAut_mem_M_mapIsom_iff φW φV _).2 m.property,
        ⟨α u.val.val, (d.isomAut_mem_whittB_map_iff φW φV FW FV _).2 u.val.property⟩,
        (d.isomAut_mem_whittU_map_iff φW φV FW FV _).2 u.property, Subtype.ext ?_⟩
      change α m.val.val * α u.val.val = p.val
      rw [← map_mul, show m.val.val * u.val.val = α.symm p.val from congrArg Subtype.val hmu,
        α.apply_symm_apply]

private theorem isLevi_mapIsom_symm {L : d.FlagLeviDatum} (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {FW' : IsotropicFlag d.QW} {FV' : IsotropicFlag d.QV}
    (hL' : d.IsLevi FW' FV' (L.mapIsom φW φV).M) :
    d.IsLevi (FW'.map φW.symm) (FV'.map φV.symm) L.M :=
  L.mapIsom_symm_mapIsom_M φW φV ▸ isLevi_mapIsom (L := L.mapIsom φW φV) φW.symm φV.symm hL'

private theorem mapsLattice_map_specP_isomAut {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] [TopologicalSpace V] [IsModuleTopology F V] {Q : QuadraticForm F V}
    (hQ : IsNondeg Q) (φ : Q.IsometryEquiv Q) {κ : Type*} (e : Basis κ F V)
    {g : GSpin Q} (hg : MapsLattice e (specP Q g : V →ₗ[F] V)) :
    MapsLattice (e.map φ.toLinearEquiv)
      (specP Q (GSpin.isomAut hQ φ g) : V →ₗ[F] V) := by
  intro v hv i
  have hv' : ∀ j, ‖e.repr (φ.symm v) j‖ ≤ 1 := fun j => by simpa [Basis.map_repr] using hv j
  have heq : φ.symm (specP Q (GSpin.isomAut hQ φ g) v) = specP Q g (φ.symm v) := by
    have h := specP_isomMulEquiv hQ φ g (φ.symm v)
    change specP Q (GSpin.isomAut hQ φ g) (φ (φ.symm v)) = φ (specP Q g (φ.symm v)) at h
    rw [φ.apply_symm_apply] at h
    rw [h, φ.symm_apply_apply]
  change ‖e.repr (φ.symm (specP Q (GSpin.isomAut hQ φ g) v)) i‖ ≤ 1
  rw [heq]
  exact hg (φ.symm v) hv' i

private def goodKMapIsom (L : d.FlagLeviDatum) (K : d.GoodK L)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) :
    d.GoodK (L.mapIsom φW φV) where
  K := K.K.map (d.isomAut φW φV).toMulEquiv.toMonoidHom
  isCompact := K.isCompact.image (d.isomAut φW φV).continuous
  isOpen := (d.isomAut φW φV).isOpenMap _ K.isOpen
  mul_eq P' hP' g := by
    obtain ⟨FW', FV', rfl, hL'⟩ := hP'
    let α := d.isomAut φW φV
    obtain ⟨p, hp, k, hk, hpk⟩ :=
      K.mul_eq _ ⟨FW'.map φW.symm, FV'.map φV.symm, rfl, isLevi_mapIsom_symm φW φV hL'⟩ (α.symm g)
    have hp' : α p ∈ d.whittB FW' FV' := by
      have h := (d.isomAut_mem_whittB_map_iff φW φV (FW'.map φW.symm) (FV'.map φV.symm) p).2 hp
      rwa [IsotropicFlag.map_symm_map FW' φW, IsotropicFlag.map_symm_map FV' φV] at h
    exact ⟨α p, hp', α k, ⟨k, hk, rfl⟩, by rw [← map_mul, ← hpk, α.apply_symm_apply]⟩
  goodPositionW := by
    obtain ⟨κ, hκ, e, he, hmap⟩ := K.goodPositionW
    refine ⟨κ, hκ, e.map φW.toLinearEquiv, fun i => ?_, fun g hg => ?_⟩
    · obtain ⟨w, hw⟩ := he i
      exact ⟨w, by
        change (e.map φW.toLinearEquiv) i ∈ wtSpan (L.bW.map φW.toLinearEquiv) L.wtW w
        rw [wtSpan_map]; exact Submodule.mem_map_of_mem hw⟩
    · rcases hg with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      rw [show (d.isomAut φW φV).toMulEquiv.toMonoidHom k = d.isomAut φW φV k from rfl,
        fst_isomAut]
      exact mapsLattice_map_specP_isomAut d.nondeg φW e (hmap _ ⟨k, hk, rfl⟩)
  goodPositionV := by
    obtain ⟨κ, hκ, e, he, hmap⟩ := K.goodPositionV
    refine ⟨κ, hκ, e.map φV.toLinearEquiv, fun i => ?_, fun g hg => ?_⟩
    · obtain ⟨w, hw⟩ := he i
      exact ⟨w, by
        change (e.map φV.toLinearEquiv) i ∈ wtSpan (L.bV.map φV.toLinearEquiv) L.wtV w
        rw [wtSpan_map]; exact Submodule.mem_map_of_mem hw⟩
    · rcases hg with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      rw [show (d.isomAut φW φV).toMulEquiv.toMonoidHom k = d.isomAut φW φV k from rfl,
        snd_isomAut]
      exact mapsLattice_map_specP_isomAut d.nondeg_QV φV e (hmap _ ⟨k, hk, rfl⟩)

private theorem isSpecial_goodKMapIsom {L : d.FlagLeviDatum} {K : d.GoodK L}
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (hK : K.IsSpecial) :
    (goodKMapIsom L K φW φV).IsSpecial := by
  obtain ⟨SW, SV, hSW, hSV, hKK⟩ := hK
  refine ⟨SW.map φW, SV.map φV, hSW.map φW, hSV.map φV, ?_⟩
  ext g
  let α := d.isomAut φW φV
  change g ∈ K.K.map α.toMulEquiv.toMonoidHom ↔ g ∈ d.specialStab (SW.map φW) (SV.map φV)
  rw [Subgroup.mem_map, mem_specialStab, hcG_eq_one_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hKK, mem_specialStab, hcG_eq_one_iff] at hk
    change (hcMap d.QW (d.fst (α k)) = 1 ∧ hcMap d.QV (d.snd (α k)) = 1) ∧
      d.fst (α k) ∈ latticeStab d.QW (SW.map φW).R ∧ d.snd (α k) ∈ latticeStab d.QV (SV.map φV).R
    rw [fst_isomAut, snd_isomAut]
    exact ⟨⟨(hcMap_isomAut_eq_one_iff d.nondeg φW _).2 hk.1.1,
        (hcMap_isomAut_eq_one_iff d.nondeg_QV φV _).2 hk.1.2⟩,
      (isomAut_mem_latticeStab_map_iff d.nondeg φW SW _).2 hk.2.1,
      (isomAut_mem_latticeStab_map_iff d.nondeg_QV φV SV _).2 hk.2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨α.symm g, ?_, α.apply_symm_apply g⟩
    rw [hKK, mem_specialStab, hcG_eq_one_iff]
    have hg1 : GSpin.isomAut d.nondeg φW (d.fst (α.symm g)) = d.fst g := by
      rw [← fst_isomAut, α.apply_symm_apply]
    have hg2 : GSpin.isomAut d.nondeg_QV φV (d.snd (α.symm g)) = d.snd g := by
      rw [← snd_isomAut, α.apply_symm_apply]
    refine ⟨⟨(hcMap_isomAut_eq_one_iff d.nondeg φW _).1 (hg1.symm ▸ h1),
        (hcMap_isomAut_eq_one_iff d.nondeg_QV φV _).1 (hg2.symm ▸ h2)⟩,
      (isomAut_mem_latticeStab_map_iff d.nondeg φW SW _).1 (hg1.symm ▸ h3),
      (isomAut_mem_latticeStab_map_iff d.nondeg_QV φV SV _).1 (hg2.symm ▸ h4)⟩

private theorem vM_mapIsom (L : d.ReducedLeviDatum) (K : d.GoodK L.toFlagLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (h : ↥d.G) :
    (L.mapIsom φW φV).vM (goodKMapIsom L.toFlagLeviDatum K φW φV).toIwasawaK
        (d.isomAut φW φV h) = L.vM K.toIwasawaK h :=
  vM_eq_of_mulEquiv (L := L) (L' := L.mapIsom φW φV) (LinearEquiv.refl ℝ L.aM)
    (d.isomAut φW φV).toMulEquiv
    (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV) (L.isomAut_mem_AMF_mapIsom_iff φW φV)
    (d.isomAut_mem_AG_iff φW φV)
    (fun m m' hm => by
      have hm' : m' = ⟨d.isomAut φW φV m.val,
          (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV m.val).2 m.property⟩ := Subtype.ext hm
      rw [hm']; exact L.HM_mapIsom φW φV m)
    K.toIwasawaK (goodKMapIsom L.toFlagLeviDatum K φW φV).toIwasawaK
    (fun k hk => ⟨k, hk, rfl⟩)
    (fun hL => ⟨_, _, isLevi_mapIsom φW φV hL,
      fun u hu => (d.isomAut_mem_whittU_map_iff φW φV _ _ u).2 hu⟩)
    (fun hL' => ⟨_, _, isLevi_mapIsom_symm φW φV hL', fun u hu => by
      have h := (d.isomAut_mem_whittU_map_iff φW φV _ _ u).2 hu
      rwa [IsotropicFlag.map_symm_map _ φW, IsotropicFlag.map_symm_map _ φV] at h⟩) h

private theorem preimage_AGxMapIsom_AGxOne (L : d.ReducedLeviDatum)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) (g : ↥d.G) :
    L.AGxMapIsom φW φV g ⁻¹' ((L.mapIsom φW φV).AGxOne (d.isomAut φW φV g) :
        Set ↥((L.mapIsom φW φV).AGx (d.isomAut φW φV g))) =
      (L.AGxOne g : Set ↥(L.AGx g)) := by
  ext a
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_AGxOne]
  have h1 : (L.mapIsom φW φV).AGxToM (d.isomAut φW φV g) (L.AGxMapIsom φW φV g a) =
      ⟨d.isomAut φW φV (L.AGxToM g a).val,
        (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV _).2 (L.AGxToM g a).property⟩ :=
    Subtype.ext (by
      change (((L.AGxMapIsom φW φV g a : ↥(d.centG (d.isomAut φW φV g))) : ↥d.G)) =
        d.isomAut φW φV a.val.val
      have hsub : (L.AGxMapIsom φW φV g a : ↥(d.centG (d.isomAut φW φV g))) =
          d.centIsomAut φW φV g a.val := ContinuousMulEquiv.coe_ofSubgroups_apply _ _ a
      rw [hsub, d.coe_centIsomAut])
  rw [h1, L.HM_mapIsom φW φV (L.AGxToM g a)]
  rfl

private theorem IsDcMeasure.mapIsom {L : d.ReducedLeviDatum} (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {g : ↥d.G} (hg : g ∈ regularSet d.G d.lie)
    {μ : Measure ↥(d.centG g)} (hμ : L.IsDcMeasure g μ) :
    (L.mapIsom φW φV).IsDcMeasure (d.isomAut φW φV g) (μ.map (d.centIsomAut φW φV g)) :=
  hμ.map_of_equiv hg (d.centIsomAut φW φV g) (L.AGxMapIsom φW φV g)
    (fun a => ContinuousMulEquiv.coe_ofSubgroups_apply _ _ a) (L.preimage_AGxMapIsom_AGxOne φW φV g)

private theorem dcMeasure_mapIsom (L : d.ReducedLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {g : ↥d.G} (hg : g ∈ regularSet d.G d.lie) :
    (L.mapIsom φW φV).dcMeasure (d.isomAut φW φV g) =
      (L.dcMeasure g).map (d.centIsomAut φW φV g) :=
  dcMeasure_map_of_equiv hg ((d.isomAut_mem_regularSet_iff φW φV g).2 hg) (d.centIsomAut φW φV g)
    (L.AGxMapIsom φW φV g) (fun a => ContinuousMulEquiv.coe_ofSubgroups_apply _ _ a)
    (L.preimage_AGxMapIsom_AGxOne φW φV g)

/-- Abstract integral transport for `weightedIntegrand` along an automorphism `α : G ≃ₜ* G`
preserving `Measure.haar`, `v_M`, and `d_c t`. -/
private theorem integral_weightedIntegrand_of_equiv
    {L L' : d.ReducedLeviDatum} (K : d.IwasawaK L.toFlagLeviDatum)
    (K' : d.IwasawaK L'.toFlagLeviDatum) (α : ↥d.G ≃ₜ* ↥d.G)
    (hhaar : (Measure.haar : Measure ↥d.G).map α = Measure.haar)
    {g : ↥d.G} (eG : ↥(d.centG g) ≃ₜ* ↥(d.centG (α g)))
    (hι : ∀ c, (d.centG (α g)).subtype (eG c) = α ((d.centG g).subtype c))
    (hM' : d.centG (α g) ≤ L'.M)
    {μ : Measure ↥(d.centG g)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {μ' : Measure ↥(d.centG (α g))} [μ'.IsHaarMeasure] [μ'.IsMulRightInvariant]
    (hμ : μ.map eG = μ') (hv : ∀ x, L'.vM K' (α x) = L.vM K x) (f : ↥d.G → ℂ) :
    ∫ q, d.weightedIntegrand L' K' (α g) f (CosetSpace.out _ q)
        ∂d.orbQuotMeasure (α g) μ' =
      ∫ q, d.weightedIntegrand L K g (f ∘ α) (CosetSpace.out _ q)
        ∂d.orbQuotMeasure g μ := by
  let ι := (d.centG g).subtype
  let ι' := (d.centG (α g)).subtype
  let ē := CosetSpace.mapHomeomorph ι ι' eG.toMulEquiv α hι
  have hW := (d.orbQuotMeasure_spec μ).map eG α hι
  rw [hhaar, hμ] at hW
  have hq : d.orbQuotMeasure (α g) μ' = (d.orbQuotMeasure g μ).map ē :=
    d.orbQuotMeasure_eq μ' hW
  rw [hq, ē.measurableEmbedding.integral_map]
  congr 1
  funext q
  have hē : ē q = CosetSpace.mk ι' (α (CosetSpace.out ι q)) := by
    conv_lhs => rw [← CosetSpace.mk_out ι q]
    rfl
  rw [hē, d.weightedIntegrand_out_mk hM' f (α (CosetSpace.out ι q))]
  unfold weightedIntegrand
  rw [← map_inv α, ← map_mul α, ← map_mul α, hv]
  rfl

/-- **Transport of `thetaFBP` along `d.isomAut φW φV`**: for any reduced Levi datum `L`,
special good compact subgroup `K`, and regular `g ∈ L.M`, `thetaFBP` for the transported
presentation at `α(g)` equals `thetaFBP` of `f ∘ α` at `g`. -/
theorem thetaFBP_mapIsom (L : d.ReducedLeviDatum)
    (K : d.GoodK L.toFlagLeviDatum) (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) (hK : K.IsSpecial) :
    ∃ K' : d.GoodK (L.mapIsom φW φV).toFlagLeviDatum, K'.IsSpecial ∧
      ∀ (f : ↥d.G → ℂ) {g : ↥d.G}, g ∈ regularSet d.G d.lie → g ∈ L.M →
        (L.mapIsom φW φV).thetaFBP K' f (d.isomAut φW φV g) =
          L.thetaFBP K (f ∘ d.isomAut φW φV) g := by
  let L' : d.ReducedLeviDatum := L.mapIsom φW φV
  let K' : d.GoodK L'.toFlagLeviDatum := goodKMapIsom L.toFlagLeviDatum K φW φV
  let α := d.isomAut φW φV
  refine ⟨K', isSpecial_goodKMapIsom φW φV hK, fun f {g} hg hgM => ?_⟩
  have hg' : α g ∈ regularSet d.G d.lie := (d.isomAut_mem_regularSet_iff φW φV g).2 hg
  have hgM' : α g ∈ L'.M := (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV g).2 hgM
  have hdim : finrank ℝ L'.aMG = finrank ℝ L.aMG :=
    finrank_aMG_eq_of_mulEquiv (L := L) (L' := L') (LinearEquiv.refl ℝ L.aM) α.toMulEquiv
      (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV) (d.isomAut_mem_AG_iff φW φV)
      fun m m' hm => by
        have hm' : m' = ⟨α m.val,
            (L.toFlagLeviDatum.isomAut_mem_M_mapIsom_iff φW φV m.val).2 m.property⟩ :=
          Subtype.ext hm
        rw [hm']; exact L.HM_mapIsom φW φV m
  rw [L'.thetaFBP_eq_integral K'.toIwasawaK f (α g),
    L.thetaFBP_eq_integral K.toIwasawaK (f ∘ α) g, hdim]
  congr 1
  by_cases h : ∃ μ, L.IsDcMeasure g μ
  · have hdc := isDcMeasure_dcMeasure h
    have := hdc.1
    have := isMulRightInvariant_of_mem_regularSet hg (L.dcMeasure g)
    have hμeq : L'.dcMeasure (α g) = (L.dcMeasure g).map (d.centIsomAut φW φV g) :=
      L.dcMeasure_mapIsom φW φV hg
    have hdc' : L'.IsDcMeasure (α g) (L'.dcMeasure (α g)) :=
      hμeq ▸ hdc.mapIsom φW φV hg
    have := hdc'.1
    have := isMulRightInvariant_of_mem_regularSet hg' (L'.dcMeasure (α g))
    exact integral_weightedIntegrand_of_equiv (L := L) (L' := L') K.toIwasawaK K'.toIwasawaK α
      (d.map_isomAut_haar φW φV) (d.centIsomAut φW φV g)
      (fun c => d.coe_centIsomAut φW φV g c)
      (centG_le_M L'.toFlagLeviDatum hg' hgM') hμeq.symm (L.vM_mapIsom K φW φV) f
  · rw [L.dcMeasure_mapIsom φW φV hg, dcMeasure_of_not_exists h, Measure.map_zero,
      d.orbQuotMeasure_zero, d.orbQuotMeasure_zero, integral_zero_measure, integral_zero_measure]

end ReducedLeviDatum

/-- **Transport of `thetaF` along `d.isomAut φW φV`** for strongly cuspidal `f ∈ C_c^∞(G(F))`
(via `thetaF_eq_thetaFBP` and `waldspurger2010_lemme_5_3`):
`thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`. -/
theorem thetaF_comp_isomAut_of_cusp (φW : d.QW.IsometryEquiv d.QW)
    (φV : d.QV.IsometryEquiv d.QV) {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G)
    (hcusp : IsStronglyCuspidalInline d f) (g : ↥d.G) :
    thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g) := by
  by_cases hg : g ∈ regularSet d.G d.lie
  · have hg' : d.isomAut φW φV g ∈ regularSet d.G d.lie :=
      (d.isomAut_mem_regularSet_iff φW φV g).2 hg
    obtain ⟨L, hL⟩ := ReducedLeviDatum.exists_isMx hg
    obtain ⟨K, hK⟩ := d.exists_specialK L
    obtain ⟨K', hK', hbp⟩ := L.thetaFBP_mapIsom K φW φV hK
    have hf' := d.comp_isomAut_mem_testFunctions φW φV hf
    have hcusp' := d.isStronglyCuspidalInline_comp_isomAut φW φV hcusp
    rw [thetaF_eq_thetaFBP hf' hcusp' hg hL hK,
      thetaF_eq_thetaFBP hf hcusp hg' (ReducedLeviDatum.isMx_mapIsom φW φV hL) hK',
      hbp f hg hL.mem]
  · have hg' : d.isomAut φW φV g ∉ regularSet d.G d.lie :=
      mt (d.isomAut_mem_regularSet_iff φW φV g).1 hg
    rw [thetaF_of_not_mem hg, thetaF_of_not_mem hg']

/-- **Transport of `thetaF` along `d.isomAut φW φV`** for `f ∈ ScuspTestFn d χ` (off hyperbolic
planes): `thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g)`. -/
theorem thetaF_comp_isomAut (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (φW : d.QW.IsometryEquiv d.QW) (φV : d.QV.IsometryEquiv d.QV) {χ : CentralCharOn d}
    {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ) (g : ↥d.G) :
    thetaF d (f ∘ d.isomAut φW φV) g = thetaF d f (d.isomAut φW φV g) := by
  let α := d.isomAut φW φV
  have hhcG : ∀ x : ↥d.G, d.hcG (α x) = d.hcG x := fun x => by
    change (hcMap d.QW (d.fst (α x)), hcMap d.QV (d.snd (α x))) =
      (hcMap d.QW (d.fst x), hcMap d.QV (d.snd x))
    rw [fst_isomAut, snd_isomAut, hcMap_isomAut_of_not_isHypPlane d.nondeg hW,
      hcMap_isomAut_of_not_isHypPlane d.nondeg_QV hV]
  have hcut : ∀ x : ↥d.G, d.agCutoff (α x) = d.agCutoff x := fun x => by
    unfold agCutoff; rw [hhcG x]
  have hmul : d.agCutoff * (f ∘ α) = (d.agCutoff * f) ∘ α := by
    funext x; simp [Pi.mul_apply, hcut x]
  obtain ⟨hcf_tf, hcf_sc, -⟩ := cutoff_mul_spec d χ (isAGCutoff_agCutoff d) hf
  obtain ⟨b, hb⟩ := d.exists_hcDomain (d.hcG g)
  have hmem : d.hcG ((b : ↥d.G) * g) ∈ d.hcDomain := by
    rw [map_mul]; exact (hb b).2 rfl
  have hcut_bg : d.agCutoff ((b : ↥d.G) * g) = ((d.hcVol : ℂ))⁻¹ := by
    unfold agCutoff; rw [ite_eq_left hmem]
  have hcut_inv : ∀ h y : ↥d.G, d.agCutoff (h⁻¹ * y * h) = d.agCutoff y := fun h y => by
    unfold agCutoff
    rw [show h⁻¹ * y * h = h⁻¹ * y * (h⁻¹)⁻¹ by simp, d.hcG_conj]
  have hstep := d.thetaF_comp_isomAut_of_cusp φW φV hcf_tf hcf_sc ((b : ↥d.G) * g)
  rw [← hmul, map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV b.property,
    thetaF_mul_invariant hcut_inv (f ∘ α) ((b : ↥d.G) * g),
    thetaF_mul_invariant hcut_inv f ((b : ↥d.G) * α g),
    hcut_bg, show d.agCutoff ((b : ↥d.G) * α g) = ((d.hcVol : ℂ))⁻¹ by
      have := hcut ((b : ↥d.G) * g)
      rw [map_mul, d.isomAut_eq_self_of_mem_AG hW hV φW φV b.property] at this
      exact this.trans hcut_bg,
    thetaF_mul_AG_of_isChiEquivariant χ (d.comp_isomAut_mem_scuspTestFn hW hV φW φV hf).2.1 b g,
    thetaF_mul_AG_of_isChiEquivariant χ hf.2.1 b (α g)] at hstep
  have hvol0 : ((d.hcVol : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 d.hcVol_pos.ne')
  have hχ0 : (((χ.toHom b)⁻¹ : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  exact mul_left_cancel₀ hχ0 (mul_left_cancel₀ hvol0 hstep)

end PAdicTransport

end GGPData

end GSpinGGP
