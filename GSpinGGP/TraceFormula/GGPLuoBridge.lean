/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LuoJLieExp
import GSpinGGP.Foundations.CosetSpaceTranslate
import TauCeti.MeasureTheory.Group.Measure

/-!
# Integrability and strong-cuspidality bridge between `d` and `d.luoOf`

Transports `IsScusp`, `K^Lie`-integrability, and orbital-integrand integrability between a
`GGPData` `d` and its associated `LuoDatum` `d.luoOf` along `d.toSO : d.lieZero ≃ d.luoOf.lie` and
`d.GmodAG ≃ₜ* d.luoOf.Gbar`.

* `GGPData.isLieScusp_comp_toSO`: converse of `GGPData.isScusp_toSO`.
* `GGPData.integrable_kernelLie_luoOf_of_integrable`: integrability counterpart of
  `GGPData.exists_JLie_transfer`, valid for any Haar measures `μG`, `μH`, any additive Haar
  measure `μ𝔥` on `𝔥(F)`, and any Weil measure `m` on `H̄(F)\Ḡ(F)`.
* `GGPData.integrable_orbitalIntegrand_luoOf_of_integrable`: transports integrability of the inner
  orbital pairing integrand from `G(F)/A_G(F)` to `Ḡ(F)`.
-/

noncomputable section

open MeasureTheory Topology Filter Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP


/-! ## Between `d` and `d.luoOf` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- Converse of `isProperFlagPair_of_luoOf`: a proper parabolic of `G` gives a proper parabolic of
`Ḡ = SO(W) × SO(V)`. -/
theorem isProperFlagPair_luoOf_of {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (h : d.IsProperFlagPair FW FV) : d.luoOf.IsProperFlagPair FW FV := by
  have hne : ∃ x : ↥d.G, x ∉ d.whittB FW FV := by
    by_contra hall
    push Not at hall
    exact h (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨x, hx⟩ := hne
  refine ⟨d.toGbarU x, (d.toGbar x).property, fun hstab => hx ⟨fun i => ?_, fun i => ?_⟩⟩
  · have hle : (FW.sub i).map
        (specP d.QW (d.fst x) : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) ≤ FW.sub i := hstab.1 i
    exact Submodule.eq_of_le_of_finrank_eq hle
      (LinearEquiv.finrank_map_eq (specP d.QW (d.fst x)) (FW.sub i))
  · have hle : (FV.sub i).map (specP d.QV (d.snd x) : d.V →ₗ[F] d.V) ≤ FV.sub i := hstab.2 i
    exact Submodule.eq_of_le_of_finrank_eq hle
      (LinearEquiv.finrank_map_eq (specP d.QV (d.snd x)) (FV.sub i))

/-- **Converse of `isScusp_toSO`**: pulling back a strongly cuspidal function on `so(W) ⊕ so(V)`
along `ad : 𝔤⁰ ≃ so(W) ⊕ so(V)` gives a strongly cuspidal function on `𝔤⁰(F)`. -/
theorem isLieScusp_comp_toSO {f : ↥d.luoOf.lie → ℂ} (hf : d.luoOf.IsScusp f) :
    d.IsLieScusp (f ∘ d.toSO) := by
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := isTopologicalRing_of_moduleTopology F d.luoOf.Amb
  refine ⟨⟨hf.1.1.comp_continuous d.toSOCLE.continuous,
    hf.1.2.comp_homeomorph d.toSOCLE.toHomeomorph⟩, ?_⟩
  intro FW FV hP X hX μ hμ
  letI : MeasurableSpace ↥(d.luoOf.lieUnip FW FV) := d.luoOf.instMeasurableSpaceLieUnip FW FV
  haveI : BorelSpace ↥(d.lieUnip FW FV) := ⟨rfl⟩
  haveI : BorelSpace ↥(d.luoOf.lieUnip FW FV) := ⟨rfl⟩
  set X' : ↥d.luoOf.lie := d.toSO X with hX'def
  have hX' : (X' : d.luoOf.Amb) ∈ d.luoOf.liePar FW FV := (d.mem_liePar_iff X).mp hX
  set e := d.toSOUnipCLE FW FV
  set em : ↥(d.lieUnip FW FV) ≃ᵐ ↥(d.luoOf.lieUnip FW FV) :=
    e.toHomeomorph.toMeasurableEquiv
  haveI : (μ.map em).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨hint, h0⟩ :=
    hf.2 FW FV (d.isProperFlagPair_luoOf_of hP) X' hX' (μ.map em) inferInstance
  have key : (fun N : ↥(d.lieUnip FW FV) =>
      (f ∘ d.toSO) ⟨(X : d.ambient) + N, d.lie0.add_mem X.property
        (d.lieUnip_le_lie0 FW FV N.property)⟩) =
      (fun N' : ↥(d.luoOf.lieUnip FW FV) =>
        f ⟨(X' : d.luoOf.Amb) + N', d.luoOf.lie.add_mem X'.property
          (d.luoOf.lieUnip_le_lie FW FV N'.property)⟩) ∘ em := by
    funext N
    simp only [Function.comp_apply]
    congr 1
    apply Subtype.ext
    change d.toSOLin ((X : d.ambient) + (N : d.ambient)) = d.toSOLin X + d.toSOLin N
    exact map_add d.toSOLin _ _
  refine ⟨?_, ?_⟩
  · rw [key]; exact (integrable_map_equiv em _).mp hint
  · rw [key]; exact (integral_map_equiv em _).symm.trans h0

/-- **Integrability of `K^Lie` transfers from `d` to `d.luoOf`** for arbitrary Haar measures `μG`,
`μH`, any additive Haar measure `μ𝔥` on `𝔥(F)`, and any Weil measure `m` on `H̄(F)\Ḡ(F)`. -/
theorem integrable_kernelLie_luoOf_of_integrable (ψ : NontrivialAddChar F)
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (μG : Measure ↥d.luoOf.Gbar) [μG.IsHaarMeasure]
    (μH : Measure ↥d.luoOf.Hbar) [μH.IsHaarMeasure]
    (μ𝔥 : Measure ↥d.luoOf.lieH) [μ𝔥.IsAddHaarMeasure]
    (m : Measure (CosetSpace d.luoOf.Hbar.subtype))
    (hm : IsWeilMeasure d.luoOf.Hbar.subtype μG μH m)
    {f : ↥d.luoOf.lie → ℂ}
    (hint : Integrable (fun q : d.HGQuot => d.kernelLie ψ (f ∘ d.toSO) (d.repHG q))
      d.weilMeasureHG) :
    Integrable (fun q : CosetSpace d.luoOf.Hbar.subtype =>
      d.luoOf.kernelLie ψ μ𝔥 f (CosetSpace.out d.luoOf.Hbar.subtype q)) m := by
  haveI := d.isMulRightInvariant_haar_HmodAGH
  obtain ⟨eG, heG⟩ := d.exists_continuousMulEquiv_toGbar hW hV
  obtain ⟨eH, heH⟩ := d.exists_continuousMulEquiv_HmodAGH hW hV eG heG
  have hcomp : ∀ s, d.luoOf.Hbar.subtype (eH s) = eG (d.toGmodAG s) := fun s => heH s
  haveI : SecondCountableTopology ↥d.luoOf.Gbar :=
    eG.symm.isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology ↥d.luoOf.Hbar :=
    eH.symm.isEmbedding.secondCountableTopology
  haveI : LocallyCompactSpace ↥d.luoOf.Hbar :=
    eH.symm.isClosedEmbedding.locallyCompactSpace
  haveI : T2Space ↥d.luoOf.Hbar := eH.symm.isEmbedding.t2Space
  have hHemb : IsClosedEmbedding d.luoOf.Hbar.subtype := by
    have hfun : (d.luoOf.Hbar.subtype : ↥d.luoOf.Hbar → ↥d.luoOf.Gbar) =
        eG ∘ d.toGmodAG ∘ eH.symm := by
      funext s
      simp only [Function.comp_apply, ← hcomp, ContinuousMulEquiv.apply_symm_apply]
    rw [hfun]
    exact eG.toHomeomorph.isClosedEmbedding.comp
      (d.isClosedEmbedding_toGmodAG.comp eH.symm.toHomeomorph.isClosedEmbedding)
  -- Push forward the reference measures from `d` to `d.luoOf`.
  set μG₀ : Measure ↥d.luoOf.Gbar := d.measGmodAG.map eG
  set μH₀ : Measure ↥d.luoOf.Hbar := (Measure.haar : Measure d.HmodAGH).map eH
  set μ𝔥₀ : Measure ↥d.luoOf.lieH := d.measH0.map d.toSOHCLE
  set ē := CosetSpace.mapHomeomorph d.toGmodAG d.luoOf.Hbar.subtype eH.toMulEquiv eG hcomp
  set m₀ : Measure (CosetSpace d.luoOf.Hbar.subtype) := d.weilMeasureHG.map ē
  haveI : μG₀.IsHaarMeasure :=
    eG.toMulEquiv.isHaarMeasure_map d.measGmodAG eG.continuous eG.symm.continuous
  haveI : μG₀.IsMulRightInvariant := Measure.isMulRightInvariant_map eG.toMulEquiv.toMulHom
    eG.continuous.measurable eG.surjective
  haveI : μH₀.IsHaarMeasure :=
    eH.toMulEquiv.isHaarMeasure_map Measure.haar eH.continuous eH.symm.continuous
  haveI : μH₀.IsMulRightInvariant :=
    Measure.isMulRightInvariant_map eH.toMulEquiv.toMulHom
      eH.continuous.measurable eH.surjective
  haveI : μG.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μG μG₀]; infer_instance
  haveI : μH.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μH μH₀]; infer_instance
  have hm₀ : IsWeilMeasure d.luoOf.Hbar.subtype μG₀ μH₀ m₀ :=
    IsWeilMeasure.map d.weilMeasureHG_spec eH eG hcomp
  have heH' : ∀ h : ↥d.H,
      (eH (QuotientGroup.mk h) : ↥d.luoOf.Gbar) = d.toGbar (h : ↥d.G) := by
    intro h
    refine (heH _).trans ((congrFun heG _).trans ?_)
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul d.AG (h : ↥d.G)
    change d.toGbar (Quotient.out (QuotientGroup.mk (h : ↥d.G) : d.GmodAG)) = _
    rw [hn, map_mul, d.toGbar_eq_one_of_mem_AG hW hV n.property, mul_one]
  have hE : d.luoOf.IsExpCompatH μH₀ μ𝔥₀ := d.isExpCompatH_map_toSOHCLE eH heH'
  haveI : μ𝔥₀.IsAddHaarMeasure := hE.1
  -- Compare `K^Lie` for `μ𝔥` and `μ𝔥₀`: they differ by a positive scalar.
  haveI := submodule_isTopologicalAddGroup d.luoOf.lieH
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieH
  set c𝔥 : NNReal := Measure.addHaarScalarFactor μ𝔥 μ𝔥₀
  have hμ𝔥 : μ𝔥 = c𝔥 • μ𝔥₀ := Measure.isAddLeftInvariant_eq_smul μ𝔥 μ𝔥₀
  have hKscale : ∀ x : ↥d.luoOf.Gbar,
      d.luoOf.kernelLie ψ μ𝔥 f x = (c𝔥 : ℂ) * d.luoOf.kernelLie ψ μ𝔥₀ f x := by
    intro x
    unfold LuoDatum.kernelLie
    rw [hμ𝔥, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have hKinv : ∀ (s : ↥d.luoOf.Hbar) (x : ↥d.luoOf.Gbar),
      d.luoOf.kernelLie ψ μ𝔥₀ f (d.luoOf.Hbar.subtype s * x) =
        d.luoOf.kernelLie ψ μ𝔥₀ f x := fun s x =>
    d.luoOf.kernelLie_mul_left ψ (d.map_conj_map_haar eH) hE f s.property x
  have hint0 : Integrable (fun q => d.luoOf.kernelLie ψ μ𝔥₀ f
      (CosetSpace.out d.luoOf.Hbar.subtype q)) m₀ := by
    rw [integrable_map_mapHomeomorph_iff eH.toMulEquiv eG hcomp d.weilMeasureHG _ hKinv]
    refine hint.congr (Eventually.of_forall fun q => ?_)
    dsimp only
    have hq : eG (CosetSpace.out d.toGmodAG q) = d.toGbar (d.repHG q) := congrFun heG _
    rw [hq]
    have hcompf : (f ∘ d.toSO) ∘ d.toSO.symm = f := by
      funext X; simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hker := d.kernelLie_toGbar ψ d.measH0 (f ∘ d.toSO) (d.repHG q)
    rw [hcompf] at hker
    exact hker.symm
  have hintm : Integrable (fun q => d.luoOf.kernelLie ψ μ𝔥₀ f
      (CosetSpace.out d.luoOf.Hbar.subtype q)) m :=
    integrable_of_isWeilMeasure continuous_subtypeVal hHemb hm₀ hm hint0
  simpa only [hKscale] using hintm.const_mul (c𝔥 : ℂ)

/-- **Integrability of the orbital-pairing integrand transfers from `G(F)/A_G(F)` to `Ḡ(F)`**
(for `d.luoOf` and any Haar measure `μG` on `Ḡ(F)`). -/
theorem integrable_orbitalIntegrand_luoOf_of_integrable (ψ : NontrivialAddChar F)
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (μG : Measure ↥d.luoOf.Gbar) [μG.IsHaarMeasure]
    {f f' : ↥d.luoOf.lie → ℂ}
    (hint : Integrable (fun x : d.GmodAG =>
      ∫ X : ↥d.lieZero, (f ∘ d.toSO) (d.adLie0 (Quotient.out x)⁻¹ X) *
        (f' ∘ d.toSO) X ∂d.measLie0 ψ) Measure.haar) :
    Integrable (fun x : ↥d.luoOf.Gbar =>
      ∫ X : ↥d.luoOf.lie,
        d.luoOf.extFn f (d.luoOf.conjInv x X) * f' X ∂d.luoOf.measLie ψ) μG := by
  haveI := isTopologicalAddGroup_lieSubalgebra d.lieZero
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lieZero
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lieZero
  haveI := isTopologicalAddGroup_lieSubalgebra d.luoOf.lie
  haveI := isModuleTopology_lieSubalgebra (F := F) d.luoOf.lie
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.luoOf.lie
  haveI := d.isAddHaarMeasure_measLie0 ψ
  haveI := d.luoOf.isAddHaarMeasure_measLie d.nondeg_QV ψ
  obtain ⟨eG, heG⟩ := d.exists_continuousMulEquiv_toGbar hW hV
  haveI : SecondCountableTopology ↥d.luoOf.Gbar :=
    eG.symm.isEmbedding.secondCountableTopology
  -- Compare `d.luoOf.measLie ψ` and `(d.measLie0 ψ).map d.toSOCLE`.
  set μL₀ : Measure ↥d.luoOf.lie := (d.measLie0 ψ).map d.toSOCLE
  haveI : μL₀.IsAddHaarMeasure := d.toSOCLE.isAddHaarMeasure_map (d.measLie0 ψ)
  set cL : NNReal := Measure.addHaarScalarFactor (d.luoOf.measLie ψ) μL₀
  have hμL : d.luoOf.measLie ψ = cL • μL₀ := Measure.isAddLeftInvariant_eq_smul _ _
  -- Compare `μG` and `(Measure.haar : Measure d.GmodAG).map eG`.
  set μG₀ : Measure ↥d.luoOf.Gbar :=
    (Measure.haar : Measure d.GmodAG).map (eG : d.GmodAG → ↥d.luoOf.Gbar)
  haveI : μG₀.IsHaarMeasure :=
    eG.toMulEquiv.isHaarMeasure_map Measure.haar eG.continuous eG.symm.continuous
  set cG : NNReal := Measure.haarScalarFactor μG μG₀
  have hμG : μG = cG • μG₀ := Measure.isMulLeftInvariant_eq_smul μG μG₀
  rw [hμG]
  refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  have hmeG : MeasurableEmbedding (eG : d.GmodAG → ↥d.luoOf.Gbar) :=
    eG.toHomeomorph.measurableEmbedding
  have hmeL : MeasurableEmbedding (d.toSOCLE : ↥d.lieZero → ↥d.luoOf.lie) :=
    d.toSOCLE.toHomeomorph.measurableEmbedding
  rw [hmeG.integrable_map_iff]
  have hpoint : ∀ x : d.GmodAG,
      (∫ X : ↥d.luoOf.lie, d.luoOf.extFn f (d.luoOf.conjInv (eG x) X) * f' X
        ∂d.luoOf.measLie ψ) =
      (cL : ℂ) * ∫ X : ↥d.lieZero, (f ∘ d.toSO) (d.adLie0 (Quotient.out x)⁻¹ X) *
        (f' ∘ d.toSO) X ∂d.measLie0 ψ := by
    intro x
    rw [hμL, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    congr 1
    rw [hmeL.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    have hx : eG x = d.toGbar (Quotient.out x) := congrFun heG x
    have hconj : d.luoOf.conjInv (d.toGbar (Quotient.out x)) (d.toSOLin X) =
        d.toSOLin (d.adLie0 (Quotient.out x)⁻¹ X) :=
      (d.toSOLin_adLie0_inv (Quotient.out x) X).symm
    have hext : d.luoOf.extFn f (d.toSOLin (d.adLie0 (Quotient.out x)⁻¹ X)) =
        f (d.toSO (d.adLie0 (Quotient.out x)⁻¹ X)) := by
      unfold LuoDatum.extFn
      rw [dite_eq_left_of_eq_true (eq_true (d.toSO_mem _))]
      rfl
    change d.luoOf.extFn f (d.luoOf.conjInv (eG x) (d.toSOLin X)) * f' (d.toSO X) = _
    rw [hx, hconj, hext]
    rfl
  change Integrable (fun x : d.GmodAG =>
    ∫ X : ↥d.luoOf.lie, d.luoOf.extFn f (d.luoOf.conjInv (eG x) X) * f' X
      ∂d.luoOf.measLie ψ) Measure.haar
  simpa only [hpoint] using hint.const_mul (cL : ℂ)

end GGPData

end GSpinGGP
