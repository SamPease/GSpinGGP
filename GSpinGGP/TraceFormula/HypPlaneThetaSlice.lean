/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneChart
import GSpinGGP.TraceFormula.ChartTestFn
import GSpinGGP.TraceFormula.HypPlaneLieAG

/-!
# `θ_f ∘ exp ∘ σ` represents the orbital pairing on `so(V)` (`W` a hyperbolic plane)

For `f ∈ 𝒞_scusp(G, χ⁻¹)` and a closed slice neighbourhood `ω ∋ 0` with `exp : ω ≃ Ω₀` (injective
modulo `A_G(F)`, conjugate into a small neighbourhood of `0`, invariant), the function
`X ↦ (θ_f)_ω(σ X)` on `so(V)` satisfies the defining identity of `θ_φ` (W1 §6.1) for
`φ = f_ω ∘ σ` and the Haar measure `μG = (x ↦ P(x))_* dx` of `SO(V)(F) ≅ G(F)/A_G(F)`
(`isThetaFW1_liftLie_thetaF_slice`).  The slice analogue of `isThetaFLie_liftLie_thetaF`
(`TraceFormula/ThetaExp.lean`), with the chart `(a, X) ↦ a e^{σ X}` of `exists_nhds_chart_slice`
and the chart test function `exists_testFn_integral_mul_eq_of_chart`: the constant `r` of the chart
test function appears on both sides of the pairing and cancels, and `μG` is exactly the push-forward
of the measure of `G(F)/A_G(F)` in the orbital pairing, so no constant remains.
-/

noncomputable section

open MeasureTheory Topology Filter CliffordAlgebra
open scoped Pointwise

set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **Regular semisimple in the slice implies regular semisimple in `𝔤`** (`W` a hyperbolic
plane): `𝔤 = Lie(A_G) ⊕ 𝔰` with `Lie(A_G)` central in `𝔤`, so the centralizer of `Y ∈ 𝔰` in `𝔤`
is `Lie(A_G)` plus its centralizer in `𝔰`. -/
theorem isRegularSS_lie_of_lieSliceV (hW : IsHypPlane d.QW) {Y : d.ambient}
    (hY : Y ∈ d.lieSliceV) (h : IsRegularSS d.lieSliceV Y) : IsRegularSS d.lie Y := by
  refine ⟨h.1, ?_⟩
  have hab := isLieAbelian_iff_forall_commute.1 h.2
  rw [isLieAbelian_iff_forall_commute]
  have hYl : Y ∈ d.lie := d.lieZero_le_lie hY.1
  have hdec : ∀ Z ∈ lieCentralizer d.lie Y, ∃ z ∈ d.lieCenterW,
      ∃ s ∈ lieCentralizer d.lieSliceV Y, Z = z + s := by
    intro Z hZ
    obtain ⟨hZl, hc⟩ := mem_lieCentralizer.mp hZ
    have hZs : Z ∈ d.lieCenterW ⊔ d.lieSliceV.toSubmodule := by
      rw [← d.lie_toSubmodule_eq_lieCenterW_sup]; exact hZl
    obtain ⟨z, hz, s, hs, rfl⟩ := Submodule.mem_sup.mp hZs
    refine ⟨z, hz, s, mem_lieCentralizer.mpr ⟨hs, ?_⟩, rfl⟩
    have hzY : Y * z = z * Y := ((d.commute_of_mem_lieCenterW hW hz hYl).eq).symm
    rw [mul_add, add_mul, hzY] at hc
    exact add_left_cancel hc
  intro Z₁ h₁ Z₂ h₂
  obtain ⟨z₁, hz₁, s₁, hs₁, rfl⟩ := hdec Z₁ h₁
  obtain ⟨z₂, hz₂, s₂, hs₂, rfl⟩ := hdec Z₂ h₂
  have hs₁l : s₁ ∈ d.lie := d.lieZero_le_lie (mem_lieCentralizer.mp hs₁).1.1
  have h12 : Commute (z₁ + s₁) (z₂ + s₂) := by
    refine Commute.add_left (d.commute_of_mem_lieCenterW hW hz₁ (mem_lieCentralizer.mp h₂).1) ?_
    exact Commute.add_right (d.commute_of_mem_lieCenterW hW hz₂ hs₁l).symm (hab _ hs₁ _ hs₂)
  exact h12.eq

/-- `Ad(y⁻¹) σ(X)` lies in the slice (`W` a hyperbolic plane). -/
theorem adLie0_toSO_symm_mem_lieSliceV (hW : IsHypPlane d.QW) (y : ↥d.G) (X : ↥d.luoOf.soV) :
    ((d.adLie0 y (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) : ↥d.lieZero) : d.ambient) ∈
      d.lieSliceV := by
  refine ⟨(d.adLie0 _ _).2, ?_⟩
  rw [coe_adLie0,
    d.fst_conj_of_hypW hW y (by rw [d.fst_toSO_symm_pair_zero]; exact zero_mem _),
    d.fst_toSO_symm_pair_zero]

/-- `ad_V(Ad(y) σ(X))_V = P(y) X P(y)⁻¹`. -/
theorem sliceVLin_adLie0_toSO_symm (y : ↥d.G) (X : ↥d.luoOf.soV) :
    d.sliceVLin ((d.adLie0 y (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) : ↥d.lieZero) :
      d.ambient) =
      (((d.toSOV y : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) * (X : d.luoOf.EndV) *
        ((((d.toSOV y : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)⁻¹ : d.luoOf.EndVˣ) : d.luoOf.EndV) := by
  rw [coe_adLie0, d.sliceVLin_conj y (d.lieZero_le_lie (d.toSO.symm _).2),
    d.sliceVLin_toSO_symm_pair_zero]

/-- **`φ(P(y)⁻¹ X P(y)) = f_ω(Ad(y⁻¹) σ X)`** for `φ = f_ω ∘ σ` extended by `0` (`extV`). -/
theorem extV_liftLie_conj (hW : IsHypPlane d.QW) (ω : Set ↥d.lieZero) (f : ↥d.G → ℂ)
    (y : ↥d.G) (X : ↥d.luoOf.soV) :
    d.luoOf.extV (fun Z : ↥d.luoOf.soV => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
      ((((d.toSOV y)⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) * (X : d.luoOf.EndV) *
        (((d.toSOV y : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) =
      d.liftLie ω f (d.adLie0 y⁻¹ (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩)) := by
  classical
  have hs := d.adLie0_toSO_symm_mem_lieSliceV hW y⁻¹ X
  have hM := d.sliceVLin_adLie0_toSO_symm y⁻¹ X
  rw [map_inv, Subgroup.coe_inv, inv_inv] at hM
  have hmem : ((((d.toSOV y)⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) *
      (X : d.luoOf.EndV) * (((d.toSOV y : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) ∈
        d.luoOf.soV := by
    rw [Subgroup.coe_inv, ← hM]; exact d.sliceVLin_mem_soV hs
  unfold LuoDatum.extV
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  show d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie ⟨_, hmem⟩⟩) = _
  congr 1
  apply Subtype.ext
  refine d.eq_of_sliceVLin_eq (d.toSO_symm_pair_zero_mem_lieSliceV _) hs ?_
  rw [d.sliceVLin_toSO_symm_pair_zero, hM]
  rfl

/-- **(C) `θ_f ∘ exp ∘ σ` represents the orbital pairing of `φ = f_ω ∘ σ` on `so(V)`** (`W` a
hyperbolic plane; Thesis §12.4, W1 §6.1): the slice version of `isThetaFLie_liftLie_thetaF`, with
`μG` the push-forward of the measure of `G(F)/A_G(F)` along `x ↦ P(x)`.  Constant `1`: the chart
constant `r` of `exists_testFn_integral_mul_eq_of_chart` multiplies both sides and cancels. -/
theorem isThetaFW1_liftLie_thetaF_slice (ψ : NontrivialAddChar F) (hW : IsHypPlane d.QW)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) →
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) →
      IsClosed ω → (0 : ↥d.lieZero) ∈ ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') →
      d.IsConjSmall ω₀ ω → ∀ (e : ↥ω ≃ₜ ↥Ω₀),
      (∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((X : ↥d.lieZero) : d.ambient)) →
      ∀ f ∈ ScuspTestFn d χ, ∀ μG : Measure ↥d.luoOf.SOV,
        μG = Measure.map (fun x : d.GmodAG => d.toSOV (Quotient.out x)) d.measGmodAG →
        LocallyIntegrable (fun X : ↥d.luoOf.soV =>
            d.liftLie ω (thetaF d f) (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩))
          (selfDualHaar d.luoOf.soV d.luoOf.bV ψ) ∧
        ContinuousOn (fun X : ↥d.luoOf.soV =>
            d.liftLie ω (thetaF d f) (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩))
          {X : ↥d.luoOf.soV | IsRegularSS d.luoOf.soV (X : d.luoOf.EndV)} ∧
        ∀ f' : ↥d.luoOf.soV → ℂ, IsTestFn f' →
          ∫ X, d.liftLie ω (thetaF d f) (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) * f' X
              ∂selfDualHaar d.luoOf.soV d.luoOf.bV ψ =
            ∫ g : ↥d.luoOf.SOV, (∫ X : ↥d.luoOf.soV, d.luoOf.extV
              (fun Z : ↥d.luoOf.soV => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
              ((((g⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) * (X : d.luoOf.EndV) *
                (((g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) * f' X
              ∂selfDualHaar d.luoOf.soV d.luoOf.bV ψ) ∂μG := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  haveI := isModuleTopology_lieSubalgebra (F := F) d.luoOf.soV
  haveI := isTopologicalAddGroup_lieSubalgebra d.luoOf.soV
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.luoOf.soV
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate d.luoOf.soV
    (d.luoOf.restrictForm_soV_nondegenerate hW) ψ).1
  obtain ⟨ω₀T, hω₀T, hT⟩ := d.exists_nhds_chart_slice ψ hW
  obtain ⟨ω₀R, hω₀R, hR⟩ := d.exists_nhds_expA_mem_regularSet_of_conj
  refine ⟨ω₀T ∩ ω₀R, inter_mem hω₀T hω₀R,
    fun ω Ω₀ h1 hU hc h0 hinv hinj hs e he f hf μG hμG => ?_⟩
  obtain ⟨hopen, hmeasT⟩ := hT ω Ω₀ h1 hU hc h0 hinj hs.of_inter_left e he
  obtain ⟨c, hc0, hctop, hmeas⟩ := hmeasT (Measure.haar : Measure ↥d.AG)
  set μS := selfDualHaar d.luoOf.soV d.luoOf.bV ψ with hμSdef
  set σ : ↥d.luoOf.soV → ↥d.lieZero := fun X => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ with hσ
  have hσc : Continuous σ := d.continuous_toSO_symm_pair_zero
  set P' : Set ↥d.luoOf.soV := σ ⁻¹' ω with hP'def
  have hP'o : IsOpen P' := d.isOpen_preimage_toSO_symm_pair_zero hU
  have hP'c : IsClosed P' := hc.preimage hσc
  have hP'm : MeasurableSet P' := hP'o.measurableSet
  set κ : ↥P' → ↥d.G := fun X => ((e ⟨_, X.2⟩ : ↥Ω₀) : ↥d.G) with hκdef
  have hκc : Continuous κ :=
    continuous_subtypeVal.comp (e.continuous.comp
      ((hσc.comp continuous_subtypeVal).subtype_mk _))
  set Ψ : ↥d.AG × ↥P' → ↥d.G := fun p => (p.1 : ↥d.G) * κ p.2 with hΨdef
  have hΨm : MeasurableEmbedding Ψ := hopen.measurableEmbedding
  set ν₀ : Measure ↥P' := μS.comap Subtype.val with hν₀def
  haveI : SigmaFinite ν₀ := SigmaFinite.of_map _ measurable_subtypeVal.aemeasurable
    (by rw [hν₀def, map_comap_subtypeVal hP'm]; infer_instance)
  have hrange : Set.range Ψ = (d.AG : Set ↥d.G) * Ω₀ := by
    ext g
    constructor
    · rintro ⟨⟨a, X⟩, rfl⟩
      exact ⟨a, a.2, _, (e _).2, rfl⟩
    · rintro ⟨a, ha, y, hy, rfl⟩
      set X := e.symm ⟨y, hy⟩ with hXdef
      obtain ⟨M', hM'⟩ := d.exists_toSO_symm_pair_zero_eq (h1 _ X.2)
      have hM'P : M' ∈ P' := by
        show σ M' ∈ ω
        rw [show σ M' = _ from hM']; exact X.2
      refine ⟨(⟨a, ha⟩, ⟨M', hM'P⟩), ?_⟩
      show (a : ↥d.G) * ((e ⟨σ M', hM'P⟩ : ↥Ω₀) : ↥d.G) = a * y
      have : (⟨σ M', hM'P⟩ : ↥ω) = X := Subtype.ext hM'
      rw [this, hXdef, Homeomorph.apply_symm_apply]
  have hmeas' : (Measure.haar : Measure ↥d.G).restrict
      (Set.range fun p : ↥d.AG × ↥P' => (p.1 : ↥d.G) * κ p.2) =
      c • Measure.map (fun p : ↥d.AG × ↥P' => (p.1 : ↥d.G) * κ p.2)
        ((Measure.haar : Measure ↥d.AG).prod ν₀) := by
    rw [show (Set.range fun p : ↥d.AG × ↥P' => (p.1 : ↥d.G) * κ p.2) = Set.range Ψ from rfl,
      hrange]
    exact hmeas
  obtain ⟨hli, hcont, -⟩ := (thetaF_spec d χ hf).1
  have hθP : ∀ X : ↥P', d.liftLie ω (thetaF d f) (σ X) = thetaF d f (κ X) := fun X =>
    d.liftLie_eq _ X.2 (he _)
  have hθoff : ∀ X, X ∉ P' → d.liftLie ω (thetaF d f) (σ X) = 0 := fun X hX =>
    d.liftLie_of_notMem _ hX
  refine ⟨?_, ?_, ?_⟩
  · -- local integrability
    obtain ⟨K, hKc, hKo, hKχ⟩ := χ.exists_compact_open_le_ker
    have hon : ∀ V : Set ↥d.luoOf.soV, IsCompact V → V ⊆ P' →
        IntegrableOn (fun X => d.liftLie ω (thetaF d f) (σ X)) V μS := by
      intro V hVc hVP
      set S' : Set ↥P' := Subtype.val ⁻¹' V with hS'def
      have hS' : IsCompact S' := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hVP]
        exact hVc
      have hS'm : MeasurableSet S' := hS'.isClosed.measurableSet
      set T : Set (↥d.AG × ↥P') := (K : Set ↥d.AG) ×ˢ S' with hTdef
      have hTm : MeasurableSet T := hKo.measurableSet.prod hS'm
      have h1' : IntegrableOn (thetaF d f) (Ψ '' T)
          ((Measure.haar : Measure ↥d.G).restrict (Set.range Ψ)) :=
        (hli.integrableOn_isCompact ((hKc.prod hS').image hopen.continuous)).mono_measure
          Measure.restrict_le_self
      rw [hmeas', IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc0 hctop,
        ← IntegrableOn, hΨm.integrableOn_map_iff, hopen.injective.preimage_image] at h1'
      have h2 := ((integrable_indicator_iff hTm).2 h1').integral_prod_right
      have h3 : (fun X : ↥P' => ∫ a, T.indicator (thetaF d f ∘ Ψ) (a, X)
          ∂(Measure.haar : Measure ↥d.AG)) = fun X =>
            (Measure.haar : Measure ↥d.AG).real (K : Set ↥d.AG) •
              S'.indicator (fun X => thetaF d f (κ X)) X := by
        funext X
        rw [← integral_indicator_const _ hKo.measurableSet]
        congr 1
        funext a
        by_cases ha : a ∈ (K : Set ↥d.AG)
        · have hχa : χ.toHom a = 1 := hKχ ha
          by_cases hX : X ∈ S'
          · rw [Set.indicator_of_mem (Set.mk_mem_prod ha hX), Set.indicator_of_mem ha,
              Set.indicator_of_mem hX, Function.comp_apply, hΨdef,
              thetaF_mul_AG_of_isChiEquivariant χ hf.2.1, hχa, inv_one, Circle.coe_one, one_mul]
          · rw [Set.indicator_of_notMem (fun h => hX (Set.mem_prod.1 h).2),
              Set.indicator_of_mem ha, Set.indicator_of_notMem hX]
        · rw [Set.indicator_of_notMem (fun h => ha (Set.mem_prod.1 h).1),
            Set.indicator_of_notMem ha]
      rw [h3] at h2
      have hne : (Measure.haar : Measure ↥d.AG).real (K : Set ↥d.AG) ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.2
          ⟨hKo.measure_ne_zero _ ⟨1, K.one_mem⟩, hKc.measure_ne_top⟩
      have h4 : IntegrableOn (fun X : ↥P' => thetaF d f (κ X)) S' ν₀ := by
        rw [← integrable_indicator_iff hS'm]
        exact (integrable_smul_iff hne _).1 h2
      rw [(MeasurableEmbedding.subtypeVal hP'm).integrableOn_iff_comap
        (by rwa [Subtype.range_coe])]
      exact h4.congr_fun (fun X _ => (hθP X).symm) hS'm
    intro X
    by_cases hX : X ∈ P'
    · obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds X
      exact ⟨N ∩ P', inter_mem hN (hP'o.mem_nhds hX),
        hon _ (hNc.inter_right hP'c) Set.inter_subset_right⟩
    · refine ⟨P'ᶜ, hP'c.isOpen_compl.mem_nhds hX, ?_⟩
      exact (integrableOn_zero).congr_fun (fun Y hY => (hθoff Y hY).symm)
        hP'c.isOpen_compl.measurableSet
  · -- continuity on the regular set
    set Reg : Set ↥d.luoOf.soV := {X | IsRegularSS d.luoOf.soV (X : d.luoOf.EndV)} with hRegdef
    have hreg : ∀ X : ↥P', IsRegularSS d.luoOf.soV ((X : ↥d.luoOf.soV) : d.luoOf.EndV) →
        κ X ∈ regularSet d.G d.lie := by
      intro X hX
      have hsl := d.toSO_symm_pair_zero_mem_lieSliceV (X : ↥d.luoOf.soV)
      have hrs : IsRegularSS d.lieSliceV ((σ X : ↥d.lieZero) : d.ambient) :=
        (d.isRegularSS_sliceVLin_iff hsl).1 (by rw [d.sliceVLin_toSO_symm_pair_zero]; exact hX)
      obtain ⟨g, Y, hY, hXY⟩ := hs _ X.2
      exact hR _ (d.lieZero_le_lie (σ X).2) (d.isRegularSS_lie_of_lieSliceV hW hsl hrs)
        ⟨g, Y, hY.2, hXY⟩ _ (he _)
    have hon : ContinuousOn (fun X => d.liftLie ω (thetaF d f) (σ X)) (Reg ∩ P') := by
      rw [continuousOn_iff_continuous_domRestrict]
      set m : ↥(Reg ∩ P') → ↥(regularSet d.G d.lie) := fun p =>
        ⟨κ ⟨p.val, p.property.2⟩, hreg ⟨p.val, p.property.2⟩ p.property.1⟩ with hmdef
      have hm : Continuous m :=
        (hκc.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
      have := (continuousOn_iff_continuous_domRestrict.1 hcont).comp hm
      convert this using 1
      funext p
      exact hθP ⟨p.val, p.property.2⟩
    intro X hX
    by_cases hXP : X ∈ P'
    · exact (continuousWithinAt_inter (hP'o.mem_nhds hXP)).1 (hon X ⟨hX, hXP⟩)
    · refine ((continuousAt_const (y := (0 : ℂ))).congr ?_).continuousWithinAt
      filter_upwards [hP'c.isOpen_compl.mem_nhds hXP] with Y hY
      exact (hθoff Y hY).symm
  · -- the pairing
    intro f' hf'
    have hindP : IsLocallyConstant (P'.indicator fun _ => (1 : ℂ)) :=
      (LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ))
        ⟨hP'c, hP'o⟩).isLocallyConstant
    set f'' : ↥d.luoOf.soV → ℂ := fun X => P'.indicator (fun _ => (1 : ℂ)) X * f' X
      with hf''def
    have hf''t : IsTestFn f'' := ⟨hindP.mul hf'.1, hf'.2.mul_left⟩
    have hf''0 : ∀ X, X ∉ P' → f'' X = 0 := fun X hX => by
      simp only [hf''def, Set.indicator_of_notMem hX, zero_mul]
    have hL : ∀ ρ : ↥d.luoOf.soV → ℂ, (∀ X, X ∉ P' → ρ X = 0) →
        (fun X => ρ X * f' X) = fun X => ρ X * f'' X := by
      intro ρ hρ
      funext X
      by_cases hX : X ∈ P'
      · simp only [hf''def, Set.indicator_of_mem hX, one_mul]
      · simp only [hρ X hX, zero_mul]
    -- the chart test function
    set g'' : ↥P' → ℂ := fun X => f'' X with hg''def
    have hg''l : IsLocallyConstant g'' := hf''t.1.comp_continuous continuous_subtypeVal
    have hg''c : HasCompactSupport g'' :=
      hf''t.2.comp_isClosedEmbedding hP'c.isClosedEmbedding_subtypeVal
    haveI : BorelSpace ↥P' := Subtype.borelSpace _
    have hTF := d.exists_testFn_integral_mul_eq_of_chart (P := ↥P') χ κ hopen ν₀
      (Measure.haar : Measure ↥d.AG) c hc0 hctop
    obtain ⟨F', hF', r, hr, hint⟩ := hTF hmeas' g'' hg''l hg''c
    have hsub : ∀ (ρ : ↥d.luoOf.soV → ℂ) (τ : ↥P' → ℂ), (∀ X : ↥P', τ X = ρ X) →
        ∫ X : ↥P', τ X * g'' X ∂ν₀ = ∫ X, ρ X * f'' X ∂μS := by
      intro ρ τ hτ
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P')
        (fun X hX => by rw [hf''0 X hX, mul_zero]), ← integral_subtype_comap hP'm]
      exact integral_congr_ae (Eventually.of_forall fun X => by simp only [hτ, hg''def])
    -- the `θ_f` side
    have hθ := (thetaF_spec d χ hf).1.2.2 F' hF'
    rw [hint _ (thetaF_mul_AG_of_isChiEquivariant χ hf.2.1),
      hsub (fun X => d.liftLie ω (thetaF d f) (σ X)) _ (fun X => (hθP X).symm)] at hθ
    -- the orbital pairing side
    set φ : ↥d.luoOf.soV → ℂ := fun Z => d.liftLie ω f (σ Z) with hφdef
    have hconj : ∀ y : ↥d.G,
        ∫ g, f (y⁻¹ * g * y) * F' g ∂Measure.haar =
          r * ∫ X, d.luoOf.extV φ
            ((((d.toSOV y)⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) * (X : d.luoOf.EndV) *
              (((d.toSOV y : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) * f' X ∂μS := by
      intro y
      have heq : IsChiEquivariant d χ fun g => f (y⁻¹ * g * y) := by
        intro a g
        have hcent := Subgroup.mem_center_iff.mp (d.AG_le_center a.property)
        have e1 : y⁻¹ * ((a : ↥d.G) * g) * y = (a : ↥d.G) * (y⁻¹ * g * y) := by
          simp only [mul_assoc]
          rw [← mul_assoc y⁻¹ (a : ↥d.G), hcent y⁻¹, mul_assoc]
        simp only
        rw [e1, hf.2.1 a]
      rw [hint _ heq]
      congr 1
      have hext : ∀ X : ↥d.luoOf.soV, d.luoOf.extV φ
          ((((d.toSOV y)⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) * (X : d.luoOf.EndV) *
            (((d.toSOV y : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) =
          d.liftLie ω f (d.adLie0 y⁻¹ (σ X)) := fun X => d.extV_liftLie_conj hW ω f y X
      rw [hL _ fun X hX => by
        rw [hext X]
        refine d.liftLie_of_notMem f fun hm => hX ?_
        have := hinv y _ hm
        show σ X ∈ ω
        convert this using 1
        apply Subtype.ext
        simp [mul_assoc]]
      refine hsub _ _ fun X => ?_
      rw [hext]
      have hX : d.adLie0 y⁻¹ (σ X) ∈ ω := hinv y⁻¹ _ X.2
      refine (d.liftLie_eq f hX ?_).symm
      rw [coe_adLie0, expA_conj_G, ← he ⟨σ X, X.2⟩]
      simp [mul_assoc, hκdef]
    obtain ⟨e', he'⟩ := d.exists_continuousMulEquiv_toSOV hW
    have hpair : orbitalPairing d f F' = r * ∫ g : ↥d.luoOf.SOV, (∫ X : ↥d.luoOf.soV,
        d.luoOf.extV φ ((((g⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) *
          (X : d.luoOf.EndV) * (((g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) * f' X
          ∂μS) ∂μG := by
      have hme : MeasurableEmbedding ⇑e' := e'.toHomeomorph.measurableEmbedding
      rw [hμG, ← he', hme.integral_map, orbitalPairing,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hconj (Quotient.out x)]
      simp only [he']
    rw [hpair] at hθ
    rw [hL _ hθoff]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) hθ

end GGPData

end GSpinGGP
