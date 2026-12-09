/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.WaldspurgerLie
import GSpinGGP.TraceFormula.LieQCScale
import GSpinGGP.TraceFormula.SOLieConvergent
import GSpinGGP.TraceFormula.SOLieThetaW

/-!
# Existence of `θ_f` on `so(W) ⊕ so(V)`

Assembles the representing quasi-character `θ_f` for strongly cuspidal functions on
`𝔤(F) = so(W)(F) ⊕ so(V)(F)` from the single-factor results on `so(W)` and `so(V)`:

* `LuoDatum.exists_haar_prod_eq`: every Haar measure on `Ḡ(F) = SO(W)(F) × SO(V)(F)` is the
  push-forward of a product of Haar measures along `L.gbarProdEquiv`.
* `LuoDatum.exists_isThetaF_lie_SO`: for `W` and `V` not hyperbolic planes and `f ∈ S_scusp(𝔤(F))`,
  there exists a quasi-character `θ` on `𝔤(F)` that is locally integrable, continuous on
  `𝔤_reg(F)`, and represents the orbital pairing `L.orbitalPairing ψ μG f`. Derived from
  Waldspurger 2010 §6.1 Lemme (`waldspurger2010_lemme_6_1_exists_thetaF`) on `so(V)` and
  `LuoDatum.exists_isThetaFW1_soW` on `so(W)` via the tensor decomposition
  `LuoDatum.exists_sum_isVeryCuspidal_of_isScusp` and orbital-integrand integrability
  `LuoDatum.integrable_orbitalIntegrand_of_isScusp`.
-/

noncomputable section

open MeasureTheory Topology Filter Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-- Any Haar measure `μG` on `Ḡ = SO(W) × SO(V)` is the push-forward of a product of Haar measures
`μW` on `SO(W)` and `μV` on `SO(V)` along `L.gbarProdEquiv`. -/
theorem exists_haar_prod_eq (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure] :
    ∃ (μW : Measure ↥L.SOW) (μV : Measure ↥L.SOV),
      μW.IsHaarMeasure ∧ μV.IsHaarMeasure ∧
      μG = (μW.prod μV).map (L.gbarProdEquiv : ↥L.SOW × ↥L.SOV → ↥L.Gbar) := by
  haveI : SecondCountableTopology ↥L.SOW := subgroup_secondCountableTopology F L.EndW L.SOW
  haveI : SecondCountableTopology ↥L.SOV := subgroup_secondCountableTopology F L.EndV L.SOV
  haveI : SecondCountableTopology ↥L.Gbar := subgroup_secondCountableTopology F L.Amb L.Gbar
  set μW : Measure ↥L.SOW := Measure.haar
  set μV₀ : Measure ↥L.SOV := Measure.haar
  haveI : ((μW.prod μV₀).map (L.gbarProdEquiv : ↥L.SOW × ↥L.SOV → ↥L.Gbar)).IsHaarMeasure :=
    L.gbarProdEquiv.toMulEquiv.isHaarMeasure_map (μW.prod μV₀)
      L.gbarProdEquiv.continuous L.gbarProdEquiv.symm.continuous
  set c : NNReal :=
    Measure.haarScalarFactor μG ((μW.prod μV₀).map (L.gbarProdEquiv : ↥L.SOW × ↥L.SOV → ↥L.Gbar))
  have hcpos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hc0 : (c : ENNReal) ≠ 0 := by exact_mod_cast hcpos.ne'
  set μV : Measure ↥L.SOV := (c : ENNReal) • μV₀
  haveI : μV.IsHaarMeasure := Measure.IsHaarMeasure.smul μV₀ hc0 ENNReal.coe_ne_top
  refine ⟨μW, μV, inferInstance, inferInstance, ?_⟩
  rw [Measure.prod_smul_right, Measure.map_smul]
  · exact Measure.isMulLeftInvariant_eq_smul _ _
  · exact L.gbarProdEquiv.continuous.measurable.aemeasurable

private theorem extFn_pureTensorLie_pair (fW : ↥L.soW → ℂ) (fV : ↥L.soV → ℂ)
    (A : L.EndW) (B : L.EndV) :
    L.extFn (L.pureTensorLie fW fV) (L.pair A B) = L.extW fW A * L.extV fV B := by
  unfold extFn extW extV
  by_cases hA : A ∈ L.soW
  · by_cases hB : B ∈ L.soV
    · have hAB : L.pair A B ∈ L.lie := ⟨hA, hB⟩
      rw [dite_eq_left_of_eq_true (eq_true hAB), dite_eq_left_of_eq_true (eq_true hA),
        dite_eq_left_of_eq_true (eq_true hB)]
      rfl
    · have hAB : L.pair A B ∉ L.lie := fun h => hB h.2
      rw [dite_eq_right_of_eq_false (eq_false hAB), dite_eq_right_of_eq_false (eq_false hB),
        mul_zero]
  · have hAB : L.pair A B ∉ L.lie := fun h => hA h.1
    rw [dite_eq_right_of_eq_false (eq_false hAB), dite_eq_right_of_eq_false (eq_false hA),
      zero_mul]

private theorem locallyIntegrable_pureTensorLie (ψ : NontrivialAddChar F)
    {θW : ↥L.soW → ℂ} {θV : ↥L.soV → ℂ}
    (hW : LocallyIntegrable θW (selfDualHaar L.soW L.bW ψ))
    (hV : LocallyIntegrable θV (selfDualHaar L.soV L.bV ψ)) :
    LocallyIntegrable (L.pureTensorLie θW θV) (L.measLie ψ) := by
  haveI := isTopologicalAddGroup_lieSubalgebra L.soW
  haveI := isModuleTopology_lieSubalgebra (F := F) L.soW
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soW
  haveI := isTopologicalAddGroup_lieSubalgebra L.soV
  haveI := isModuleTopology_lieSubalgebra (F := F) L.soV
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soV
  haveI : (selfDualHaar L.soW L.bW ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate L.soW L.restrictForm_bW_nondegenerate ψ).1
  haveI : (selfDualHaar L.soV L.bV ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate L.soV L.restrictForm_bV_nondegenerate ψ).1
  rw [L.measLie_eq_map_prod ψ]
  intro Z
  set p := L.soProdEquiv.symm Z
  obtain ⟨U, hU, hintU⟩ := hW p.1
  obtain ⟨V, hV', hintV⟩ := hV p.2
  set U₀ := interior U
  set V₀ := interior V
  have hU₀o : IsOpen U₀ := isOpen_interior
  have hV₀o : IsOpen V₀ := isOpen_interior
  have hintU₀ : IntegrableOn θW U₀ (selfDualHaar L.soW L.bW ψ) := hintU.mono_set interior_subset
  have hintV₀ : IntegrableOn θV V₀ (selfDualHaar L.soV L.bV ψ) := hintV.mono_set interior_subset
  have hprod : IntegrableOn (fun q : ↥L.soW × ↥L.soV => θW q.1 * θV q.2) (U₀ ×ˢ V₀)
      ((selfDualHaar L.soW L.bW ψ).prod (selfDualHaar L.soV L.bV ψ)) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hintU₀.mul_prod hintV₀
  have himg_open : IsOpen ((L.soProdEquiv : ↥L.soW × ↥L.soV → ↥L.lie) '' (U₀ ×ˢ V₀)) :=
    L.soProdEquiv.toHomeomorph.isOpenMap _ (hU₀o.prod hV₀o)
  have himg : (L.soProdEquiv : ↥L.soW × ↥L.soV → ↥L.lie) '' (U₀ ×ˢ V₀) ∈ 𝓝 Z :=
    himg_open.mem_nhds ⟨p, ⟨mem_interior_iff_mem_nhds.mpr hU, mem_interior_iff_mem_nhds.mpr hV'⟩,
      L.soProdEquiv.apply_symm_apply Z⟩
  refine ⟨(L.soProdEquiv : ↥L.soW × ↥L.soV → ↥L.lie) '' (U₀ ×ˢ V₀), himg, ?_⟩
  have hme : MeasurableEmbedding (L.soProdEquiv : ↥L.soW × ↥L.soV → ↥L.lie) :=
    L.soProdEquiv.toHomeomorph.measurableEmbedding
  rw [IntegrableOn, Measure.restrict_map hme.measurable himg_open.measurableSet,
    L.soProdEquiv.injective.preimage_image, hme.integrable_map_iff]
  simpa [IntegrableOn, Function.comp_def, L.pureTensorLie_soProdEquiv] using hprod

private theorem continuousOn_regularSet_pureTensorLie {θW : ↥L.soW → ℂ} {θV : ↥L.soV → ℂ}
    (hW : ContinuousOn θW {X : ↥L.soW | IsRegularSS L.soW (X : L.EndW)})
    (hV : ContinuousOn θV {Y : ↥L.soV | IsRegularSS L.soV (Y : L.EndV)}) :
    ContinuousOn (L.pureTensorLie θW θV) {Z : ↥L.lie | IsRegularSS L.lie (Z : L.Amb)} := by
  have h1 : ContinuousOn (fun Z : ↥L.lie => θW (L.soProdEquiv.symm Z).1)
      {Z : ↥L.lie | IsRegularSS L.lie (Z : L.Amb)} :=
    hW.comp (continuous_fst.comp L.soProdEquiv.symm.continuous).continuousOn
      fun Z hZ => (L.isRegularSS_comp_of_mem_regularSetLie ⟨Z.property, hZ⟩).1.2
  have h2 : ContinuousOn (fun Z : ↥L.lie => θV (L.soProdEquiv.symm Z).2)
      {Z : ↥L.lie | IsRegularSS L.lie (Z : L.Amb)} :=
    hV.comp (continuous_snd.comp L.soProdEquiv.symm.continuous).continuousOn
      fun Z hZ => (L.isRegularSS_comp_of_mem_regularSetLie ⟨Z.property, hZ⟩).2.2
  exact h1.mul h2

/-- Orbital pairing on pure tensors `f_W ⊗ f_V` and `f'_W ⊗ f'_V` factors as the product of the
orbital pairings on `so(W)` and `so(V)`. -/
private theorem orbitalPairing_pureTensorLie_pureTensorLie (ψ : NontrivialAddChar F)
    {μG : Measure ↥L.Gbar} {μW : Measure ↥L.SOW} {μV : Measure ↥L.SOV}
    [μW.IsHaarMeasure] [μV.IsHaarMeasure]
    (hμG : μG = (μW.prod μV).map (L.gbarProdEquiv : ↥L.SOW × ↥L.SOV → ↥L.Gbar))
    {fW θW f'W : ↥L.soW → ℂ} {fV θV f'V : ↥L.soV → ℂ}
    (hθW : L.IsThetaFW1W ψ μW fW θW) (hθV : L.IsThetaFW1 ψ μV fV θV)
    (hf'W : IsTestFn f'W) (hf'V : IsTestFn f'V) :
    ∫ Z, L.pureTensorLie θW θV Z * L.pureTensorLie f'W f'V Z ∂L.measLie ψ =
      L.orbitalPairing ψ μG (L.pureTensorLie fW fV) (L.pureTensorLie f'W f'V) := by
  haveI : SecondCountableTopology ↥L.SOW := subgroup_secondCountableTopology F L.EndW L.SOW
  haveI : SecondCountableTopology ↥L.SOV := subgroup_secondCountableTopology F L.EndV L.SOV
  haveI := isTopologicalAddGroup_lieSubalgebra L.soW
  haveI := isModuleTopology_lieSubalgebra (F := F) L.soW
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soW
  haveI := isTopologicalAddGroup_lieSubalgebra L.soV
  haveI := isModuleTopology_lieSubalgebra (F := F) L.soV
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soV
  haveI : (selfDualHaar L.soW L.bW ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate L.soW L.restrictForm_bW_nondegenerate ψ).1
  haveI : (selfDualHaar L.soV L.bV ψ).IsAddHaarMeasure :=
    (isSelfDual_selfDualHaar_of_nondegenerate L.soV L.restrictForm_bV_nondegenerate ψ).1
  have hmeL : MeasurableEmbedding (L.soProdEquiv : ↥L.soW × ↥L.soV → ↥L.lie) :=
    L.soProdEquiv.toHomeomorph.measurableEmbedding
  have hmeG : MeasurableEmbedding (L.gbarProdEquiv : ↥L.SOW × ↥L.SOV → ↥L.Gbar) :=
    L.gbarProdEquiv.toHomeomorph.measurableEmbedding
  have hlhs : (∫ Z, L.pureTensorLie θW θV Z * L.pureTensorLie f'W f'V Z ∂L.measLie ψ) =
      (∫ X, θW X * f'W X ∂selfDualHaar L.soW L.bW ψ) *
        (∫ Y, θV Y * f'V Y ∂selfDualHaar L.soV L.bV ψ) := by
    rw [L.measLie_eq_map_prod ψ, hmeL.integral_map]
    have hfun : (fun p : ↥L.soW × ↥L.soV =>
        L.pureTensorLie θW θV (L.soProdEquiv p) * L.pureTensorLie f'W f'V (L.soProdEquiv p)) =
        fun p : ↥L.soW × ↥L.soV => (θW p.1 * f'W p.1) * (θV p.2 * f'V p.2) := by
      funext p; simp only [pureTensorLie_soProdEquiv]; ring
    rw [hfun]
    exact integral_prod_mul (f := fun X => θW X * f'W X) (g := fun Y => θV Y * f'V Y)
  have hrhs : L.orbitalPairing ψ μG (L.pureTensorLie fW fV) (L.pureTensorLie f'W f'V) =
      (∫ h : ↥L.SOW, (∫ X : ↥L.soW, L.extW fW ((((h⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) *
          (X : L.EndW) * (((h : ↥L.SOW) : L.EndWˣ) : L.EndW)) * f'W X
          ∂selfDualHaar L.soW L.bW ψ) ∂μW) *
      (∫ g : ↥L.SOV, (∫ Y : ↥L.soV, L.extV fV ((((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) *
          (Y : L.EndV) * (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) * f'V Y
          ∂selfDualHaar L.soV L.bV ψ) ∂μV) := by
    unfold orbitalPairing
    rw [hμG, hmeG.integral_map, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [L.measLie_eq_map_prod ψ, hmeL.integral_map, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have hconj : L.conjInv (L.gbarProdEquiv p) (L.soProdEquiv q : L.Amb) =
        L.pair ((((p.1⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) * (q.1 : L.EndW) *
            (((p.1 : ↥L.SOW) : L.EndWˣ) : L.EndW))
          ((((p.2⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * (q.2 : L.EndV) *
            (((p.2 : ↥L.SOV) : L.EndVˣ) : L.EndV)) := by
      unfold conjInv
      rw [← map_inv L.gbarProdEquiv p]
      rfl
    dsimp only
    rw [hconj, L.extFn_pureTensorLie_pair, pureTensorLie_soProdEquiv]
    ring
  rw [hlhs, hrhs, hθW.2.2.2 f'W hf'W, hθV.2.2.2 f'V hf'V]

private theorem isTestFn_extFn_conjInv_mul (x : ↥L.Gbar) {f f' : ↥L.lie → ℂ}
    (hf : IsTestFn f) (hf' : IsTestFn f') :
    IsTestFn (fun Z : ↥L.lie => L.extFn f (L.conjInv x Z) * f' Z) := by
  haveI := t2Space_of_moduleTopology F L.Amb
  haveI := isTopologicalRing_of_moduleTopology F L.Amb
  have hmem : ∀ Z : ↥L.lie, L.conjInv x (Z : L.Amb) ∈ L.lie := fun Z => by
    have h := L.conj_mem_lie_of_mem_Gbar (x⁻¹ : ↥L.Gbar) (x⁻¹).property Z Z.property
    unfold conjInv
    simpa [Subgroup.coe_inv] using h
  have hcont : Continuous (fun Z : ↥L.lie => (⟨L.conjInv x Z, hmem Z⟩ : ↥L.lie)) := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul continuous_subtypeVal).mul continuous_const
  have hfun : (fun Z : ↥L.lie => L.extFn f (L.conjInv x Z) * f' Z) =
      fun Z : ↥L.lie => f ⟨L.conjInv x Z, hmem Z⟩ * f' Z := by
    funext Z
    unfold extFn
    rw [dite_eq_left_of_eq_true (eq_true (hmem Z))]
  refine ⟨?_, hf'.2.mul_left⟩
  rw [hfun]
  exact (hf.1.comp_continuous hcont).mul hf'.1

/-- `0` is a quasi-character on `𝔤(F)`. -/
theorem isLieQuasiCharacter_zero (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ 0 := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun X _ => ⟨0, by simp, Set.univ, Filter.univ_mem, ?_⟩⟩
  intro Y _ _ _ Z _
  simp

/-- A finite sum of quasi-characters on `𝔤(F)` is a quasi-character. -/
theorem isLieQuasiCharacter_finsetSum {ι : Type*} (ψ : NontrivialAddChar F)
    (s : Finset ι) {θ : ι → ↥L.lie → ℂ}
    (hθ : ∀ i ∈ s, IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (θ i)) :
    IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.isLieQuasiCharacter_zero ψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hθ a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hθ i (Finset.mem_insert_of_mem hi))

/-- `extFn` is additive over finite sums. -/
theorem extFn_finsetSum {ι : Type*} (t : Finset ι) (f : ι → ↥L.lie → ℂ) (Y : L.Amb) :
    L.extFn (∑ i ∈ t, f i) Y = ∑ i ∈ t, L.extFn (f i) Y := by
  unfold extFn
  by_cases hY : Y ∈ L.lie
  · simp only [dite_eq_left_of_eq_true (eq_true hY), Finset.sum_apply]
  · simp only [dite_eq_right_of_eq_false (eq_false hY), Finset.sum_const_zero]

/-- **`θ_f` on `so(W) ⊕ so(V)`, with its tensor decomposition**: for `W` and `V` not hyperbolic
planes and `f ∈ S_scusp(𝔤(F))`, there are Haar measures `μW`, `μV` with
`μG = (μW × μV) ∘ gbarProdEquiv⁻¹`, very cuspidal `f_{W,i}`, `f_{V,i}` with
`f = Σ_i f_{W,i} ⊗ f_{V,i}` (`exists_sum_isVeryCuspidal_of_isScusp`), and `θ_{W,i} = θ_{f_{W,i}}`,
`θ_{V,i} = θ_{f_{V,i}}` (`exists_isThetaFW1_soW`, `waldspurger2010_lemme_6_1_exists_thetaF`),
such that `θ = Σ_i θ_{W,i} ⊗ θ_{V,i}` is a quasi-character on `𝔤(F)`, locally integrable,
continuous on `𝔤_reg(F)`, and represents the orbital pairing `L.orbitalPairing ψ μG f`. -/
theorem exists_tensor_isThetaF_lie_SO (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F) (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure]
    (f : ↥L.lie → ℂ) (hf : L.IsScusp f) :
    ∃ (μW : Measure ↥L.SOW) (μV : Measure ↥L.SOV) (n : ℕ)
      (fW θW : Fin n → ↥L.soW → ℂ) (fV θV : Fin n → ↥L.soV → ℂ),
      μW.IsHaarMeasure ∧ μV.IsHaarMeasure ∧
      μG = (μW.prod μV).map (L.gbarProdEquiv : ↥L.SOW × ↥L.SOV → ↥L.Gbar) ∧
      (∀ i, L.IsVeryCuspidalW (fW i) ∧ L.IsThetaFW1W ψ μW (fW i) (θW i)) ∧
      (∀ i, L.IsVeryCuspidal (fV i) ∧ L.IsThetaFW1 ψ μV (fV i) (θV i)) ∧
      f = ∑ i, L.pureTensorLie (fW i) (fV i) ∧
      (LocallyIntegrable (∑ i, L.pureTensorLie (θW i) (θV i)) (L.measLie ψ) ∧
        ContinuousOn (∑ i, L.pureTensorLie (θW i) (θV i))
          {X : ↥L.lie | IsRegularSS L.lie (X : L.Amb)} ∧
        ∀ f' : ↥L.lie → ℂ, IsTestFn f' →
          ∫ X, (∑ i, L.pureTensorLie (θW i) (θV i)) X * f' X ∂L.measLie ψ =
            L.orbitalPairing ψ μG f f') ∧
      IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (∑ i, L.pureTensorLie (θW i) (θV i)) := by
  haveI := t2Space_of_moduleTopology F L.Amb
  haveI := isTopologicalAddGroup_lieSubalgebra L.lie
  haveI := isModuleTopology_lieSubalgebra (F := F) L.lie
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.lie
  haveI : (L.measLie ψ).IsAddHaarMeasure := L.isAddHaarMeasure_measLie L.isNondeg_QV ψ
  obtain ⟨μW, μV, hμW, hμV, hμG⟩ := L.exists_haar_prod_eq μG
  obtain ⟨n, fW, fV, hfW, hfV, hfab⟩ := L.exists_sum_isVeryCuspidal_of_isScusp hf
  have hθW_ex : ∀ i : Fin n, ∃ τ : ↥L.soW → ℂ, L.IsThetaFW1W ψ μW (fW i) τ :=
    fun i => L.exists_isThetaFW1_soW hW ψ μW hμW (fW i) (hfW i)
  have hθV_ex : ∀ i : Fin n, ∃ τ : ↥L.soV → ℂ, L.IsThetaFW1 ψ μV (fV i) τ :=
    fun i => waldspurger2010_lemme_6_1_exists_thetaF L L.isNondeg_QV hV ψ μV hμV (fV i) (hfV i)
  choose θW hθW using hθW_ex
  choose θV hθV using hθV_ex
  set θi : Fin n → ↥L.lie → ℂ := fun i => L.pureTensorLie (θW i) (θV i)
  set fi : Fin n → ↥L.lie → ℂ := fun i => L.pureTensorLie (fW i) (fV i)
  have hloc_i : ∀ i : Fin n, LocallyIntegrable (θi i) (L.measLie ψ) :=
    fun i => L.locallyIntegrable_pureTensorLie ψ (hθW i).2.1 (hθV i).2.1
  have hcont_i : ∀ i : Fin n, ContinuousOn (θi i) {X : ↥L.lie | IsRegularSS L.lie (X : L.Amb)} :=
    fun i => L.continuousOn_regularSet_pureTensorLie (hθW i).2.2.1 (hθV i).2.2.1
  have hqc_i : ∀ i : Fin n, IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (θi i) :=
    fun i => L.isLieQuasiCharacter_pureTensorLie_of_not_isHypPlane ψ hW hV (hθW i).1 (hθV i).1
  have hscusp_i : ∀ i : Fin n, L.IsScusp (fi i) :=
    fun i => L.isScusp_pureTensorLie (hfW i) (hfV i)
  have hpair_i : ∀ i : Fin n, ∀ f' : ↥L.lie → ℂ, IsTestFn f' →
      ∫ X, θi i X * f' X ∂L.measLie ψ = L.orbitalPairing ψ μG (fi i) f' := by
    intro i f' hf'
    obtain ⟨k, a, b, ha, hb, hf'ab⟩ := L.exists_eq_sum_pureTensorLie hf'
    rw [hf'ab]
    have hL : (∫ X, θi i X * (∑ j : Fin k, L.pureTensorLie (a j) (b j)) X ∂L.measLie ψ) =
        ∑ j : Fin k, ∫ X, θi i X * L.pureTensorLie (a j) (b j) X ∂L.measLie ψ := by
      simp_rw [Finset.sum_apply, Finset.mul_sum]
      exact integral_finsetSum _ fun j _ =>
        (hloc_i i).integrable_smul_right_of_hasCompactSupport
          (L.isTestFn_pureTensorLie (ha j) (hb j)).1.continuous
          (L.isTestFn_pureTensorLie (ha j) (hb j)).2
    have hR : L.orbitalPairing ψ μG (fi i) (∑ j : Fin k, L.pureTensorLie (a j) (b j)) =
        ∑ j : Fin k, L.orbitalPairing ψ μG (fi i) (L.pureTensorLie (a j) (b j)) := by
      unfold orbitalPairing
      have hinner : ∀ x : ↥L.Gbar,
          (∫ X : ↥L.lie, L.extFn (fi i) (L.conjInv x X) *
              (∑ j : Fin k, L.pureTensorLie (a j) (b j)) X ∂L.measLie ψ) =
          ∑ j : Fin k, ∫ X : ↥L.lie, L.extFn (fi i) (L.conjInv x X) *
              L.pureTensorLie (a j) (b j) X ∂L.measLie ψ := fun x => by
        simp_rw [Finset.sum_apply, Finset.mul_sum]
        exact integral_finsetSum _ fun j _ =>
          (L.isTestFn_extFn_conjInv_mul x (hscusp_i i).1
            (L.isTestFn_pureTensorLie (ha j) (hb j))).integrable _
      simp_rw [hinner]
      exact integral_finsetSum _ fun j _ =>
        L.integrable_orbitalIntegrand_of_isScusp hW hV ψ μG (hscusp_i i)
          (L.isTestFn_pureTensorLie (ha j) (hb j))
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j _ =>
      L.orbitalPairing_pureTensorLie_pureTensorLie ψ hμG (hθW i) (hθV i) (ha j) (hb j)
  refine ⟨μW, μV, n, fW, θW, fV, θV, hμW, hμV, hμG, fun i => ⟨hfW i, hθW i⟩,
    fun i => ⟨hfV i, hθV i⟩, hfab, ?_⟩
  show (LocallyIntegrable (∑ i : Fin n, θi i) (L.measLie ψ) ∧
      ContinuousOn (∑ i : Fin n, θi i) {X : ↥L.lie | IsRegularSS L.lie (X : L.Amb)} ∧
      ∀ f' : ↥L.lie → ℂ, IsTestFn f' →
        ∫ X, (∑ i : Fin n, θi i) X * f' X ∂L.measLie ψ = L.orbitalPairing ψ μG f f') ∧
    IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (∑ i : Fin n, θi i)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact locallyIntegrable_finsetSum' _ fun i _ => hloc_i i
  · simpa only [← Finset.sum_apply] using continuousOn_finsetSum Finset.univ fun i _ => hcont_i i
  · intro f' hf'
    have hL : (∫ X, (∑ i : Fin n, θi i) X * f' X ∂L.measLie ψ) =
        ∑ i : Fin n, ∫ X, θi i X * f' X ∂L.measLie ψ := by
      simp_rw [Finset.sum_apply, Finset.sum_mul]
      exact integral_finsetSum _ fun i _ =>
        (hloc_i i).integrable_smul_right_of_hasCompactSupport hf'.1.continuous hf'.2
    have hR : L.orbitalPairing ψ μG f f' = ∑ i : Fin n, L.orbitalPairing ψ μG (fi i) f' := by
      rw [hfab]
      unfold orbitalPairing
      have hinner : ∀ x : ↥L.Gbar,
          (∫ X : ↥L.lie, L.extFn (∑ i : Fin n, fi i) (L.conjInv x X) * f' X ∂L.measLie ψ) =
          ∑ i : Fin n, ∫ X : ↥L.lie, L.extFn (fi i) (L.conjInv x X) * f' X ∂L.measLie ψ := by
        intro x
        have hext : ∀ Y : L.Amb,
            L.extFn (∑ i : Fin n, fi i) Y = ∑ i : Fin n, L.extFn (fi i) Y :=
          L.extFn_finsetSum Finset.univ fi
        simp_rw [hext, Finset.sum_mul]
        exact integral_finsetSum _ fun i _ =>
          (L.isTestFn_extFn_conjInv_mul x (hscusp_i i).1 hf').integrable _
      simp_rw [hinner]
      exact integral_finsetSum _ fun i _ =>
        L.integrable_orbitalIntegrand_of_isScusp hW hV ψ μG (hscusp_i i) hf'
    rw [hL, hR]
    exact Finset.sum_congr rfl fun i _ => hpair_i i f' hf'
  · exact L.isLieQuasiCharacter_finsetSum ψ Finset.univ fun i _ => hqc_i i

/-- **Existence of the representing quasi-character `θ_f` on `so(W) ⊕ so(V)`**: for `W` and `V`
not hyperbolic planes and any strongly cuspidal `f` on `𝔤(F) = so(W)(F) ⊕ so(V)(F)`, there exists
a quasi-character `θ` on `𝔤(F)` that is locally integrable, continuous on `𝔤_reg(F)`, and
represents the orbital pairing `L.orbitalPairing ψ μG f`. -/
theorem exists_isThetaF_lie_SO (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F) (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure]
    (f : ↥L.lie → ℂ) (hf : L.IsScusp f) :
    ∃ θ : ↥L.lie → ℂ,
      (LocallyIntegrable θ (L.measLie ψ) ∧
        ContinuousOn θ {X : ↥L.lie | IsRegularSS L.lie (X : L.Amb)} ∧
        ∀ f' : ↥L.lie → ℂ, IsTestFn f' →
          ∫ X, θ X * f' X ∂L.measLie ψ = L.orbitalPairing ψ μG f f') ∧
      IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ θ := by
  obtain ⟨_, _, _, _, θW, _, θV, -, -, -, -, -, -, h⟩ :=
    L.exists_tensor_isThetaF_lie_SO hW hV ψ μG f hf
  exact ⟨_, h⟩

end LuoDatum

end GSpinGGP
