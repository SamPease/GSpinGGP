/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ExpConjSmall
import GSpinGGP.TraceFormula.ExpCompatH

/-!
# `dX` on `𝔥⁰(F)` and `dh` on `H(F)/A_{G,H}(F)` on conjugates of a small ball

The identity `dX(S) = dh(e^S A_{G,H}(F))` defining `measH0` near `0` (`IsExpCompatH`) holds on every
set `S ⊆ 𝔥⁰(F)` whose elements become small after conjugating by one fixed `g ∈ G(F)`
(`exists_nhds_measH0_eq_haar_image_of_conj_mem`), with a neighbourhood independent of `g`.

Proof: apply the explicit-radius `exp` chart `exists_expA_chart_of_dual` to the same group `H(F)`
embedded by `h ↦ g⁻¹ h g`, with Lie algebra `g⁻¹ 𝔥⁰ g`, and the linear form `p` vanishing on `𝔤⁰`
(so on every `g⁻¹ 𝔥⁰ g`); `e^X ∈ H(F)` and the logarithm direction hold uniformly in `g` on the
conjugates of a fixed neighbourhood of `0` (`exists_nhds_exists_mem_H_eq_expA`,
`exists_nhds_exists_sub_algebraMap_mem_lieH0_of_conj`). Transported to `𝔥⁰` along `X ↦ g X g⁻¹`,
this gives an additive Haar measure `ν_g` on `𝔥⁰(F)` with `ν_g(S) = dh(e^S A_{G,H}(F))` on the
conjugate ball. The conjugate ball contains `0`, so it meets the neighbourhood of `0` where `measH0`
has the same property in an open set of positive finite measure, and `ν_g = measH0`. Only the
left-invariant Haar measure on `H(F)/A_{G,H}(F)` itself enters, so no modulus appears.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`dX(S) = dh(e^S A_{G,H}(F))` on conjugates of a small ball** (BP §1.6; Waldspurger 2010 §3.1,
`exp` "préserve les mesures"): there is a neighbourhood `ω₀` of `0` such that for every `g ∈ G(F)`
and every measurable `S ⊆ 𝔥⁰(F)` with `g⁻¹ X g ∈ ω₀` for all `X ∈ S`, the image
`{e^X A_{G,H}(F) : X ∈ S}` is measurable and `measH0 S` is its Haar measure. -/
theorem exists_nhds_measH0_eq_haar_image_of_conj_mem :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (g : ↥d.G) (S : Set ↥d.lieH0), MeasurableSet S →
      (∀ X ∈ S, ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        ((g : d.ambientˣ) : d.ambient) ∈ ω₀) →
      MeasurableSet {q : d.HmodAGH | ∃ X ∈ S, ∃ h : ↥d.H,
          (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : d.ambient)) ∧
          q = (h : d.HmodAGH)} ∧
      d.measH0 S = (Measure.haar : Measure d.HmodAGH)
        {q | ∃ X ∈ S, ∃ h : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : d.ambient)) ∧ q = (h : d.HmodAGH)} := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := submodule_isTopologicalAddGroup d.lieH0
  haveI := submodule_isModuleTopology (F := F) d.lieH0
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.lieH0
  -- the linear form `p` with `p(t·1) = t` vanishing on `𝔤⁰`
  have hA1 : (1 : d.ambient) ∉ d.lie0 := fun h =>
    one_ne_zero (d.eq_zero_of_algebraMap_mem_lie0 (t := 1) (by rw [map_one]; exact h))
  obtain ⟨f, hf1, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hA1 inferInstance
  set p : d.ambient →ₗ[F] F := (f 1)⁻¹ • f with hpdef
  have hp0 : ∀ X ∈ d.lie0, p X = 0 := by
    intro X hX
    have : f X ∈ d.lie0.map f := Submodule.mem_map_of_mem hX
    rw [hf0, Submodule.mem_bot] at this
    simp [hpdef, this]
  have hpt : ∀ t : F, p (algebraMap F d.ambient t) = t := by
    intro t
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
    simp [hpdef, hf1]
  -- the uniform neighbourhoods and the radius
  obtain ⟨Ue, hUe, hexpH⟩ := d.exists_nhds_exists_mem_H_eq_expA
  obtain ⟨Ul, hUl, hlogH⟩ := d.exists_nhds_exists_sub_algebraMap_mem_lieH0_of_conj
  obtain ⟨r, hr0, -, hchart⟩ := exists_expA_chart_of_dual p hpt (inter_mem hUe hUl)
  obtain ⟨hμ, U, hU, hUS⟩ := d.isExpCompatH_measH0
  refine ⟨{Y | ‖lmulPi F Y‖ ≤ r}, lmulPi_ball_mem_nhds F hr0, fun g S hS hSr => ?_⟩
  -- conjugation by `u = g⁻¹`
  set u : d.ambientˣ := (g : d.ambientˣ)⁻¹ with hudef
  have hu1 : ((u : d.ambientˣ) : d.ambient) = ((g⁻¹ : d.ambientˣ) : d.ambient) := rfl
  have hu2 : ((u⁻¹ : d.ambientˣ) : d.ambient) = ((g : d.ambientˣ) : d.ambient) := by
    rw [hudef, inv_inv]
  let c : d.ambient ≃L[F] d.ambient :=
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (LinearMap.mulRight F ((u⁻¹ : d.ambientˣ) : d.ambient) ∘ₗ LinearMap.mulLeft F (u : d.ambient))
        (LinearMap.mulRight F (u : d.ambient) ∘ₗ LinearMap.mulLeft F ((u⁻¹ : d.ambientˣ) : d.ambient))
        (LinearMap.ext fun a => by simp [mul_assoc]) (LinearMap.ext fun a => by simp [mul_assoc])
      continuous_toFun := IsModuleTopology.continuous_of_linearMap _
      continuous_invFun := IsModuleTopology.continuous_of_linearMap _ }
  have hc : ∀ a, c a = (u : d.ambient) * a * ((u⁻¹ : d.ambientˣ) : d.ambient) := fun a => rfl
  have hcs : ∀ a, c.symm a = ((u⁻¹ : d.ambientˣ) : d.ambient) * a * (u : d.ambient) :=
    fun a => rfl
  set 𝔤g : Submodule F d.ambient := d.lieH0.map (c.toLinearEquiv : d.ambient →ₗ[F] d.ambient)
    with h𝔤g
  haveI := submodule_isTopologicalAddGroup 𝔤g
  haveI := submodule_isModuleTopology (F := F) 𝔤g
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔤g
  letI : MeasurableSpace ↥𝔤g := borel _
  haveI : BorelSpace ↥𝔤g := ⟨rfl⟩
  -- `e : 𝔥⁰ ≃ g⁻¹ 𝔥⁰ g`
  let e : ↥d.lieH0 ≃L[F] ↥𝔤g :=
    { toLinearEquiv := c.toLinearEquiv.submoduleMap d.lieH0
      continuous_toFun := IsModuleTopology.continuous_of_linearMap
        ((c.toLinearEquiv.submoduleMap d.lieH0 : ↥d.lieH0 ≃ₗ[F] ↥𝔤g) : ↥d.lieH0 →ₗ[F] ↥𝔤g)
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        ((c.toLinearEquiv.submoduleMap d.lieH0).symm : ↥𝔤g →ₗ[F] ↥d.lieH0) }
  have he : ∀ X : ↥d.lieH0, ((e X : ↥𝔤g) : d.ambient) = c X := fun X => rfl
  have hes : ∀ X' : ↥𝔤g, ((e.symm X' : ↥d.lieH0) : d.ambient) = c.symm X' := by
    intro X'
    have h := he (e.symm X')
    rw [e.apply_symm_apply] at h
    rw [h, c.symm_apply_apply]
  -- the conjugated embedding of `H(F)`
  let j : ↥d.H →* d.ambientˣ := d.G.subtype.comp d.H.subtype
  have hj : Topology.IsEmbedding fun h : ↥d.H => ((j h : d.ambientˣ) : d.ambient) :=
    (isEmbedding_units_val F).comp
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  let jg : ↥d.H →* d.ambientˣ := (MulAut.conj u).toMonoidHom.comp j
  have hjg : ∀ h, ((jg h : d.ambientˣ) : d.ambient) = c ((j h : d.ambientˣ) : d.ambient) := by
    intro h
    rw [hc]
    rfl
  have hjgE : Topology.IsEmbedding fun h : ↥d.H => ((jg h : d.ambientˣ) : d.ambient) := by
    have : (fun h : ↥d.H => ((jg h : d.ambientˣ) : d.ambient)) =
        c ∘ fun h : ↥d.H => ((j h : d.ambientˣ) : d.ambient) := funext hjg
    rw [this]
    exact c.toHomeomorph.isEmbedding.comp hj
  have hcalg : ∀ t : F, c (algebraMap F d.ambient t) = algebraMap F d.ambient t := by
    intro t
    rw [hc, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  have hZ : ∀ h : ↥d.H, h ∈ d.AGHinH ↔
      ((jg h : d.ambientˣ) : d.ambient) ∈ Set.range (algebraMap F d.ambient) := by
    intro h
    rw [Subgroup.mem_subgroupOf, hjg]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨(a : F), ?_⟩
      rw [← hcalg, ← GGPData.coe_diag_scalarGSpin a]
      exact congrArg (fun g : ↥d.G => c ((g : d.ambientˣ) : d.ambient)) ha
    · rintro ⟨t, ht⟩
      have ht' : ((j h : d.ambientˣ) : d.ambient) = algebraMap F d.ambient t := by
        apply c.injective; rw [hcalg]; exact ht.symm
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [map_zero] at ht'
        exact Units.ne_zero _ ht'
      refine ⟨Units.mk0 t ht0, Subtype.ext (Units.ext ?_)⟩
      change (((d.diag (scalarGSpin d.QW (Units.mk0 t ht0)) : ↥d.G) : d.ambientˣ) :
        d.ambient) = _
      rw [GGPData.coe_diag_scalarGSpin]
      exact ht'.symm
  have hscal : ∀ t : F, t ≠ 0 → ∃ h : ↥d.H,
      ((jg h : d.ambientˣ) : d.ambient) = algebraMap F d.ambient t := by
    intro t ht
    refine ⟨⟨d.diag (scalarGSpin d.QW (Units.mk0 t ht)), d.AGH_le_H ⟨_, rfl⟩⟩, ?_⟩
    rw [hjg, ← hcalg t]
    congr 1
  -- `p` vanishes on `g⁻¹ 𝔥⁰ g ⊆ 𝔤⁰`
  have hp𝔤 : ∀ X ∈ 𝔤g, p X = 0 := by
    rintro _ ⟨X, hX, rfl⟩
    apply hp0
    have := d.conj_mem_lie0 (g⁻¹) (d.lieH0_le_lie0 hX)
    convert this using 1
    change c X = _
    rw [hc]
    simp [hudef]
  -- `exp` and `log` on `g⁻¹ 𝔥⁰ g` near `0`
  have hexp : ∀ X ∈ Ue ∩ Ul, X ∈ 𝔤g → ∃ h : ↥d.H, ((jg h : d.ambientˣ) : d.ambient) = expA F X := by
    rintro _ ⟨hXe, -⟩ ⟨X₁, hX₁, rfl⟩
    have hX₁' : X₁ = ((g : d.ambientˣ) : d.ambient) * (c X₁) *
        ((g⁻¹ : d.ambientˣ) : d.ambient) := by
      rw [hc, hu1, hu2]; simp [mul_assoc]
    obtain ⟨h, hh⟩ := hexpH X₁ hX₁ g (c X₁) hXe hX₁'
    refine ⟨h, ?_⟩
    rw [hjg]
    show c (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (c X₁)
    rw [hh, hc, hc]
    exact (expA_units_conj F u X₁).symm
  have hlog : ∀ W ∈ Ue ∩ Ul, ∀ h : ↥d.H, ((jg h : d.ambientˣ) : d.ambient) = expA F W →
      ∃ t : F, W - algebraMap F d.ambient t ∈ 𝔤g := by
    rintro W ⟨-, hWl⟩ h hh
    have hW1 : ((g : d.ambientˣ) : d.ambient) * W * ((g⁻¹ : d.ambientˣ) : d.ambient) = c.symm W := by
      rw [hcs, hu1, hu2]
    have hh' : (((h : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F (((g : d.ambientˣ) : d.ambient) * W * ((g⁻¹ : d.ambientˣ) : d.ambient)) := by
      rw [hW1]
      have e1 : (((h : ↥d.G) : d.ambientˣ) : d.ambient) = c.symm (expA F W) := by
        rw [← hh, hjg, c.symm_apply_apply]; rfl
      rw [e1, hcs, hcs]
      have := expA_units_conj F u⁻¹ W
      rw [inv_inv] at this
      exact this.symm
    obtain ⟨t, ht⟩ := hlogH g W hWl h hh'
    refine ⟨t, ⟨_, ht, ?_⟩⟩
    change c _ = _
    rw [map_sub, hcalg, hW1, c.apply_symm_apply]
  have hexpc : ∀ a, expA F (c a) = c (expA F a) := by
    intro a; rw [hc, hc]; exact expA_units_conj F u a
  have hexpcs : ∀ a, expA F (c.symm a) = c.symm (expA F a) := by
    intro a
    conv_rhs => rw [← c.apply_symm_apply a, hexpc, c.symm_apply_apply]
  -- the chart for `h ↦ g⁻¹ h g`
  obtain ⟨μ', hμ', Φ, -, -, hΦX, -, hΦS⟩ := hchart jg hjgE d.AGHinH hZ hscal 𝔤g hp𝔤 hexp hlog
    (Measure.haar : Measure d.HmodAGH)
  set img : Set ↥d.lieH0 → Set d.HmodAGH := fun S => {q | ∃ X ∈ S, ∃ h : ↥d.H,
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : d.ambient)) ∧ q = (h : d.HmodAGH)}
    with himgdef
  have hsubT : ∀ T : Set ↥d.lieH0, (∀ X ∈ T, ‖lmulPi F (c (X : d.ambient))‖ ≤ r) →
      e.symm ⁻¹' T ⊆ (scalarBall 𝔤g hr0.le : Set ↥𝔤g) := by
    intro T hT X' hX'
    refine ⟨0, ?_⟩
    have := hT _ hX'
    rw [map_zero, add_zero]
    rwa [← he, e.apply_symm_apply] at this
  have himg : ∀ T : Set ↥d.lieH0, (∀ X ∈ T, ‖lmulPi F (c (X : d.ambient))‖ ≤ r) →
      Φ '' (e.symm ⁻¹' T) = img T := by
    intro T hT
    rw [← setOf_expA_eq_image jg hjgE.injective d.AGHinH (fun X hX => (hΦX X hX).2) (hsubT T hT)]
    ext q
    constructor
    · rintro ⟨X', hX', h, hh, rfl⟩
      refine ⟨e.symm X', hX', h, ?_, rfl⟩
      rw [hes, hexpcs, ← hh, hjg, c.symm_apply_apply]
      rfl
    · rintro ⟨X, hX, h, hh, rfl⟩
      refine ⟨e X, by simpa using hX, h, ?_, rfl⟩
      rw [hjg, he]
      show c (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (c X)
      rw [hh, hc, hc]
      exact (expA_units_conj F u X).symm
  -- the transported measure `ν` on `𝔥⁰`
  set ν : Measure ↥d.lieH0 := μ'.map e.symm with hνdef
  haveI : ν.IsAddHaarMeasure := by rw [hνdef]; infer_instance
  have hνT : ∀ T : Set ↥d.lieH0, MeasurableSet T →
      (∀ X ∈ T, ‖lmulPi F (c (X : d.ambient))‖ ≤ r) →
      MeasurableSet (img T) ∧ ν T = (Measure.haar : Measure d.HmodAGH) (img T) := by
    intro T hT hTr
    have hm : MeasurableSet (e.symm ⁻¹' T) := e.symm.continuous.measurable hT
    obtain ⟨h1, h2⟩ := hΦS _ (hsubT T hTr) hm
    rw [himg T hTr] at h1 h2
    refine ⟨h1, ?_⟩
    rw [hνdef, Measure.map_apply e.symm.continuous.measurable hT, h2]
  -- `ν = measH0`, compared on a neighbourhood of `0`
  haveI := hμ
  have hκ := Measure.isAddLeftInvariant_eq_smul ν d.measH0
  have hB : (fun X : ↥d.lieH0 => c (X : d.ambient)) ⁻¹' {Y | ‖lmulPi F Y‖ ≤ r} ∈
      𝓝 (0 : ↥d.lieH0) :=
    (c.continuous.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds
      (by simpa using lmulPi_ball_mem_nhds F (A := d.ambient) hr0)
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : ↥d.lieH0)
  set V := interior (U ∩ (fun X : ↥d.lieH0 => c (X : d.ambient)) ⁻¹' {Y | ‖lmulPi F Y‖ ≤ r} ∩ K)
    with hVdef
  have hV0 : (0 : ↥d.lieH0) ∈ V := mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem hU hB) hK0)
  have hVo : IsOpen V := isOpen_interior
  have hVpos : d.measH0 V ≠ 0 := (hVo.measure_pos _ ⟨0, hV0⟩).ne'
  have hVfin : d.measH0 V ≠ ⊤ :=
    ((measure_mono (interior_subset.trans Set.inter_subset_right)).trans_lt hK.measure_lt_top).ne
  have hVeq : ν V = d.measH0 V := by
    rw [(hνT V hVo.measurableSet fun X hX => (interior_subset hX).1.2).2,
      hUS V hVo.measurableSet fun X hX => (interior_subset hX).1.1]
  have hfac : Measure.addHaarScalarFactor ν d.measH0 = 1 := by
    have h := hVeq
    rw [hκ, smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    have h' : ((Measure.addHaarScalarFactor ν d.measH0 : ENNReal)) * d.measH0 V = 1 * d.measH0 V := by
      rw [one_mul]; exact h
    exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj hVpos hVfin).mp h')
  have hνeq : ν = d.measH0 := by rw [hκ, hfac, one_smul]
  have hcX : ∀ a, c a = ((g⁻¹ : d.ambientˣ) : d.ambient) * a * ((g : d.ambientˣ) : d.ambient) := by
    intro a; rw [hc, hu1, hu2]
  obtain ⟨h1, h2⟩ := hνT S hS (fun X hX => by rw [hcX]; exact hSr X hX)
  exact ⟨h1, hνeq ▸ h2⟩

/-- **`dX(S) = dh(e^S A_{G,H}(F))` on conjugates of small elements, with measurability of the
image**: the content of `measH0_eq_haar_image_of_conj_small`, together with the measurability of
`{e^X A_{G,H}(F) : X ∈ S}` (a countable union of the measurable images of
`exists_nhds_measH0_eq_haar_image_of_conj_mem`). -/
theorem measurableSet_image_and_measH0_eq_haar_image_of_conj_small :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ S : Set ↥d.lieH0, MeasurableSet S →
      (∀ X ∈ S, ∃ g : ↥d.G, ∃ Y ∈ ω₀,
        (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      MeasurableSet {q : d.HmodAGH | ∃ X ∈ S, ∃ h : ↥d.H,
          (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : d.ambient)) ∧
          q = (h : d.HmodAGH)} ∧
      d.measH0 S = (Measure.haar : Measure d.HmodAGH)
        {q | ∃ X ∈ S, ∃ h : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : d.ambient)) ∧ q = (h : d.HmodAGH)} := by
  classical
  obtain ⟨ω₁, hω₁, hmeas⟩ := d.exists_nhds_measH0_eq_haar_image_of_conj_mem
  obtain ⟨ω₂, hω₂, hinj⟩ := d.exists_nhds_eq_of_expA_eq_mul_AGH
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.lieH0
  refine ⟨interior (ω₁ ∩ ω₂), interior_mem_nhds.mpr (inter_mem hω₁ hω₂), fun S hS hSc => ?_⟩
  set ω := interior (ω₁ ∩ ω₂) with hωdef
  set img : Set ↥d.lieH0 → Set d.HmodAGH := fun S => {q | ∃ X ∈ S, ∃ h : ↥d.H,
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : d.ambient)) ∧ q = (h : d.HmodAGH)}
    with himgdef
  change MeasurableSet (img S) ∧ d.measH0 S = (Measure.haar : Measure d.HmodAGH) (img S)
  -- the open pieces `O g = {X : g⁻¹ X g ∈ ω}`
  let O : ↥d.G → Set ↥d.lieH0 := fun g => {X | ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
    ((g : d.ambientˣ) : d.ambient) ∈ ω}
  have hO : ∀ g, IsOpen (O g) := fun g =>
    isOpen_interior.preimage
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  have hSO : S ⊆ ⋃ g, O g := by
    intro X hX
    obtain ⟨g, Y, hY, hXY⟩ := hSc X hX
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    show ((g⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) * ((g : d.ambientˣ) : d.ambient) ∈ ω
    rw [hXY]
    simpa [mul_assoc] using hY
  rcases S.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
  · have : img ∅ = ∅ := by
      ext q; simp [himgdef]
    rw [this, measure_empty, measure_empty]
    exact ⟨MeasurableSet.empty, rfl⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hTne : T.Nonempty := by
    have := hSO hX₀
    rw [← hTU] at this
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp this
    exact ⟨g, (Set.mem_iUnion.mp hg).1⟩
  obtain ⟨gs, rfl⟩ := hTc.exists_eq_range hTne
  have hSO' : S ⊆ ⋃ n, O (gs n) := by
    intro X hX
    have := hSO hX
    rw [← hTU] at this
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp this
    obtain ⟨⟨n, rfl⟩, hX'⟩ := Set.mem_iUnion.mp hg
    exact Set.mem_iUnion.mpr ⟨n, hX'⟩
  -- disjoint measurable pieces
  set D := disjointed fun n => O (gs n) with hDdef
  have hDm : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n => (hO (gs n)).measurableSet
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  set P : ℕ → Set ↥d.lieH0 := fun n => S ∩ D n with hPdef
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hS.inter (hDm n)
  have hPd : Pairwise (Function.onFun Disjoint P) := fun m n hmn =>
    (hDd hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hSP : S = ⋃ n, P n := by
    rw [← Set.inter_iUnion, hDdef, iUnion_disjointed, Set.inter_eq_left.mpr hSO']
  have hPω : ∀ n, ∀ X ∈ P n, ((gs n)⁻¹ : d.ambientˣ) * (X : d.ambient) *
      ((gs n : d.ambientˣ) : d.ambient) ∈ ω₁ := fun n X hX =>
    (interior_subset (disjointed_subset _ n hX.2)).1
  have hPimg : ∀ n, MeasurableSet (img (P n)) ∧ d.measH0 (P n) =
      (Measure.haar : Measure d.HmodAGH) (img (P n)) := fun n => hmeas (gs n) _ (hPm n) (hPω n)
  -- the images of the pieces are disjoint
  have hImgd : Pairwise (Function.onFun Disjoint fun n => img (P n)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro q ⟨X, hX, h, hh, rfl⟩ ⟨X', hX', h', hh', hq⟩
    have hsmall : ∀ Z ∈ S, ∃ g : ↥d.G, ∃ Y ∈ ω₂,
        (Z : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := by
      intro Z hZ
      obtain ⟨g, Y, hY, hZY⟩ := hSc Z hZ
      exact ⟨g, Y, (interior_subset hY).2, hZY⟩
    have hXX := hinj X X' (d.lieH0_le_lie0 X.2) (d.lieH0_le_lie0 X'.2) (hsmall X hX.1)
      (hsmall X' hX'.1) h h' hh hh' hq
    exact Set.disjoint_left.mp (hPd hmn) hX (by rw [Subtype.ext hXX]; exact hX')
  have hImgU : img S = ⋃ n, img (P n) := by
    ext q
    simp only [himgdef, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, h, hh, rfl⟩
      rw [hSP] at hX
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hX
      exact ⟨n, X, hn, h, hh, rfl⟩
    · rintro ⟨n, X, hX, h, hh, rfl⟩
      exact ⟨X, hX.1, h, hh, rfl⟩
  rw [hImgU]
  refine ⟨MeasurableSet.iUnion fun n => (hPimg n).1, ?_⟩
  rw [measure_iUnion hImgd fun n => (hPimg n).1]
  conv_lhs => rw [hSP]
  rw [measure_iUnion hPd hPm]
  exact tsum_congr fun n => (hPimg n).2

/-- **`exp` preserves measures on the part of `𝔥⁰(F)` conjugate into a small neighbourhood of `0`**
(the Jacobian `j^H = 1` there). There is a neighbourhood `ω₀` of `0` such that for every measurable
`S ⊆ 𝔥⁰(F)` whose elements are all `G(F)`-conjugate into `ω₀` (for example `S = ω ∩ 𝔥⁰` for a
good neighbourhood `ω ⊆ ω₀^{G(F)}` of `waldspurger_goodNbhd_one`, which is not bounded), the measure
`dX` of `J^Lie` gives `S` the Haar measure of its image `{e^X}` in `H(F)/A_{G,H}(F)`: the
identity defining `measH0` near `0` holds on all of `S`.

The smallness hypothesis is what makes the Jacobian `|det φ(ad X|𝔥)|`, `φ(z) = (1 - e^{-z})/z`, equal
to `1`: `𝔥` is `ad X`-stable, the eigenvalues of `ad X` are invariant under conjugation and so are
small on `S` (the nilpotent parts need not be). It also makes `X ↦ e^X A_{G,H}(F)` injective on `S`: if
`e^X = a e^{X'}` with `a ∈ A_{G,H}(F)` scalar, then `a` is a root of unity (`X, X' ∈ 𝔤⁰` have trace `0`) and
close to `1` (the eigenvalues of `e^X` and `e^{X'}` are), so `a = 1`, and `log` recovers `X` (on the
semisimple and nilpotent parts of its Jordan decomposition).
Waldspurger 2010 §3.1 (p. 14: under condition (6), `exp` on a good neighbourhood "préserve les
mesures") and §8.2 (p. 47: `N ↦ exp(−X) exp(X + N)` on `𝔲_x(F)` "préserve les mesures"), adapted:
condition (6) is replaced by conjugacy into `ω₀`, and `H̄ = SO(W) ⋉ N` is not reductive.

Proof: `S` is covered by countably many of the open sets `{X : g⁻¹ X g ∈ ω₀}` (`𝔥⁰(F)` is second
countable); on each piece `exists_nhds_measH0_eq_haar_image_of_conj_mem` applies, and the images of
disjoint pieces are disjoint by `exists_nhds_eq_of_expA_eq_mul_AGH`. -/
theorem measH0_eq_haar_image_of_conj_small :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ S : Set ↥d.lieH0, MeasurableSet S →
      (∀ X ∈ S, ∃ g : ↥d.G, ∃ Y ∈ ω₀,
        (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      d.measH0 S = (Measure.haar : Measure d.HmodAGH)
        {q | ∃ X ∈ S, ∃ h : ↥d.H, (((h : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : d.ambient)) ∧ q = (h : d.HmodAGH)} :=
  let ⟨ω₀, hω₀, h⟩ := d.measurableSet_image_and_measH0_eq_haar_image_of_conj_small
  ⟨ω₀, hω₀, fun S hS hSc => (h S hS hSc).2⟩

end GGPData

end GSpinGGP
