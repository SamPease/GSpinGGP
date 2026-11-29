/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.AGExpChart
import GSpinGGP.TraceFormula.RegularSetAG
import GSpinGGP.TraceFormula.LuoTransfer

/-!
# `dg = c · da dX` on `A_G(F)·Ω₀` for a descent neighbourhood

For a descent neighbourhood `ω ⊆ 𝔤⁰(F)` with `exp : ω ≃ Ω₀` (`IsLieDescentNbhd`) whose elements are
conjugate into a small neighbourhood of `0`, the Haar measure of `G(F)` restricted to the open set
`A_G(F)·Ω₀` is a positive multiple of the image of `da × dX` (any Haar measure `da` on `A_G(F)`, the
self-dual `dX = measLie0` on `ω`) under the open embedding `(a, X) ↦ a e^X`
(`exists_nhds_haar_restrict_AG_mul_exp_eq`).

Proof. Write `M(T) = dg(a e^T)` for measurable `T ⊆ A_G(F) × ω`.
* For `P ⊆ ω` relatively compact, `E ↦ M(E × P)` is a left-invariant measure on `A_G(F)`, finite on
  compacts (`A_G(F)` is central), so it is `κ_P · da`.
* For the compact set `E₀ = e^{B}` (`B` a small compact neighbourhood of `0` in `𝔷 = F² `),
  `e^{E₀ × P} = exp(B + P)` with `exp` injective on `B + P ⊆ 𝔤 = 𝔷 ⊕ 𝔤⁰` and `B + P` conjugate into a
  small ball element by element, so `M(E₀ × P) = ν(B + P)` for an additive Haar measure `ν` on `𝔤`
  (`exists_isAddHaarMeasure_haar_expA_of_conj_small`); and `P ↦ ν(B + P)` is translation invariant
  on `𝔤⁰`, so it is `c₁ · dX(P)`.
* Hence `M(E × P) = (c₁ / da(E₀)) da(E) dX(P)`, and the rectangles determine the measure.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **`dg = c · da dX` on `A_G(F)·Ω₀`** (Thesis §12.4; BP §3.3; Waldspurger 2010 §3.1, `exp`
"préserve les mesures"): there is a neighbourhood `ω₀` of `0` such that for every descent
neighbourhood `ω` with `exp : ω ≃ Ω₀` whose elements are conjugate into `ω₀`, and every Haar
measure `da` on `A_G(F)`, the Haar measure of `G(F)` restricted to `A_G(F)·Ω₀` is `c` times the
image of `da × dX|_ω` under `(a, X) ↦ a e^X`, for some `c ∈ (0, ∞)`. -/
theorem exists_nhds_haar_restrict_AG_mul_exp_eq :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω → ∀ (e : ↥ω ≃ₜ ↥Ω₀),
      (∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((X : ↥d.lieZero) : d.ambient)) →
      ∀ (μA : Measure ↥d.AG) [μA.IsHaarMeasure], ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
        (Measure.haar : Measure ↥d.G).restrict ((d.AG : Set ↥d.G) * Ω₀) =
          c • Measure.map (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G))
            (μA.prod ((d.measLie0 ψ).comap Subtype.val)) := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalAddGroup_lieSubalgebra d.lie
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lie
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lie
  haveI := isTopologicalAddGroup_lieSubalgebra d.lieZero
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lieZero
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lieZero
  haveI := d.isAddHaarMeasure_measLie0 ψ
  obtain ⟨ω₀T, hω₀T, hT1⟩ := d.exists_nhds_isOpenEmbedding_AG_mul_exp
  obtain ⟨ν, hν, ω₀ν, hω₀ν, hνS⟩ := d.exists_isAddHaarMeasure_haar_expA_of_conj_small
  obtain ⟨U, hU, hUadd⟩ := d.exists_nhds_expA_cenAlg_add_conj
  obtain ⟨V, hV0, hVV⟩ := exists_nhds_zero_half hω₀ν
  obtain ⟨r, hr0, -, -, hiso, -⟩ := exists_expA_isometry F (A := d.ambient) Filter.univ_mem
  obtain ⟨U6, hU6, -, hcont6⟩ := exists_nhds_continuousOn_expA F (A := d.ambient)
  refine ⟨ω₀T ∩ V ∩ U, inter_mem (inter_mem hω₀T hV0) hU,
    fun ω Ω₀ hω hsmall e he μA _ => ?_⟩
  set Ψ : ↥d.AG × ↥ω → ↥d.G := fun p => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) with hΨdef
  have hΨ : IsOpenEmbedding Ψ := hT1 ω Ω₀ hω (IsConjSmall.mono d hsmall fun _ h => h.1.1) e he
  have hΨm : MeasurableEmbedding Ψ := hΨ.measurableEmbedding
  have hωm : MeasurableSet ω := hω.isOpen.measurableSet
  have hvalm : MeasurableEmbedding (Subtype.val : ↥ω → ↥d.lieZero) :=
    MeasurableEmbedding.subtypeVal hωm
  set ν₀ : Measure ↥ω := (d.measLie0 ψ).comap Subtype.val with hν₀def
  have hν₀ : ∀ P : Set ↥ω, ν₀ P = d.measLie0 ψ (Subtype.val '' P) := fun P =>
    hvalm.comap_apply _ P
  -- the compact neighbourhood `B` of `0` in `𝔷 = F²` and `E₀ = e^B ⊆ A_G(F)`
  have hc' : Tendsto d.cenAlg (𝓝 (0 : F × F)) (𝓝 0) := by
    have := d.continuous_cenAlg.tendsto (0 : F × F)
    rwa [map_zero] at this
  have hWF : {w : F × F | d.cenAlg w ∈ V ∩ U ∩ U6 ∩ {Y | ‖lmulPi F Y‖ ≤ r} ∧
      ∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) = expA F (d.cenAlg w)} ∈ 𝓝 (0 : F × F) := by
    filter_upwards [hc' (inter_mem (inter_mem (inter_mem hV0 hU) hU6)
      (lmulPi_ball_mem_nhds F hr0)), d.eventually_expA_cenAlg] with w h1 h2
    exact ⟨h1, h2.2⟩
  obtain ⟨B, hB0, hBWF, hBc⟩ := local_compact_nhds hWF
  have hemb : IsEmbedding fun a : ↥d.AG => (((a : ↥d.G) : d.ambientˣ) : d.ambient) :=
    (isEmbedding_units_val F).comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  set E₀ : Set ↥d.AG := {a | ∃ w ∈ B, (((a : ↥d.G) : d.ambientˣ) : d.ambient) =
    expA F (d.cenAlg w)} with hE₀def
  have hE₀c : IsCompact E₀ := by
    have himc : IsCompact ((fun w => expA F (d.cenAlg w)) '' B) :=
      hBc.image_of_continuousOn (hcont6.comp d.continuous_cenAlg.continuousOn
        fun w hw => (hBWF hw).1.1.2)
    have hsub : (fun w => expA F (d.cenAlg w)) '' B ⊆
        Set.range fun a : ↥d.AG => (((a : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, ha, hav⟩ := (hBWF hw).2
      exact ⟨⟨a, ha⟩, hav⟩
    have e0 : E₀ = (fun a : ↥d.AG => (((a : ↥d.G) : d.ambientˣ) : d.ambient)) ⁻¹'
        ((fun w => expA F (d.cenAlg w)) '' B) := by
      ext a
      simp only [hE₀def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩⟩
    rw [e0]
    exact (hemb.isInducing.isCompact_preimage_iff hsub).2 himc
  -- `e^{z + X} = e^z e^X`
  have hdec : ∀ w ∈ B, ∀ X : ↥ω, expA F (d.cenAlg w + ((X : ↥d.lieZero) : d.ambient)) =
      expA F (d.cenAlg w) * expA F ((X : ↥d.lieZero) : d.ambient) := by
    intro w hw X
    obtain ⟨h, Y, hY, hXY⟩ := hsmall X X.2
    rw [hXY]
    exact hUadd w (hBWF hw).1.1.1.2 h Y hY.2
  -- the projection `𝔤 → 𝔤⁰` along `𝔷`
  let π : ↥d.lie → ↥d.lieZero := fun Y =>
    ⟨(Y : d.ambient) - d.cenAlg (d.cenCoord Y), d.sub_cenAlg_cenCoord_mem_lie0 Y.2⟩
  have hπc : Continuous π :=
    (continuous_subtypeVal.sub
      (d.continuous_cenAlg.comp (d.continuous_cenCoord.comp continuous_subtypeVal))).subtype_mk _
  have hπY : ∀ Y : ↥d.lie, (Y : d.ambient) = d.cenAlg (d.cenCoord Y) + ((π Y : ↥d.lieZero) :
      d.ambient) := fun Y => by
    show (Y : d.ambient) = d.cenAlg (d.cenCoord Y) + ((Y : d.ambient) - d.cenAlg (d.cenCoord Y))
    abel
  set SB : Set ↥d.lie := {Y | d.cenCoord (Y : d.ambient) ∈ B} with hSBdef
  have hSBm : MeasurableSet SB :=
    (hBc.isClosed.preimage (d.continuous_cenCoord.comp continuous_subtypeVal)).measurableSet
  set S : Set ↥ω → Set ↥d.lie := fun P => SB ∩ π ⁻¹' (Subtype.val '' P) with hSdef
  set img : Set ↥d.lie → Set ↥d.G := fun S => {h : ↥d.G | ∃ Y ∈ S,
    ((h : d.ambientˣ) : d.ambient) = expA F (Y : d.ambient)} with himgdef
  -- the element of `A_G(F) × ω` attached to `Y ∈ S P`
  have hpt : ∀ Y : ↥d.lie, Y ∈ SB → ∀ hX : π Y ∈ ω, ∃ a : ↥d.AG, a ∈ E₀ ∧
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (d.cenAlg (d.cenCoord Y)) ∧
      ((Ψ (a, ⟨π Y, hX⟩) : d.ambientˣ) : d.ambient) = expA F (Y : d.ambient) := by
    intro Y hY hX
    obtain ⟨a, ha, hav⟩ := (hBWF hY).2
    refine ⟨⟨a, ha⟩, ⟨_, hY, hav⟩, hav, ?_⟩
    show ((a : d.ambientˣ) : d.ambient) * ((((e ⟨π Y, hX⟩ : ↥Ω₀) : ↥d.G) : d.ambientˣ) :
      d.ambient) = _
    rw [he, hav, ← hdec _ hY ⟨π Y, hX⟩, ← hπY]
  -- (I) `e^{E₀ × P} = exp(S P)`
  have himgP : ∀ P : Set ↥ω, Ψ '' (E₀ ×ˢ P) = img (S P) := by
    intro P
    ext h
    constructor
    · rintro ⟨⟨a, X⟩, ⟨⟨w, hwB, haw⟩, hXP⟩, rfl⟩
      have hY : d.cenAlg w + ((X : ↥d.lieZero) : d.ambient) ∈ d.lie :=
        add_mem (d.cenAlg_mem_lie w) (d.lieZero_le_lie (X : ↥d.lieZero).2)
      have hcc : d.cenCoord (d.cenAlg w + ((X : ↥d.lieZero) : d.ambient)) = w :=
        d.cenCoord_cenAlg_add (d.mem_lieZero.1 (X : ↥d.lieZero).2)
      have hπ : π ⟨_, hY⟩ = (X : ↥d.lieZero) := by
        apply Subtype.ext
        show _ - d.cenAlg (d.cenCoord _) = _
        rw [hcc, add_sub_cancel_left]
      refine ⟨⟨_, hY⟩, ⟨show d.cenCoord _ ∈ B by rw [hcc]; exact hwB, X, hXP, hπ.symm⟩, ?_⟩
      show ((a : d.ambientˣ) : d.ambient) * ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) :
        d.ambient) = _
      rw [he, haw, hdec w hwB X]
    · rintro ⟨Y, ⟨hYB, X, hXP, hXπ⟩, hh⟩
      have hX : π Y ∈ ω := hXπ ▸ X.2
      obtain ⟨a, haE, -, ha⟩ := hpt Y hYB hX
      have hXX : (⟨π Y, hX⟩ : ↥ω) = X := Subtype.ext hXπ.symm
      refine ⟨(a, X), ⟨haE, hXP⟩, ?_⟩
      rw [← hXX]
      exact Subtype.ext (Units.ext (ha.trans hh.symm))
  -- (II) `dg(exp(S P)) = ν(S P)`
  have hSm : ∀ P : Set ↥ω, MeasurableSet P → MeasurableSet (S P) := fun P hP =>
    hSBm.inter ((hvalm.measurableSet_image.2 hP).preimage hπc.measurable)
  have hνP : ∀ P : Set ↥ω, MeasurableSet P →
      MeasurableSet (img (S P)) ∧ ν (S P) = (Measure.haar : Measure ↥d.G) (img (S P)) := by
    intro P hP
    refine hνS (S P) (hSm P hP) ?_ ?_
    · rintro Y ⟨hYB, X, -, hXπ⟩
      obtain ⟨h, Y', hY', hXY'⟩ := hsmall X X.2
      refine ⟨h, d.cenAlg (d.cenCoord (Y : d.ambient)) + Y',
        hVV _ (hBWF hYB).1.1.1.1 _ hY'.1.2, ?_⟩
      rw [d.conj_add_cenAlg, ← hXY', hXπ]
      exact hπY Y
    · rintro Y ⟨hYB, X, -, hXπ⟩ Y' ⟨hY'B, X', -, hXπ'⟩ hYY
      have hX : π Y ∈ ω := hXπ ▸ X.2
      have hX' : π Y' ∈ ω := hXπ' ▸ X'.2
      obtain ⟨a, -, haw, ha⟩ := hpt Y hYB hX
      obtain ⟨a', -, haw', ha'⟩ := hpt Y' hY'B hX'
      have hΨeq := hΨ.injective (a₁ := (a, ⟨π Y, hX⟩)) (a₂ := (a', ⟨π Y', hX'⟩))
        (Subtype.ext (Units.ext (by rw [ha, ha', hYY])))
      simp only [Prod.mk.injEq] at hΨeq
      obtain ⟨haa, hXX⟩ := hΨeq
      have hexp : expA F (d.cenAlg (d.cenCoord (Y : d.ambient))) =
          expA F (d.cenAlg (d.cenCoord (Y' : d.ambient))) := by rw [← haw, ← haw', haa]
      have hzz : d.cenAlg (d.cenCoord (Y : d.ambient)) =
          d.cenAlg (d.cenCoord (Y' : d.ambient)) := by
        have h0 := hiso _ _ (hBWF hYB).1.2 (hBWF hY'B).1.2
        rw [hexp, sub_self, lmulPi_zero, norm_zero] at h0
        exact sub_eq_zero.mp (lmulPi_injective F (by
          rw [norm_eq_zero.mp h0.symm, lmulPi_zero]))
      have hππ : π Y = π Y' := congrArg Subtype.val hXX
      apply Subtype.ext
      rw [hπY Y, hπY Y', hzz, hππ]
  -- (III) `P ↦ ν(S P)` is translation invariant on `𝔤⁰`, hence `c₁ · dX`
  set m' : Measure ↥d.lieZero := Measure.map π (ν.restrict SB) with hm'def
  have hm'Q : ∀ Q : Set ↥d.lieZero, MeasurableSet Q → m' Q = ν (SB ∩ π ⁻¹' Q) := by
    intro Q hQ
    rw [hm'def, Measure.map_apply hπc.measurable hQ,
      Measure.restrict_apply (hQ.preimage hπc.measurable), Set.inter_comm]
  have hcc0 : ∀ (X : ↥d.lieZero) (Y : ↥d.lie),
      d.cenCoord ((X : d.ambient) + (Y : d.ambient)) = d.cenCoord (Y : d.ambient) := by
    intro X Y
    unfold cenCoord
    rw [d.trPair_add, d.trPair_eq_zero_of_mem_lie0 (d.mem_lieZero.1 X.2), zero_add]
  haveI : m'.IsAddLeftInvariant := ⟨fun X => by
    ext Q hQ
    rw [Measure.map_apply (measurable_const_add X) hQ,
      hm'Q _ (hQ.preimage (measurable_const_add X)), hm'Q Q hQ]
    set ιX : ↥d.lie := ⟨X, d.lieZero_le_lie X.2⟩
    have e1 : SB ∩ π ⁻¹' ((fun Z => X + Z) ⁻¹' Q) = (fun Y => ιX + Y) ⁻¹' (SB ∩ π ⁻¹' Q) := by
      ext Y
      have h1 : d.cenCoord ((ιX + Y : ↥d.lie) : d.ambient) = d.cenCoord (Y : d.ambient) :=
        hcc0 X Y
      have h2 : π (ιX + Y) = X + π Y := by
        apply Subtype.ext
        show ((X : d.ambient) + Y) - d.cenAlg (d.cenCoord ((X : d.ambient) + Y)) =
          (X : d.ambient) + ((Y : d.ambient) - d.cenAlg (d.cenCoord Y))
        rw [hcc0 X Y]; abel
      simp only [Set.mem_inter_iff, Set.mem_preimage, hSBdef, Set.mem_ofPred_eq, h1, h2]
    rw [e1, measure_preimage_add]⟩
  have hL : Continuous fun p : (F × F) × ↥d.lieZero =>
      (⟨d.cenAlg p.1 + (p.2 : d.ambient),
        add_mem (d.cenAlg_mem_lie _) (d.lieZero_le_lie p.2.2)⟩ : ↥d.lie) :=
    ((d.continuous_cenAlg.comp _root_.continuous_fst).add
      (continuous_subtypeVal.comp _root_.continuous_snd)).subtype_mk _
  haveI : IsFiniteMeasureOnCompacts m' := ⟨fun K hK => by
    rw [hm'Q K hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) ((hBc.prod hK).image hL).measure_lt_top
    rintro Y ⟨hYB, hYK⟩
    exact ⟨(d.cenCoord (Y : d.ambient), π Y), ⟨hYB, hYK⟩, Subtype.ext (hπY Y).symm⟩⟩
  set c₁ : NNReal := Measure.addHaarScalarFactor m' (d.measLie0 ψ) with hc₁def
  have hm'eq : m' = c₁ • d.measLie0 ψ := Measure.isAddLeftInvariant_eq_smul m' (d.measLie0 ψ)
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    have hm0 : m' Set.univ = 0 := by rw [hm'eq, h0, zero_smul]; rfl
    rw [hm'Q _ MeasurableSet.univ, Set.preimage_univ, Set.inter_univ] at hm0
    have hopen : IsOpen {Y : ↥d.lie | d.cenCoord (Y : d.ambient) ∈ interior B} :=
      isOpen_interior.preimage (d.continuous_cenCoord.comp continuous_subtypeVal)
    have h0mem : (0 : ↥d.lie) ∈ {Y : ↥d.lie | d.cenCoord (Y : d.ambient) ∈ interior B} := by
      show d.cenCoord ((0 : ↥d.lie) : d.ambient) ∈ interior B
      rw [ZeroMemClass.coe_zero, d.cenCoord_zero]; exact mem_interior_iff_mem_nhds.mpr hB0
    exact (hopen.measure_pos ν ⟨0, h0mem⟩).ne'
      (measure_mono_null (fun Y (hY : d.cenCoord (Y : d.ambient) ∈ interior B) =>
        (show Y ∈ SB from interior_subset (s := B) hY)) hm0)
  have hνSP : ∀ P : Set ↥ω, MeasurableSet P → ν (S P) = c₁ * ν₀ P := by
    intro P hP
    have h := hm'Q _ (hvalm.measurableSet_image.2 hP)
    rw [hm'eq, Measure.coe_nnreal_smul_apply] at h
    rw [hν₀, h]
  -- (IV) `dg(e^{E₀ × P}) = c₁ dX(P)`
  have hMP : ∀ P : Set ↥ω, MeasurableSet P →
      (Measure.haar : Measure ↥d.G) (Ψ '' (E₀ ×ˢ P)) = c₁ * ν₀ P := fun P hP => by
    rw [himgP, ← (hνP P hP).2, hνSP P hP]
  -- (V) the rectangles
  set M : Measure (↥d.AG × ↥ω) := Measure.comap Ψ (Measure.haar : Measure ↥d.G) with hMdef
  have hM : ∀ T, M T = (Measure.haar : Measure ↥d.G) (Ψ '' T) := fun T => hΨm.comap_apply _ T
  set D : Set (Set ↥ω) := {P | MeasurableSet P ∧ ∃ K : Set ↥d.lieZero, IsCompact K ∧
    P ⊆ Subtype.val ⁻¹' K} with hDdef
  have hcptω : ∀ K : Set ↥d.lieZero, IsCompact K → IsCompact (Subtype.val ⁻¹' K : Set ↥ω) :=
    fun K hK => hω.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hκ : ∀ P ∈ D, ∃ κ : NNReal, ∀ E : Set ↥d.AG, MeasurableSet E →
      M (E ×ˢ P) = κ * μA E := by
    rintro P ⟨hP, K, hK, hPK⟩
    set mP : Measure ↥d.AG := Measure.map Prod.fst (M.restrict (Set.univ ×ˢ P)) with hmPdef
    have hmP : ∀ E, MeasurableSet E → mP E = M (E ×ˢ P) := by
      intro E hE
      rw [hmPdef, Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
      congr 1
      ext x
      simp [Set.mem_prod]
    haveI : mP.IsMulLeftInvariant := ⟨fun a => by
      ext E hE
      rw [Measure.map_apply (measurable_const_mul a) hE,
        hmP _ (hE.preimage (measurable_const_mul a)), hmP E hE, hM, hM]
      have e1 : Ψ '' (((fun b => a * b) ⁻¹' E) ×ˢ P) =
          (fun g => (a : ↥d.G) * g) ⁻¹' (Ψ '' (E ×ˢ P)) := by
        ext g
        constructor
        · rintro ⟨⟨b, X⟩, ⟨hb, hX⟩, rfl⟩
          exact ⟨(a * b, X), ⟨hb, hX⟩, by simp [hΨdef, mul_assoc]⟩
        · rintro ⟨⟨b, X⟩, ⟨hb, hX⟩, hg⟩
          refine ⟨(a⁻¹ * b, X), ⟨by simpa using hb, hX⟩, ?_⟩
          simp only [hΨdef, Subgroup.coe_mul, Subgroup.coe_inv] at hg ⊢
          rw [mul_assoc, hg, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [e1, measure_preimage_mul]⟩
    haveI : IsFiniteMeasureOnCompacts mP := ⟨fun K' hK' => by
      rw [hmP K' hK'.measurableSet, hM]
      exact lt_of_le_of_lt (measure_mono (Set.image_mono (Set.prod_mono le_rfl hPK)))
        ((hK'.prod (hcptω K hK)).image hΨ.continuous).measure_lt_top⟩
    refine ⟨Measure.haarScalarFactor mP μA, fun E hE => ?_⟩
    have h := congrArg (fun m : Measure ↥d.AG => m E) (Measure.isMulLeftInvariant_eq_smul mP μA)
    rw [← hmP E hE, h, Measure.coe_nnreal_smul_apply]
  have hE₀m : MeasurableSet E₀ := hE₀c.isClosed.measurableSet
  have hE₀top : μA E₀ ≠ ⊤ := hE₀c.measure_lt_top.ne
  obtain ⟨K₁, hK₁c, hK₁0⟩ := exists_compact_mem_nhds (0 : ↥d.lieZero)
  have hP₁D : (Subtype.val ⁻¹' K₁ : Set ↥ω) ∈ D :=
    ⟨hK₁c.isClosed.measurableSet.preimage measurable_subtypeVal, K₁, hK₁c, le_rfl⟩
  have hν₀P₁ : ν₀ (Subtype.val ⁻¹' K₁) ≠ 0 := by
    rw [hν₀]
    have hsub : interior K₁ ∩ ω ⊆ Subtype.val '' (Subtype.val ⁻¹' K₁ : Set ↥ω) :=
      fun X hX => ⟨⟨X, hX.2⟩, (interior_subset hX.1 : X ∈ K₁), rfl⟩
    intro h0
    exact ((isOpen_interior.inter hω.isOpen).measure_pos (d.measLie0 ψ)
      ⟨0, mem_interior_iff_mem_nhds.mpr hK₁0, hω.zero_mem⟩).ne' (measure_mono_null hsub h0)
  have hE₀0 : μA E₀ ≠ 0 := by
    obtain ⟨κ, hκ1⟩ := hκ _ hP₁D
    have h := hκ1 E₀ hE₀m
    rw [hM, hMP _ hP₁D.1] at h
    intro h0
    rw [h0, mul_zero] at h
    exact mul_ne_zero (ENNReal.coe_ne_zero.2 hc₁0) hν₀P₁ h
  set c : ENNReal := (c₁ : ENNReal) * (μA E₀)⁻¹ with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.2 hc₁0) (ENNReal.inv_ne_zero.2 hE₀top)
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.2 hE₀0)
  have hrect : ∀ E : Set ↥d.AG, MeasurableSet E → ∀ P ∈ D, M (E ×ˢ P) = μA E * (c • ν₀) P := by
    intro E hE P hPD
    obtain ⟨κ, hκP⟩ := hκ P hPD
    have h0 := hκP E₀ hE₀m
    rw [hM, hMP P hPD.1] at h0
    rw [hκP E hE, smul_apply, smul_eq_mul, hcdef]
    have h1 : (c₁ : ENNReal) * (μA E₀)⁻¹ * ν₀ P = κ := by
      rw [mul_right_comm, h0, mul_assoc, ENNReal.mul_inv_cancel hE₀0 hE₀top, mul_one]
    rw [h1, mul_comm]
  -- (VI) the rectangles determine the measure
  have hspan0 : ν₀.FiniteSpanningSetsIn D :=
    { set := fun n => Subtype.val ⁻¹' compactCovering ↥d.lieZero n
      set_mem := fun n => ⟨(isCompact_compactCovering _ n).isClosed.measurableSet.preimage
        measurable_subtypeVal, _, isCompact_compactCovering _ n, le_rfl⟩
      finite := fun n => by
        rw [hν₀]
        exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
          (isCompact_compactCovering _ n).measure_lt_top
      spanning := by rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ] }
  haveI : SigmaFinite ν₀ := hspan0.sigmaFinite
  have hspan : (c • ν₀).FiniteSpanningSetsIn D :=
    { set := hspan0.set
      set_mem := hspan0.set_mem
      finite := fun n => by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hctop) (hspan0.finite n)
      spanning := hspan0.spanning }
  have hDpi : IsPiSystem D := by
    rintro P ⟨hP, K, hK, hPK⟩ Q ⟨hQ, -, -, -⟩ -
    exact ⟨hP.inter hQ, K, hK, Set.inter_subset_left.trans hPK⟩
  have hDgen : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace ↥ω) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun P hP => hP.1) fun P hP => ?_
    have e : P = ⋃ n, P ∩ Subtype.val ⁻¹' compactCovering ↥d.lieZero n := by
      rw [← Set.inter_iUnion, ← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ,
        Set.inter_univ]
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom
      ⟨hP.inter ((isCompact_compactCovering _ n).isClosed.measurableSet.preimage
        measurable_subtypeVal), _, isCompact_compactCovering _ n, Set.inter_subset_right⟩
  have hprod : μA.prod (c • ν₀) = M :=
    Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet hDgen
      MeasurableSpace.isPiSystem_measurableSet hDpi μA.toFiniteSpanningSetsIn hspan
      fun E hE P hP => hrect E hE P hP
  -- (VII) conclusion
  have hrange : Set.range Ψ = (d.AG : Set ↥d.G) * Ω₀ := by
    ext g
    constructor
    · rintro ⟨⟨a, X⟩, rfl⟩
      exact ⟨a, a.2, _, (e X).2, rfl⟩
    · rintro ⟨a, ha, y, hy, rfl⟩
      exact ⟨(⟨a, ha⟩, e.symm ⟨y, hy⟩), by simp [hΨdef]⟩
  refine ⟨c, hc0, hctop, ?_⟩
  rw [← hrange, ← hΨm.map_comap, ← hMdef, ← hprod, Measure.prod_smul_right,
    Measure.map_smul _ hΨm.measurable.aemeasurable]

end GGPData

end GSpinGGP
