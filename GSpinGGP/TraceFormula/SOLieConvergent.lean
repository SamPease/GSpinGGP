/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.TraceFormula
import GSpinGGP.TraceFormula.ConeTorus
import GSpinGGP.TraceFormula.LieDescent
import GSpinGGP.TraceFormula.LieScuspLift
import GSpinGGP.TraceFormula.LuoToGGPBridge

/-!
# Convergence of `J^Lie` and orbital pairings on `𝔤⁰` and `so(W) ⊕ so(V)`

Establishes the convergence of `J^Lie(f)` and of the orbital pairing for strongly cuspidal
functions on `𝔤⁰(F)` and on `𝔤(F) = so(W)(F) ⊕ so(V)(F)`.

* `NontrivialAddChar.scale`: scaling `ψ_c(t) = ψ(c t)` of a nontrivial additive character by
  `c ∈ Fˣ`.
* `exists_units_smul_subset`: any compact subset of a topological `F`-vector space can be scaled
  into any open neighbourhood of `0` by some unit `c ∈ Fˣ`.
* `GGPData.integrable_kernelLie_of_isLieScusp` and `LuoDatum.integrable_kernelLie_of_isScusp`:
  for a strongly cuspidal function `f`, the kernel `K^Lie(f, ·)` is integrable on `H̄(F)\Ḡ(F)`
  (derived from group-level convergence `GGPData.distribJ_convergent` via scaling `X ↦ λ⁻¹ X`,
  `ψ ↦ ψ_{λ⁻¹}` and the Lie-to-group lift `GGPData.exists_scuspTestFn_liftLie_eq`).
* `GGPData.integrable_orbitalIntegrand_lieZero` and
  `LuoDatum.integrable_orbitalIntegrand_of_isScusp`: for `f` strongly cuspidal and `f'` a test
  function, `x ↦ ∫_{𝔤(F)} f(x⁻¹ X x) f'(X) dX` is integrable on `Ḡ(F)` (derived from
  `LitTF.bp_integrable_kernel_scusp` via scaling and `GGPData.exists_testFn_scusp_lift_orbital`).
-/

noncomputable section

open MeasureTheory Topology Filter Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

/-! ## 1. Scaling additive characters and shrinking compact sets -/

/-- The scaled additive character `t ↦ ψ(c * t)` for `c ∈ Fˣ`. -/
def NontrivialAddChar.scale {F : Type*} [NontriviallyNormedField F]
    (ψ : NontrivialAddChar F) (c : Fˣ) : NontrivialAddChar F where
  toAddChar :=
    { toFun := fun t => ψ.toAddChar ((c : F) * t)
      map_zero_eq_one' := by rw [mul_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  continuous := ψ.continuous.comp (continuous_const_mul (c : F))
  ne_one := by
    intro h
    apply ψ.ne_one
    ext t
    have ht := congrFun (congrArg DFunLike.coe h) ((c⁻¹ : Fˣ) * t)
    change ψ.toAddChar ((c : F) * ((c⁻¹ : Fˣ) * t)) = 1 at ht
    have ht' : ψ.toAddChar t = 1 := by simpa [← mul_assoc] using ht
    exact congrArg Subtype.val ht'

@[simp] theorem NontrivialAddChar.scale_apply {F : Type*} [NontriviallyNormedField F]
    (ψ : NontrivialAddChar F) (c : Fˣ) (t : F) :
    ψ.scale c t = ψ ((c : F) * t) := rfl

/-- Any compact subset `K` of a topological `F`-vector space can be scaled into any open
neighbourhood `ω` of `0` by some unit `c ∈ Fˣ`. -/
theorem exists_units_smul_subset {F E : Type*} [NontriviallyNormedField F]
    [AddCommGroup E] [Module F E] [TopologicalSpace E] [ContinuousSMul F E]
    {K ω : Set E} (hK : IsCompact K) (hω : IsOpen ω) (h0 : (0 : E) ∈ ω) :
    ∃ c : Fˣ, ∀ x ∈ K, (c : F) • x ∈ ω := by
  classical
  have hmem : ∀ x ∈ K, ∃ U ∈ 𝓝 (0 : F), ∃ V ∈ 𝓝 x, ∀ a ∈ U, ∀ y ∈ V, a • y ∈ ω := by
    intro x _
    have hcont : ContinuousAt (fun p : F × E => p.1 • p.2) (0, x) := continuous_smul.continuousAt
    have hpre : (fun p : F × E => p.1 • p.2) ⁻¹' ω ∈ 𝓝 ((0 : F), x) :=
      hcont.preimage_mem_nhds (by simpa [zero_smul] using hω.mem_nhds h0)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U, hU, V, hV, hUV⟩ := hpre
    exact ⟨U, hU, V, hV, fun a ha y hy => hUV (Set.mk_mem_prod ha hy)⟩
  choose U hU V hV hUV using hmem
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover (fun x => if hx : x ∈ K then V x hx else ∅)
    (fun x hx => by rw [dite_eq_left_of_eq_true (eq_true hx)]; exact hV x hx)
  have hUinter : (⋂ x ∈ t, if hx : x ∈ K then U x hx else Set.univ) ∈ 𝓝 (0 : F) :=
    (Filter.biInter_finset_mem t).mpr fun x _ => by
      by_cases hx : x ∈ K
      · rw [dite_eq_left_of_eq_true (eq_true hx)]; exact hU x hx
      · rw [dite_eq_right_of_eq_false (eq_false hx)]; exact Filter.univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hUinter
  obtain ⟨a, ha0, haε⟩ := NormedField.exists_norm_lt F hε
  refine ⟨Units.mk0 a (norm_pos_iff.mp ha0), fun y hy => ?_⟩
  have hy' : y ∈ ⋃ x ∈ t, if hx : x ∈ K then V x hx else ∅ := ht.2 hy
  simp only [Set.mem_iUnion, exists_prop] at hy'
  obtain ⟨x, hxt, hyV⟩ := hy'
  have hx : x ∈ K := ht.1 x hxt
  rw [dite_eq_left_of_eq_true (eq_true hx)] at hyV
  have haB : a ∈ Metric.ball (0 : F) ε := by simpa [Metric.mem_ball, dist_zero_right] using haε
  have haU := hball haB
  simp only [Set.mem_iInter] at haU
  have haUx := haU x hxt
  rw [dite_eq_left_of_eq_true (eq_true hx)] at haUx
  exact hUV x hx a haUx y hyV

private def invSmulCLE {F E : Type*} [NontriviallyNormedField F] [AddCommGroup E] [Module F E]
    [TopologicalSpace E] [ContinuousSMul F E] (c : Fˣ) : E ≃L[F] E where
  toFun x := (c : F)⁻¹ • x
  invFun x := (c : F) • x
  map_add' x y := smul_add (c : F)⁻¹ x y
  map_smul' a x := smul_comm (c : F)⁻¹ a x
  left_inv x := by dsimp only; rw [smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]
  right_inv x := by dsimp only; rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
  continuous_toFun := continuous_const_smul (c : F)⁻¹
  continuous_invFun := continuous_const_smul (c : F)

/-! ## 2. Scaling and convergence on `GGPData` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

private theorem adLie0_smul (g : ↥d.G) (a : F) (X : ↥d.lieZero) :
    d.adLie0 g (a • X) = a • d.adLie0 g X :=
  Subtype.ext (by simp only [coe_adLie0, SetLike.val_smul, mul_smul_comm, smul_mul_assoc])

private theorem lamLie_smul (a : F) (X : d.ambient) :
    d.lamLie (a • X) = a * d.lamLie X := by
  unfold lamLie
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change bform d.QV (d.zV (-(i : ℤ) - 1)) (adV d.QV (a • X.2) (d.zV (i : ℕ))) = _
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]

/-- Dilation `X ↦ g ((c⁻¹ : F) • X)` preserves strong cuspidality on `𝔤⁰(F)`. -/
theorem isLieScusp_scale {g : ↥d.lieZero → ℂ} (hg : d.IsLieScusp g) (c : Fˣ) :
    d.IsLieScusp (fun X => g ((c⁻¹ : F) • X)) := by
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := IsModuleTopology.toContinuousSMul F d.ambient
  set eL : ↥d.lieZero ≃L[F] ↥d.lieZero := invSmulCLE c
  refine ⟨⟨hg.1.1.comp_continuous (continuous_const_smul (c⁻¹ : F)),
    hg.1.2.comp_homeomorph eL.toHomeomorph⟩, ?_⟩
  intro FW FV hP X hX μ hμ
  haveI : BorelSpace ↥(d.lieUnip FW FV) := ⟨rfl⟩
  set eU : ↥(d.lieUnip FW FV) ≃L[F] ↥(d.lieUnip FW FV) := invSmulCLE c
  set em : ↥(d.lieUnip FW FV) ≃ᵐ ↥(d.lieUnip FW FV) := eU.toHomeomorph.toMeasurableEquiv
  haveI : (μ.map em).IsAddHaarMeasure := eU.isAddHaarMeasure_map μ
  set X' : ↥d.lieZero := (c⁻¹ : F) • X
  have hX' : (X' : d.ambient) ∈ d.liePar FW FV := (d.liePar FW FV).smul_mem (c⁻¹ : F) hX
  obtain ⟨hint, h0⟩ := hg.2 FW FV hP X' hX' (μ.map em) inferInstance
  have key : (fun N : ↥(d.lieUnip FW FV) =>
      g ((c⁻¹ : F) • (⟨(X : d.ambient) + N,
        d.lie0.add_mem X.property (d.lieUnip_le_lie0 FW FV N.property)⟩ : ↥d.lieZero))) =
      (fun N' : ↥(d.lieUnip FW FV) =>
        g ⟨(X' : d.ambient) + N',
          d.lie0.add_mem X'.property (d.lieUnip_le_lie0 FW FV N'.property)⟩) ∘ em := by
    funext N
    simp only [Function.comp_apply]
    congr 1
    apply Subtype.ext
    have hem : (em N : d.ambient) = (c⁻¹ : F) • (N : d.ambient) := rfl
    change (c⁻¹ : F) • ((X : d.ambient) + (N : d.ambient)) =
      (c⁻¹ : F) • (X : d.ambient) + (em N : d.ambient)
    rw [hem, smul_add]
  refine ⟨?_, ?_⟩
  · rw [key]; exact (integrable_map_equiv em _).mp hint
  · rw [key]; exact (integral_map_equiv em _).symm.trans h0

/-- Scaling `g` by `c⁻¹` and `ψ` by `c⁻¹` scales `d.kernelLie` by a positive constant independent
of `x ∈ G(F)`. -/
theorem exists_pos_kernelLie_scale (ψ : NontrivialAddChar F) (g : ↥d.lieZero → ℂ) (c : Fˣ) :
    ∃ s : NNReal, 0 < s ∧ ∀ x : ↥d.G,
      d.kernelLie (ψ.scale c⁻¹) (fun X => g ((c⁻¹ : F) • X)) x =
        (s : ℂ) * d.kernelLie ψ g x := by
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := IsModuleTopology.toContinuousSMul F d.ambient
  haveI := submodule_isTopologicalAddGroup d.lieH0
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.lieH0
  haveI : BorelSpace ↥d.lieH0 := ⟨rfl⟩
  haveI : d.measH0.IsAddHaarMeasure := d.isExpCompatH_measH0.1
  set eH : ↥d.lieH0 ≃L[F] ↥d.lieH0 := invSmulCLE c
  haveI : (d.measH0.map eH).IsAddHaarMeasure := eH.isAddHaarMeasure_map d.measH0
  set s : NNReal := Measure.addHaarScalarFactor (d.measH0.map eH) d.measH0
  have hspos : 0 < s := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hmeas : d.measH0.map eH = s • d.measH0 := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨s, hspos, fun x => ?_⟩
  have hme : MeasurableEmbedding (eH : ↥d.lieH0 → ↥d.lieH0) := eH.toHomeomorph.measurableEmbedding
  unfold kernelLie
  have h1 : (s : ℂ) * ∫ Z : ↥d.lieH0, g (d.adLie0 x⁻¹ (d.lieH0Incl Z)) * d.xiLie ψ Z
        ∂d.measH0 =
      ∫ Z : ↥d.lieH0, g (d.adLie0 x⁻¹ (d.lieH0Incl Z)) * d.xiLie ψ Z
        ∂(d.measH0.map eH) := by
    rw [hmeas, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [h1, hme.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  dsimp only
  have heHY : eH Y = (c⁻¹ : F) • Y := rfl
  have h0 : d.adLie0 x⁻¹ (d.lieH0Incl (eH Y)) = (c⁻¹ : F) • d.adLie0 x⁻¹ (d.lieH0Incl Y) := by
    rw [heHY]
    exact d.adLie0_smul x⁻¹ (c⁻¹ : F) (d.lieH0Incl Y)
  have hξ : d.xiLie ψ (eH Y) = d.xiLie (ψ.scale c⁻¹) Y := by
    rw [heHY]
    unfold xiLie
    rw [NontrivialAddChar.scale_apply, Units.val_inv_eq_inv_val, SetLike.val_smul, d.lamLie_smul]
  rw [h0, hξ]

/-- Scaling both `g` and `g'` by `c⁻¹` scales the inner orbital integral on `𝔤⁰(F)` by a positive
constant independent of `x ∈ G(F)`. -/
theorem exists_pos_orbitalInner_lieZero_scale (ψ : NontrivialAddChar F)
    (g g' : ↥d.lieZero → ℂ) (c : Fˣ) :
    ∃ s : NNReal, 0 < s ∧ ∀ y : ↥d.G,
      (∫ X : ↥d.lieZero, g ((c⁻¹ : F) • d.adLie0 y⁻¹ X) * g' ((c⁻¹ : F) • X) ∂d.measLie0 ψ) =
        (s : ℂ) * ∫ X : ↥d.lieZero, g (d.adLie0 y⁻¹ X) * g' X ∂d.measLie0 ψ := by
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := IsModuleTopology.toContinuousSMul F d.ambient
  haveI := isTopologicalAddGroup_lieSubalgebra d.lieZero
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lieZero
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lieZero
  haveI : (d.measLie0 ψ).IsAddHaarMeasure := d.isAddHaarMeasure_measLie0 ψ
  set eL : ↥d.lieZero ≃L[F] ↥d.lieZero := invSmulCLE c
  haveI : ((d.measLie0 ψ).map eL).IsAddHaarMeasure := eL.isAddHaarMeasure_map (d.measLie0 ψ)
  set s : NNReal := Measure.addHaarScalarFactor ((d.measLie0 ψ).map eL) (d.measLie0 ψ)
  have hspos : 0 < s := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hmeas : (d.measLie0 ψ).map eL = s • d.measLie0 ψ := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨s, hspos, fun y => ?_⟩
  have hme : MeasurableEmbedding (eL : ↥d.lieZero → ↥d.lieZero) :=
    eL.toHomeomorph.measurableEmbedding
  have h1 : (s : ℂ) * ∫ Z : ↥d.lieZero, g (d.adLie0 y⁻¹ Z) * g' Z ∂d.measLie0 ψ =
      ∫ Z : ↥d.lieZero, g (d.adLie0 y⁻¹ Z) * g' Z ∂((d.measLie0 ψ).map eL) := by
    rw [hmeas, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [h1, hme.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  dsimp only
  have heLX : eL X = (c⁻¹ : F) • X := rfl
  have h0 : d.adLie0 y⁻¹ (eL X) = (c⁻¹ : F) • d.adLie0 y⁻¹ X := by
    rw [heLX]
    exact d.adLie0_smul y⁻¹ (c⁻¹ : F) X
  rw [h0, heLX]

/-- **Convergence of `J^Lie(g)` for strongly cuspidal `g` on `𝔤⁰(F)`**: the kernel
`x ↦ K^Lie(g, x)` is integrable on `H(F)\G(F)/A_G(F)`. Proved by scaling `g` into a small descent
neighbourhood, lifting to `ScuspTestFn d 1`, and invoking group-level convergence
`GGPData.distribJ_convergent`.
The proof uses `distribJ_convergent`, which depends on the unproved bound `kernelK_bound_scusp`
(a `sorry`); this theorem inherits that dependency. -/
theorem integrable_kernelLie_of_isLieScusp (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (ψ : NontrivialAddChar F) {g : ↥d.lieZero → ℂ} (hg : d.IsLieScusp g) :
    Integrable (fun q : d.HGQuot => d.kernelLie ψ g (d.repHG q)) d.weilMeasureHG := by
  haveI := IsModuleTopology.toContinuousSMul F d.ambient
  obtain ⟨ω₁, hω₁, hker⟩ := d.kernelK_eq_kernelLie_liftLie_forall hW hV (CentralCharOn.one d)
  obtain ⟨ω₂, hω₂, hlift⟩ := d.exists_scuspTestFn_liftLie_eq hW hV (CentralCharOn.one d)
  obtain ⟨ω, Ω₀, hD, hsmall⟩ := d.exists_isLieDescentNbhd hW hV (inter_mem hω₁ hω₂)
  obtain ⟨c, hc⟩ := exists_units_smul_subset (F := F) (E := ↥d.lieZero)
    hg.1.2 hD.isOpen hD.zero_mem
  set gc : ↥d.lieZero → ℂ := fun X => g ((c⁻¹ : F) • X)
  have hgc : d.IsLieScusp gc := d.isLieScusp_scale hg c
  have hsupp : Function.support gc ⊆ ω := by
    intro X hX
    have hsm := hc _ (subset_tsupport g hX)
    simpa [smul_smul] using hsm
  obtain ⟨f, hf, hfsupp, hflift⟩ := hlift ω Ω₀ hD hsmall.of_inter_right gc hgc hsupp
  have hconv := d.distribJ_convergent (CentralCharOn.one d) (ψ.scale c⁻¹) f hf
  obtain ⟨s, hspos, hscale⟩ := d.exists_pos_kernelLie_scale ψ g c
  have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have hEq : (fun q : d.HGQuot => d.kernelLie ψ g (d.repHG q)) =
      fun q : d.HGQuot => (s : ℂ)⁻¹ * kernelK d (ψ.scale c⁻¹) f (d.repHG q) := by
    funext q
    rw [hker ω Ω₀ hD hsmall.of_inter_left (ψ.scale c⁻¹) f hf hfsupp (d.repHG q), hflift, hscale]
    exact (inv_mul_cancel_left₀ hsne _).symm
  rw [hEq]
  exact hconv.const_mul (s : ℂ)⁻¹

/-- **Convergence of the orbital pairing on `𝔤⁰(F)`**: for strongly cuspidal `g` and a test
function `g'` on `𝔤⁰(F)`, `x ↦ ∫_{𝔤⁰(F)} g(x⁻¹ X x) g'(X) dX` is integrable on `G(F)/A_G(F)`.
Proved by scaling `g, g'` into a small descent neighbourhood, lifting to compactly supported
group test functions via `GGPData.exists_testFn_scusp_lift_orbital`, and invoking
`LitTF.bp_integrable_kernel_scusp`. -/
theorem integrable_orbitalIntegrand_lieZero (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (ψ : NontrivialAddChar F) {g g' : ↥d.lieZero → ℂ} (hg : d.IsLieScusp g) (hg' : IsTestFn g') :
    Integrable (fun x : d.GmodAG =>
      ∫ X : ↥d.lieZero, g (d.adLie0 (Quotient.out x)⁻¹ X) * g' X ∂d.measLie0 ψ) Measure.haar := by
  haveI := IsModuleTopology.toContinuousSMul F d.ambient
  obtain ⟨ω₀, hω₀, hlift⟩ := d.exists_testFn_scusp_lift_orbital hW hV ψ
  obtain ⟨ω, Ω₀, hD, hsmall⟩ := d.exists_isLieDescentNbhd hW hV hω₀
  obtain ⟨c, hc⟩ := exists_units_smul_subset (F := F) (E := ↥d.lieZero)
    (hg.1.2.union hg'.2) hD.isOpen hD.zero_mem
  set gc : ↥d.lieZero → ℂ := fun X => g ((c⁻¹ : F) • X)
  set g'c : ↥d.lieZero → ℂ := fun X => g' ((c⁻¹ : F) • X)
  have hgc : d.IsLieScusp gc := d.isLieScusp_scale hg c
  set eL : ↥d.lieZero ≃L[F] ↥d.lieZero := invSmulCLE c
  have hg'c : IsTestFn g'c :=
    ⟨hg'.1.comp_continuous (continuous_const_smul (c⁻¹ : F)),
      hg'.2.comp_homeomorph eL.toHomeomorph⟩
  have hsuppg : Function.support gc ⊆ ω := fun X hX => by
    have hsm := hc _ (Or.inl (subset_tsupport g hX))
    simpa [smul_smul] using hsm
  have hsuppg' : Function.support g'c ⊆ ω := fun X hX => by
    have hsm := hc _ (Or.inr (subset_tsupport g' hX))
    simpa [smul_smul] using hsm
  obtain ⟨f₀, f'₀, cvol, hcvolpos, hf₀, hf'₀, hcusp, horb⟩ :=
    hlift ω Ω₀ hD hsmall gc g'c hgc hsuppg hg'c hsuppg'
  have hintG := LitTF.bp_integrable_kernel_scusp d f₀ hf₀ hcusp f'₀ hf'₀
  obtain ⟨s, hspos, hscale⟩ := d.exists_pos_orbitalInner_lieZero_scale ψ g g' c
  have hcsne : ((cvol : ℂ) * (s : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hcvolpos.ne') (by exact_mod_cast hspos.ne')
  have hEq : (fun x : d.GmodAG =>
      ∫ X : ↥d.lieZero, g (d.adLie0 (Quotient.out x)⁻¹ X) * g' X ∂d.measLie0 ψ) =
      fun x : d.GmodAG => ((cvol : ℂ) * (s : ℂ))⁻¹ *
        ∫ y : ↥d.G, f₀ ((Quotient.out x)⁻¹ * y * Quotient.out x) * f'₀ y ∂Measure.haar := by
    funext x
    rw [horb (Quotient.out x), hscale (Quotient.out x), ← mul_assoc (cvol : ℂ)]
    exact (inv_mul_cancel_left₀ hcsne _).symm
  rw [hEq]
  exact hintG.const_mul ((cvol : ℂ) * (s : ℂ))⁻¹

end GGPData

/-! ## 3. Convergence on an arbitrary `LuoDatum` -/

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-- **Convergence of `J^Lie(f)` on `so(W) ⊕ so(V)`**: for any strongly cuspidal `f`, any Haar
measures `μG`, `μH`, any additive Haar measure `μ𝔥` on `𝔥(F)`, and any Weil measure `m` on
`H̄(F)\Ḡ(F)`, `K^Lie(f, ·)` is `m`-integrable.
The proof uses `distribJ_convergent`, which depends on the unproved bound `kernelK_bound_scusp`
(a `sorry`); this theorem inherits that dependency. -/
theorem integrable_kernelLie_of_isScusp (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F)
    (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure]
    (μH : Measure ↥L.Hbar) [μH.IsHaarMeasure]
    (μ𝔥 : Measure ↥L.lieH) [μ𝔥.IsAddHaarMeasure]
    (m : Measure (CosetSpace L.Hbar.subtype))
    (hm : IsWeilMeasure L.Hbar.subtype μG μH m)
    {f : ↥L.lie → ℂ} (hf : L.IsScusp f) :
    Integrable (fun q => L.kernelLie ψ μ𝔥 f (CosetSpace.out L.Hbar.subtype q)) m :=
  L.integrable_kernelLie_of_toGGP hW hV ψ μG μH μ𝔥 m hm fun μG' _ μH' _ μ𝔥' _ m' hm' =>
    L.toGGP.integrable_kernelLie_luoOf_of_integrable ψ hW (L.not_isHypPlane_toGGP_QV hV)
      μG' μH' μ𝔥' m' hm'
      (L.toGGP.integrable_kernelLie_of_isLieScusp hW (L.not_isHypPlane_toGGP_QV hV) ψ
        (L.toGGP.isLieScusp_comp_toSO (L.isScusp_comp_toGGP hf)))

/-- **Convergence of the orbital pairing on `so(W) ⊕ so(V)`**: for strongly cuspidal `f` and a test
function `f'` on `𝔤(F)`, `x ↦ ∫_{𝔤(F)} f(x⁻¹ X x) f'(X) dX` is integrable on `Ḡ(F)` against any
Haar measure `μG`. -/
theorem integrable_orbitalIntegrand_of_isScusp (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    (ψ : NontrivialAddChar F) (μG : Measure ↥L.Gbar) [μG.IsHaarMeasure]
    {f f' : ↥L.lie → ℂ} (hf : L.IsScusp f) (hf' : IsTestFn f') :
    Integrable (fun x : ↥L.Gbar =>
      ∫ X : ↥L.lie, L.extFn f (L.conjInv x X) * f' X ∂L.measLie ψ) μG := by
  haveI := t2Space_of_moduleTopology F L.toGGP.ambient
  haveI := isTopologicalRing_of_moduleTopology F L.toGGP.ambient
  haveI := isTopologicalRing_of_moduleTopology F L.toGGP.luoOf.Amb
  have hf'pull : IsTestFn ((f' ∘ L.toGGPAlgEquivData.lieHomeomorph) ∘ L.toGGP.toSO) := by
    have h1 : IsTestFn (f' ∘ L.toGGPAlgEquivData.lieHomeomorph) :=
      ⟨hf'.1.comp_continuous L.toGGPAlgEquivData.lieHomeomorph.continuous,
        hf'.2.comp_homeomorph L.toGGPAlgEquivData.lieHomeomorph⟩
    exact ⟨h1.1.comp_continuous L.toGGP.toSOCLE.continuous,
      h1.2.comp_homeomorph L.toGGP.toSOCLE.toHomeomorph⟩
  exact L.integrable_orbitalIntegrand_of_toGGP ψ μG fun μG' _ =>
    L.toGGP.integrable_orbitalIntegrand_luoOf_of_integrable ψ hW (L.not_isHypPlane_toGGP_QV hV) μG'
      (L.toGGP.integrable_orbitalIntegrand_lieZero hW (L.not_isHypPlane_toGGP_QV hV) ψ
        (L.toGGP.isLieScusp_comp_toSO (L.isScusp_comp_toGGP hf)) hf'pull)

end LuoDatum

end GSpinGGP
