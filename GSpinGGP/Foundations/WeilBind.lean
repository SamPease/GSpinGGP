/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceMeasurable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The Weil measure on a graph quotient, in stages

Let `A`, `B` be locally compact, Hausdorff, second countable groups, `S ≤ B` a closed subgroup and
`ρ : S → A` a continuous homomorphism. The graph `{(ρ s, s)}` is a closed subgroup of `A × B`
(`isClosedEmbedding_prod_subtype`), with coset space `{(ρ s, s)}\(A × B)`. Over each point
`q'` of `S\B` lies a copy of `A`, namely `a ↦ [a, out q']`. Pushing a left Haar measure `μA` on `A`
forward along these maps and integrating against a Weil measure `m'` on `S\B` gives the measure

  `m'.bind (q' ↦ μA.map (a ↦ [a, out q']))`

on `{(ρ s, s)}\(A × B)`. This file shows that it is a Weil measure for `μA × μB` and `μS`
(`IsWeilMeasure.bind_graph`), so by uniqueness it is *the* Weil measure
(`IsWeilMeasure.eq_bind_graph`).
Integrating against the composite measure (Mathlib's kernel composition) then gives the formula

  `∫_{{(ρ s, s)}\(A × B)} Φ = ∫_{S\B} ∫_A Φ(a, out q') dμA(a) dm'(q')`

for every left-invariant `Φ` whose function on the quotient is integrable, together with the
integrability of the inner integral (`integral_cosetSpace_graph`). No density argument is needed.

## Main statements

* `IsWeilMeasure.lintegral_eq`: the Weil formula for nonnegative `φ ∈ C_c(Γ)` in `lintegral` form;
* `isWeilMeasure_of_lintegral_eq`: conversely, the `lintegral` form for nonnegative `φ ∈ C_c(Γ)`
  implies the Weil formula;
* `measurable_graphFibre`, `IsWeilMeasure.bind_graph`, `IsWeilMeasure.eq_bind_graph`,
  `integral_cosetSpace_graph`.
-/

open MeasureTheory Topology ProbabilityTheory
open scoped ENNReal

namespace GSpinGGP

section General

variable {S Γ : Type*} [Group S] [Group Γ]

/-- The `lintegral` form of `integral_fibre_eq_of_rel`: the fibre `lintegral` is independent of
the representative, for right-invariant `μ`. -/
theorem lintegral_fibre_eq_of_rel [MeasurableSpace S] [MeasurableMul S] (ι : S →* Γ)
    (μ : Measure S) [μ.IsMulRightInvariant] (f : Γ → ℝ≥0∞) {γ γ' : Γ}
    (h : QuotientGroup.rightRel ι.range γ γ') :
    ∫⁻ s, f (ι s * γ') ∂μ = ∫⁻ s, f (ι s * γ) ∂μ := by
  obtain ⟨s₀, rfl⟩ := (CosetSpace.rel_iff ι γ γ').1 h
  have : (fun s => f (ι s * (ι s₀ * γ))) = fun s => (fun t => f (ι t * γ)) (s * s₀) := by
    funext s; simp [mul_assoc]
  rw [this, lintegral_mul_right_eq_self (fun t => f (ι t * γ)) s₀]

/-- The fibre `lintegral` at the chosen representative `out (mk γ)` equals the one at `γ`. -/
theorem lintegral_fibre_out_mk [MeasurableSpace S] [MeasurableMul S] (ι : S →* Γ)
    (μ : Measure S) [μ.IsMulRightInvariant] (f : Γ → ℝ≥0∞) (γ : Γ) :
    ∫⁻ s, f (ι s * CosetSpace.out ι (CosetSpace.mk ι γ)) ∂μ = ∫⁻ s, f (ι s * γ) ∂μ :=
  (lintegral_fibre_eq_of_rel ι μ f (CosetSpace.rel_out_mk ι γ)).symm

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [TopologicalSpace S] [IsTopologicalGroup S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {ι : S →* Γ} {ν : Measure Γ} {μ : Measure S} {m : Measure (CosetSpace ι)}

/-- For measurable `f ≥ 0` on `Γ`, the fibre `lintegral` `q ↦ ∫⁻ s, f (ι s * out q) dμ` is
measurable on `ι(S)\Γ` (`ι(S)` closed, `μ` right invariant and s-finite). -/
theorem measurable_lintegral_fibre (hemb : IsClosedEmbedding ι) [μ.IsMulRightInvariant]
    [SFinite μ] {f : Γ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : CosetSpace ι => ∫⁻ s, f (ι s * CosetSpace.out ι q) ∂μ := by
  have : IsClosed (ι.range : Set Γ) := by rw [MonoidHom.coe_range]; exact hemb.isClosed_range
  refine CosetSpace.measurable_comp_out ι (G := fun x => ∫⁻ s, f (ι s * x) ∂μ) ?_ fun t x => ?_
  · have hc : Continuous fun p : Γ × S => ι p.2 * p.1 :=
      (hemb.continuous.comp continuous_snd).mul continuous_fst
    exact (hf.comp hc.measurable).lintegral_prod_right'
  · exact lintegral_fibre_eq_of_rel ι μ f ((CosetSpace.rel_iff ι x (ι t * x)).2 ⟨t, rfl⟩)

omit [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ] [IsTopologicalGroup S]
  [SecondCountableTopology S] in
/-- **The Weil formula for nonnegative `φ ∈ C_c(Γ)`, in `lintegral` form.** -/
theorem IsWeilMeasure.lintegral_eq (hemb : IsClosedEmbedding ι)
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    (h : IsWeilMeasure ι ν μ m) (φ : Γ → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : 0 ≤ φ) :
    ∫⁻ g, ENNReal.ofReal (φ g) ∂ν =
      ∫⁻ q, ∫⁻ s, ENNReal.ofReal (φ (ι s * CosetSpace.out ι q)) ∂μ ∂m := by
  -- each fibre function is continuous with compact support on `S`
  have hfib : ∀ γ : Γ, Integrable (fun s => φ (ι s * γ)) μ := fun γ => by
    have he : IsClosedEmbedding fun s : S => ι s * γ :=
      (Homeomorph.mulRight γ).isClosedEmbedding.comp hemb
    exact (hφ.comp he.continuous).integrable_of_hasCompactSupport
      (hφc.comp_isClosedEmbedding he)
  have hinner : ∀ q : CosetSpace ι, ∫⁻ s, ENNReal.ofReal (φ (ι s * CosetSpace.out ι q)) ∂μ =
      ENNReal.ofReal (∫ s, φ (ι s * CosetSpace.out ι q) ∂μ) := fun q =>
    (ofReal_integral_eq_lintegral_ofReal (hfib _) (Filter.Eventually.of_forall
      fun s => hφ0 _)).symm
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_of_hasCompactSupport hφc)
    (Filter.Eventually.of_forall hφ0)]
  by_cases h0 : ∫ g, φ g ∂ν = 0
  · -- then `φ = 0`, since `ν` is positive on open sets
    have hφz : φ = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
      exact (hφ.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφc hφ0 hx).ne' h0
    simp [hφz]
  · have hF : Integrable (fun q : CosetSpace ι => ∫ s, φ (ι s * CosetSpace.out ι q) ∂μ) m :=
      Integrable.of_integral_ne_zero (by rwa [← h φ hφ hφc])
    rw [h φ hφ hφc, ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall
      fun q => integral_nonneg fun s => hφ0 _)]

/-- **The `lintegral` form of the Weil formula for nonnegative `φ ∈ C_c(Γ)` implies the Weil
formula.** -/
theorem isWeilMeasure_of_lintegral_eq (hemb : IsClosedEmbedding ι) [IsFiniteMeasureOnCompacts ν]
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (h : ∀ φ : Γ → ℝ, Continuous φ → HasCompactSupport φ → 0 ≤ φ →
      ∫⁻ g, ENNReal.ofReal (φ g) ∂ν =
        ∫⁻ q, ∫⁻ s, ENNReal.ofReal (φ (ι s * CosetSpace.out ι q)) ∂μ ∂m) :
    IsWeilMeasure ι ν μ m := by
  have hfib : ∀ (ψ : Γ → ℝ), Continuous ψ → HasCompactSupport ψ → ∀ γ : Γ,
      Integrable (fun s => ψ (ι s * γ)) μ := fun ψ hψ hψc γ => by
    have he : IsClosedEmbedding fun s : S => ι s * γ :=
      (Homeomorph.mulRight γ).isClosedEmbedding.comp hemb
    exact (hψ.comp he.continuous).integrable_of_hasCompactSupport
      (hψc.comp_isClosedEmbedding he)
  -- the nonnegative case
  have key : ∀ ψ : Γ → ℝ, Continuous ψ → HasCompactSupport ψ → 0 ≤ ψ →
      Integrable (fun q : CosetSpace ι => ∫ s, ψ (ι s * CosetSpace.out ι q) ∂μ) m ∧
        ∫ g, ψ g ∂ν = ∫ q, ∫ s, ψ (ι s * CosetSpace.out ι q) ∂μ ∂m := by
    intro ψ hψ hψc hψ0
    set F : CosetSpace ι → ℝ := fun q => ∫ s, ψ (ι s * CosetSpace.out ι q) ∂μ
    have hF0 : ∀ q, 0 ≤ F q := fun q => integral_nonneg fun s => hψ0 _
    have hinner : ∀ q, ENNReal.ofReal (F q) =
        ∫⁻ s, ENNReal.ofReal (ψ (ι s * CosetSpace.out ι q)) ∂μ := fun q =>
      ofReal_integral_eq_lintegral_ofReal (hfib ψ hψ hψc _)
        (Filter.Eventually.of_forall fun s => hψ0 _)
    have hFm : Measurable F := by
      have : F = fun q => (∫⁻ s, ENNReal.ofReal (ψ (ι s * CosetSpace.out ι q)) ∂μ).toReal := by
        funext q; rw [← hinner, ENNReal.toReal_ofReal (hF0 q)]
      rw [this]
      exact (measurable_lintegral_fibre hemb
        (ENNReal.measurable_ofReal.comp hψ.measurable)).ennreal_toReal
    have hlin : ∫⁻ q, ENNReal.ofReal (F q) ∂m = ∫⁻ g, ENNReal.ofReal (ψ g) ∂ν := by
      simp_rw [hinner]; exact (h ψ hψ hψc hψ0).symm
    have hfin : ∫⁻ g, ENNReal.ofReal (ψ g) ∂ν < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hψ.integrable_of_hasCompactSupport hψc)
        (Filter.Eventually.of_forall hψ0)]
      exact ENNReal.ofReal_lt_top
    have hFi : Integrable F m :=
      ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall hF0)).2 (hlin ▸ hfin)⟩
    refine ⟨hFi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hψ0)
        hψ.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0)
        hFm.aestronglyMeasurable, hlin]
  intro φ hφ hφc
  have hpc : Continuous fun x => max (φ x) 0 := hφ.max continuous_const
  have hnc : Continuous fun x => max (-φ x) 0 := hφ.neg.max continuous_const
  have hps : HasCompactSupport fun x => max (φ x) 0 :=
    hφc.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hns : HasCompactSupport fun x => max (-φ x) 0 :=
    hφc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hp := key _ hpc hps fun x => le_max_right _ _
  have hn := key _ hnc hns fun x => le_max_right _ _
  have hsplit : ∀ x, max (φ x) 0 - max (-φ x) 0 = φ x := fun x => max_zero_sub_eq_self _
  calc ∫ g, φ g ∂ν = ∫ g, (max (φ g) 0 - max (-φ g) 0) ∂ν := by simp_rw [hsplit]
    _ = ∫ g, max (φ g) 0 ∂ν - ∫ g, max (-φ g) 0 ∂ν :=
        integral_sub (hpc.integrable_of_hasCompactSupport hps)
          (hnc.integrable_of_hasCompactSupport hns)
    _ = ∫ q, (∫ s, max (φ (ι s * CosetSpace.out ι q)) 0 ∂μ -
          ∫ s, max (-φ (ι s * CosetSpace.out ι q)) 0 ∂μ) ∂m := by
        rw [hp.2, hn.2, integral_sub hp.1 hn.1]
    _ = ∫ q, ∫ s, φ (ι s * CosetSpace.out ι q) ∂μ ∂m := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        dsimp only
        rw [← integral_sub (hfib _ hpc hps _) (hfib _ hnc hns _)]
        simp_rw [hsplit]

end General

section Graph

variable {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [LocallyCompactSpace A] [LocallyCompactSpace B]
  [T2Space A] [T2Space B] [SecondCountableTopology A] [SecondCountableTopology B]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
  {S : Subgroup B} [MeasurableSpace ↥S] [BorelSpace ↥S] {ρ : ↥S →* A}

omit [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace ↥S] [BorelSpace ↥S] in
/-- The fibre measures `q' ↦ μA.map (a ↦ [a, out q'])` of `{(ρ s, s)}\(A × B)` over `S\B` form a
measurable map (`μA` left invariant and s-finite; no continuity of `ρ` is needed). -/
theorem measurable_graphFibre (hS : IsClosed (S : Set B)) (μA : Measure A)
    [μA.IsMulLeftInvariant] [SFinite μA] :
    Measurable fun q' : CosetSpace S.subtype =>
      μA.map fun a => CosetSpace.mk (ρ.prod S.subtype) (a, CosetSpace.out S.subtype q') := by
  have : IsClosed (S.subtype.range : Set B) := by rwa [S.range_subtype]
  set ι := ρ.prod S.subtype
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hT : MeasurableSet (CosetSpace.mk ι ⁻¹' E) := CosetSpace.measurable_mk ι hE
  have hap : ∀ q' : CosetSpace S.subtype,
      (μA.map fun a => CosetSpace.mk ι (a, CosetSpace.out S.subtype q')) E =
        μA ((fun a => (a, CosetSpace.out S.subtype q')) ⁻¹' (CosetSpace.mk ι ⁻¹' E)) :=
    fun q' => Measure.map_apply ((CosetSpace.measurable_mk ι).comp measurable_prodMk_right) hE
  simp_rw [hap]
  refine CosetSpace.measurable_comp_out S.subtype
    (G := fun b => μA ((fun a => (a, b)) ⁻¹' (CosetSpace.mk ι ⁻¹' E)))
    (measurable_measure_prodMk_right hT) fun s b => ?_
  have hpre : (fun a => (a, S.subtype s * b)) ⁻¹' (CosetSpace.mk ι ⁻¹' E) =
      (fun a => (ρ s)⁻¹ * a) ⁻¹' ((fun a => (a, b)) ⁻¹' (CosetSpace.mk ι ⁻¹' E)) := by
    ext a
    simp only [Set.mem_preimage]
    rw [show CosetSpace.mk ι ((ρ s)⁻¹ * a, b) = CosetSpace.mk ι (a, S.subtype s * b) from
      (CosetSpace.mk_eq_mk_iff ι _ _).2 ((CosetSpace.rel_iff ι _ _).2
        ⟨s, by simp [ι]⟩)]
  rw [hpre, measure_preimage_mul]

/-- The `lintegral` identity behind `IsWeilMeasure.bind_graph`, for nonnegative `φ ∈ C_c`. -/
theorem lintegral_bind_graph (hS : IsClosed (S : Set B)) (hρ : Continuous ρ)
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    {m' : Measure (CosetSpace S.subtype)} (hm' : IsWeilMeasure S.subtype μB μS m')
    (φ : A × B → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφ0 : 0 ≤ φ) :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂(μA.prod μB) =
      ∫⁻ q, ∫⁻ s, ENNReal.ofReal (φ (ρ.prod S.subtype s * CosetSpace.out (ρ.prod S.subtype) q))
        ∂μS ∂(m'.bind fun q' => μA.map fun a =>
          CosetSpace.mk (ρ.prod S.subtype) (a, CosetSpace.out S.subtype q')) := by
  have : LocallyCompactSpace ↥S := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology ↥S := TopologicalSpace.Subtype.secondCountableTopology _
  set ι := ρ.prod S.subtype
  have hemb : IsClosedEmbedding ι := isClosedEmbedding_prod_subtype hS hρ
  set f : A × B → ℝ≥0∞ := fun x => ENNReal.ofReal (φ x)
  have hfc : Continuous f := ENNReal.continuous_ofReal.comp hφ
  have hκ := measurable_graphFibre (ρ := ρ) hS μA
  have hg : Measurable fun q => ∫⁻ s, f (ι s * CosetSpace.out ι q) ∂μS :=
    measurable_lintegral_fibre hemb hfc.measurable
  rw [Measure.lintegral_bind hκ.aemeasurable hg.aemeasurable]
  -- the fibre over `q'`: unfold the push-forward, then swap the integrals over `A` and `S`
  have h1 : ∀ q' : CosetSpace S.subtype,
      ∫⁻ q, (∫⁻ s, f (ι s * CosetSpace.out ι q) ∂μS) ∂(μA.map fun a =>
          CosetSpace.mk ι (a, CosetSpace.out S.subtype q')) =
        ∫⁻ s, ∫⁻ a, f (ρ s * a, S.subtype s * CosetSpace.out S.subtype q') ∂μA ∂μS := by
    intro q'
    rw [lintegral_map hg (g := fun a => CosetSpace.mk ι (a, CosetSpace.out S.subtype q'))
      ((CosetSpace.measurable_mk ι).comp measurable_prodMk_right)]
    simp_rw [lintegral_fibre_out_mk ι μS f]
    refine lintegral_lintegral_swap (Continuous.aemeasurable ?_)
    exact hfc.comp ((hemb.continuous.comp continuous_snd).mul
      (continuous_fst.prodMk continuous_const))
  -- left invariance of `μA` removes `ρ s`
  have h2 : ∀ (q' : CosetSpace S.subtype) (s : ↥S),
      ∫⁻ a, f (ρ s * a, S.subtype s * CosetSpace.out S.subtype q') ∂μA =
        ∫⁻ a, f (a, S.subtype s * CosetSpace.out S.subtype q') ∂μA := fun q' s =>
    lintegral_mul_left_eq_self (fun a => f (a, S.subtype s * CosetSpace.out S.subtype q')) (ρ s)
  refine Eq.trans ?_ (lintegral_congr fun q' =>
    (h1 q').trans (lintegral_congr fun s => h2 q' s)).symm
  -- the partial integral `ψ y = ∫ φ(a, y) dμA` is in `C_c(B)`
  set ψ : B → ℝ := fun y => ∫ a, φ (a, y) ∂μA
  have hfib : ∀ y : B, Integrable (fun a => φ (a, y)) μA := fun y => by
    have he : IsClosedEmbedding fun a : A => (a, y) :=
      ⟨isEmbedding_prodMkLeft y, by
        convert isClosed_univ.prod (isClosed_singleton (x := y)) using 1
        ext ⟨a, b⟩; simp [eq_comm]⟩
    exact (hφ.comp he.continuous).integrable_of_hasCompactSupport (hφc.comp_isClosedEmbedding he)
  have hzero : ∀ a y, φ (a, y) ≠ 0 → (a, y) ∈ tsupport φ := fun a y h =>
    subset_tsupport φ (Function.mem_support.2 h)
  have hψ : Continuous ψ := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support (f := fun y a => φ (a, y))
      (hφc.image continuous_fst) (hφ.comp continuous_swap).continuousOn fun y a _ ha => ?_
    by_contra h
    exact ha ⟨_, hzero a y h, rfl⟩
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (hφc.image continuous_snd) fun y hy => ?_
    have : (fun a => φ (a, y)) = 0 := funext fun a => by
      by_contra h
      exact hy ⟨_, hzero a y h, rfl⟩
    simp only [ψ, this]
    exact integral_zero A ℝ
  have hψ0 : 0 ≤ ψ := fun y => integral_nonneg fun a => hφ0 _
  have hΨ : ∀ y, ∫⁻ a, f (a, y) ∂μA = ENNReal.ofReal (ψ y) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hfib y)
      (Filter.Eventually.of_forall fun a => hφ0 _)).symm
  simp_rw [hΨ]
  rw [← hm'.lintegral_eq hS.isClosedEmbedding_subtypeVal ψ hψ hψc hψ0]
  simp_rw [← hΨ]
  exact lintegral_prod_symm' f hfc.measurable

/-- **The candidate is a Weil measure** (the `C_c` formula in stages): for a Weil measure `m'` on
`S\B`, the measure `m'.bind (q' ↦ μA.map (a ↦ [a, out q']))` is a Weil measure on
`{(ρ s, s)}\(A × B)` for `μA × μB` and `μS`. -/
theorem IsWeilMeasure.bind_graph (hS : IsClosed (S : Set B)) (hρ : Continuous ρ)
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    {m' : Measure (CosetSpace S.subtype)} (hm' : IsWeilMeasure S.subtype μB μS m') :
    IsWeilMeasure (ρ.prod S.subtype) (μA.prod μB) μS
      (m'.bind fun q' => μA.map fun a =>
        CosetSpace.mk (ρ.prod S.subtype) (a, CosetSpace.out S.subtype q')) := by
  have : LocallyCompactSpace ↥S := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology ↥S := TopologicalSpace.Subtype.secondCountableTopology _
  exact isWeilMeasure_of_lintegral_eq (isClosedEmbedding_prod_subtype hS hρ)
    fun φ hφ hφc hφ0 => lintegral_bind_graph hS hρ μA μB μS hm' φ hφ hφc hφ0

/-- **The Weil measure on `{(ρ s, s)}\(A × B)` disintegrates over `S\B`**: it is
`m'.bind (q' ↦ μA.map (a ↦ [a, out q']))` for the Weil measure `m'` on `S\B`. -/
theorem IsWeilMeasure.eq_bind_graph (hS : IsClosed (S : Set B)) (hρ : Continuous ρ)
    (μA : Measure A) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
    (μB : Measure B) [μB.IsHaarMeasure] [μB.IsMulRightInvariant]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    {m : Measure (CosetSpace (ρ.prod S.subtype))} {m' : Measure (CosetSpace S.subtype)}
    (hm : IsWeilMeasure (ρ.prod S.subtype) (μA.prod μB) μS m)
    (hm' : IsWeilMeasure S.subtype μB μS m') :
    m = m'.bind fun q' => μA.map fun a =>
      CosetSpace.mk (ρ.prod S.subtype) (a, CosetSpace.out S.subtype q') := by
  have : LocallyCompactSpace ↥S := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology ↥S := TopologicalSpace.Subtype.secondCountableTopology _
  have hemb := isClosedEmbedding_prod_subtype hS hρ
  exact hm.unique hemb.continuous hemb (hm'.bind_graph hS hρ μA μB μS)

/-- **The Weil formula in stages for integrable invariant functions.** For `Φ` on `A × B`, left
invariant under the graph `{(ρ s, s)}` and with `q ↦ Φ (out q)` integrable for the Weil measure
`m` on `{(ρ s, s)}\(A × B)`: the function `q' ↦ ∫_A Φ(a, out q') dμA` is integrable for the Weil
measure `m'` on `S\B`, and

  `∫_{{(ρ s, s)}\(A × B)} Φ(out q) dm(q) = ∫_{S\B} ∫_A Φ(a, out q') dμA(a) dm'(q')`. -/
theorem integral_cosetSpace_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : IsClosed (S : Set B)) (hρ : Continuous ρ)
    (μA : Measure A) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
    (μB : Measure B) [μB.IsHaarMeasure] [μB.IsMulRightInvariant]
    (μS : Measure ↥S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    {m : Measure (CosetSpace (ρ.prod S.subtype))} {m' : Measure (CosetSpace S.subtype)}
    (hm : IsWeilMeasure (ρ.prod S.subtype) (μA.prod μB) μS m)
    (hm' : IsWeilMeasure S.subtype μB μS m')
    (Φ : A × B → E) (hΦm : StronglyMeasurable Φ)
    (hΦ : ∀ (s : ↥S) x, Φ ((ρ s, (s : B)) * x) = Φ x)
    (hint : Integrable (fun q => Φ (CosetSpace.out (ρ.prod S.subtype) q)) m) :
    Integrable (fun q' => ∫ a, Φ (a, CosetSpace.out S.subtype q') ∂μA) m' ∧
      ∫ q, Φ (CosetSpace.out (ρ.prod S.subtype) q) ∂m =
        ∫ q', ∫ a, Φ (a, CosetSpace.out S.subtype q') ∂μA ∂m' := by
  have hemb : IsClosedEmbedding (ρ.prod S.subtype) := isClosedEmbedding_prod_subtype hS hρ
  have : IsClosed ((ρ.prod S.subtype).range : Set (A × B)) := by
    rw [MonoidHom.coe_range]; exact hemb.isClosed_range
  -- the fibre measures form a kernel, and `m` is its composite with `m'`
  let κ : Kernel (CosetSpace S.subtype) (CosetSpace (ρ.prod S.subtype)) :=
    ⟨fun q' => μA.map fun a =>
      CosetSpace.mk (ρ.prod S.subtype) (a, CosetSpace.out S.subtype q'),
      measurable_graphFibre (ρ := ρ) hS μA⟩
  have hmeq : m = κ ∘ₘ m' := hm.eq_bind_graph hS hρ μA μB μS hm'
  have hG : StronglyMeasurable fun q => Φ (CosetSpace.out (ρ.prod S.subtype) q) :=
    CosetSpace.stronglyMeasurable_comp_out (ρ.prod S.subtype) hΦm hΦ
  have hfib : ∀ q', ∫ q, Φ (CosetSpace.out (ρ.prod S.subtype) q) ∂κ q' =
      ∫ a, Φ (a, CosetSpace.out S.subtype q') ∂μA := by
    intro q'
    refine (integral_map ((CosetSpace.measurable_mk (ρ.prod S.subtype)).comp
      measurable_prodMk_right).aemeasurable hG.aestronglyMeasurable).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun a => ?_))
    obtain ⟨s, hs⟩ := CosetSpace.exists_out_mk (ρ.prod S.subtype)
      (a, CosetSpace.out S.subtype q')
    exact (hΦ s _).symm.trans (congrArg Φ hs.symm)
  rw [hmeq, Measure.comp_eq_comp_const_apply] at hint ⊢
  have h1 := hint.integral_comp
  rw [Kernel.const_apply] at h1
  refine ⟨h1.congr (Filter.Eventually.of_forall hfib), ?_⟩
  rw [Kernel.integral_comp hint, Kernel.const_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall hfib)

end Graph

end GSpinGGP
