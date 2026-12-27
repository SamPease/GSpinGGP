/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceTranslate
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Integration in stages over coset spaces

Let `ι : S → B` and `j : B → Γ` be closed embeddings of locally compact, Hausdorff, second countable
groups, all three unimodular, with Haar measures `μS`, `μB`, `ν`. Over each point `q` of `B\Γ` lies
a copy of `S\B` in `S\Γ`, namely `p ↦ [j(out p) · out q]`. This file shows that the Weil measure on
`S\Γ` is obtained from those on `S\B` and `B\Γ` by integrating along these fibres
(`IsWeilMeasure.eq_bind_stages`), and deduces

  `∫_{S\Γ} φ = ∫_{B\Γ} ∫_{S\B} φ[j(out p) · out q] dp dq`

for every integrable `φ` on `S\Γ` with values in a normed space, together with the integrability of
the inner function on almost every fibre and of the inner integral (`integral_cosetSpace_stages`).
For measurable `φ ≥ 0` the formula holds without integrability (`lintegral_cosetSpace_stages`), so a
strongly measurable `φ` whose norm has a finite iterated integral is integrable
(`integrable_of_lintegral_stages_lt_top`); `stronglyMeasurable_integral_of_comp_surjective` gives
the measurability of functions defined by integrals over a quotient.  Bourbaki, *Intégration*,
VII §2 no. 8.

`WeilBind.lean` treats the graph of a homomorphism in a product, where the fibres are identified
with a group.
-/

open MeasureTheory Topology ProbabilityTheory
open scoped ENNReal

namespace GSpinGGP

/-- **Measurability of a partial integral on quotients**: if `p : A → C` and `q : B → D` are
continuous surjections and `(a, b) ↦ H (p a) (q b)` is measurable, then `c ↦ ∫ H c y dμ(y)` is
strongly measurable (Souslin, `measurable_iff_comp_prodMap_of_surjective`). -/
theorem stronglyMeasurable_integral_of_comp_surjective {A B C D : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    [TopologicalSpace C] [T2Space C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    [TopologicalSpace D] [T2Space D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : A → C} {q : B → D} (hp : Continuous p)
    (hps : Function.Surjective p) (hq : Continuous q) (hqs : Function.Surjective q)
    {H : C → D → E} (hH : Measurable fun z : A × B => H (p z.1) (q z.2)) (μ : Measure D)
    [SFinite μ] : StronglyMeasurable fun c => ∫ y, H c y ∂μ := by
  have : Measurable (Function.uncurry H) :=
    (measurable_iff_comp_prodMap_of_surjective hp.measurable hps hq.measurable hqs).2 hH
  exact this.stronglyMeasurable.integral_prod_right

section Stages

variable {S B Γ : Type*} [Group S] [Group B] [Group Γ]
  [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  {ι : S →* B} {j : B →* Γ}
  {μS : Measure S} [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
  {μB : Measure B} [μB.IsHaarMeasure] [μB.IsMulRightInvariant]
  {ν : Measure Γ} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {m : Measure (CosetSpace (j.comp ι))} {m₁ : Measure (CosetSpace ι)}
  {m₂ : Measure (CosetSpace j)}

omit [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] in
/-- The class of `j b · x` in `S\Γ` depends only on the class of `b` in `S\B`. -/
theorem CosetSpace.mk_comp_out_mk_mul (ι : S →* B) (j : B →* Γ) (b : B) (x : Γ) :
    CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι (CosetSpace.mk ι b)) * x) =
      CosetSpace.mk (j.comp ι) (j b * x) := by
  obtain ⟨s, hs⟩ := CosetSpace.exists_out_mk ι b
  refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((CosetSpace.rel_iff _ _ _).2 ⟨s, ?_⟩)
  conv_lhs => rw [hs]
  simp [mul_assoc]

omit [T2Space S] [IsTopologicalGroup S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] in
/-- The map `(x, p) ↦ [j(out p) · x]` from `Γ × S\B` to `S\Γ` is measurable. -/
private theorem measurable_stagesMap (hι : IsClosedEmbedding ι) (hj : Continuous j) :
    Measurable fun z : Γ × CosetSpace ι =>
      CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι z.2) * z.1) := by
  have : IsClosed (ι.range : Set B) := by rw [MonoidHom.coe_range]; exact hι.isClosed_range
  refine (measurable_iff_comp_prodMap_of_surjective (f := (id : Γ → Γ)) measurable_id
    Function.surjective_id (CosetSpace.measurable_mk ι)
    fun q => ⟨CosetSpace.out ι q, CosetSpace.mk_out ι q⟩).2 ?_
  have he : (fun z : Γ × CosetSpace ι =>
      CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι z.2) * z.1)) ∘
        Prod.map id (CosetSpace.mk ι) = fun z => CosetSpace.mk (j.comp ι) (j z.2 * z.1) :=
    funext fun z => CosetSpace.mk_comp_out_mk_mul ι j z.2 z.1
  rw [he]
  exact (CosetSpace.measurable_mk _).comp
    ((hj.comp continuous_snd).mul continuous_fst).measurable

omit [T2Space S] [IsTopologicalGroup S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] in
/-- For fixed `x`, the map `p ↦ [j(out p) · x]` from `S\B` to `S\Γ` is measurable. -/
private theorem measurable_stagesMap_right (hι : IsClosedEmbedding ι) (hj : Continuous j) (x : Γ) :
    Measurable fun p : CosetSpace ι =>
      CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * x) :=
  (measurable_stagesMap hι hj).comp measurable_prodMk_left

/-- **Right translation by `b ∈ B` preserves a Weil measure on `S\B`** when `B` is unimodular. -/
theorem IsWeilMeasure.measurePreserving_mulRight
    (hι : IsClosedEmbedding ι) (h₁ : IsWeilMeasure ι μB μS m₁) (b : B) :
    MeasurePreserving (CosetSpace.mulRight ι b) m₁ m₁ :=
  ⟨(CosetSpace.mulRight ι b).continuous.measurable,
    (h₁.unique hι.continuous hι (h₁.map_mulRight b)).symm⟩

/-- The fibre measures `q ↦ (p ↦ [j(out p) · out q])_* m₁` of `S\Γ` over `B\Γ` form a measurable
map, for a Weil measure `m₁` on `S\B`. -/
theorem IsWeilMeasure.measurable_stagesFibre (hι : IsClosedEmbedding ι) (hj : IsClosedEmbedding j)
    (h₁ : IsWeilMeasure ι μB μS m₁) :
    Measurable fun q : CosetSpace j => m₁.map fun p =>
      CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q) := by
  have : IsClosed (ι.range : Set B) := by rw [MonoidHom.coe_range]; exact hι.isClosed_range
  have : IsClosed (j.range : Set Γ) := by rw [MonoidHom.coe_range]; exact hj.isClosed_range
  have := h₁.isFiniteMeasureOnCompacts hι.continuous hι
  have hM := measurable_stagesMap hι hj.continuous
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hap : ∀ q : CosetSpace j, (m₁.map fun p =>
      CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q)) E =
        m₁ ((fun p => CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) *
          CosetSpace.out j q)) ⁻¹' E) := fun q =>
    Measure.map_apply (measurable_stagesMap_right hι hj.continuous _) hE
  simp_rw [hap]
  refine CosetSpace.measurable_comp_out j (G := fun x => m₁ ((fun p =>
    CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * x)) ⁻¹' E))
    (measurable_measure_prodMk_left (hM hE)) fun b x => ?_
  -- replacing `x` by `j b · x` is right translation by `b` on `S\B`, which preserves `m₁`
  have hinv : m₁.map (CosetSpace.mulRight ι b) = m₁ := (h₁.measurePreserving_mulRight hι b).map_eq
  conv_rhs => rw [← hinv, Measure.map_apply (CosetSpace.mulRight ι b).continuous.measurable
    (measurable_stagesMap_right hι hj.continuous x hE)]
  congr 1
  ext p
  induction p using CosetSpace.ind with
  | h c =>
    simp only [Set.mem_preimage, CosetSpace.mulRight_mk, CosetSpace.mk_comp_out_mk_mul, map_mul,
      mul_assoc]

omit [ν.IsMulRightInvariant] in
/-- **Weil measures in stages**: for Weil measures `m₁` on `S\B` and `m₂` on `B\Γ`, integrating the
fibre measures `(p ↦ [j(out p) · out q])_* m₁` against `m₂` gives a Weil measure on `S\Γ`. -/
theorem IsWeilMeasure.bind_stages (hι : IsClosedEmbedding ι) (hj : IsClosedEmbedding j)
    (h₁ : IsWeilMeasure ι μB μS m₁) (h₂ : IsWeilMeasure j ν μB m₂) :
    IsWeilMeasure (j.comp ι) ν μS (m₂.bind fun q => m₁.map fun p =>
      CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q)) := by
  have hemb : IsClosedEmbedding (j.comp ι) := hj.comp hι
  refine isWeilMeasure_of_lintegral_eq hemb fun φ hφ _ _ => ?_
  set f : Γ → ℝ≥0∞ := fun x => ENNReal.ofReal (φ x)
  have hf : Measurable f := (ENNReal.continuous_ofReal.comp hφ).measurable
  have hg := measurable_lintegral_fibre (μ := μS) hemb hf
  rw [Measure.lintegral_bind (h₁.measurable_stagesFibre hι hj).aemeasurable hg.aemeasurable,
    h₂.lintegral_eq_of_measurable hj hf]
  refine lintegral_congr fun q => ?_
  rw [lintegral_map hg (measurable_stagesMap_right hι hj.continuous _),
    h₁.lintegral_eq_of_measurable hι (f := fun b => f (j b * CosetSpace.out j q))
      (hf.comp (hj.continuous.mul continuous_const).measurable)]
  refine lintegral_congr fun p => ?_
  rw [lintegral_fibre_out_mk]
  simp [mul_assoc]

/-- **The Weil measure on `S\Γ` disintegrates over `B\Γ`**, with the Weil measure on `S\B` on the
fibres. -/
theorem IsWeilMeasure.eq_bind_stages (hι : IsClosedEmbedding ι) (hj : IsClosedEmbedding j)
    (h : IsWeilMeasure (j.comp ι) ν μS m)
    (h₁ : IsWeilMeasure ι μB μS m₁) (h₂ : IsWeilMeasure j ν μB m₂) :
    m = m₂.bind fun q => m₁.map fun p =>
      CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q) :=
  have hemb : IsClosedEmbedding (j.comp ι) := hj.comp hι
  h.unique hemb.continuous hemb (h₁.bind_stages hι hj h₂)

/-- **Integration in stages for a nonnegative function** (Bourbaki, *Intégration*, VII §2 no. 8):
for `f ≥ 0` measurable on `S\Γ`, `∫_{S\Γ} f = ∫_{B\Γ} ∫_{S\B} f[j(out p) · out q] dm₁(p) dm₂(q)`,
with no integrability assumption. -/
theorem lintegral_cosetSpace_stages (hι : IsClosedEmbedding ι) (hj : IsClosedEmbedding j)
    (h : IsWeilMeasure (j.comp ι) ν μS m)
    (h₁ : IsWeilMeasure ι μB μS m₁) (h₂ : IsWeilMeasure j ν μB m₂)
    {f : CosetSpace (j.comp ι) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂m = ∫⁻ q, ∫⁻ p,
      f (CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q)) ∂m₁ ∂m₂ := by
  rw [h.eq_bind_stages hι hj h₁ h₂,
    Measure.lintegral_bind (h₁.measurable_stagesFibre hι hj).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun q => lintegral_map hf (measurable_stagesMap_right hι hj.continuous _)

/-- **Integrability from the iterated integral** (Bourbaki, *Intégration*, VII §2 no. 8): a strongly
measurable `φ` on `S\Γ` with `∫_{B\Γ} ∫_{S\B} ‖φ[j(out p) · out q]‖ dm₁(p) dm₂(q) < ∞` is
integrable. -/
theorem integrable_of_lintegral_stages_lt_top {E : Type*} [NormedAddCommGroup E]
    (hι : IsClosedEmbedding ι) (hj : IsClosedEmbedding j)
    (h : IsWeilMeasure (j.comp ι) ν μS m)
    (h₁ : IsWeilMeasure ι μB μS m₁) (h₂ : IsWeilMeasure j ν μB m₂)
    {φ : CosetSpace (j.comp ι) → E} (hφ : StronglyMeasurable φ)
    (hfin : ∫⁻ q, ∫⁻ p, ‖φ (CosetSpace.mk (j.comp ι)
      (j (CosetSpace.out ι p) * CosetSpace.out j q))‖ₑ ∂m₁ ∂m₂ < ∞) :
    Integrable φ m :=
  ⟨hφ.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_cosetSpace_stages hι hj h h₁ h₂ hφ.eNorm]
    exact hfin⟩

/-- **Integration in stages over coset spaces** (Bourbaki, *Intégration*, VII §2 no. 8). For closed
embeddings `S → B → Γ` of unimodular groups, with Weil measures `m`, `m₁`, `m₂` on `S\Γ`, `S\B`,
`B\Γ`, and `φ` integrable on `S\Γ`: the function `p ↦ φ[j(out p) · out q]` is integrable on `S\B`
for almost every `q`, its integral is an integrable function of `q`, and
`∫_{S\Γ} φ = ∫_{B\Γ} ∫_{S\B} φ[j(out p) · out q] dm₁(p) dm₂(q)`. -/
theorem integral_cosetSpace_stages {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hι : IsClosedEmbedding ι) (hj : IsClosedEmbedding j)
    (h : IsWeilMeasure (j.comp ι) ν μS m)
    (h₁ : IsWeilMeasure ι μB μS m₁) (h₂ : IsWeilMeasure j ν μB m₂)
    {φ : CosetSpace (j.comp ι) → E} (hφ : Integrable φ m) :
    (∀ᵐ q ∂m₂, Integrable (fun p =>
        φ (CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q))) m₁) ∧
      Integrable (fun q => ∫ p,
        φ (CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q)) ∂m₁) m₂ ∧
      ∫ q, φ q ∂m = ∫ q, ∫ p,
        φ (CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q)) ∂m₁ ∂m₂ := by
  -- the fibre measures form a kernel `κ`, and `m = κ ∘ₘ m₂`
  let κ : Kernel (CosetSpace j) (CosetSpace (j.comp ι)) :=
    ⟨_, h₁.measurable_stagesFibre hι hj⟩
  have hmeq : m = κ ∘ₘ m₂ := h.eq_bind_stages hι hj h₁ h₂
  have hM := fun q => measurable_stagesMap_right hι hj.continuous (CosetSpace.out j q)
  rw [hmeq, Measure.comp_eq_comp_const_apply] at hφ ⊢
  have hae : ∀ᵐ q ∂m₂, Integrable φ (κ q) := by simpa using hφ.ae_of_comp
  have hfib : (fun q => ∫ x, φ x ∂κ q) =ᵐ[m₂] fun q => ∫ p,
      φ (CosetSpace.mk (j.comp ι) (j (CosetSpace.out ι p) * CosetSpace.out j q)) ∂m₁ :=
    hae.mono fun q hq => integral_map (hM q).aemeasurable hq.1
  refine ⟨hae.mono fun q hq => hq.comp_measurable (hM q), ?_, ?_⟩
  · have := hφ.integral_comp
    rw [Kernel.const_apply] at this
    exact this.congr hfib
  · rw [Kernel.integral_comp hφ, Kernel.const_apply]
    exact integral_congr_ae hfib

/-- **Integration in stages for an invariant function on the group**: the form of
`integral_cosetSpace_stages` for `Φ` on `Γ`, left invariant under `S`, with `Φ (out q)` integrable
on `S\Γ`. The inner function on `S\B` is `p ↦ Φ(j(out p) · out q)`. -/
theorem integral_cosetSpace_stages_of_invariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hι : IsClosedEmbedding ι) (hj : IsClosedEmbedding j)
    (h : IsWeilMeasure (j.comp ι) ν μS m)
    (h₁ : IsWeilMeasure ι μB μS m₁) (h₂ : IsWeilMeasure j ν μB m₂)
    {Φ : Γ → E} (hinv : ∀ s x, Φ (j (ι s) * x) = Φ x)
    (hΦ : Integrable (fun q => Φ (CosetSpace.out (j.comp ι) q)) m) :
    (∀ᵐ q ∂m₂, Integrable (fun p =>
        Φ (j (CosetSpace.out ι p) * CosetSpace.out j q)) m₁) ∧
      Integrable (fun q => ∫ p, Φ (j (CosetSpace.out ι p) * CosetSpace.out j q) ∂m₁) m₂ ∧
      ∫ q, Φ (CosetSpace.out (j.comp ι) q) ∂m =
        ∫ q, ∫ p, Φ (j (CosetSpace.out ι p) * CosetSpace.out j q) ∂m₁ ∂m₂ := by
  have he : ∀ x, Φ (CosetSpace.out (j.comp ι) (CosetSpace.mk (j.comp ι) x)) = Φ x := fun x => by
    obtain ⟨s, hs⟩ := CosetSpace.exists_out_mk (j.comp ι) x
    conv_rhs => rw [hs]
    exact (hinv s _).symm
  simpa only [he] using integral_cosetSpace_stages hι hj h h₁ h₂ hΦ

end Stages

end GSpinGGP
