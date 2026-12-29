/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceTopology
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Measurability on a coset space

For a locally compact, Hausdorff, second countable group `Γ` and `ι : S →* Γ` with closed image,
the projection `mk : Γ → ι(S)\Γ` is a measurable surjection from a standard Borel space onto a
countably separated one. By Souslin's theorem (Mathlib's `measurable_comp_iff_of_surjective`), a map
`g` out of `ι(S)\Γ` is then measurable as soon as `g ∘ mk` is.

The main consequence is `CosetSpace.measurable_comp_out`: if `G : Γ → β` is measurable and left
`ι(S)`-invariant, then `q ↦ G (out q)` is measurable, although the section `out` of `mk` is chosen
by `Quotient.out` and need not be measurable itself.

## Main statements

* `CosetSpace.measurable_iff_comp_mk`, `measurable_iff_comp_prodMap_of_surjective`;
* `CosetSpace.measurable_comp_out`, `CosetSpace.stronglyMeasurable_comp_out`;
* `measurable_comp_out_of_invariant`: the same for the quotient `X/A` by a closed subgroup;
* `measurable_of_comp_out`: conversely, `f` is measurable if `q ↦ f (out q)` is;
* `lintegral_out_mul_right_of_invariant`, `lintegral_out_mul_left_of_invariant`: translation in
  integrals of `A`-invariant functions over `X/A`;
* `stronglyMeasurable_integral_of_comp_surjective`: functions defined by integrals over a quotient;
* `Prod.instMeasurableMul`: product instance of `MeasurableMul` (and `MeasurableAdd`);
* `Topology.IsClosedEmbedding.prodMk_of_continuous`: `x ↦ (f x, g x)` is a closed embedding when `f`
  is continuous into a Hausdorff space and `g` is a closed embedding;
* `isClosedEmbedding_prod_subtype`: the graph `{(ρ s, s)}` of a continuous homomorphism
  `ρ : S → A` on a closed subgroup `S ≤ B` is closed in `A × B`, and `ρ.prod S.subtype` is a closed
  embedding.
-/

open MeasureTheory Topology

namespace GSpinGGP

namespace CosetSpace

variable {S Γ : Type*} [Group S] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
  [MeasurableSpace Γ] [BorelSpace Γ] (ι : S →* Γ) [IsClosed (ι.range : Set Γ)]

/-- **A map out of `ι(S)\Γ` is measurable iff its composite with `mk` is** (Souslin). -/
theorem measurable_iff_comp_mk {β : Type*} [MeasurableSpace β] {g : CosetSpace ι → β} :
    Measurable g ↔ Measurable (g ∘ mk ι) := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace Γ
  exact (Measurable.measurable_comp_iff_of_surjective (measurable_mk ι)
    fun q => ⟨out ι q, mk_out ι q⟩).symm

/-- **Invariant functions at the representatives are measurable**: if `G` is measurable and
`G (ι s * x) = G x`, then `q ↦ G (out q)` is measurable on `ι(S)\Γ`. -/
theorem measurable_comp_out {β : Type*} [MeasurableSpace β] {G : Γ → β} (hG : Measurable G)
    (hinv : ∀ s x, G (ι s * x) = G x) : Measurable fun q => G (out ι q) := by
  refine (measurable_iff_comp_mk ι).2 ?_
  convert hG using 1
  exact funext (apply_out_mk ι hinv)

/-- The strongly measurable form of `measurable_comp_out` (any pseudo-metrizable codomain). -/
theorem stronglyMeasurable_comp_out {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {G : Γ → E} (hG : StronglyMeasurable G)
    (hinv : ∀ s x, G (ι s * x) = G x) : StronglyMeasurable fun q => G (out ι q) := by
  borelize E
  exact stronglyMeasurable_iff_measurable_separable.2
    ⟨measurable_comp_out ι hG.measurable hinv,
      hG.isSeparable_range.mono (Set.range_comp_subset_range (out ι) G)⟩

end CosetSpace

/-- A measurable right `A`-invariant function on `X` descends to a measurable function on `X/A`
(Souslin); `CosetSpace.measurable_comp_out` is the same for `ι(S)\X`. -/
theorem measurable_comp_out_of_invariant {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (A : Subgroup X) [IsClosed (A : Set X)]
    [MeasurableSpace (X ⧸ A)] [BorelSpace (X ⧸ A)] {β : Type*} [MeasurableSpace β] {f : X → β}
    (hf : Measurable f) (hinv : ∀ x, ∀ a ∈ A, f (x * a) = f x) :
    Measurable fun q : X ⧸ A => f (Quotient.out q) := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace X
  refine (Measurable.measurable_comp_iff_of_surjective
    (QuotientGroup.continuous_mk (N := A)).measurable QuotientGroup.mk_surjective).1 ?_
  convert hf using 1
  exact funext (comp_out_mk_of_invariant A hinv)

/-- A right `A`-invariant function `f` on `X` is measurable if `q ↦ f (out q)` is measurable on
`X/A`. -/
theorem measurable_of_comp_out {X : Type*} [Group X] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (A : Subgroup X) [MeasurableSpace (X ⧸ A)] [BorelSpace (X ⧸ A)] {β : Type*}
    [MeasurableSpace β] {f : X → β} (hinv : ∀ x, ∀ a ∈ A, f (x * a) = f x)
    (hf : Measurable fun q : X ⧸ A => f (Quotient.out q)) : Measurable f := by
  convert hf.comp (QuotientGroup.continuous_mk (N := A)).measurable using 1
  exact funext fun x => (comp_out_mk_of_invariant A hinv x).symm

section Translate

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] {A : Subgroup X}
  [A.Normal] [MeasurableSpace (X ⧸ A)] [BorelSpace (X ⧸ A)] (μ : Measure (X ⧸ A)) {f : X → ENNReal}
  (hinv : ∀ x, ∀ a ∈ A, f (x * a) = f x)
include hinv

/-- `∫_{X/A} f(q x) dq = ∫_{X/A} f(q) dq` for right `A`-invariant `f` and right invariant `dq`. -/
theorem lintegral_out_mul_right_of_invariant [μ.IsMulRightInvariant] (x : X) :
    ∫⁻ q : X ⧸ A, f (Quotient.out q * x) ∂μ = ∫⁻ q : X ⧸ A, f (Quotient.out q) ∂μ := by
  refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_mul_right_eq_self
    (fun q : X ⧸ A => f (Quotient.out q)) (QuotientGroup.mk x))
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [← QuotientGroup.mk_mul, comp_out_mk_of_invariant A hinv]
    refine comp_out_mk_of_invariant A (f := fun g => f (g * x)) (fun g a ha => ?_) h
    rw [show g * a * x = g * x * (x⁻¹ * a * x) by group]
    exact hinv _ _ (by simpa using (inferInstance : A.Normal).conj_mem a ha x⁻¹)

/-- `∫_{X/A} f(x q) dq = ∫_{X/A} f(q) dq` for right `A`-invariant `f` and left invariant `dq`. -/
theorem lintegral_out_mul_left_of_invariant [μ.IsMulLeftInvariant] (x : X) :
    ∫⁻ q : X ⧸ A, f (x * Quotient.out q) ∂μ = ∫⁻ q : X ⧸ A, f (Quotient.out q) ∂μ := by
  refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_mul_left_eq_self
    (fun q : X ⧸ A => f (Quotient.out q)) (QuotientGroup.mk x))
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [← QuotientGroup.mk_mul, comp_out_mk_of_invariant A hinv]
    exact comp_out_mk_of_invariant A (f := fun g => f (x * g))
      (fun g a ha => by rw [← mul_assoc, hinv _ a ha]) h

end Translate

/-- If `f : X → Y` is continuous with `Y` Hausdorff and `g : X → Z` is a closed embedding, then
`x ↦ (f x, g x)` is a closed embedding. -/
theorem _root_.Topology.IsClosedEmbedding.prodMk_of_continuous {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] {f : X → Y}
    {g : X → Z} (hg : IsClosedEmbedding g) (hf : Continuous f) :
    IsClosedEmbedding fun x => (f x, g x) := by
  have hgraph : IsClosedEmbedding fun x => (x, f x) :=
    ⟨isEmbedding_graph hf, by
      convert hf.isClosed_graph using 1
      ext ⟨x, y⟩
      simp [Function.graph, eq_comm]⟩
  exact ((IsClosedEmbedding.id.prodMap hg).comp
    ((Homeomorph.prodComm X Y).isClosedEmbedding.comp hgraph) :)

/-- The graph `{(ρ s, s)}` of a continuous homomorphism `ρ : S → A` on a closed subgroup `S ≤ B`
is closed in `A × B`: `ρ.prod S.subtype` is a closed embedding. -/
theorem isClosedEmbedding_prod_subtype {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [T2Space A] {S : Subgroup B} (hS : IsClosed (S : Set B))
    {ρ : ↥S →* A} (hρ : Continuous ρ) : IsClosedEmbedding (ρ.prod S.subtype) :=
  hS.isClosedEmbedding_subtypeVal.prodMk_of_continuous hρ

/-- A map out of a product `Y₁ × Y₂` is measurable iff its composite with a product of measurable
surjections from locally compact, Hausdorff, second countable spaces is measurable (Souslin). -/
theorem measurable_iff_comp_prodMap_of_surjective {X₁ X₂ Y₁ Y₂ β : Type*}
    [TopologicalSpace X₁] [LocallyCompactSpace X₁] [T2Space X₁] [SecondCountableTopology X₁]
    [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [LocallyCompactSpace X₂] [T2Space X₂] [SecondCountableTopology X₂]
    [MeasurableSpace X₂] [BorelSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace.CountablySeparated (Y₁ × Y₂)]
    [MeasurableSpace β] {f : X₁ → Y₁} {g : X₂ → Y₂}
    (hf : Measurable f) (hfs : Function.Surjective f)
    (hg : Measurable g) (hgs : Function.Surjective g) {h : Y₁ × Y₂ → β} :
    Measurable h ↔ Measurable (h ∘ Prod.map f g) := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (X₁ × X₂)
  exact (Measurable.measurable_comp_iff_of_surjective (hf.prodMap hg) (hfs.prodMap hgs)).symm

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

@[to_additive]
instance _root_.Prod.instMeasurableMul {A B : Type*} [Mul A] [MeasurableSpace A] [MeasurableMul A]
    [Mul B] [MeasurableSpace B] [MeasurableMul B] : MeasurableMul (A × B) where
  measurable_const_mul c :=
    ((measurable_const_mul c.1).comp measurable_fst).prodMk
      ((measurable_const_mul c.2).comp measurable_snd)
  measurable_mul_const c :=
    ((measurable_mul_const c.1).comp measurable_fst).prodMk
      ((measurable_mul_const c.2).comp measurable_snd)

end GSpinGGP
