/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Gluing a measure identity over countably many open pieces

`measurableSet_and_measure_eq_of_subset_iUnion`: let `R` be a relation from `X` to `Y`, with
image `R(S) = {q : ∃ x ∈ S, R x q}`. If a measurable set `S` of a second countable space is
covered by open sets `O i`, every measurable `P ⊆ S` inside one `O i` has `R(P)` measurable with
`μ(P) = ν(R(P))`, and `R` is injective on `S` (`R x q`, `R x' q` with `x, x' ∈ S` force
`x = x'`), then `R(S)` is measurable and `μ(S) = ν(R(S))`. Proof: countably many `O i` cover `S`
(second countability); the disjointed pieces `S ∩ D n` have disjoint images by injectivity, and
both sides are countably additive.

`addHaar_eq_of_measure_eq`: two additive Haar measures that agree on one set of positive finite
measure are equal (they differ by a scalar).
-/

open MeasureTheory Set

namespace GSpinGGP

/-- **Gluing a measure identity over countably many open pieces**: if `S` is covered by open sets
`O i`, every measurable `P ⊆ S` contained in one `O i` has `R(P) = {q : ∃ x ∈ P, R x q}`
measurable with `μ(P) = ν(R(P))`, and `R` is injective on `S`, then `R(S)` is measurable and
`μ(S) = ν(R(S))`. -/
theorem measurableSet_and_measure_eq_of_subset_iUnion {X Y ι : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (R : X → Y → Prop) (O : ι → Set X) (hO : ∀ i, IsOpen (O i))
    {S : Set X} (hS : MeasurableSet S) (hSO : S ⊆ ⋃ i, O i)
    (hpiece : ∀ i, ∀ P : Set X, MeasurableSet P → P ⊆ S → P ⊆ O i →
      MeasurableSet {q | ∃ x ∈ P, R x q} ∧ μ P = ν {q | ∃ x ∈ P, R x q})
    (hinj : ∀ x ∈ S, ∀ x' ∈ S, ∀ q, R x q → R x' q → x = x') :
    MeasurableSet {q | ∃ x ∈ S, R x q} ∧ μ S = ν {q | ∃ x ∈ S, R x q} := by
  set img : Set X → Set Y := fun S => {q | ∃ x ∈ S, R x q} with himgdef
  change MeasurableSet (img S) ∧ μ S = ν (img S)
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have : img ∅ = ∅ := by
      ext q; simp [himgdef]
    rw [this, measure_empty, measure_empty]
    exact ⟨MeasurableSet.empty, rfl⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hTne : T.Nonempty := by
    have := hSO hx₀
    rw [← hTU] at this
    obtain ⟨i, hi⟩ := mem_iUnion.mp this
    exact ⟨i, (mem_iUnion.mp hi).1⟩
  obtain ⟨is, rfl⟩ := hTc.exists_eq_range hTne
  have hSO' : S ⊆ ⋃ n, O (is n) := by
    intro x hx
    have := hSO hx
    rw [← hTU] at this
    obtain ⟨i, hi⟩ := mem_iUnion.mp this
    obtain ⟨⟨n, rfl⟩, hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨n, hx'⟩
  -- disjoint measurable pieces
  set D := disjointed fun n => O (is n) with hDdef
  have hDm : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n => (hO (is n)).measurableSet
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  set P : ℕ → Set X := fun n => S ∩ D n with hPdef
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hS.inter (hDm n)
  have hPd : Pairwise (Function.onFun Disjoint P) := fun m n hmn =>
    (hDd hmn).mono inter_subset_right inter_subset_right
  have hSP : S = ⋃ n, P n := by
    rw [← inter_iUnion, hDdef, iUnion_disjointed, inter_eq_left.mpr hSO']
  have hPimg : ∀ n, MeasurableSet (img (P n)) ∧ μ (P n) = ν (img (P n)) := fun n =>
    hpiece (is n) _ (hPm n) inter_subset_left fun x hx => disjointed_subset _ n hx.2
  -- the images of the pieces are disjoint
  have hImgd : Pairwise (Function.onFun Disjoint fun n => img (P n)) := by
    intro m n hmn
    rw [Function.onFun, disjoint_left]
    rintro q ⟨x, hx, hq⟩ ⟨x', hx', hq'⟩
    have hxx := hinj x hx.1 x' hx'.1 q hq hq'
    exact disjoint_left.mp (hPd hmn) hx (by rw [hxx]; exact hx')
  have hImgU : img S = ⋃ n, img (P n) := by
    ext q
    simp only [himgdef, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hq⟩
      rw [hSP] at hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, x, hn, hq⟩
    · rintro ⟨n, x, hx, hq⟩
      exact ⟨x, hx.1, hq⟩
  rw [hImgU]
  refine ⟨MeasurableSet.iUnion fun n => (hPimg n).1, ?_⟩
  rw [measure_iUnion hImgd fun n => (hPimg n).1]
  conv_lhs => rw [hSP]
  rw [measure_iUnion hPd hPm]
  exact tsum_congr fun n => (hPimg n).2

/-- **Two additive Haar measures agreeing on one set of positive finite measure are equal**:
`μ' = c • μ` (`Measure.isAddLeftInvariant_eq_smul`), and `μ'(S) = μ(S) ∈ (0, ∞)` forces `c = 1`. -/
theorem addHaar_eq_of_measure_eq {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ' μ : Measure G) [μ.IsAddHaarMeasure]
    [IsFiniteMeasureOnCompacts μ'] [μ'.IsAddLeftInvariant] {S : Set G} (h0 : μ S ≠ 0)
    (htop : μ S ≠ ⊤) (h : μ' S = μ S) : μ' = μ := by
  have hκ := Measure.isAddLeftInvariant_eq_smul μ' μ
  have hfac : Measure.addHaarScalarFactor μ' μ = 1 := by
    rw [hκ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj h0 htop).mp (h.trans (one_mul _).symm))
  rw [hκ, hfac, one_smul]

end GSpinGGP
