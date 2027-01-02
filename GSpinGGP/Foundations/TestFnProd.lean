/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import TauCeti.Topology.ContinuousMap.CompactlySupported

/-!
# Locally constant compactly supported functions on a product

Let `X` and `Y` be locally compact zero-dimensional spaces (for instance finite-dimensional vector
spaces over a non-archimedean local field). A locally constant function with compact support on
`X × Y`, with values in an additive group `M`, is a finite sum of functions
`(x, y) ↦ 1_U(x) 1_V(y) m` with `U ⊆ X`, `V ⊆ Y` compact clopen and nonempty and `U × V` contained
in the support of the function. For `M = ℂ` this says that a test function on `X × Y` is a finite
sum of products `f₁(x) f₂(y)` of test functions, where each factor is supported in the projection of
the support of `f`.

Mathlib's `TopologicalSpace.Clopens.exists_finset_eq_sup_prod` writes a clopen subset of a product
of two compact spaces as a finite union of clopen boxes; here the spaces are only locally compact
and the boxes are kept inside a given set.

## Main results

* `exists_isClopen_isCompact_prod_subset`: a point of an open subset of `X × Y` lies in a box
  `U × V` inside it, with `U`, `V` compact and clopen.
* `IsLocallyConstant.exists_eq_sum_indicator_prod`: the decomposition into indicators of boxes.
* `HasCompactSupport.mul_prod`, `IsTestFn.mul_prod`: `f₁ ⊗ f₂` is compactly supported, resp. a
  test function.
* `IsTestFn.extend_zero`: the extension by zero of a test function along an open embedding into
  an `R₁` space is a test function.
* `IsTestFn.exists_eq_sum_mul`: the decomposition of a test function into products of test
  functions.
-/

open Set Function Topology

namespace GSpinGGP

section Box

variable {X : Type*} [TopologicalSpace X]

/-- In a locally compact zero-dimensional space, compact clopen sets form a basis. -/
theorem exists_isClopen_isCompact_subset [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ U : Set X, IsClopen U ∧ IsCompact U ∧ x ∈ U ∧ U ⊆ W := by
  obtain ⟨L, hL, hxL, hLW⟩ := exists_compact_subset hW hx
  obtain ⟨U, hU, hxU, hUL⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hxL
  exact ⟨U, hU, hL.of_isClosed_subset hU.isClosed (hUL.trans interior_subset), hxU,
    hUL.trans (interior_subset.trans hLW)⟩

variable {Y : Type*} [TopologicalSpace Y]

/-- In a product of locally compact zero-dimensional spaces, every point of an open set `W` lies
in a box `U × V ⊆ W` with `U`, `V` compact and clopen. -/
theorem exists_isClopen_isCompact_prod_subset [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    [LocallyCompactSpace Y] [ZeroDimensionalSpace Y] {W : Set (X × Y)} (hW : IsOpen W)
    {p : X × Y} (hp : p ∈ W) :
    ∃ U : Set X, ∃ V : Set Y, IsClopen U ∧ IsCompact U ∧ IsClopen V ∧ IsCompact V ∧
      p ∈ U ×ˢ V ∧ U ×ˢ V ⊆ W := by
  obtain ⟨U', V', hU', hV', hpU', hpV', hUV'⟩ := isOpen_prod_iff.mp hW p.1 p.2 hp
  obtain ⟨U, hU, hUc, hpU, hUU'⟩ := exists_isClopen_isCompact_subset hU' hpU'
  obtain ⟨V, hV, hVc, hpV, hVV'⟩ := exists_isClopen_isCompact_subset hV' hpV'
  exact ⟨U, V, hU, hUc, hV, hVc, ⟨hpU, hpV⟩, (prod_mono hUU' hVV').trans hUV'⟩

end Box

section Decomposition

variable {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup M]

/-- The indicators of boxes `U × V ⊆ S` with `U`, `V` nonempty, compact and clopen, times a
constant. -/
private def boxIndicators (S : Set (X × Y)) : Set (X × Y → M) :=
  {g | ∃ U : Set X, ∃ V : Set Y, ∃ m : M, IsClopen U ∧ IsCompact U ∧ U.Nonempty ∧
    IsClopen V ∧ IsCompact V ∧ V.Nonempty ∧ U ×ˢ V ⊆ S ∧ g = (U ×ˢ V).indicator fun _ => m}

private theorem indicator_mem_span_boxIndicators {S : Set (X × Y)} {U₀ : Set X} {V₀ : Set Y}
    (hU₀ : IsClopen U₀) (hV₀ : IsClopen V₀) {g : X × Y → M}
    (hg : g ∈ Submodule.span ℤ (boxIndicators S)) :
    (U₀ ×ˢ V₀).indicator g ∈ Submodule.span ℤ (boxIndicators S) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨U, V, m, hU, hUc, -, hV, hVc, -, hUVS, rfl⟩ := hg
    rw [indicator_indicator, prod_inter_prod]
    by_cases hne : (U₀ ∩ U).Nonempty ∧ (V₀ ∩ V).Nonempty
    · exact Submodule.subset_span ⟨U₀ ∩ U, V₀ ∩ V, m, hU₀.inter hU, hUc.inter_left hU₀.isClosed,
        hne.1, hV₀.inter hV, hVc.inter_left hV₀.isClosed, hne.2,
        (prod_mono inter_subset_right inter_subset_right).trans hUVS, rfl⟩
    · have hemp : (U₀ ∩ U) ×ˢ (V₀ ∩ V) = ∅ := by
        rcases not_and_or.mp hne with h | h
        · rw [not_nonempty_iff_eq_empty.mp h, empty_prod]
        · rw [not_nonempty_iff_eq_empty.mp h, prod_empty]
      rw [hemp, indicator_empty]
      exact Submodule.zero_mem _
  | zero => rw [indicator_zero']; exact Submodule.zero_mem _
  | add g h _ _ hg hh => rw [indicator_add']; exact Submodule.add_mem _ hg hh
  | smul z g _ hg =>
    have : (U₀ ×ˢ V₀).indicator (z • g) = z • (U₀ ×ˢ V₀).indicator g := by
      ext p
      by_cases hp : p ∈ U₀ ×ˢ V₀ <;> simp [indicator_of_mem, indicator_of_notMem, hp]
    rw [this]
    exact Submodule.smul_mem _ z hg

private theorem indicator_biUnion_mem_span_boxIndicators {S : Set (X × Y)} {ι : Type*}
    (t : Finset ι) (U : ι → Set X) (V : ι → Set Y)
    (hU : ∀ i ∈ t, IsClopen (U i) ∧ IsCompact (U i) ∧ (U i).Nonempty)
    (hV : ∀ i ∈ t, IsClopen (V i) ∧ IsCompact (V i) ∧ (V i).Nonempty)
    (hS : ∀ i ∈ t, U i ×ˢ V i ⊆ S) (m : M) :
    (⋃ i ∈ t, U i ×ˢ V i).indicator (fun _ => m) ∈ Submodule.span ℤ (boxIndicators S) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, indicator_empty]
    exact Submodule.zero_mem _
  | insert a t hat ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hU hV hS
    have hB := ih hU.2 hV.2 hS.2
    have hR : (U a ×ˢ V a).indicator (fun _ => m) ∈ Submodule.span ℤ (boxIndicators S) :=
      Submodule.subset_span ⟨U a, V a, m, hU.1.1, hU.1.2.1, hU.1.2.2, hV.1.1, hV.1.2.1, hV.1.2.2,
        hS.1, rfl⟩
    have hRB := indicator_mem_span_boxIndicators hU.1.1 hV.1.1 hB
    have heq : (⋃ i ∈ insert a t, U i ×ˢ V i).indicator (fun _ => m) =
        (U a ×ˢ V a).indicator (fun _ => m) + (⋃ i ∈ t, U i ×ˢ V i).indicator (fun _ => m) -
          (U a ×ˢ V a).indicator ((⋃ i ∈ t, U i ×ˢ V i).indicator fun _ => m) := by
      rw [Finset.set_biUnion_insert, indicator_indicator, eq_sub_iff_add_eq]
      exact indicator_union_add_inter _ _ _
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hR hB) hRB

variable [LocallyCompactSpace X] [ZeroDimensionalSpace X] [LocallyCompactSpace Y]
  [ZeroDimensionalSpace Y]

/-- **Box decomposition.** On a product of locally compact zero-dimensional spaces, a locally
constant function `f` with compact support and values in an additive group is a finite sum of
indicators of boxes `U × V` (times constants) with `U`, `V` nonempty, compact and clopen and
`U × V` contained in the support of `f`. -/
theorem _root_.IsLocallyConstant.exists_eq_sum_indicator_prod {f : X × Y → M}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∃ (n : ℕ) (U : Fin n → Set X) (V : Fin n → Set Y) (m : Fin n → M),
      (∀ i, IsClopen (U i) ∧ IsCompact (U i) ∧ (U i).Nonempty) ∧
      (∀ i, IsClopen (V i) ∧ IsCompact (V i) ∧ (V i).Nonempty) ∧
      (∀ i, U i ×ˢ V i ⊆ support f) ∧
      f = ∑ i, (U i ×ˢ V i).indicator fun _ => m i := by
  classical
  -- `f` lies in the `ℤ`-span of the box indicators inside `support f`.
  have mem_of_indicator_ne_zero : f ∈ Submodule.span ℤ (boxIndicators (M := M) (support f)) := by
    have hK : IsCompact (support f) :=
      hfc.of_isClosed_subset (show IsClosed (support f) from (hf.isOpen_fiber 0).isClosed_compl)
        (subset_tsupport f)
    -- around each point of the support, a box inside the fibre through it
    have hbox : ∀ p : X × Y, ∃ U : Set X, ∃ V : Set Y, p ∈ support f →
        IsClopen U ∧ IsCompact U ∧ IsClopen V ∧ IsCompact V ∧ p ∈ U ×ˢ V ∧
          U ×ˢ V ⊆ {q | f q = f p} := fun p => by
      obtain ⟨U, V, h⟩ := exists_isClopen_isCompact_prod_subset (hf.isOpen_fiber (f p))
        (show p ∈ {q | f q = f p} from rfl)
      exact ⟨U, V, fun _ => h⟩
    choose U V hUV using hbox
    obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun p => U p ×ˢ V p) fun p hp =>
      ((hUV p hp).1.isOpen.prod (hUV p hp).2.2.1.isOpen).mem_nhds (hUV p hp).2.2.2.2.1
    have hfib : ∀ p ∈ t, ∀ q ∈ U p ×ˢ V p, f q = f p := fun p hp q hq =>
      (hUV p (ht p hp)).2.2.2.2.2 hq
    have hsupp : ∀ p ∈ t, U p ×ˢ V p ⊆ support f := fun p hp q hq => by
      rw [mem_support, hfib p hp q hq]; exact ht p hp
    -- group the boxes by the value of `f`
    have hsum : f = ∑ c ∈ t.image f,
        (⋃ p ∈ t.filter (fun p => f p = c), U p ×ˢ V p).indicator fun _ => c := by
      ext q
      rw [Finset.sum_apply]
      by_cases hq : ∃ p ∈ t, q ∈ U p ×ˢ V p
      · obtain ⟨p, hpt, hqp⟩ := hq
        rw [Finset.sum_eq_single (f p)]
        · rw [indicator_of_mem, hfib p hpt q hqp]
          exact mem_biUnion (Finset.mem_filter.mpr ⟨hpt, rfl⟩) hqp
        · intro c _ hc
          refine indicator_of_notMem ?_ _
          simp only [mem_iUnion, Finset.mem_filter, not_exists]
          rintro p' ⟨hp't, hp'c⟩ hqp'
          exact hc (by rw [← hp'c, ← hfib p' hp't q hqp', hfib p hpt q hqp])
        · intro h; exact absurd (Finset.mem_image_of_mem f hpt) h
      · push Not at hq
        have hq0 : f q = 0 := by
          by_contra h0
          obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hcov h0)
          exact hq p hp hqp
        rw [hq0]
        refine (Finset.sum_eq_zero fun c _ => indicator_of_notMem ?_ _).symm
        simp only [mem_iUnion, Finset.mem_filter, not_exists]
        exact fun p hp => hq p hp.1
    nth_rw 2 [hsum]
    refine Submodule.sum_mem _ fun c _ =>
      indicator_biUnion_mem_span_boxIndicators (t.filter fun p => f p = c) U V
      (fun p hp => ?_) (fun p hp => ?_) (fun p hp => hsupp p (Finset.mem_filter.mp hp).1) c
    · have h := hUV p (ht p (Finset.mem_filter.mp hp).1)
      exact ⟨h.1, h.2.1, ⟨_, h.2.2.2.2.1.1⟩⟩
    · have h := hUV p (ht p (Finset.mem_filter.mp hp).1)
      exact ⟨h.2.2.1, h.2.2.2.1, ⟨_, h.2.2.2.2.1.2⟩⟩
  obtain ⟨n, z, g, hg⟩ := Submodule.mem_span_set'.mp mem_of_indicator_ne_zero
  choose U V m hU hUc hUne hV hVc hVne hS hgi using fun i => (g i).property
  refine ⟨n, U, V, fun i => z i • m i, fun i => ⟨hU i, hUc i, hUne i⟩,
    fun i => ⟨hV i, hVc i, hVne i⟩, hS, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgi i]
  ext p
  by_cases hp : p ∈ U i ×ˢ V i <;> simp [indicator_of_mem, indicator_of_notMem, hp]

end Decomposition

section TestFn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The indicator of a compact clopen set, times a constant, is a test function. -/
theorem isTestFn_indicator_const {W : Set X} (c : ℂ) (hW : IsClopen W) (hWc : IsCompact W) :
    IsTestFn (W.indicator fun _ => c) :=
  ⟨(LocallyConstant.indicator (LocallyConstant.const _ c) hW).isLocallyConstant,
    HasCompactSupport.intro' hWc hW.isClosed fun _ hx => indicator_of_notMem hx _⟩

/-- The extension by zero of a test function along an open embedding into an `R₁` space is a
test function. -/
theorem IsTestFn.extend_zero [R1Space Y] {e : X → Y} (he : IsOpenEmbedding e) {φ : X → ℂ}
    (hφ : IsTestFn φ) : IsTestFn (Function.extend e φ 0) := by
  let : TopologicalSpace ℂ := ⊥
  have : DiscreteTopology ℂ := ⟨rfl⟩
  let E := CompactlySupportedContinuousMap.extendZero he ⟨⟨φ, hφ.1.continuous⟩, hφ.2⟩
  exact ⟨(IsLocallyConstant.iff_continuous _).2 E.continuous, E.hasCompactSupport⟩

/-- The tensor product `(x, y) ↦ f(x) g(y)` of compactly supported functions is compactly
supported. -/
theorem _root_.HasCompactSupport.mul_prod {M : Type*} [MulZeroClass M] {f : X → M} {g : Y → M}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport fun p : X × Y => f p.1 * g p.2 := by
  refine HasCompactSupport.intro' (hf.isCompact.prod hg.isCompact)
    ((isClosed_tsupport f).prod (isClosed_tsupport g)) fun p hp => ?_
  rcases not_and_or.mp hp with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- The tensor product `(x, y) ↦ f₁(x) f₂(y)` of two test functions is a test function. -/
theorem IsTestFn.mul_prod {f₁ : X → ℂ} {f₂ : Y → ℂ} (hf₁ : IsTestFn f₁) (hf₂ : IsTestFn f₂) :
    IsTestFn fun p : X × Y => f₁ p.1 * f₂ p.2 :=
  ⟨(hf₁.1.comp_continuous continuous_fst).mul (hf₂.1.comp_continuous continuous_snd),
    hf₁.2.mul_prod hf₂.2⟩

/-- **A test function on `X × Y` is a finite sum of products of test functions**, each factor
supported in the projection of the support of `f`: `f(x, y) = ∑ᵢ f₁ᵢ(x) f₂ᵢ(y)` with
`f₁ᵢ(x) f₂ᵢ(y) ≠ 0 ⇒ f(x, y) ≠ 0`, and every point where `f₁ᵢ` (resp. `f₂ᵢ`) does not vanish is the
first (resp. second) coordinate of a point where `f` does not vanish. -/
theorem IsTestFn.exists_eq_sum_mul [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    [LocallyCompactSpace Y] [ZeroDimensionalSpace Y] {f : X × Y → ℂ} (hf : IsTestFn f) :
    ∃ (n : ℕ) (f₁ : Fin n → X → ℂ) (f₂ : Fin n → Y → ℂ),
      (∀ i, IsTestFn (f₁ i)) ∧ (∀ i, IsTestFn (f₂ i)) ∧
      (∀ i x y, f₁ i x ≠ 0 → f₂ i y ≠ 0 → f (x, y) ≠ 0) ∧
      (∀ i x, f₁ i x ≠ 0 → ∃ y, f (x, y) ≠ 0) ∧
      (∀ i y, f₂ i y ≠ 0 → ∃ x, f (x, y) ≠ 0) ∧
      ∀ p, f p = ∑ i, f₁ i p.1 * f₂ i p.2 := by
  classical
  obtain ⟨n, U, V, m, hU, hV, hS, hsum⟩ := IsLocallyConstant.exists_eq_sum_indicator_prod hf.1 hf.2
  refine ⟨n, fun i => (U i).indicator fun _ => m i, fun i => (V i).indicator fun _ => 1,
    fun i => isTestFn_indicator_const _ (hU i).1 (hU i).2.1,
    fun i => isTestFn_indicator_const _ (hV i).1 (hV i).2.1,
    fun i x y hx hy => hS i ⟨mem_of_indicator_ne_zero hx, mem_of_indicator_ne_zero hy⟩,
    fun i x hx => ?_, fun i y hy => ?_, fun p => ?_⟩
  · obtain ⟨y, hy⟩ := (hV i).2.2
    exact ⟨y, hS i ⟨mem_of_indicator_ne_zero hx, hy⟩⟩
  · obtain ⟨x, hx⟩ := (hU i).2.2
    exact ⟨x, hS i ⟨hx, mem_of_indicator_ne_zero hy⟩⟩
  · rw [hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : p.1 ∈ U i <;> by_cases h2 : p.2 ∈ V i <;>
      simp [mem_prod, h1, h2]

end TestFn

end GSpinGGP
