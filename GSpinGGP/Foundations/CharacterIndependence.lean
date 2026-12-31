/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SmoothRepresentations
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.RepresentationTheory.FunLeft
import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RingTheory.Semisimple.Burnside

/-!
# Linear independence of characters of irreducible admissible representations

Let `G` be a topological group in which the compact open subgroups form a basis of
neighbourhoods of `1` (a locally profinite group). The distribution characters
`f ↦ tr ρ(f)` (`Representation.traceOf`) of pairwise inequivalent irreducible admissible smooth
representations of `G` are linearly independent (Casselman, *Introduction to the theory of
admissible representations of p-adic reductive groups*, 1995 notes, Prop. 2.3.1, p. 25;
Renard, *Représentations des groupes réductifs p-adiques*, III.1.13).

The proof is a direct one along the lines of the Hecke-algebra argument. Fix a compact open `K`
fixing a nonzero vector of every member of the family. For `f` a bi-`K`-invariant test function,
the operators `ρ(f)` on `V^K` form an algebra (`exists_haarHeckeOp_comp`, convolution; the unit is
`μ(K)⁻¹ 1_K`), `V^K` is a simple module over it (`eq_bot_or_eq_of_haarHeckeOp_mem`), and `V^K`
determines `V`: an injective map `V^K → W^K` commuting with all `ρ(f)` comes from an equivalence
`V ≃ W` (`nonempty_equiv_of_haarHeckeOp_comm`). Both facts use the projector `e_K` (Tau Ceti's
`Representation.smoothAverage`) and the identity `e_K ρ(g) = c · ρ(1_{KgK})` on `V^K`
(`haarHeckeOp_indicator_doubleCoset`). For the second, the subspace
`N = {(v, w) | φ(e_K ρ(g) v) = e_K σ(g) w for all g}` of `V × W` is `G`-stable and contains the
graph of `φ`; irreducibility makes it the graph of an equivalence. Burnside's theorem for several
simple modules (Tau Ceti's `IsSemisimpleModule.exists_forall_lsmul_eq`) then produces a test
function whose trace is `1` on one member of the family and `0` on the others
(`eq_zero_of_forall_sum_trace`).

## Main results

* `Representation.traceOf_eq_of_equiv`: the trace is invariant under equivalence.
* `GSpinGGP.eq_zero_of_sum_traceOf`: linear independence for pairwise inequivalent families.
* `GSpinGGP.sum_filter_equiv_eq_zero_of_sum_traceOf`: for an arbitrary finite family, the
  coefficients of a vanishing relation sum to zero on every equivalence class.

Tau Ceti's `TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick` has a parallel unweighted
Hecke-operator API (`Representation.heckeOp`, without the Haar volume factor `μ(K)`); this file
uses `Representation.haarHeckeOp` (`Foundations/SmoothRepresentations.lean`), which carries `μ(K)`.
-/

open MeasureTheory
open scoped Pointwise

noncomputable section

namespace GSpinGGP

/-! ### Linear algebra -/

/-- **Burnside for several simple modules**: if a subalgebra `B` of `∏ᵢ End(Tᵢ)` acts simply on
each finite-dimensional `Tᵢ`, with no two `Tᵢ` isomorphic as `B`-modules, then the trace
functionals `b ↦ tr(bᵢ)` are linearly independent on `B` (Tau Ceti's
`IsSemisimpleModule.exists_forall_lsmul_eq` gives `b` acting by `(dim Tᵢ₀)⁻¹` on `Tᵢ₀` and by `0`
on the others). -/
theorem eq_zero_of_forall_sum_trace {ι : Type*} [Fintype ι] {T : ι → Type*}
    [∀ i, AddCommGroup (T i)] [∀ i, Module ℂ (T i)] [∀ i, FiniteDimensional ℂ (T i)]
    [∀ i, Nontrivial (T i)] (B : Subalgebra ℂ (∀ i, Module.End ℂ (T i)))
    (hsimple : ∀ i (M : Submodule ℂ (T i)), (∀ b ∈ B, ∀ x ∈ M, b i x ∈ M) → M = ⊥ ∨ M = ⊤)
    (hiso : ∀ i j, (∃ e : T i ≃ₗ[ℂ] T j, ∀ b ∈ B, ∀ x, e (b i x) = b j (e x)) → i = j)
    (c : ι → ℂ) (hc : ∀ b ∈ B, ∑ i, c i * LinearMap.trace ℂ (T i) (b i) = 0) : c = 0 := by
  classical
  let _ (i : ι) : Module B (T i) :=
    Module.compHom (T i) ((Pi.evalRingHom (fun i => Module.End ℂ (T i)) i).comp
      (B.val : B →ₐ[ℂ] _).toRingHom)
  have hsmul (i : ι) (b : B) (x : T i) : b • x = (b : ∀ i, Module.End ℂ (T i)) i x := rfl
  have (i : ι) : IsScalarTower ℂ B (T i) :=
    ⟨fun a b x => by simp only [hsmul]; rfl⟩
  have (i : ι) : IsSimpleModule B (T i) := by
    refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun N => ?_ }
    · refine ⟨⊥, ⊤, fun h => ?_⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : T i)
      exact hx ((Submodule.mem_bot B).1 (h ▸ Submodule.mem_top))
    · rcases hsimple i (N.restrictScalars ℂ) (fun b hb x hx => N.smul_mem ⟨b, hb⟩ hx) with h | h
      · left
        exact (Submodule.restrictScalars_eq_bot_iff ℂ B (T i)).1 h
      · right
        exact (Submodule.restrictScalars_eq_top_iff ℂ B (T i)).1 h
  have hT : Pairwise fun i j => IsEmpty (T i ≃ₗ[B] T j) := by
    intro i j hij
    refine ⟨fun e => hij (hiso i j ⟨e.restrictScalars ℂ, fun b hb x => ?_⟩)⟩
    exact e.map_smul ⟨b, hb⟩ x
  funext i₀
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq (k := ℂ) (A := B) hT
    (fun i => if i = i₀ then ((Module.finrank ℂ (T i) : ℂ)⁻¹) • LinearMap.id else 0)
  have ha' (i : ι) : (a : ∀ i, Module.End ℂ (T i)) i =
      if i = i₀ then ((Module.finrank ℂ (T i) : ℂ)⁻¹) • LinearMap.id else 0 := by
    rw [← ha i]
    ext x
    rfl
  have := hc a a.2
  simp only [ha'] at this
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (by simp)] at this
  simp only [ite_true] at this
  have hd : (Module.finrank ℂ (T i₀) : ℂ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  simpa [hd] using this


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- An equivalence of representations matches the `K`-fixed vectors. -/
theorem _root_.Representation.Equiv.mem_invariants_comp_iff {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (K : Subgroup G) (v : V) :
    e v ∈ Representation.invariants (σ.comp K.subtype) ↔
      v ∈ Representation.invariants (ρ.comp K.subtype) := by
  simp only [Representation.mem_invariants, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype]
  refine forall_congr' fun k => ?_
  have h : e (ρ k v) = σ k (e v) := e.toIntertwiningMap.isIntertwining ρ σ (k : G) v
  rw [← h]
  exact e.toLinearEquiv.injective.eq_iff

/-- An equivalence of representations intertwines the Hecke operators `ρ(f)`, `f` a test
function. -/
theorem _root_.Representation.Equiv.haarHeckeOp_apply {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) {f : G → ℂ} (hf : f ∈ testFunctions G) {K : Subgroup G}
    (hKo : IsOpen (K : Set G)) (v : V) :
    e (Representation.haarHeckeOp ρ f K v) = Representation.haarHeckeOp σ f K (e v) := by
  have hs := finite_setOf_out_ne_zero (K := K) hKo hf.2
  have hfin : (Function.support fun c : G ⧸ K => f c.out • ρ c.out v).Finite :=
    hs.subset fun c hc h0 => hc (by simp [h0])
  rw [haarHeckeOp_apply_of_finite ρ f K hs, haarHeckeOp_apply_of_finite σ f K hs]
  change (e.toLinearEquiv : V →ₗ[ℂ] W) _ = _
  rw [LinearMap.map_smul_of_tower, map_finsum _ hfin]
  congr 1
  refine finsum_congr fun c => ?_
  rw [map_smul]
  exact congrArg _ (Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap _ v)

/-- A trace datum for `ρ` is one for any equivalent `σ`. -/
theorem _root_.Representation.Equiv.traceDatum {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) {f : G → ℂ} (hf : f ∈ testFunctions G) {K : Subgroup G}
    (hK : Representation.TraceDatum ρ f K) : Representation.TraceDatum σ f K := by
  obtain ⟨hKo, hKc, hfK, hfd, hmap⟩ := hK
  have hmap' : Submodule.map e.toLinearEquiv.toLinearMap
      (Representation.invariants (ρ.comp K.subtype)) =
      Representation.invariants (σ.comp K.subtype) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Representation.Equiv.mem_invariants_comp_iff e K v).2 hv
    · intro hw
      refine ⟨e.symm w, ?_, ?_⟩
      · rw [SetLike.mem_coe, ← Representation.Equiv.mem_invariants_comp_iff e K]
        convert hw
        exact e.toLinearEquiv.apply_symm_apply w
      · exact e.toLinearEquiv.apply_symm_apply w
  refine ⟨hKo, hKc, hfK, ?_, fun w hw => ?_⟩
  · rw [← hmap']
    infer_instance
  · have hv : e.symm w ∈ Representation.invariants (ρ.comp K.subtype) := by
      rw [← Representation.Equiv.mem_invariants_comp_iff e K]
      convert hw
      exact e.toLinearEquiv.apply_symm_apply w
    have := (Representation.Equiv.mem_invariants_comp_iff e K _).2 (hmap _ hv)
    rw [Representation.Equiv.haarHeckeOp_apply e hf hKo] at this
    convert this
    exact (e.toLinearEquiv.apply_symm_apply w).symm

/-- `tr ρ(f)` is invariant under equivalence of representations. -/
theorem _root_.Representation.traceOf_eq_of_equiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) {f : G → ℂ} (hf : f ∈ testFunctions G) :
    Representation.traceOf ρ f = Representation.traceOf σ f := by
  by_cases h : ∃ K, Representation.TraceDatum ρ f K
  · obtain ⟨K, hK⟩ := h
    have hK' := Representation.Equiv.traceDatum e hf hK
    rw [Representation.traceOf_eq ρ hf K hK, Representation.traceOf_eq σ hf K hK']
    have := hK.2.2.2.1
    let E : Representation.invariants (ρ.comp K.subtype) ≃ₗ[ℂ]
        Representation.invariants (σ.comp K.subtype) :=
      e.toLinearEquiv.ofSubmodules _ _ (by
        ext w
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact (Representation.Equiv.mem_invariants_comp_iff e K v).2 hv
        · intro hw
          refine ⟨e.symm w, ?_, e.toLinearEquiv.apply_symm_apply w⟩
          rw [SetLike.mem_coe, ← Representation.Equiv.mem_invariants_comp_iff e K]
          convert hw
          exact e.toLinearEquiv.apply_symm_apply w)
    rw [← LinearMap.trace_conj' _ E]
    congr 1
    ext ⟨w, hw⟩
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.coe_restrict_apply]
    change e (Representation.haarHeckeOp ρ f K (e.symm w)) = _
    rw [Representation.Equiv.haarHeckeOp_apply e hf hK.1]
    congr 1
    exact e.toLinearEquiv.apply_symm_apply w
  · have h' : ¬ ∃ K, Representation.TraceDatum σ f K := fun ⟨K, hK⟩ =>
      h ⟨K, Representation.Equiv.traceDatum e.symm hf hK⟩
    classical
    unfold Representation.traceOf
    simp [h, h']

/-- Equivalent representations have the same characters. -/
theorem _root_.Representation.Equiv.isCharacterOf {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (e : ρ.Equiv σ) {θ : G → ℂ} (h : σ.IsCharacterOf θ) :
    ρ.IsCharacterOf θ :=
  ⟨h.1, fun f hf => (h.2 f hf).trans (Representation.traceOf_eq_of_equiv e hf).symm⟩

/-! ### Test functions from right-invariant functions -/

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A function invariant under right translation by an open subgroup is locally constant. -/
theorem isLocallyConstant_of_mul_right {K : Subgroup G} (hKo : IsOpen (K : Set G)) {f : G → ℂ}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ho : IsOpen ((fun y => x⁻¹ * y) ⁻¹' (K : Set G)) :=
    hKo.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ (fun y => x⁻¹ * y) ⁻¹' (K : Set G) := by simp [K.one_mem]
  filter_upwards [ho.mem_nhds hx] with y hy
  have := hf x (x⁻¹ * y) hy
  rwa [mul_inv_cancel_left] at this

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A right `K`-invariant function (`K` open) vanishing off a compact set is a test function. -/
theorem mem_testFunctions_of_mul_right {K : Subgroup G} (hKo : IsOpen (K : Set G)) {f : G → ℂ}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) {C : Set G} (hC : IsCompact C)
    (hfC : ∀ x, f x ≠ 0 → x ∈ C) : f ∈ testFunctions G := by
  have hlc := isLocallyConstant_of_mul_right hKo hf
  refine ⟨hlc, ?_⟩
  have hcl : IsClosed (Function.support f) := by
    have := (hlc.isClopen_fiber 0).isOpen
    exact this.isClosed_compl
  unfold HasCompactSupport tsupport
  rw [hcl.closure_eq]
  exact hC.of_isClosed_subset hcl fun x hx => hfC x hx

/-! ### Hecke operators as finite sums -/

/-- `ρ(f) v = μ(K) Σ_{c ∈ S} f(c) ρ(c) v` for any finite set `S` of cosets `c ∈ G/K` containing
those with `f(c) ≠ 0`. -/
theorem _root_.Representation.haarHeckeOp_apply_eq_finset_sum (ρ : Representation ℂ G V) {f : G → ℂ}
    {K : Subgroup G} (S : Finset (G ⧸ K)) (hS : ∀ c : G ⧸ K, f c.out ≠ 0 → c ∈ S) (v : V) :
    Representation.haarHeckeOp ρ f K v =
      ((Measure.haar : Measure G) (K : Set G)).toReal • ∑ c ∈ S, f c.out • ρ c.out v := by
  classical
  have h1 : (Function.support fun c : G ⧸ K => f c.out • ρ c.out) ⊆ S := by
    intro c hc
    exact hS c fun h0 => hc (by simp [h0])
  rw [Representation.haarHeckeOp, LinearMap.smul_apply, finsum_eq_sum_of_support_subset _ h1,
    LinearMap.sum_apply]
  rfl

/-- `ρ(f + c f') = ρ(f) + c ρ(f')` for test functions `f`, `f'`. -/
theorem _root_.Representation.haarHeckeOp_add_smul_left (ρ : Representation ℂ G V) {K : Subgroup G}
    (hKo : IsOpen (K : Set G)) {f f' : G → ℂ} (hf : f ∈ testFunctions G)
    (hf' : f' ∈ testFunctions G) (c : ℂ) (v : V) :
    Representation.haarHeckeOp ρ (f + c • f') K v =
      Representation.haarHeckeOp ρ f K v + c • Representation.haarHeckeOp ρ f' K v := by
  classical
  set S := (finite_setOf_out_ne_zero (K := K) hKo hf.2).toFinset ∪
    (finite_setOf_out_ne_zero (K := K) hKo hf'.2).toFinset
  have h1 : ∀ c : G ⧸ K, f c.out ≠ 0 → c ∈ S := fun c hc =>
    Finset.mem_union_left _ (by simpa using hc)
  have h2 : ∀ c : G ⧸ K, f' c.out ≠ 0 → c ∈ S := fun c hc =>
    Finset.mem_union_right _ (by simpa using hc)
  have h3 : ∀ q : G ⧸ K, (f + c • f') q.out ≠ 0 → q ∈ S := by
    intro q hq
    by_contra hn
    have a := mt (h1 q) hn
    have b := mt (h2 q) hn
    push Not at a b
    exact hq (by simp [a, b])
  rw [Representation.haarHeckeOp_apply_eq_finset_sum ρ S h1, Representation.haarHeckeOp_apply_eq_finset_sum ρ S h2,
    Representation.haarHeckeOp_apply_eq_finset_sum ρ S h3]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, smul_add]
  rw [smul_comm c ((Measure.haar : Measure G) (K : Set G)).toReal, smul_comm c (f' q.out)]

/-- A compact open subgroup has finite positive Haar measure. -/
theorem haar_toReal_ne_zero_of_isOpen_isCompact {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) : ((Measure.haar : Measure G) (K : Set G)).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨(hKo.measure_pos _ ⟨1, K.one_mem⟩).ne', hKc.measure_lt_top.ne⟩

/-- `ρ(μ(K)⁻¹ 1_K)` is the identity on `V^K`. -/
theorem haarHeckeOp_indicator_subgroup (ρ : Representation ℂ G V) {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) {v : V} (hv : v ∈ Representation.invariants (ρ.comp K.subtype)) :
    Representation.haarHeckeOp ρ
      ((((Measure.haar : Measure G) (K : Set G)).toReal⁻¹ : ℂ) • (K : Set G).indicator 1) K v =
      v := by
  classical
  have hmem : ∀ c : G ⧸ K, c.out ∈ K ↔ c = ((1 : G) : G ⧸ K) := fun c => by
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rw [QuotientGroup.eq, mul_one, inv_mem_iff]
  have hS : ∀ c : G ⧸ K, ((((Measure.haar : Measure G) (K : Set G)).toReal⁻¹ : ℂ) •
      (K : Set G).indicator (1 : G → ℂ)) c.out ≠ 0 → c ∈ ({((1 : G) : G ⧸ K)} : Finset (G ⧸ K)) := by
    intro c hc
    rw [Finset.mem_singleton, ← hmem]
    by_contra hn
    exact hc (by simp [Set.indicator_of_notMem (show c.out ∉ (K : Set G) from hn)])
  rw [Representation.haarHeckeOp_apply_eq_finset_sum ρ _ hS, Finset.sum_singleton]
  have h1 : ((1 : G) : G ⧸ K).out ∈ K := (hmem _).2 rfl
  have hr := haar_toReal_ne_zero_of_isOpen_isCompact hKo hKc
  have hρ1 : ρ ((1 : G) : G ⧸ K).out v = v := (Representation.mem_invariants _ _).1 hv ⟨_, h1⟩
  rw [Pi.smul_apply, Set.indicator_of_mem (show ((1 : G) : G ⧸ K).out ∈ (K : Set G) from h1), hρ1]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [← smul_assoc]
  convert one_smul ℂ v
  rw [Complex.real_smul]
  exact mul_inv_cancel₀ (by exact_mod_cast hr)

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A multiple of the indicator of a compact open subgroup `K` is a bi-`K`-invariant test
function. -/
theorem smul_indicator_subgroup_mem_testFunctions (K : Subgroup G) (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (c : ℂ) :
    c • (K : Set G).indicator (1 : G → ℂ) ∈ testFunctions G ∧
      IsBiInvariant K (c • (K : Set G).indicator (1 : G → ℂ)) := by
  classical
  have hbi : IsBiInvariant K (c • (K : Set G).indicator (1 : G → ℂ)) := by
    intro k hk g
    simp only [Pi.smul_apply, Set.indicator_apply, SetLike.mem_coe, K.mul_mem_cancel_left hk,
      K.mul_mem_cancel_right hk, Pi.one_apply, and_self]
  refine ⟨mem_testFunctions_of_mul_right hKo (fun g k hk => (hbi k hk g).2) hKc ?_, hbi⟩
  intro x hx
  by_contra hn
  exact hx (by simp [Set.indicator_of_notMem hn])

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A multiple of the indicator of a double coset `K g K` (`K` compact open) is a
bi-`K`-invariant test function. -/
theorem indicator_doubleCoset_mem {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (g : G) (c : ℂ) : c • (DoubleCoset.doubleCoset g K K).indicator (1 : G → ℂ) ∈ testFunctions G ∧
      IsBiInvariant K (c • (DoubleCoset.doubleCoset g K K).indicator (1 : G → ℂ)) := by
  classical
  have hbi : IsBiInvariant K (c • (DoubleCoset.doubleCoset g K K).indicator (1 : G → ℂ)) := by
    intro k hk x
    simp only [Pi.smul_apply, Set.indicator_apply, DoubleCoset.mul_mem_doubleCoset_iff hk,
      DoubleCoset.mul_mem_doubleCoset_iff_right hk, Pi.one_apply, and_self]
  have hC : IsCompact (DoubleCoset.doubleCoset g (K : Set G) K) :=
    (hKc.mul isCompact_singleton).mul hKc
  refine ⟨mem_testFunctions_of_mul_right hKo (fun x k hk => (hbi k hk x).2) hC ?_, hbi⟩
  intro x hx
  by_contra hn
  exact hx (by simp [Set.indicator_of_notMem hn])

/-- `ρ(c f) = c ρ(f)` for a test function `f`. -/
theorem _root_.Representation.haarHeckeOp_smul_left (ρ : Representation ℂ G V) {K : Subgroup G}
    (hKo : IsOpen (K : Set G))    {f : G → ℂ} (hf : f ∈ testFunctions G) (c : ℂ) (v : V) :
    Representation.haarHeckeOp ρ (c • f) K v = c • Representation.haarHeckeOp ρ f K v := by
  have h := Representation.haarHeckeOp_add_smul_left ρ hKo (testFunctions G).zero_mem hf c v
  have h0 : Representation.haarHeckeOp ρ 0 K v = 0 := by
    rw [Representation.haarHeckeOp_apply_eq_finset_sum ρ ∅ (fun c hc => absurd rfl hc)]
    simp
  rwa [zero_add, h0, zero_add] at h

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- `gKg⁻¹ ∩ K` is open in `K` for `K` open. -/
theorem isOpen_subgroupOf_conj {K : Subgroup G} (hKo : IsOpen (K : Set G)) (g : G) :
    IsOpen (((ConjAct.toConjAct g • K).subgroupOf K : Subgroup K) : Set K) := by
  have h : ((ConjAct.toConjAct g • K : Subgroup G) : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' K := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Set.mem_preimage,
      ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]
  have ho : IsOpen ((ConjAct.toConjAct g • K : Subgroup G) : Set G) := by
    rw [h]
    exact hKo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  rw [Subgroup.coe_subgroupOf]
  exact ho.preimage continuous_subtypeVal

/-- `e_K ρ(g)` on `V^K` is the Hecke operator of a multiple of the indicator of `K g K`. -/
theorem haarHeckeOp_indicator_doubleCoset (ρ : Representation ℂ G V) [ρ.IsSmooth] {K : Subgroup G}
    [CompactSpace K] (hKo : IsOpen (K : Set G)) (g : G) {v : V}
    (hv : v ∈ Representation.invariants (ρ.comp K.subtype)) :
    Representation.haarHeckeOp ρ
      ((((Measure.haar : Measure G) (K : Set G)).toReal *
        ((ConjAct.toConjAct g • K).subgroupOf K).index : ℂ)⁻¹ •
        (DoubleCoset.doubleCoset g K K).indicator 1) K v =
      Representation.smoothAverage (ρ.comp K.subtype) (TauCeti.hasUnitProOrder_of_algebra ℚ)
        (ρ g v) := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have hr := haar_toReal_ne_zero_of_isOpen_isCompact hKo hKc
  set H := (ConjAct.toConjAct g • K).subgroupOf K
  have hstab : H ≤ Representation.stabilizer (ρ.comp K.subtype) (ρ g v) := by
    intro h hh
    rw [Representation.mem_stabilizer]
    have hh' : g⁻¹ * (h : G) * g ∈ K := by
      have := Subgroup.mem_subgroupOf.1 hh
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv] at this
      exact this
    have hfix : ρ (g⁻¹ * (h : G) * g) v = v := (Representation.mem_invariants _ _).1 hv ⟨_, hh'⟩
    change ρ (h : G) (ρ g v) = ρ g v
    conv_rhs => rw [← hfix]
    simp only [← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  have hD : (DoubleCoset.doubleCoset g (K : Set G) K).indicator (1 : G → ℂ) ∈ testFunctions G := by
    simpa using (indicator_doubleCoset_mem hKo hKc g 1).1
  rw [Representation.smoothAverage_apply_of_le _ _ (isOpen_subgroupOf_conj hKo g) hstab,
    Representation.haarHeckeOp_smul_left ρ hKo hD, Representation.haarHeckeOp,
    ← Representation.heckeOperator_def, ← Representation.doubleCosetOperator_def,
    LinearMap.smul_apply,
    Representation.doubleCosetOperator_apply_eq_finsum g (by rwa [Representation.weightSpace_one]),
    Ring.inverse_eq_inv, ← Complex.coe_smul, smul_smul]
  congr 1
  · rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast hr), one_mul]
  · refine finsum_congr fun q => ?_
    simp [map_mul]

/-- `e_K ρ(g)` maps the Hecke-stable subspaces of `V^K` into themselves. -/
theorem smoothAverage_apply_mem_of_haarHeckeOp_mem (ρ : Representation ℂ G V) [ρ.IsSmooth] {K : Subgroup G}
    [CompactSpace K] (hKo : IsOpen (K : Set G)) (M : Submodule ℂ V)
    (hMK : M ≤ Representation.invariants (ρ.comp K.subtype))
    (hM : ∀ f ∈ testFunctions G, IsBiInvariant K f → ∀ m ∈ M, Representation.haarHeckeOp ρ f K m ∈ M)
    (g : G) {m : V} (hm : m ∈ M) :
    Representation.smoothAverage (ρ.comp K.subtype) (TauCeti.hasUnitProOrder_of_algebra ℚ)
      (ρ g m) ∈ M := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  rw [← haarHeckeOp_indicator_doubleCoset ρ hKo g (hMK hm)]
  exact hM _ (indicator_doubleCoset_mem hKo hKc g _).1 (indicator_doubleCoset_mem hKo hKc g _).2 m hm

/-- `V^K` is a simple module for the Hecke operators. -/
theorem eq_bot_or_eq_of_haarHeckeOp_mem (ρ : Representation ℂ G V) [ρ.IsSmooth] (hρ : ρ.IsIrreducible)
    {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (M : Submodule ℂ V) (hMK : M ≤ Representation.invariants (ρ.comp K.subtype))
    (hM : ∀ f ∈ testFunctions G, IsBiInvariant K f → ∀ m ∈ M, Representation.haarHeckeOp ρ f K m ∈ M) :
    M = ⊥ ∨ M = Representation.invariants (ρ.comp K.subtype) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set P := Representation.smoothAverage (ρ.comp K.subtype) (TauCeti.hasUnitProOrder_of_algebra ℚ)
  let N : Subrepresentation ρ :=
    { toSubmodule := ⨅ g : G, M.comap (P ∘ₗ ρ g)
      apply_mem_toSubmodule := by
        intro h v hv
        simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
          Function.comp_apply] at hv ⊢
        intro g
        have := hv (g * h)
        rwa [map_mul, mul_apply_eq_comp] at this }
  have hmemN : ∀ v, v ∈ N.toSubmodule ↔ ∀ g, P (ρ g v) ∈ M := fun v => by
    simp [N]
  by_cases hM0 : M = ⊥
  · exact Or.inl hM0
  right
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
  have hmN : m ∈ N.toSubmodule := (hmemN m).2 fun g => smoothAverage_apply_mem_of_haarHeckeOp_mem ρ hKo M hMK hM g hm
  rcases hρ.eq_bot_or_eq_top N with hN | hN
  · rw [hN] at hmN
    exact absurd ((Submodule.mem_bot ℂ).1 hmN) hm0
  refine le_antisymm hMK fun v hv => ?_
  have hvN : v ∈ N.toSubmodule := by rw [hN]; exact Submodule.mem_top
  have := (hmemN v).1 hvN 1
  rwa [map_one, one_apply_eq_self,
    Representation.smoothAverage_apply_of_mem_invariants _ _ hv] at this

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- A subrepresentation of an irreducible representation containing a nonzero vector is
everything. -/
theorem _root_.Representation.IsIrreducible.toSubmodule_eq_top_of_mem {ρ : Representation ℂ G V}
    (hρ : ρ.IsIrreducible) (N : Subrepresentation ρ) {v : V} (hv : v ∈ N.toSubmodule)
    (hv0 : v ≠ 0) :
    N.toSubmodule = ⊤ := by
  rcases hρ.eq_bot_or_eq_top N with hN | hN
  · rw [hN] at hv
    exact absurd ((Submodule.mem_bot ℂ).1 hv) hv0
  · rw [hN]
    rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- A subrepresentation of an irreducible representation missing some vector is `0`. -/
theorem _root_.Representation.IsIrreducible.toSubmodule_eq_bot_of_notMem {ρ : Representation ℂ G V}
    (hρ : ρ.IsIrreducible) (N : Subrepresentation ρ) {v : V} (hv : v ∉ N.toSubmodule) :
    N.toSubmodule = ⊥ := by
  rcases hρ.eq_bot_or_eq_top N with hN | hN
  · rw [hN]
    rfl
  · rw [hN] at hv
    exact absurd Submodule.mem_top hv

/-- `V^K` determines `V`: an injective map `V^K → W^K` commuting with the Hecke operators comes from
an equivalence `V ≃ W`. -/
theorem nonempty_equiv_of_haarHeckeOp_comm (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [ρ.IsSmooth] [σ.IsSmooth] (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (φ : V →ₗ[ℂ] W)
    (hφK : ∀ v ∈ Representation.invariants (ρ.comp K.subtype),
      φ v ∈ Representation.invariants (σ.comp K.subtype))
    (hφinj : ∀ v ∈ Representation.invariants (ρ.comp K.subtype), φ v = 0 → v = 0)
    (hcomm : ∀ f ∈ testFunctions G, IsBiInvariant K f →
      ∀ v ∈ Representation.invariants (ρ.comp K.subtype),
        φ (Representation.haarHeckeOp ρ f K v) = Representation.haarHeckeOp σ f K (φ v))
    (hne : Representation.invariants (ρ.comp K.subtype) ≠ ⊥) : Nonempty (ρ.Equiv σ) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set P := Representation.smoothAverage (ρ.comp K.subtype) (TauCeti.hasUnitProOrder_of_algebra ℚ)
  set Q := Representation.smoothAverage (σ.comp K.subtype) (TauCeti.hasUnitProOrder_of_algebra ℚ)
  have hkey : ∀ v ∈ Representation.invariants (ρ.comp K.subtype), ∀ g,
      φ (P (ρ g v)) = Q (σ g (φ v)) := by
    intro v hv g
    rw [← haarHeckeOp_indicator_doubleCoset ρ hKo g hv, ← haarHeckeOp_indicator_doubleCoset σ hKo g (hφK v hv)]
    exact hcomm _ (indicator_doubleCoset_mem hKo hKc g _).1 (indicator_doubleCoset_mem hKo hKc g _).2 v hv
  -- the graph `N`
  let N : Submodule ℂ (V × W) :=
    ⨅ g : G, LinearMap.ker
      (φ ∘ₗ P ∘ₗ ρ g ∘ₗ LinearMap.fst ℂ V W - Q ∘ₗ σ g ∘ₗ LinearMap.snd ℂ V W)
  have hN : ∀ x : V × W, x ∈ N ↔ ∀ g, φ (P (ρ g x.1)) = Q (σ g x.2) := fun x => by
    simp [N, sub_eq_zero]
  have hNst : ∀ h (x : V × W), x ∈ N → (ρ h x.1, σ h x.2) ∈ N := by
    intro h x hx
    rw [hN] at hx ⊢
    intro g
    have := hx (g * h)
    simpa only [map_mul, mul_apply_eq_comp] using this
  obtain ⟨v₀, hv₀, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hφv₀ : φ v₀ ≠ 0 := fun h => hv₀0 (hφinj v₀ hv₀ h)
  have hgraph : (v₀, φ v₀) ∈ N := (hN _).2 (hkey v₀ hv₀)
  -- the four subrepresentations
  let A : Subrepresentation σ :=
    { toSubmodule := N.comap (LinearMap.inr ℂ V W)
      apply_mem_toSubmodule := fun h w hw => by
        have := hNst h _ hw
        simpa using this }
  let B : Subrepresentation ρ :=
    { toSubmodule := N.comap (LinearMap.inl ℂ V W)
      apply_mem_toSubmodule := fun h v hv => by
        have := hNst h _ hv
        simpa using this }
  let C : Subrepresentation ρ :=
    { toSubmodule := N.map (LinearMap.fst ℂ V W)
      apply_mem_toSubmodule := fun h v hv => by
        obtain ⟨x, hx, rfl⟩ := hv
        exact ⟨_, hNst h x hx, rfl⟩ }
  let D : Subrepresentation σ :=
    { toSubmodule := N.map (LinearMap.snd ℂ V W)
      apply_mem_toSubmodule := fun h w hw => by
        obtain ⟨x, hx, rfl⟩ := hw
        exact ⟨_, hNst h x hx, rfl⟩ }
  have hA : A.toSubmodule = ⊥ := by
    refine hσ.toSubmodule_eq_bot_of_notMem A (v := φ v₀) fun h => hφv₀ ?_
    have hQ : Q (φ v₀) = φ v₀ :=
      Representation.smoothAverage_apply_of_mem_invariants _ _ (hφK v₀ hv₀)
    have := ((hN _).1 h) 1
    simpa [hQ] using this.symm
  have hB : B.toSubmodule = ⊥ := by
    refine hρ.toSubmodule_eq_bot_of_notMem B (v := v₀) fun h => hφv₀ ?_
    have hP : P v₀ = v₀ := Representation.smoothAverage_apply_of_mem_invariants _ _ hv₀
    have := ((hN _).1 h) 1
    simpa [hP] using this
  have hC : C.toSubmodule = ⊤ := hρ.toSubmodule_eq_top_of_mem C ⟨_, hgraph, rfl⟩ hv₀0
  have hD : D.toSubmodule = ⊤ := hσ.toSubmodule_eq_top_of_mem D ⟨_, hgraph, rfl⟩ hφv₀
  have huniq : ∀ v w w', (v, w) ∈ N → (v, w') ∈ N → w = w' := by
    intro v w w' h h'
    have h0 : w - w' ∈ A.toSubmodule := by
      change LinearMap.inr ℂ V W (w - w') ∈ N
      simpa using N.sub_mem h h'
    rw [hA] at h0
    exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 h0)
  have hex : ∀ v, ∃ w, (v, w) ∈ N := by
    intro v
    have : v ∈ C.toSubmodule := by rw [hC]; exact Submodule.mem_top
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x.2, hx⟩
  choose Φ hΦ using hex
  let Φl : V →ₗ[ℂ] W :=
    { toFun := Φ
      map_add' := fun v v' => huniq _ _ _ (hΦ (v + v')) (N.add_mem (hΦ v) (hΦ v'))
      map_smul' := fun c v => huniq _ _ _ (hΦ (c • v)) (N.smul_mem c (hΦ v)) }
  let I : ρ.IntertwiningMap σ :=
    { toLinearMap := Φl
      isIntertwining' := fun g => LinearMap.ext fun v =>
        huniq _ _ _ (hΦ (ρ g v)) (hNst g _ (hΦ v)) }
  refine ⟨I.ofBijective ⟨fun v v' hvv' => ?_, fun w => ?_⟩⟩
  · have h1 : (v - v', (0 : W)) ∈ N := by
      have := N.sub_mem (hΦ v) (hΦ v')
      have e : Φ v - Φ v' = 0 := sub_eq_zero.2 hvv'
      simpa [e] using this
    have h0 : v - v' ∈ B.toSubmodule := by
      change LinearMap.inl ℂ V W (v - v') ∈ N
      simpa using h1
    rw [hB] at h0
    exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 h0)
  · have : w ∈ D.toSubmodule := by rw [hD]; exact Submodule.mem_top
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x.1, huniq _ _ _ (hΦ x.1) hx⟩

/-- Convolution: the composite of two Hecke operators on `V^K` is a Hecke operator, of a function
not depending on the representation. -/
theorem exists_haarHeckeOp_comp {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {f f' : G → ℂ} (hf : f ∈ testFunctions G) (hfK : IsBiInvariant K f)
    (hf' : f' ∈ testFunctions G) (hf'K : IsBiInvariant K f') :
    ∃ F, F ∈ testFunctions G ∧ IsBiInvariant K F ∧
      ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) (v : W),
        v ∈ Representation.invariants (ρ.comp K.subtype) →
        Representation.haarHeckeOp ρ f K (Representation.haarHeckeOp ρ f' K v) =
          Representation.haarHeckeOp ρ F K v := by
  classical
  set μK := ((Measure.haar : Measure G) (K : Set G)).toReal
  have hr := haar_toReal_ne_zero_of_isOpen_isCompact hKo hKc
  have hSf := finite_setOf_out_ne_zero (K := K) hKo hf.2
  set S := hSf.toFinset
  have hS : ∀ c : G ⧸ K, f c.out ≠ 0 → c ∈ S := fun c hc => by simpa [S] using hc
  -- the convolution `conv x = ∑_{c ∈ S} f(c) f'(c⁻¹ x)`
  set conv : G → ℂ := fun x => ∑ c ∈ S, f c.out * f' (c.out⁻¹ * x)
  -- it is `μ(K)⁻¹` times the Hecke operator of `f` for left translation, applied to `f'`
  set lG := (Representation.trivial ℂ G ℂ).funLeft G
  have hlG : Representation.haarHeckeOp lG f K f' = (μK : ℂ) • conv := by
    rw [Representation.haarHeckeOp_apply_eq_finset_sum lG S hS]
    funext x
    simp [conv, lG, Finset.sum_apply, smul_eq_mul, Complex.real_smul]
    exact Or.inl rfl
  have hf'inv : f' ∈ Representation.invariants (lG.comp K.subtype) := by
    rw [Representation.mem_invariants]
    intro k
    funext x
    simp only [lG, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      Representation.funLeft_apply, Representation.trivial_apply, smul_eq_mul]
    exact (hf'K _ (K.inv_mem k.2) x).1
  -- left invariance
  have hleft := haarHeckeOp_mem_invariants lG hKo hf.2 (fun g k hk => (hfK k hk g).2)
    (fun l hl g => (hfK l hl g).1) hf'inv
  rw [hlG] at hleft
  have hconvK : IsBiInvariant K conv := by
    intro k hk x
    constructor
    · have := congrFun ((Representation.mem_invariants _ _).1 hleft ⟨k⁻¹, K.inv_mem hk⟩) x
      simp only [lG, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        Representation.funLeft_apply, Representation.trivial_apply, inv_inv, smul_eq_mul,
        Pi.smul_apply] at this
      exact mul_left_cancel₀ (by exact_mod_cast hr) this
    · simp only [conv, ← mul_assoc, (hf'K k hk _).2]
  -- compact support
  have hCmp : IsCompact (tsupport f * tsupport f') := hf.2.mul hf'.2
  have hconvT : conv ∈ testFunctions G := by
    refine mem_testFunctions_of_mul_right hKo (fun g k hk => (hconvK k hk g).2) hCmp ?_
    intro x hx
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have h1 : f c.out ≠ 0 := left_ne_zero_of_mul hc
    have h2 : f' (c.out⁻¹ * x) ≠ 0 := right_ne_zero_of_mul hc
    exact ⟨c.out, subset_tsupport _ h1, c.out⁻¹ * x, subset_tsupport _ h2, mul_inv_cancel_left _ _⟩
  refine ⟨(μK : ℂ) • conv, (testFunctions G).smul_mem _ hconvT, ?_, ?_⟩
  · intro k hk x
    simp only [Pi.smul_apply, (hconvK k hk x).1, (hconvK k hk x).2, and_self]
  · intro W _ _ ρ v hv
    have hHO : ∀ F : G → ℂ, Representation.haarHeckeOp ρ F K = μK • ρ.heckeOperator K F := fun F => by
      rw [Representation.haarHeckeOp, Representation.heckeOperator_def]
    have hf'fin : (Function.support fun q : G ⧸ K => f' q.out).Finite :=
      finite_setOf_out_ne_zero (K := K) hKo hf'.2
    have hffin : (Function.support fun q : G ⧸ K => f q.out).Finite := hSf
    have hcomp := Representation.heckeOperator_heckeOperator (ρ := ρ) (K := K) (f := f')
      (fun g k hk => (hf'K k hk g).2) hf'fin (by rwa [Representation.weightSpace_one]) hffin
    have hconv' : (fun x => ∑ q ∈ hffin.toFinset, f q.out * f' (q.out⁻¹ * x)) = conv := rfl
    rw [hconv'] at hcomp
    rw [Representation.haarHeckeOp_smul_left ρ hKo hconvT, hHO, hHO, hHO, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.map_smul_of_tower, hcomp, LinearMap.smul_apply, ← Complex.coe_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- Bi-`K`-invariant functions form a vector space. -/
theorem IsBiInvariant.add_smul {K : Subgroup G} {f f' : G → ℂ} (hf : IsBiInvariant K f)
    (hf' : IsBiInvariant K f') (c : ℂ) : IsBiInvariant K (f + c • f') := fun k hk g => by
  simp only [Pi.add_apply, Pi.smul_apply, (hf k hk g).1, (hf k hk g).2, (hf' k hk g).1,
    (hf' k hk g).2, and_self]

/-! ### Linear independence of characters -/

section Independence

variable (hG : ∀ U ∈ nhds (1 : G), ∃ K : Subgroup G,
  IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
include hG

/-- **Linear independence of characters** (Casselman, *Introduction to the theory of admissible
representations of p-adic reductive groups*, Prop. 2.3.1, p. 25; Renard III.1.13): for a
group in which compact open subgroups form a basis of neighbourhoods of `1`, the distribution
characters of pairwise inequivalent irreducible admissible representations are linearly
independent. -/
theorem eq_zero_of_sum_traceOf {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i)) (hirr : ∀ i, (ρ i).IsIrreducible)
    (hadm : ∀ i, (ρ i).IsAdmissible) (hineq : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    (c : ι → ℂ) (hc : ∀ f ∈ testFunctions G, ∑ i, c i * Representation.traceOf (ρ i) f = 0) :
    c = 0 := by
  classical
  have hsm : ∀ i, (ρ i).IsSmooth := fun i => (hadm i).toIsSmooth
  -- nonzero vectors and a compact open `K` fixing all of them
  have hnt : ∀ i, ∃ v : V i, v ≠ 0 := fun i => by
    obtain ⟨a, b, hab⟩ := (hirr i).exists_pair_ne
    by_contra h
    push Not at h
    have : Subsingleton (V i) := ⟨fun x y => by rw [h x, h y]⟩
    exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  choose v hv using hnt
  have hU : (⋂ i, (Representation.stabilizer (ρ i) (v i) : Set G)) ∈ nhds (1 : G) :=
    (Filter.iInter_mem).2 fun i =>
      ((hsm i).isOpen_stabilizer (v i)).mem_nhds (Subgroup.one_mem _)
  obtain ⟨K, hKo, hKc, hKU⟩ := hG _ hU
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hvK : ∀ i, v i ∈ Representation.invariants ((ρ i).comp K.subtype) := fun i => by
    rw [Representation.mem_invariants]
    intro k
    exact Representation.mem_stabilizer.1 (Set.mem_iInter.1 (hKU k.2) i)
  set T : (i : ι) → Submodule ℂ (V i) := fun i => Representation.invariants ((ρ i).comp K.subtype)
  have hfd : ∀ i, FiniteDimensional ℂ (T i) := fun i => (hadm i).finite_invariants ⟨K, hKo⟩ hKc
  have hnt' : ∀ i, Nontrivial (T i) := fun i =>
    ⟨⟨⟨v i, hvK i⟩, 0, fun h => hv i (congrArg Subtype.val h)⟩⟩
  -- the Hecke operator of `f` on each `V_i^K`
  have hmap : ∀ f, f ∈ testFunctions G → IsBiInvariant K f → ∀ i, ∀ x ∈ T i,
      Representation.haarHeckeOp (ρ i) f K x ∈ T i := fun f hf hfK i x hx =>
    haarHeckeOp_mem_invariants (ρ i) hKo hf.2 (fun g k hk => (hfK k hk g).2)
      (fun l hl g => (hfK l hl g).1) hx
  let tOf : ∀ f, f ∈ testFunctions G → IsBiInvariant K f → ∀ i, Module.End ℂ (T i) :=
    fun f hf hfK i => (Representation.haarHeckeOp (ρ i) f K).restrict (hmap f hf hfK i)
  have htOf : ∀ f hf hfK i (x : T i), ((tOf f hf hfK i x : T i) : V i) =
      Representation.haarHeckeOp (ρ i) f K x := fun _ _ _ _ _ => rfl
  -- the algebra of Hecke operators
  let B : Subalgebra ℂ (∀ i, Module.End ℂ (T i)) :=
    { carrier := {t | ∃ f, ∃ (hf : f ∈ testFunctions G) (hfK : IsBiInvariant K f),
        t = tOf f hf hfK}
      mul_mem' := by
        rintro _ _ ⟨f, hf, hfK, rfl⟩ ⟨f', hf', hf'K, rfl⟩
        obtain ⟨F, hF, hFK, hcomp⟩ := exists_haarHeckeOp_comp hKo hKc hf hfK hf' hf'K
        refine ⟨F, hF, hFK, funext fun i => LinearMap.ext fun x => Subtype.ext ?_⟩
        exact hcomp (ρ i) x x.2
      add_mem' := by
        rintro _ _ ⟨f, hf, hfK, rfl⟩ ⟨f', hf', hf'K, rfl⟩
        have h := (testFunctions G).add_mem hf ((testFunctions G).smul_mem 1 hf')
        refine ⟨f + (1 : ℂ) • f', h, hfK.add_smul hf'K 1,
          funext fun i => LinearMap.ext fun x => Subtype.ext ?_⟩
        change _ = Representation.haarHeckeOp (ρ i) (f + (1 : ℂ) • f') K x
        rw [Representation.haarHeckeOp_add_smul_left (ρ i) hKo hf hf', one_smul]
        rfl
      algebraMap_mem' := by
        intro a
        set u := (((Measure.haar : Measure G) (K : Set G)).toReal⁻¹ : ℂ) •
          (K : Set G).indicator (1 : G → ℂ)
        obtain ⟨hu, huK⟩ := smul_indicator_subgroup_mem_testFunctions K hKo hKc
          (((Measure.haar : Measure G) (K : Set G)).toReal⁻¹ : ℂ)
        have h0 := (testFunctions G).zero_mem
        have hbi0 : IsBiInvariant K (0 : G → ℂ) := fun _ _ _ => ⟨rfl, rfl⟩
        refine ⟨0 + a • u, (testFunctions G).add_mem h0 ((testFunctions G).smul_mem a hu),
          hbi0.add_smul huK a, funext fun i => LinearMap.ext fun x => Subtype.ext ?_⟩
        change _ = Representation.haarHeckeOp (ρ i) (0 + a • u) K x
        rw [Representation.haarHeckeOp_add_smul_left (ρ i) hKo h0 hu,
          haarHeckeOp_indicator_subgroup (ρ i) hKo hKc x.2]
        rw [show Representation.haarHeckeOp (ρ i) 0 K x = 0 by
          rw [Representation.haarHeckeOp_apply_eq_finset_sum (ρ i) ∅ (fun c hc => absurd rfl hc)]; simp, zero_add]
        rfl }
  have hmemB : ∀ f hf hfK, tOf f hf hfK ∈ B := fun f hf hfK => ⟨f, hf, hfK, rfl⟩
  refine eq_zero_of_forall_sum_trace B ?_ ?_ c ?_
  · -- simplicity
    intro i M hM
    have hMK : M.map (T i).subtype ≤ T i := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have hstab : ∀ f ∈ testFunctions G, IsBiInvariant K f → ∀ m ∈ M.map (T i).subtype,
        Representation.haarHeckeOp (ρ i) f K m ∈ M.map (T i).subtype := by
      rintro f hf hfK _ ⟨x, hx, rfl⟩
      exact ⟨_, hM _ (hmemB f hf hfK) x hx, rfl⟩
    rcases eq_bot_or_eq_of_haarHeckeOp_mem (ρ i) (hirr i) hKo hKc _ hMK hstab with h | h
    · left
      exact (Submodule.map_injective_of_injective (T i).injective_subtype)
        (h.trans (Submodule.map_bot _).symm)
    · right
      refine (Submodule.map_injective_of_injective (T i).injective_subtype) ?_
      rw [h, Submodule.map_subtype_top]
  · -- non-isomorphism
    intro i j ⟨e, he⟩
    let P := LinearMap.codRestrict (T i)
      (Representation.smoothAverage ((ρ i).comp K.subtype) (TauCeti.hasUnitProOrder_of_algebra ℚ))
      (fun x => Representation.smoothAverage_apply_mem_invariants _ _ x)
    have hP : ∀ x (hx : x ∈ T i), P x = ⟨x, hx⟩ := fun x hx =>
      Subtype.ext (Representation.smoothAverage_apply_of_mem_invariants _ _ hx)
    refine hineq i j (nonempty_equiv_of_haarHeckeOp_comm (ρ i) (ρ j) (hirr i) (hirr j) hKo hKc
      ((T j).subtype ∘ₗ e.toLinearMap ∘ₗ P) ?_ ?_ ?_ ?_)
    · intro x hx
      exact (e (P x)).2
    · intro x hx h0
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, hP x hx, ZeroMemClass.coe_eq_zero,
        LinearEquiv.map_eq_zero_iff] at h0
      exact congrArg Subtype.val h0
    · intro f hf hfK x hx
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, hP x hx, hP _ (hmap f hf hfK i x hx)]
      have := he _ (hmemB f hf hfK) ⟨x, hx⟩
      exact congrArg Subtype.val this
    · intro h
      have := hvK i
      exact hv i (by simpa [T, h] using this)
  · -- traces
    rintro _ ⟨f, hf, hfK, rfl⟩
    rw [← hc f hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact (Representation.traceOf_eq (ρ i) hf K
      ⟨hKo, hKc, hfK, hfd i, hmap f hf hfK i⟩).symm

open Classical in
/-- Grouped form of `eq_zero_of_sum_traceOf`: for an arbitrary finite family of irreducible
admissible representations, if `∑_j b_j tr ρ_j(f) = 0` for every test function `f`, the
coefficients sum to zero on each equivalence class of the family. -/
theorem sum_filter_equiv_eq_zero_of_sum_traceOf {J : Type*} [Fintype J] {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (ρ : ∀ j, Representation ℂ G (V j))
    (hirr : ∀ j, (ρ j).IsIrreducible) (hadm : ∀ j, (ρ j).IsAdmissible) (b : J → ℂ)
    (hb : ∀ f ∈ testFunctions G, ∑ j, b j * Representation.traceOf (ρ j) f = 0) (j₀ : J) :
    ∑ j ∈ Finset.univ.filter (fun j => Nonempty ((ρ j).Equiv (ρ j₀))), b j = 0 := by
  -- `rep j`: a chosen member of the class of `j`
  let r : J → J := fun j => @Classical.epsilon J ⟨j⟩ fun i => Nonempty ((ρ i).Equiv (ρ j))
  have hr : ∀ j, Nonempty ((ρ (r j)).Equiv (ρ j)) := fun j =>
    @Classical.epsilon_spec J (fun i => Nonempty ((ρ i).Equiv (ρ j))) ⟨j, ⟨.refl _⟩⟩
  have hrr : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → r i = r j := by
    rintro i j ⟨e⟩
    have : (fun k => Nonempty ((ρ k).Equiv (ρ i))) = fun k => Nonempty ((ρ k).Equiv (ρ j)) :=
      funext fun k => propext ⟨fun ⟨e'⟩ => ⟨e'.trans e⟩, fun ⟨e'⟩ => ⟨e'.trans e.symm⟩⟩
    change @Classical.epsilon J ⟨i⟩ _ = @Classical.epsilon J ⟨j⟩ _
    congr 1
  have hrel : ∀ j, Nonempty ((ρ j).Equiv (ρ j₀)) ↔ r j = r j₀ := fun j =>
    ⟨hrr j j₀, fun h => by
      obtain ⟨e₁⟩ := hr j
      obtain ⟨e₂⟩ := hr j₀
      rw [h] at e₁
      exact ⟨e₁.symm.trans e₂⟩⟩
  let R := Finset.univ.image r
  let c : R → ℂ := fun q => ∑ j ∈ Finset.univ.filter (fun j => r j = q), b j
  have hineq : ∀ p q : R, Nonempty ((ρ p).Equiv (ρ q)) → p = q := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨e₁⟩ := hr i
    obtain ⟨e₂⟩ := hr j
    obtain ⟨e⟩ := he
    exact Subtype.ext (hrr i j ⟨e₁.symm.trans (e.trans e₂)⟩)
  have hc := eq_zero_of_sum_traceOf hG (fun q : R => ρ q) (fun q => hirr q) (fun q => hadm q)
    hineq c (fun f hf => by
      rw [← hb f hf]
      have htr : ∀ j, Representation.traceOf (ρ j) f = Representation.traceOf (ρ (r j)) f :=
        fun j => (Representation.traceOf_eq_of_equiv (hr j).some hf).symm
      rw [Finset.sum_congr rfl fun j _ => congrArg (b j * ·) (htr j)]
      simp only [c, Finset.sum_mul]
      rw [Finset.sum_coe_sort R (fun q => ∑ j ∈ Finset.univ.filter (fun j => r j = q),
        b j * Representation.traceOf (ρ q) f)]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := R) (g := r)
        (fun j _ => Finset.mem_image_of_mem r (Finset.mem_univ j))]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2])
  have h0 := congrFun hc ⟨r j₀, Finset.mem_image_of_mem r (Finset.mem_univ j₀)⟩
  simp only [c, Pi.zero_apply] at h0
  rw [← h0]
  exact Finset.sum_congr (Finset.filter_congr fun j _ => hrel j) fun _ _ => rfl

end Independence

end GSpinGGP
