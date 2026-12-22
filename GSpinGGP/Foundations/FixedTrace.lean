/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CharacterIndependence
import TauCeti.RepresentationTheory.Tensor.External

/-!
# The character of a smooth representation as a limit of traces on fixed vectors

For a smooth representation `ρ` of `G` on `V` and a compact open subgroup `K`, let `e_K` be the
averaging projector onto `V^K` (Tau Ceti's `Representation.smoothAverage`).  The number
`tr(e_K ρ(g) | V^K)` (`Representation.fixedTrace`) is the value of the character distribution at the
normalized indicator of `K g K` (`traceOf_doubleCosetFun`).  Hence a function `θ`
representing the character, continuous at `g`, satisfies `θ(g) = lim_K tr(e_K ρ(g) | V^K)`
(`exists_nhds_norm_fixedTrace_sub_le`).

The numbers `tr(e_K ρ(g) | V^K)` are compatible with pullback along homomorphisms
(`Representation.fixedTrace_comp`), with equivalences (`Representation.Equiv.fixedTrace_eq`) and
multiplicative on external tensor products (`Representation.fixedTrace_externalTensor`).  So the
character of a representation of `M` whose pullback to `G₁ × G₂` is `ρ₁ ⊠ ρ₂` is `θ₁ θ₂`
(`character_eq_mul_of_equiv_externalTensor`).

Source: Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, Univ.
Lecture Series 16, AMS 1999, preface, p. ix (the character of an admissible representation); the
arguments are elementary.
-/

open MeasureTheory Topology
open scoped Pointwise TensorProduct

noncomputable section

namespace Representation

variable {G G' V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The averaging projector `e_K : V → V^K` of a smooth representation, `K` a compact subgroup. -/
def fixedProj (ρ : Representation ℂ G V) [ρ.IsSmooth] (K : Subgroup G) [CompactSpace K] :
    V →ₗ[ℂ] ↥(invariants (ρ.comp K.subtype)) :=
  (smoothAverage (ρ.comp K.subtype) (TauCeti.hasUnitProOrder_of_algebra ℚ)).codRestrict _
    (smoothAverage_apply_mem_invariants _ _)

/-- `tr(e_K ρ(g) | V^K)`. -/
def fixedTrace (ρ : Representation ℂ G V) [ρ.IsSmooth] (K : Subgroup G) [CompactSpace K] (g : G) :
    ℂ :=
  LinearMap.trace ℂ _ (ρ.fixedProj K ∘ₗ ρ g ∘ₗ (invariants (ρ.comp K.subtype)).subtype)

section Proj

variable (ρ : Representation ℂ G V) [ρ.IsSmooth] (K : Subgroup G) [CompactSpace K]

theorem fixedProj_apply_coe (v : ↥(invariants (ρ.comp K.subtype))) : ρ.fixedProj K v = v :=
  Subtype.ext (smoothAverage_apply_of_mem_invariants _ _ v.2)

/-- A linear map `f` with `f(ρ(k) v) = f(v)` for `k ∈ K` factors through `e_K`. -/
theorem map_fixedProj {W : Type*} [AddCommGroup W] [Module ℂ W] {f : V →ₗ[ℂ] W}
    (hf : ∀ k ∈ K, ∀ v, f (ρ k v) = f v) (v : V) : f (ρ.fixedProj K v) = f v :=
  map_smoothAverage_of_forall_apply_eq (ρ.comp K.subtype) _ f fun k => hf k k.2 v

/-- `e_K` is the only `K`-invariant linear map `V → V^K` that is the identity on `V^K`. -/
theorem fixedProj_eq_of_forall {Q : V →ₗ[ℂ] V}
    (hQid : ∀ v ∈ invariants (ρ.comp K.subtype), Q v = v)
    (hQK : ∀ k ∈ K, ∀ v, Q (ρ k v) = Q v) (v : V) : (ρ.fixedProj K v : V) = Q v := by
  rw [← ρ.map_fixedProj K hQK v, hQid _ (ρ.fixedProj K v).2]

theorem fixedProj_apply_apply {k : G} (hk : k ∈ K) (v : V) :
    ρ.fixedProj K (ρ k v) = ρ.fixedProj K v :=
  Subtype.ext (smoothAverage_apply_apply (ρ.comp K.subtype) _ ⟨k, hk⟩ v)

end Proj

/-- Traces on fixed vectors agree along an isomorphism of the spaces of fixed vectors compatible
with the operators `e_K ρ(g)`. -/
theorem fixedTrace_eq_of_linearEquiv {ρ : Representation ℂ G V} [ρ.IsSmooth]
    {σ : Representation ℂ G' W} [σ.IsSmooth] {K : Subgroup G} [CompactSpace K] {K' : Subgroup G'}
    [CompactSpace K'] {g : G} {g' : G'}
    (E : ↥(invariants (ρ.comp K.subtype)) ≃ₗ[ℂ] ↥(invariants (σ.comp K'.subtype)))
    (hE : ∀ v : ↥(invariants (ρ.comp K.subtype)),
      E (ρ.fixedProj K (ρ g v)) = σ.fixedProj K' (σ g' (E v))) :
    ρ.fixedTrace K g = σ.fixedTrace K' g' := by
  rw [fixedTrace, ← LinearMap.trace_conj' _ E]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  have := hE (E.symm w)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this

/-- `tr(e_K ρ(g) | V^K)` is invariant under equivalence of representations. -/
theorem Equiv.fixedTrace_eq {ρ : Representation ℂ G V} [ρ.IsSmooth]
    {σ : Representation ℂ G W} [σ.IsSmooth] (e : ρ.Equiv σ) (K : Subgroup G) [CompactSpace K]
    (g : G) : ρ.fixedTrace K g = σ.fixedTrace K g := by
  have he : ∀ (g : G) (v : V), e (ρ g v) = σ g (e v) := fun g v =>
    e.toIntertwiningMap.isIntertwining ρ σ g v
  have hm : (invariants (ρ.comp K.subtype)).map (e.toLinearEquiv : V →ₗ[ℂ] W) =
      invariants (σ.comp K.subtype) := by
    refine le_antisymm ?_ fun w hw => ⟨e.symm w, ?_, e.toLinearEquiv.apply_symm_apply w⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (Equiv.mem_invariants_comp_iff e K v).2 hv
    · rw [SetLike.mem_coe, ← Equiv.mem_invariants_comp_iff e K]
      convert hw
      exact e.toLinearEquiv.apply_symm_apply w
  refine fixedTrace_eq_of_linearEquiv (e.toLinearEquiv.ofSubmodules _ _ hm) fun v =>
    Subtype.ext ?_
  have hv : ∀ x : ↥(invariants (ρ.comp K.subtype)),
      (e.toLinearEquiv.ofSubmodules _ _ hm x : W) = e x := fun _ => rfl
  rw [hv, hv, ← he]
  -- both sides are `e_K` applied to `e (ρ g v)`
  set f : V →ₗ[ℂ] ↥(invariants (σ.comp K.subtype)) :=
    σ.fixedProj K ∘ₗ (e.toLinearEquiv : V →ₗ[ℂ] W)
  have h := ρ.map_fixedProj K (f := f) (fun k hk x => by
    change σ.fixedProj K (e (ρ k x)) = σ.fixedProj K (e x)
    rw [he, σ.fixedProj_apply_apply K hk]) (ρ g v)
  have h' : σ.fixedProj K (e (ρ.fixedProj K (ρ g v))) = σ.fixedProj K (e (ρ g v)) := h
  rw [← h']
  exact (congrArg Subtype.val (σ.fixedProj_apply_coe K
    ⟨_, (Equiv.mem_invariants_comp_iff e K _).2 (ρ.fixedProj K (ρ g v)).2⟩)).symm

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- Admissibility pulls back along a continuous open homomorphism. -/
theorem IsAdmissible.comp_of_isOpenMap {ρ : Representation ℂ G V} (hρ : ρ.IsAdmissible)
    {p : G' →* G} (hpc : Continuous p) (hpo : IsOpenMap p) :
    Representation.IsAdmissible (ρ.comp p) := by
  have := hρ.1
  refine ⟨IsSmooth.comp (ρ := ρ) hpc, fun K hKo hKc => ?_⟩
  rw [invariants_comp_comp_subtype]
  exact hρ.2 _ (by rw [Subgroup.coe_map]; exact hpo _ hKo)
    (by rw [Subgroup.coe_map]; exact hKc.image hpc)

/-- **Pullback**: for `p : G' → G` and `K = p(K')`, `V^K = V^{K'}` and
`tr(e_K ρ(p g) | V^K) = tr(e_{K'} (ρ ∘ p)(g) | V^{K'})`. -/
theorem fixedTrace_comp (ρ : Representation ℂ G V) [ρ.IsSmooth] (p : G' →* G)
    [IsSmooth (ρ.comp p)] (K' : Subgroup G') [CompactSpace K'] [CompactSpace ↥(K'.map p)] (g : G') :
    fixedTrace (ρ.comp p) K' g = ρ.fixedTrace (K'.map p) (p g) := by
  have hinv : invariants ((ρ.comp p).comp K'.subtype) = invariants (ρ.comp (K'.map p).subtype) :=
    invariants_comp_comp_subtype ρ p K'
  refine fixedTrace_eq_of_linearEquiv (LinearEquiv.ofEq _ _ hinv) fun v => Subtype.ext ?_
  refine fixedProj_eq_of_forall (ρ.comp p) K'
    (Q := (invariants _).subtype ∘ₗ ρ.fixedProj (K'.map p)) (fun v hv => ?_)
    (fun k hk v => ?_) _
  · rw [hinv] at hv
    exact congrArg Subtype.val (ρ.fixedProj_apply_coe _ ⟨v, hv⟩)
  · exact congrArg Subtype.val (ρ.fixedProj_apply_apply _ (Subgroup.mem_map_of_mem p hk) v)

section Tensor

variable (ρ : Representation ℂ G V) [ρ.IsSmooth] (σ : Representation ℂ G' W) [σ.IsSmooth]
  [(ρ.externalTensor σ).IsSmooth] (K : Subgroup G) [CompactSpace K] (K' : Subgroup G')
  [CompactSpace K'] [CompactSpace ↥(K.prod K')]

/-- `e_{K × K'} = e_K ⊗ e_{K'}` on `V ⊗ W`. -/
theorem fixedProj_externalTensor (x : V ⊗[ℂ] W) :
    ((ρ.externalTensor σ).fixedProj (K.prod K') x : V ⊗[ℂ] W) =
      TensorProduct.map ((invariants _).subtype ∘ₗ ρ.fixedProj K)
        ((invariants _).subtype ∘ₗ σ.fixedProj K') x := by
  set Q := TensorProduct.map ((invariants _).subtype ∘ₗ ρ.fixedProj K)
    ((invariants _).subtype ∘ₗ σ.fixedProj K') with hQdef
  set P := (ρ.externalTensor σ).fixedProj (K.prod K') with hP
  have hQ : ∀ x, Q x ∈ invariants ((ρ.externalTensor σ).comp (K.prod K').subtype) := by
    intro x
    rw [mem_invariants]
    rintro ⟨⟨k, k'⟩, hk, hk'⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul v w =>
      change TensorProduct.map (ρ k) (σ k') ((ρ.fixedProj K v : V) ⊗ₜ (σ.fixedProj K' w : W)) =
        (ρ.fixedProj K v : V) ⊗ₜ (σ.fixedProj K' w : W)
      rw [TensorProduct.map_tmul]
      exact congrArg₂ _ ((mem_invariants _ _).1 (ρ.fixedProj K v).2 ⟨k, hk⟩)
        ((mem_invariants _ _).1 (σ.fixedProj K' w).2 ⟨k', hk'⟩)
  -- `e_{K × K'} ∘ (e_K ⊗ e_{K'}) = e_{K × K'}`
  have hPQ : ∀ x, P (Q x) = P x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul v w =>
      change P ((ρ.fixedProj K v : V) ⊗ₜ (σ.fixedProj K' w : W)) = P (v ⊗ₜ w)
      have h1 := ρ.map_fixedProj K (f := P ∘ₗ (TensorProduct.mk ℂ V W).flip (σ.fixedProj K' w))
        (fun k hk v => by
          have := (ρ.externalTensor σ).fixedProj_apply_apply (K.prod K') (k := (k, 1))
            ⟨hk, K'.one_mem⟩ (v ⊗ₜ (σ.fixedProj K' w : W))
          rwa [externalTensor_apply_tmul, map_one] at this) v
      have h2 := σ.map_fixedProj K' (f := P ∘ₗ TensorProduct.mk ℂ V W v)
        (fun k hk w => by
          have := (ρ.externalTensor σ).fixedProj_apply_apply (K.prod K') (k := (1, k))
            ⟨K.one_mem, hk⟩ (v ⊗ₜ w)
          rwa [externalTensor_apply_tmul, map_one] at this) w
      exact h1.trans h2
  rw [← hPQ x]
  exact congrArg Subtype.val ((ρ.externalTensor σ).fixedProj_apply_coe _ ⟨Q x, hQ x⟩)

/-- `V^K ⊗ W^{K'} ≃ (V ⊗ W)^{K × K'}`. -/
def fixedTensorEquiv :
    ↥(invariants (ρ.comp K.subtype)) ⊗[ℂ] ↥(invariants (σ.comp K'.subtype)) ≃ₗ[ℂ]
      ↥(invariants ((ρ.externalTensor σ).comp (K.prod K').subtype)) :=
  LinearEquiv.ofLinearMap
    ((ρ.externalTensor σ).fixedProj (K.prod K') ∘ₗ
      TensorProduct.map (invariants _).subtype (invariants _).subtype)
    (TensorProduct.map (ρ.fixedProj K) (σ.fixedProj K') ∘ₗ (invariants _).subtype)
    (LinearMap.ext fun x => Subtype.ext <| by
      have h : TensorProduct.map (invariants (ρ.comp K.subtype)).subtype
          (invariants (σ.comp K'.subtype)).subtype
          (TensorProduct.map (ρ.fixedProj K) (σ.fixedProj K') (x : V ⊗[ℂ] W)) = x := by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← fixedProj_externalTensor,
          fixedProj_apply_coe]
      exact (congrArg (fun y => ((ρ.externalTensor σ).fixedProj (K.prod K') y : V ⊗[ℂ] W)) h).trans
        (congrArg Subtype.val (fixedProj_apply_coe _ _ x)))
    (TensorProduct.ext' fun v w => by
      change TensorProduct.map (ρ.fixedProj K) (σ.fixedProj K')
        ((ρ.externalTensor σ).fixedProj (K.prod K') ((v : V) ⊗ₜ (w : W)) : V ⊗[ℂ] W) = v ⊗ₜ w
      rw [fixedProj_externalTensor, TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, fixedProj_apply_coe])

/-- **Multiplicativity**: `tr(e_{K × K'} (ρ ⊠ σ)(g, g')) = tr(e_K ρ(g)) tr(e_{K'} σ(g'))`. -/
theorem fixedTrace_externalTensor [FiniteDimensional ℂ ↥(invariants (ρ.comp K.subtype))]
    [FiniteDimensional ℂ ↥(invariants (σ.comp K'.subtype))] (g : G) (g' : G') :
    (ρ.externalTensor σ).fixedTrace (K.prod K') (g, g') =
      ρ.fixedTrace K g * σ.fixedTrace K' g' := by
  rw [fixedTrace, fixedTrace, fixedTrace, ← LinearMap.trace_tensorProduct',
    ← LinearMap.trace_conj' _ (fixedTensorEquiv ρ σ K K').symm]
  refine congrArg _ (TensorProduct.ext' fun v w => ?_)
  change TensorProduct.map (ρ.fixedProj K) (σ.fixedProj K')
    ((ρ.externalTensor σ).fixedProj (K.prod K') ((ρ.externalTensor σ) (g, g')
      ((ρ.externalTensor σ).fixedProj (K.prod K') ((v : V) ⊗ₜ (w : W)) : V ⊗[ℂ] W)) :
        V ⊗[ℂ] W) = (ρ.fixedProj K (ρ g v)) ⊗ₜ (σ.fixedProj K' (σ g' w))
  rw [fixedProj_externalTensor, fixedProj_externalTensor, TensorProduct.map_tmul,
    externalTensor_apply_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, fixedProj_apply_coe]

end Tensor

end Representation

namespace GSpinGGP

open Representation

section Limit

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]

/-- `θ_ρ` is the character of `ρ` and is continuous on `S`, if such a function exists (as
`characterOn_spec` for unitary representations). -/
theorem _root_.Representation.characterOn_spec {ρ : Representation ℂ G V} {S : Set G}
    (h : ∃ θ, ρ.IsCharacterOf θ ∧ ContinuousOn θ S) :
    ρ.IsCharacterOf (ρ.characterOn S) ∧ ContinuousOn (ρ.characterOn S) S := by
  unfold Representation.characterOn
  split_ifs
  exact h.choose_spec

/-- Equivalent representations have the same characters. -/
theorem _root_.Representation.Equiv.isCharacterOf {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) {θ : G → ℂ}
    (h : σ.IsCharacterOf θ) : ρ.IsCharacterOf θ :=
  ⟨h.1, fun f hf => (h.2 f hf).trans (Representation.traceOf_eq_of_equiv e hf).symm⟩

/-- The indicator of `K g K`, normalized so that `ρ` of it is `e_K ρ(g)` on `V^K`. -/
def doubleCosetFun (K : Subgroup G) (g : G) : G → ℂ :=
  (((Measure.haar : Measure G) (K : Set G)).toReal *
    ((ConjAct.toConjAct g • K).subgroupOf K).index : ℂ)⁻¹ •
      (DoubleCoset.doubleCoset g K K).indicator 1

/-- The normalized indicator of `K g K` is a bi-`K`-invariant test function. -/
theorem doubleCosetFun_mem {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (g : G) :
    doubleCosetFun K g ∈ testFunctions G ∧ IsBiInvariant K (doubleCosetFun K g) :=
  indicator_doubleCoset_mem hKo hKc g _

/-- **The value of the character distribution at the normalized indicator of `K g K` is
`tr(e_K ρ(g) | V^K)`.** -/
theorem traceOf_doubleCosetFun {ρ : Representation ℂ G V} [ρ.IsSmooth] (hρ : ρ.IsAdmissible)
    {K : Subgroup G} [CompactSpace K] (hKo : IsOpen (K : Set G)) (g : G) :
    Representation.traceOf ρ (doubleCosetFun K g) = ρ.fixedTrace K g := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  obtain ⟨hf, hfK⟩ := doubleCosetFun_mem hKo hKc g
  have hD : Representation.TraceDatum ρ (doubleCosetFun K g) K :=
    ⟨hKo, hKc, hfK, hρ.2 K hKo hKc, fun v hv =>
      heckeOp_mem_invariants ρ hKo hf.2 (fun x k hk => (hfK k hk x).2)
        (fun k hk x => (hfK k hk x).1) hv⟩
  rw [Representation.traceOf_eq ρ hf K hD]
  refine congrArg _ (LinearMap.ext fun v => Subtype.ext ?_)
  exact heckeOp_indicator_doubleCoset ρ hKo g v.2

/-- The normalized indicator of `K g K` has integral `1` (`heckeOp_indicator_doubleCoset` for the
trivial representation). -/
theorem integral_doubleCosetFun {K : Subgroup G} [CompactSpace K] (hKo : IsOpen (K : Set G))
    (g : G) : ∫ x, doubleCosetFun K g x ∂(Measure.haar : Measure G) = 1 := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  obtain ⟨hf, hfK⟩ := doubleCosetFun_mem hKo hKc g
  have hinv : (1 : ℂ) ∈ invariants ((Representation.trivial ℂ G ℂ).comp K.subtype) := by
    rw [mem_invariants]; intro k; rfl
  have h : heckeOp (Representation.trivial ℂ G ℂ) (doubleCosetFun K g) K 1 = 1 :=
    (heckeOp_indicator_doubleCoset (Representation.trivial ℂ G ℂ) hKo g hinv).trans
      (smoothAverage_apply_of_mem_invariants _ _ hinv)
  rw [heckeOp_apply_of_finite _ _ _ (finite_setOf_out_ne_zero hKo hf.2)] at h
  rw [integral_eq_smul_finsum_quotient hKo hKc.measure_lt_top.ne (fun x k hk => (hfK k hk x).2)
    hf.2, ← h]
  exact congrArg _ (finsum_congr fun c => (mul_one _).symm)

/-- **The character at a point of continuity is the limit of the traces on fixed vectors**: if the
function `θ` represents the character of the admissible representation `ρ` and is continuous at `g`,
then `tr(e_K ρ(g) | V^K)` is within `ε` of `θ(g)` for every small enough compact open `K`. -/
theorem exists_nhds_norm_fixedTrace_sub_le [T2Space G] {ρ : Representation ℂ G V} [ρ.IsSmooth]
    (hρ : ρ.IsAdmissible) {θ : G → ℂ} (hθ : ρ.IsCharacterOf θ) {g : G} (hg : ContinuousAt θ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 (1 : G), ∀ (K : Subgroup G) [CompactSpace K], IsOpen (K : Set G) → (K : Set G) ⊆ N →
      ‖ρ.fixedTrace K g - θ g‖ ≤ ε := by
  have hm : ContinuousAt (fun p : G × G => p.1 * g * p.2) (1, 1) := by fun_prop
  have hev : ∀ᶠ p : G × G in 𝓝 (1, 1), ‖θ (p.1 * g * p.2) - θ g‖ < ε := by
    have h1 : Filter.Tendsto (fun p : G × G => p.1 * g * p.2) (𝓝 (1, 1)) (𝓝 g) := by
      have := hm.tendsto
      simpa using this
    exact h1.eventually (by
      have := Metric.continuousAt_iff'.1 hg ε hε
      simpa only [dist_eq_norm] using this)
  rw [nhds_prod_eq, Filter.eventually_prod_self_iff'] at hev
  obtain ⟨N, hN, hNε⟩ := hev
  refine ⟨N, hN, fun K _ hKo hKN => ?_⟩
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  obtain ⟨hf, hfK⟩ := doubleCosetFun_mem hKo hKc g
  have hfi : Integrable (doubleCosetFun K g) (Measure.haar : Measure G) :=
    hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hθf : Integrable (fun x => θ x * doubleCosetFun K g x) (Measure.haar : Measure G) := by
    have := hθ.1.integrable_smul_left_of_hasCompactSupport hf.1.continuous hf.2
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, mul_comm (θ x)]
  -- the normalized indicator is a nonnegative real function
  have hnorm : ∀ x, ((‖doubleCosetFun K g x‖ : ℝ) : ℂ) = doubleCosetFun K g x := by
    intro x
    have e : doubleCosetFun K g x = (((((Measure.haar : Measure G) (K : Set G)).toReal *
        ((ConjAct.toConjAct g • K).subgroupOf K).index)⁻¹ *
          (DoubleCoset.doubleCoset g (K : Set G) K).indicator (1 : G → ℝ) x : ℝ) : ℂ) := by
      by_cases hx : x ∈ DoubleCoset.doubleCoset g (K : Set G) K <;>
        simp [doubleCosetFun, hx]
    rw [e, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hint : ∫ x, ‖doubleCosetFun K g x‖ ∂(Measure.haar : Measure G) = 1 := by
    have := integral_doubleCosetFun hKo g
    rw [← integral_congr_ae (Filter.Eventually.of_forall hnorm), integral_complex_ofReal] at this
    exact_mod_cast this
  have key : ρ.fixedTrace K g - θ g =
      ∫ x, (θ x - θ g) * doubleCosetFun K g x ∂(Measure.haar : Measure G) := by
    simp_rw [sub_mul]
    rw [integral_sub hθf (hfi.const_mul _), integral_const_mul, integral_doubleCosetFun hKo g,
      mul_one, hθ.2 _ hf]
    exact congrArg (· - _) (traceOf_doubleCosetFun hρ hKo g).symm
  rw [key]
  refine (norm_integral_le_of_norm_le (hfi.norm.const_mul ε)
    (Filter.Eventually.of_forall fun x => ?_)).trans (by rw [integral_const_mul, hint, mul_one])
  rw [norm_mul]
  by_cases hx : x ∈ DoubleCoset.doubleCoset g (K : Set G) K
  · obtain ⟨k, hk, k', hk', rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    exact mul_le_mul_of_nonneg_right (hNε k (hKN hk) k' (hKN hk')).le (norm_nonneg _)
  · have : doubleCosetFun K g x = 0 := by
      simp [doubleCosetFun, Set.indicator_of_notMem hx]
    simp [this]

end Limit

section Product

variable {G₁ G₂ M V V₁ V₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [LocallyCompactSpace G₁] [MeasurableSpace G₁] [BorelSpace G₁] [T2Space G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [MeasurableSpace G₂] [BorelSpace G₂] [T2Space G₂]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- **The character of a representation of `M` that pulls back to `ρ₁ ⊠ ρ₂` on `G₁ × G₂` is
`θ₁ θ₂`**: for a continuous open homomorphism `p : G₁ × G₂ → M` and admissible `ρ`, `ρ₁`, `ρ₂` with
`ρ ∘ p ≃ ρ₁ ⊠ ρ₂`, whose characters are given by functions `θ`, `θ₁`, `θ₂` continuous at
`p(g₁, g₂)`, `g₁`, `g₂`, one has `θ(p(g₁, g₂)) = θ₁(g₁) θ₂(g₂)`.  No quotient measure is needed: the
three values are limits of traces on fixed vectors (`exists_nhds_norm_fixedTrace_sub_le`). -/
theorem character_eq_mul_of_equiv_externalTensor
    (hG₁ : ∀ U ∈ 𝓝 (1 : G₁), ∃ K : Subgroup G₁,
      IsOpen (K : Set G₁) ∧ IsCompact (K : Set G₁) ∧ (K : Set G₁) ⊆ U)
    (hG₂ : ∀ U ∈ 𝓝 (1 : G₂), ∃ K : Subgroup G₂,
      IsOpen (K : Set G₂) ∧ IsCompact (K : Set G₂) ∧ (K : Set G₂) ⊆ U)
    {p : G₁ × G₂ →* M} (hpc : Continuous p) (hpo : IsOpenMap p)
    {ρ : Representation ℂ M V} (hρ : ρ.IsAdmissible) {ρ₁ : Representation ℂ G₁ V₁}
    (hρ₁ : ρ₁.IsAdmissible) {ρ₂ : Representation ℂ G₂ V₂} (hρ₂ : ρ₂.IsAdmissible)
    (e : Representation.Equiv (ρ.comp p) (ρ₁.externalTensor ρ₂))
    {θ : M → ℂ} (hθ : ρ.IsCharacterOf θ) {θ₁ : G₁ → ℂ} (hθ₁ : ρ₁.IsCharacterOf θ₁)
    {θ₂ : G₂ → ℂ} (hθ₂ : ρ₂.IsCharacterOf θ₂) {g₁ : G₁} {g₂ : G₂}
    (hg : ContinuousAt θ (p (g₁, g₂))) (hg₁ : ContinuousAt θ₁ g₁) (hg₂ : ContinuousAt θ₂ g₂) :
    θ (p (g₁, g₂)) = θ₁ g₁ * θ₂ g₂ := by
  have := hρ.1
  have := hρ₁.1
  have := hρ₂.1
  have hsm : IsSmooth (ρ.comp p) := IsSmooth.comp (ρ := ρ) hpc
  have : (ρ₁.externalTensor ρ₂).IsSmooth :=
    IsSmooth.of_injective e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨η, hη, hmul⟩ := Metric.continuousAt_iff.1
    (continuous_mul.continuousAt (x := (θ₁ g₁, θ₂ g₂))) (δ / 2) (half_pos hδ)
  obtain ⟨N, hN, hNt⟩ := exists_nhds_norm_fixedTrace_sub_le hρ hθ hg (half_pos hδ)
  obtain ⟨N₁, hN₁, hNt₁⟩ := exists_nhds_norm_fixedTrace_sub_le hρ₁ hθ₁ hg₁ (half_pos hη)
  obtain ⟨N₂, hN₂, hNt₂⟩ := exists_nhds_norm_fixedTrace_sub_le hρ₂ hθ₂ hg₂ (half_pos hη)
  -- compact open `K₁`, `K₂` small enough for the three limits
  have hpN : p ⁻¹' N ∈ 𝓝 (1 : G₁ × G₂) :=
    hpc.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hN)
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 hpN
  obtain ⟨K₁, hK₁o, hK₁c, hK₁⟩ := hG₁ _ (Filter.inter_mem hN₁ hU₁)
  obtain ⟨K₂, hK₂o, hK₂c, hK₂⟩ := hG₂ _ (Filter.inter_mem hN₂ hU₂)
  have hKc : IsCompact ((K₁.prod K₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) := by
    rw [Subgroup.coe_prod]; exact hK₁c.prod hK₂c
  have hKo : IsOpen ((K₁.prod K₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) := by
    rw [Subgroup.coe_prod]; exact hK₁o.prod hK₂o
  have := isCompact_iff_compactSpace.1 hK₁c
  have := isCompact_iff_compactSpace.1 hK₂c
  have := isCompact_iff_compactSpace.1 hKc
  have : CompactSpace ↥((K₁.prod K₂).map p) := isCompact_iff_compactSpace.1
    (by rw [Subgroup.coe_map]; exact hKc.image hpc)
  have := hρ₁.2 K₁ hK₁o hK₁c
  have := hρ₂.2 K₂ hK₂o hK₂c
  -- the traces on fixed vectors are multiplicative
  have ht : ρ.fixedTrace ((K₁.prod K₂).map p) (p (g₁, g₂)) =
      ρ₁.fixedTrace K₁ g₁ * ρ₂.fixedTrace K₂ g₂ := by
    rw [← fixedTrace_comp, e.fixedTrace_eq, fixedTrace_externalTensor]
  have h := hNt ((K₁.prod K₂).map p) (by rw [Subgroup.coe_map]; exact hpo _ hKo) (by
    rintro _ ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩
    exact hU ⟨(hK₁ hk₁).2, (hK₂ hk₂).2⟩)
  have h₁ := hNt₁ K₁ hK₁o fun _ hk => (hK₁ hk).1
  have h₂ := hNt₂ K₂ hK₂o fun _ hk => (hK₂ hk).1
  have h₁₂ := hmul (x := (ρ₁.fixedTrace K₁ g₁, ρ₂.fixedTrace K₂ g₂)) (by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨h₁.trans_lt (half_lt_self hη), h₂.trans_lt (half_lt_self hη)⟩)
  rw [ht, ← dist_eq_norm, dist_comm] at h
  exact (dist_triangle _ _ _).trans ((add_le_add h h₁₂.le).trans_eq (add_halves δ))

omit [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [MeasurableSpace G₁]
  [BorelSpace G₁] [T2Space G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [MeasurableSpace G₂] [BorelSpace G₂] [T2Space G₂] in
/-- An irreducible representation `σ` of `G₂` receiving a nonzero `G₂`-map from `ρ₁ ⊠ ρ₂`, `ρ₂`
irreducible, is equivalent to `ρ₂` (Schur's lemma on some `v ⊗ V₂`). -/
theorem nonempty_equiv_of_externalTensor_ne_zero {ρ₁ : Representation ℂ G₁ V₁}
    {ρ₂ : Representation ℂ G₂ V₂} (hρ₂ : ρ₂.IsIrreducible) {σ : Representation ℂ G₂ V}
    (hσ : σ.IsIrreducible) {B : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] V} (hB0 : B ≠ 0)
    (hB : ∀ g x, B (ρ₁.externalTensor ρ₂ (1, g) x) = σ g (B x)) : Nonempty (ρ₂.Equiv σ) := by
  obtain ⟨v, hv⟩ : ∃ v, B ∘ₗ TensorProduct.mk ℂ V₁ V₂ v ≠ 0 := by
    by_contra! h
    exact hB0 (TensorProduct.ext' fun v w => LinearMap.congr_fun (h v) w)
  let f : ρ₂.IntertwiningMap σ := LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (B ∘ₗ TensorProduct.mk ℂ V₁ V₂ v) fun g w => by
      have := hB g (v ⊗ₜ w)
      rwa [externalTensor_apply_tmul, map_one] at this
  have hf : f ≠ 0 := fun h => hv (congrArg IntertwiningMap.toLinearMap h)
  exact ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩

end Product

end GSpinGGP
