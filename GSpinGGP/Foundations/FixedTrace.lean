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
Lecture Series 16, AMS 1999, preface, pp. ix–x (the character of an admissible representation); the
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
  refine fixedTrace_eq_of_linearEquiv (e.res K.subtype).invariantsLinearEquiv
    fun v => Subtype.ext ?_
  change e (smoothAverage (ρ.comp K.subtype) _ (ρ g v)) =
    smoothAverage (σ.comp K.subtype) _ (σ g (e v))
  have he : e (ρ g v) = σ g (e v) := e.toIntertwiningMap.isIntertwining ρ σ g v
  rw [← he]
  exact IntertwiningMap.map_smoothAverage (ρ.comp K.subtype) _
    (e.res K.subtype).toIntertwiningMap (ρ g v)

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

/-- `tr(e_K | V^K) = dim V^K`. -/
theorem fixedTrace_one (ρ : Representation ℂ G V) [ρ.IsSmooth] (K : Subgroup G)
    [CompactSpace K] [FiniteDimensional ℂ ↥(invariants (ρ.comp K.subtype))] :
    ρ.fixedTrace K 1 = Module.finrank ℂ ↥(invariants (ρ.comp K.subtype)) := by
  have h : ρ.fixedProj K ∘ₗ ρ 1 ∘ₗ (invariants (ρ.comp K.subtype)).subtype = LinearMap.id :=
    LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, map_one, one_apply_eq_self, Submodule.coe_subtype,
        LinearMap.id_apply]
      exact ρ.fixedProj_apply_coe K v
  rw [fixedTrace, h, LinearMap.trace_id]

/-- `g ↦ tr(e_K ρ(g) | V^K)` is right `K`-invariant. -/
theorem fixedTrace_mul_right (ρ : Representation ℂ G V) [ρ.IsSmooth]
    (K : Subgroup G) [CompactSpace K] (g : G) {k : G} (hk : k ∈ K) :
    ρ.fixedTrace K (g * k) = ρ.fixedTrace K g := by
  refine congrArg (LinearMap.trace ℂ _) (LinearMap.ext fun v => congrArg (ρ.fixedProj K) ?_)
  have hv : ρ k (v : V) = v := (mem_invariants _ _).1 v.property ⟨k, hk⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_mul, mul_apply_eq_comp, hv]

end Representation

namespace GSpinGGP

open Representation

section Limit

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]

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
    ⟨hKo, hKc, hfK, hρ.finite_invariants ⟨K, hKo⟩ hKc, fun v hv =>
      haarHeckeOp_mem_invariants ρ hKo hf.2 (fun x k hk => (hfK k hk x).2)
        (fun k hk x => (hfK k hk x).1) hv⟩
  rw [Representation.traceOf_eq ρ hf K hD]
  refine congrArg _ (LinearMap.ext fun v => Subtype.ext ?_)
  exact haarHeckeOp_indicator_doubleCoset ρ hKo g v.2

/-- The normalized indicator of `K g K` has integral `1` (`haarHeckeOp_indicator_doubleCoset` for the
trivial representation). -/
theorem integral_doubleCosetFun {K : Subgroup G} [CompactSpace K] (hKo : IsOpen (K : Set G))
    (g : G) : ∫ x, doubleCosetFun K g x ∂(Measure.haar : Measure G) = 1 := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  obtain ⟨hf, hfK⟩ := doubleCosetFun_mem hKo hKc g
  have hinv : (1 : ℂ) ∈ invariants ((Representation.trivial ℂ G ℂ).comp K.subtype) := by
    rw [mem_invariants]; intro k; rfl
  have h : haarHeckeOp (Representation.trivial ℂ G ℂ) (doubleCosetFun K g) K 1 = 1 :=
    (haarHeckeOp_indicator_doubleCoset (Representation.trivial ℂ G ℂ) hKo g hinv).trans
      (smoothAverage_apply_of_mem_invariants _ _ hinv)
  rw [haarHeckeOp_apply_of_finite _ _ _ (finite_setOf_out_ne_zero hKo hf.2)] at h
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
  -- `θ` is within `ε` of `θ(g)` on `K g K` for `K` small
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
  -- integrability of the normalized indicator `f` of `K g K`, and of `θ f`
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  obtain ⟨hf, hfK⟩ := doubleCosetFun_mem hKo hKc g
  have hfi : Integrable (doubleCosetFun K g) (Measure.haar : Measure G) :=
    hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hθf : Integrable (fun x => θ x * doubleCosetFun K g x) (Measure.haar : Measure G) := by
    have := hθ.1.integrable_smul_left_of_hasCompactSupport hf.1.continuous hf.2
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, mul_comm (θ x)]
  -- `f` is a nonnegative real function, so `∫ |f| = ∫ f = 1`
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
  -- the difference is `∫ (θ - θ(g)) f`, of absolute value at most `ε ∫ |f|`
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
  have := hρ₁.finite_invariants ⟨K₁, hK₁o⟩ hK₁c
  have := hρ₂.finite_invariants ⟨K₂, hK₂o⟩ hK₂c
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

end Product

section TraceIntegral

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]

/-- **`tr ρ(f) = ∫ f(g) tr(e_K ρ(g) | V^K) dg`** for `f` a bi-`K`-invariant test function. -/
theorem traceOf_eq_integral_fixedTrace {ρ : Representation ℂ G V} [ρ.IsSmooth]
    (hρ : ρ.IsAdmissible) {K : Subgroup G} [CompactSpace K] (hKo : IsOpen (K : Set G))
    {f : G → ℂ} (hf : f ∈ testFunctions G) (hfK : IsBiInvariant K f) :
    Representation.traceOf ρ f = ∫ g, f g * ρ.fixedTrace K g ∂(Measure.haar : Measure G) := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have := hρ.finite_invariants ⟨K, hKo⟩ hKc
  have hD : Representation.TraceDatum ρ f K := ⟨hKo, hKc, hfK, this, fun v hv =>
    haarHeckeOp_mem_invariants ρ hKo hf.2 (fun x k hk => (hfK k hk x).2)
      (fun k hk x => (hfK k hk x).1) hv⟩
  set S := (finite_setOf_out_ne_zero hKo hf.2).toFinset
  have hS : ∀ c : G ⧸ K, f c.out ≠ 0 → c ∈ S := fun c hc => by simpa [S] using hc
  have hint : ∫ g, f g * ρ.fixedTrace K g ∂(Measure.haar : Measure G) =
      ((Measure.haar : Measure G) (K : Set G)).toReal •
        ∑ c ∈ S, f c.out * ρ.fixedTrace K c.out := by
    rw [integral_eq_smul_finsum_quotient (F := fun g => f g * ρ.fixedTrace K g) hKo
        hKc.measure_lt_top.ne (fun g k hk => by rw [(hfK k hk g).2, ρ.fixedTrace_mul_right K g hk])
        hf.2.mul_right,
      finsum_eq_sum_of_support_subset _ (s := S) fun c hc => hS c (left_ne_zero_of_mul hc)]
  -- on `V^K`, `ρ(f) = e_K ρ(f) = μ(K) ∑ f(c) e_K ρ(c)`
  have hop : (Representation.haarHeckeOp ρ f K).restrict hD.2.2.2.2 =
      ((Measure.haar : Measure G) (K : Set G)).toReal • ∑ c ∈ S, f c.out •
        (ρ.fixedProj K ∘ₗ ρ c.out ∘ₗ (invariants (ρ.comp K.subtype)).subtype) := by
    refine LinearMap.ext fun v => ?_
    rw [← ρ.fixedProj_apply_coe K ((Representation.haarHeckeOp ρ f K).restrict hD.2.2.2.2 v),
      LinearMap.coe_restrict_apply, Representation.haarHeckeOp_apply_eq_finset_sum ρ S hS,
      ← Complex.coe_smul, map_smul, map_sum]
    simp [LinearMap.sum_apply]
  rw [Representation.traceOf_eq ρ hf K hD, hop, hint, ← Complex.coe_smul, map_smul, map_sum,
    Complex.real_smul, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, fixedTrace]

/-- Topological support of `doubleCosetFun K g₀` is contained in `K · g₀ · K`. -/
theorem tsupport_doubleCosetFun_subset [T2Space G] (K : Subgroup G) (hKc : IsCompact (K : Set G))
    (g₀ : G) {S : Set G} (hS : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ * g₀ * k₂ ∈ S) :
    tsupport (doubleCosetFun K g₀) ⊆ S := by
  have hcpt : IsCompact (DoubleCoset.doubleCoset g₀ (K : Set G) K) := by
    have heq : DoubleCoset.doubleCoset g₀ (K : Set G) K =
        ((fun p : G × G => p.1 * g₀ * p.2) '' ((K : Set G) ×ˢ K)) := by
      ext x
      simp only [DoubleCoset.mem_doubleCoset, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨k₁, hk₁, k₂, hk₂, hx⟩ => ⟨k₁, k₂, ⟨hk₁, hk₂⟩, hx.symm⟩,
        fun ⟨k₁, k₂, ⟨hk₁, hk₂⟩, hx⟩ => ⟨k₁, hk₁, k₂, hk₂, hx.symm⟩⟩
    rw [heq]
    exact (hKc.prod hKc).image
      ((_root_.continuous_fst.mul continuous_const).mul _root_.continuous_snd)
  have hsub_dc : Function.support (doubleCosetFun K g₀) ⊆
      DoubleCoset.doubleCoset g₀ (K : Set G) K := by
    intro x hx
    by_contra hnot
    exact hx (by
      unfold doubleCosetFun
      simp only [Pi.smul_apply, Set.indicator_of_notMem hnot, smul_zero])
  refine (closure_minimal hsub_dc hcpt.isClosed).trans fun x hx => ?_
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
  exact hS k₁ hk₁ k₂ hk₂

/-- Given a character function `θ` of an admissible smooth representation `π` that is continuous
at `g₀ ∈ U` (`U` open) with `θ g₀ ≠ 0`, there is a test function `f₂` supported in `U` with
`tr π(f₂) ≠ 0`. -/
theorem exists_testFun_traceOf_ne_zero_general [T2Space G]
    (hG : ∀ N ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      (K : Set G) ⊆ N)
    {π : Representation ℂ G V} (hadm : π.IsAdmissible) {θ : G → ℂ} (hθ : π.IsCharacterOf θ)
    {U : Set G} (hUo : IsOpen U) {g₀ : G} (hg₀ : g₀ ∈ U)
    (hθ_cont : ContinuousAt θ g₀) (hne0 : θ g₀ ≠ 0) :
    ∃ f₂ : G → ℂ, f₂ ∈ testFunctions G ∧ Representation.traceOf π f₂ ≠ 0 ∧
      tsupport f₂ ⊆ U := by
  obtain ⟨N₁, hN₁, htr_near⟩ := exists_nhds_norm_fixedTrace_sub_le hadm hθ hθ_cont
    (half_pos (norm_pos_iff.2 hne0))
  have hm_cont : ContinuousAt (fun p : G × G => p.1 * g₀ * p.2) (1, 1) :=
    ((_root_.continuous_fst.mul continuous_const).mul _root_.continuous_snd).continuousAt
  have hN₂_prod : (fun p : G × G => p.1 * g₀ * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    hm_cont.preimage_mem_nhds (by simpa using hUo.mem_nhds hg₀)
  rw [nhds_prod_eq] at hN₂_prod
  obtain ⟨N₂, hN₂, N₃, hN₃, hN₂₃⟩ := Filter.mem_prod_iff.1 hN₂_prod
  obtain ⟨K₂, hK₂o, hK₂c, hK₂sub⟩ :=
    hG (N₁ ∩ (N₂ ∩ N₃)) (Filter.inter_mem hN₁ (Filter.inter_mem hN₂ hN₃))
  have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂c
  refine ⟨doubleCosetFun K₂ g₀, (doubleCosetFun_mem hK₂o hK₂c g₀).1, ?_,
    tsupport_doubleCosetFun_subset K₂ hK₂c g₀ fun k₁ hk₁ k₂ hk₂ =>
      hN₂₃ (show (k₁, k₂) ∈ N₂ ×ˢ N₃ from ⟨(hK₂sub hk₁).2.1, (hK₂sub hk₂).2.2⟩)⟩
  rw [traceOf_doubleCosetFun hadm hK₂o g₀]
  intro h0
  have hle := htr_near K₂ hK₂o fun k hk => (hK₂sub hk).1
  rw [h0, zero_sub, norm_neg] at hle
  linarith [norm_pos_iff.2 hne0]

end TraceIntegral

end GSpinGGP
