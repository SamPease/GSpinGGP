/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Dense spans, bounded operators and bounded additive functions

* `dense_span_of_image_subset`: the image of a set of dense span under an operator of dense range
  has dense span.
* `dense_span_comp`: if the values of a bilinear map have dense span, so do those on a dense
  subspace in the second variable.
* `tendstoUniformlyOn_id_of_dense`: contractions which converge to the identity on a dense set
  converge to it uniformly on compact sets.
* `eq_zero_of_le_topologicalClosure`: a bounded additive function on a subspace vanishes if it
  vanishes on a dense subspace; `eq_zero_of_le_topologicalClosure₂`: the same in two variables;
  `eq_zero_of_le_topologicalClosure_span₂`: it is enough to test on a set of dense span.
* `norm_le_of_inner_self_eq`: `‖y‖ ≤ ‖x‖` if `⟪y, y⟫ = ⟪y, x⟫`.
-/

open Filter Topology

open scoped InnerProductSpace

namespace GSpinGGP

/-- If `S` has dense span and `T` is continuous with dense range, then every set whose span contains
`T '' S` has dense span. -/
theorem dense_span_of_image_subset {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {T : E →ₗ[ℂ] H} (hT : Continuous T) (hr : DenseRange T) {S : Set E}
    (hS : Dense (Submodule.span ℂ S : Set E)) {S' : Set H}
    (h : ∀ x ∈ S, T x ∈ Submodule.span ℂ S') : Dense (Submodule.span ℂ S' : Set H) :=
  (hr.dense_image hT hS).mono <| Set.image_subset_iff.2 <|
    Submodule.span_le (p := (Submodule.span ℂ S').comap T).2 h

/-- If the values of `B` have dense span, then so have the values `B w (S f)`, for `S` of dense
range. -/
theorem dense_span_comp {E E' E₁ H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [AddCommGroup E₁] [Module ℂ E₁]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {B : E →ₗ[ℂ] E' →ₗ[ℂ] H}
    (hB : ∀ w, Continuous (B w)) (hd : Dense (Submodule.span ℂ {x | ∃ w v, x = B w v} : Set H))
    {S : E₁ →ₗ[ℂ] E'} (hS : DenseRange S) :
    Dense (Submodule.span ℂ {x | ∃ w f, x = B w (S f)} : Set H) := by
  refine Dense.of_closure (hd.mono (Submodule.span_le
    (p := (Submodule.span ℂ {x | ∃ w f, x = B w (S f)}).topologicalClosure).2 ?_))
  rintro _ ⟨w, v, rfl⟩
  refine map_mem_closure (hB w) (hS v) ?_
  rintro _ ⟨f, rfl⟩
  exact Submodule.subset_span ⟨w, f, rfl⟩

/-- Operators of norm at most one which converge to the identity on a dense set converge to it
uniformly on compact sets. -/
theorem tendstoUniformlyOn_id_of_dense {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ι} {T : ι → E →L[ℂ] E} (hT : ∀ i, ‖T i‖ ≤ 1) {D : Set E} (hD : Dense D)
    (h : ∀ x ∈ D, Tendsto (fun i => T i x) l (𝓝 x)) {S : Set E} (hS : IsCompact S) :
    TendstoUniformlyOn (fun i => ⇑(T i)) id l S := by
  have h1 : Tendsto (fun i => ⇑(T i)) l (𝓝 id) := tendsto_pi_nhds.2 <|
    ContinuousLinearMap.tendsto_apply_of_dense hD (g := .id ℂ E) (.of_forall hT) h
  have h2 : Equicontinuous fun i => ⇑(T i) :=
    (LipschitzWith.uniformEquicontinuous _ 1 fun i =>
      (T i).lipschitzWith.weaken (by exact_mod_cast hT i)).equicontinuous
  have h3 := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {S}) (by simpa using hS)
    (fun K _ => h2.equicontinuousOn K) l id).2
      ((Pi.continuous_domRestrict _).tendsto _ |>.comp h1)
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 h3 S rfl

/-- A bounded additive function on a subspace `S` vanishes if it vanishes on a dense subspace. -/
theorem eq_zero_of_le_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S M : Submodule ℂ E} (hMS : M ≤ S) (hSM : S ≤ M.topologicalClosure)
    {T : E → ℂ} {C : ℝ} (hadd : ∀ a ∈ S, ∀ b ∈ S, T (a + b) = T a + T b)
    (hT : ∀ a ∈ S, ‖T a‖ ≤ C * ‖a‖) (h0 : ∀ a ∈ M, T a = 0) : ∀ e ∈ S, T e = 0 := by
  intro e he
  have h : Tendsto (fun a : E => C * ‖e - a‖) (𝓝[M] e) (𝓝 0) := by
    have hc : Continuous fun a : E => C * ‖e - a‖ := by fun_prop
    simpa using (hc.tendsto e).mono_left nhdsWithin_le_nhds
  have : (𝓝[M] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hSM he)
  refine norm_le_zero_iff.1 (ge_of_tendsto h (eventually_nhdsWithin_of_forall fun a ha => ?_))
  have h1 : T e = T (e - a) := by
    have := hadd (e - a) (S.sub_mem he (hMS ha)) a (hMS ha)
    rwa [sub_add_cancel, h0 a ha, add_zero] at this
  rw [h1]
  exact hT _ (S.sub_mem he (hMS ha))

/-- A bounded biadditive function on a subspace `S` vanishes if it vanishes on a dense subspace. -/
theorem eq_zero_of_le_topologicalClosure₂ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S M : Submodule ℂ E} (hMS : M ≤ S) (hSM : S ≤ M.topologicalClosure)
    {T : E → E → ℂ} {C : ℝ}
    (hl : ∀ a ∈ S, ∀ b ∈ S, ∀ e' ∈ S, T (a + b) e' = T a e' + T b e')
    (hr : ∀ e ∈ S, ∀ a ∈ S, ∀ b ∈ S, T e (a + b) = T e a + T e b)
    (hT : ∀ a ∈ S, ∀ b ∈ S, ‖T a b‖ ≤ C * ‖a‖ * ‖b‖) (h0 : ∀ a ∈ M, ∀ b ∈ M, T a b = 0) :
    ∀ e ∈ S, ∀ e' ∈ S, T e e' = 0 := by
  have h1 : ∀ b ∈ M, ∀ e ∈ S, T e b = 0 := fun b hb =>
    eq_zero_of_le_topologicalClosure (T := fun e => T e b) (C := C * ‖b‖) hMS hSM
      (fun a ha a' ha' => hl a ha a' ha' b (hMS hb))
      (fun a ha => (hT a ha b (hMS hb)).trans_eq (mul_right_comm _ _ _)) fun a ha => h0 a ha b hb
  exact fun e he => eq_zero_of_le_topologicalClosure (T := T e) (C := C * ‖e‖) hMS hSM
    (hr e he) (hT e he) fun b hb => h1 b hb e he

/-- A bounded biadditive function on a subspace `V` vanishes if it vanishes on a subset of `V` which
is stable under scalars and has dense span. -/
theorem eq_zero_of_le_topologicalClosure_span₂ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : Submodule ℂ E} {S : Set E} (hS : S ⊆ V)
    (hsmul : ∀ (a : ℂ), ∀ x ∈ S, a • x ∈ S)
    (hV : V ≤ (Submodule.span ℂ S).topologicalClosure) {T : E → E → ℂ} {C : ℝ}
    (hl : ∀ a ∈ V, ∀ b ∈ V, ∀ e' ∈ V, T (a + b) e' = T a e' + T b e')
    (hr : ∀ e ∈ V, ∀ a ∈ V, ∀ b ∈ V, T e (a + b) = T e a + T e b)
    (hT : ∀ a ∈ V, ∀ b ∈ V, ‖T a b‖ ≤ C * ‖a‖ * ‖b‖) (h0 : ∀ a ∈ S, ∀ b ∈ S, T a b = 0) :
    ∀ e ∈ V, ∀ e' ∈ V, T e e' = 0 := by
  have hM : Submodule.span ℂ S ≤ V := Submodule.span_le.2 hS
  refine eq_zero_of_le_topologicalClosure₂ hM hV hl hr hT fun x hx y hy => ?_
  induction hx using Submodule.closure_induction with
  | zero => simpa using hl 0 V.zero_mem 0 V.zero_mem y (hM hy)
  | add a b ha hb iha ihb => rw [hl a (hM ha) b (hM hb) y (hM hy), iha, ihb, add_zero]
  | smul_mem a x hx =>
    have hx' := hsmul a x hx
    induction hy using Submodule.closure_induction with
    | zero => simpa using hr _ (hS hx') 0 V.zero_mem 0 V.zero_mem
    | add c d hc hd ihc ihd => rw [hr _ (hS hx') c (hM hc) d (hM hd), ihc, ihd, add_zero]
    | smul_mem b y hy => exact h0 _ hx' _ (hsmul b y hy)

theorem norm_le_of_inner_self_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (h : ⟪y, y⟫_ℂ = ⟪y, x⟫_ℂ) : ‖y‖ ≤ ‖x‖ := by
  have h1 : ‖y‖ * ‖y‖ ≤ ‖y‖ * ‖x‖ := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) y x
    rwa [← h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h2
  nlinarith [norm_nonneg x, norm_nonneg y]

end GSpinGGP
