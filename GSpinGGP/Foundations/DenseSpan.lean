/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Dense spans and bounded operators

* `dense_span_of_image_subset`: the image of a set of dense span under an operator of dense range
  has dense span.
* `dense_span_comp`: if the values of a bilinear map have dense span, so do those on a dense
  subspace in the second variable.
* `tendstoUniformlyOn_id_of_dense`: contractions which converge to the identity on a dense set
  converge to it uniformly on compact sets.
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

theorem norm_le_of_inner_self_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (h : ⟪y, y⟫_ℂ = ⟪y, x⟫_ℂ) : ‖y‖ ≤ ‖x‖ := by
  have h1 : ‖y‖ * ‖y‖ ≤ ‖y‖ * ‖x‖ := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) y x
    rwa [← h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h2
  nlinarith [norm_nonneg x, norm_nonneg y]

end GSpinGGP
