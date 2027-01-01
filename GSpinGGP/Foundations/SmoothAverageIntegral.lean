/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.RepresentationTheory.Smooth.Averaging
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average

/-!
# The averaging projector as an integral

`Representation.map_smoothAverage_eq_average`: for a smooth representation `σ` of a compact group
`K` and a linear map `φ` to a Banach space, `φ(e_K v)` is the average of `k ↦ φ(σ(k)v)` over `K`.
-/

open MeasureTheory

namespace Representation

variable {𝕜 K V E : Type*} [RCLike 𝕜] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] [SMulCommClass ℝ 𝕜 E]

/-- **The averaging projector is given by integration**: `φ(e_K v) = ⨍_K φ(σ(k)v) dk` for a linear
map `φ` to a Banach space and a finite right-invariant measure on `K`. -/
theorem map_smoothAverage_eq_average (μ : Measure K) [IsFiniteMeasure μ] [NeZero μ]
    [μ.IsMulRightInvariant] (σ : Representation 𝕜 K V) [σ.IsSmooth]
    (hK : TauCeti.HasUnitProOrder 𝕜 K) (φ : V →ₗ[𝕜] E) (v : V) :
    φ (σ.smoothAverage hK v) = ⨍ k, φ (σ k v) ∂μ := by
  have hi : ∀ w, Integrable (fun k => φ (σ k w)) μ := fun w =>
    (((σ.isLocallyConstant_orbit w).comp φ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- the average is linear in `v`, constant on `K`-orbits
  let I : V →ₗ[𝕜] E :=
    { toFun := fun w => ⨍ k, φ (σ k w) ∂μ
      map_add' := fun w w' => by
        simp only [average_eq, map_add, integral_add (hi w) (hi w'), smul_add]
      map_smul' := fun c w => by
        simp only [average_eq, map_smul, integral_smul, RingHom.id_apply]
        rw [smul_comm] }
  have hI : ∀ k, I (σ k v) = I v := fun k => by
    change ⨍ k', φ (σ k' (σ k v)) ∂μ = ⨍ k', φ (σ k' v) ∂μ
    simp only [average_eq, ← mul_apply_eq_comp, ← map_mul]
    rw [integral_mul_right_eq_self fun k' => φ (σ k' v)]
  refine Eq.trans ?_ (map_smoothAverage_of_forall_apply_eq σ hK I hI)
  change _ = ⨍ k, φ (σ k (σ.smoothAverage hK v)) ∂μ
  simp only [apply_smoothAverage_apply, average_const]

end Representation
