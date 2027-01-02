/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import TauCeti.Topology.ContinuousMap.CompactlySupported
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Locally constant functions of compact support: integrals and extension by zero

* `exists_forall_integral_linearMap_eq`: a locally constant family `Φ : X → V` with compact support
  has an integral `v₀ ∈ V`, characterized by `∫ ℓ(Φ x) dx = ℓ(v₀)` for every linear map `ℓ` from `V`
  to a Banach space.  No topology on `V` is needed, since `Φ` takes finitely many values.
* `IsTestFn.extend_unitsVal`: the extension by zero from `F^×` to `F` of a test function is a test
  function.
-/

open MeasureTheory Topology

namespace GSpinGGP

/-- **The integral of a locally constant family with compact support** in a real vector space `V`:
there is `v₀ ∈ V` with `∫ ℓ(Φ x) dμ(x) = ℓ(v₀)` for every linear map `ℓ : V → E`. -/
theorem exists_forall_integral_linearMap_eq {X V E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {Φ : X → V} (hΦ : IsLocallyConstant Φ)
    (hc : HasCompactSupport Φ) : ∃ v₀ : V, ∀ ℓ : V →ₗ[ℝ] E, ∫ x, ℓ (Φ x) ∂μ = ℓ v₀ := by
  classical
  have hfin : (Set.range Φ).Finite := by
    refine ((hΦ.finite_image_of_isCompact hc).insert 0).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : Φ x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨x, subset_tsupport Φ hx, rfl⟩
  have hK := (isClosed_tsupport Φ).measurableSet
  have : IsFiniteMeasure (μ.restrict (tsupport Φ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  have hm : ∀ v, MeasurableSet (Φ ⁻¹' {v}) := fun v => (hΦ.isOpen_fiber v).measurableSet
  refine ⟨∑ v ∈ hfin.toFinset, (μ.restrict (tsupport Φ)).real (Φ ⁻¹' {v}) • v, fun ℓ => ?_⟩
  have h0 : ∀ x ∉ tsupport Φ, ℓ (Φ x) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
  have hsum : ∀ x, ℓ (Φ x) = ∑ v ∈ hfin.toFinset, (Φ ⁻¹' {v}).indicator (fun _ => ℓ v) x :=
    fun x => by
      rw [Finset.sum_eq_single (Φ x) (fun v _ hv =>
          Set.indicator_of_notMem (fun h : Φ x = v => hv h.symm) _)
        (fun h => absurd (hfin.mem_toFinset.2 ⟨x, rfl⟩) h)]
      simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun v _ => (integrable_const _).indicator (hm v), map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [integral_indicator_const _ (hm v), map_smul]

/-- The extension by zero from `F^×` to `F` of a locally constant function of compact support is
locally constant of compact support. -/
theorem IsTestFn.extend_unitsVal {F : Type*} [NontriviallyNormedField F] [LocalField F]
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) : IsTestFn (Function.extend (Units.val : Fˣ → F) φ 0) := by
  let : TopologicalSpace ℂ := ⊥
  have : DiscreteTopology ℂ := ⟨rfl⟩
  have : CompleteSpace F := FiniteDimensional.completeSpace F F
  let E := CompactlySupportedContinuousMap.extendZero (Units.isOpenEmbedding_val (R := F))
    ⟨⟨φ, hφ.1.continuous⟩, hφ.2⟩
  exact ⟨(IsLocallyConstant.iff_continuous _).2 E.continuous, E.hasCompactSupport⟩

end GSpinGGP
