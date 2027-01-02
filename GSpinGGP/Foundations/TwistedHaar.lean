/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import TauCeti.Algebra.Group.Action.TwistedConj
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The twisted conjugation map `u ↦ (α u)⁻¹ u` and Haar measure

For a topological group `U` and a continuous endomorphism `α`, the map `τ(u) = (α u)⁻¹ u` is, up to
inversions, an orbit map of the action `v • w = v w (α v)⁻¹` of `U` on itself (Tau Ceti's
`MonoidHom.twistedConjAction`).

* `exists_homeomorph_twistedConj_of_bijective`: if `U` is a σ-compact Hausdorff Baire space (e.g.
  locally compact, σ-compact and Hausdorff) and `τ` is bijective, then `τ` is a homeomorphism (open
  mapping theorem for orbits).
* `exists_map_haar_eq_smul_of_twisted`: if `U` is locally compact, a homeomorphism `τ` with
  `τ(u v) = a(v) τ(u) v` for some function `a` carries a regular Haar measure to a positive multiple
  of itself.

For `U` the unipotent radical of a parabolic subgroup `P`, `x ∈ P`, `α(u) = x⁻¹ u x` and
`a(v) = (α v)⁻¹`, this is the change of variables `u ↦ x⁻¹ u⁻¹ x u` in `∫_U f(u⁻¹ x u) du`; the
constant is a Jacobian, which is not computed here.  Everything is stated for general topological
groups.
-/

open MeasureTheory MeasureTheory.Measure Topology

open scoped NNReal ENNReal Pointwise

namespace GSpinGGP

variable {U : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]

/-- **A bijective twisted conjugation map is a homeomorphism**: for a continuous endomorphism `α`
of a σ-compact Hausdorff Baire group `U` such that `u ↦ (α u)⁻¹ u` is bijective, this map is a
homeomorphism.  Up to inversions it is the orbit map at `1` of the transitive action
`v • w = v w (α v)⁻¹`, which is open by `isOpenMap_smul_of_sigmaCompact`. -/
theorem exists_homeomorph_twistedConj_of_bijective [T2Space U] [BaireSpace U]
    [SigmaCompactSpace U] {α : U →* U} (hα : Continuous α)
    (hbij : Function.Bijective fun u => (α u)⁻¹ * u) :
    ∃ τ : U ≃ₜ U, ∀ u, τ u = (α u)⁻¹ * u := by
  let act := α.twistedConjAction
  have hact : ∀ v w, act.toSMul.smul v w = v * w * (α v)⁻¹ := α.twistedConjAction_smul
  have hcs : @ContinuousSMul U U act.toSMul _ _ := by
    refine @ContinuousSMul.mk U U act.toSMul _ _ ?_
    change Continuous fun p : U × U => act.toSMul.smul p.1 p.2
    simp only [hact]
    fun_prop
  have horb : ∀ w, ∃ v, act.toSMul.smul v 1 = w := fun w => by
    obtain ⟨u, hu⟩ := hbij.2 w⁻¹
    refine ⟨u⁻¹, ?_⟩
    rw [hact, ← inv_inv w, ← hu]
    simp
  have htr : @MulAction.IsPretransitive U U act.toSMul := by
    refine @MulAction.IsPretransitive.mk U U act.toSMul fun w w' => ?_
    obtain ⟨v, rfl⟩ := horb w
    obtain ⟨v', rfl⟩ := horb w'
    refine ⟨v' * v⁻¹, ?_⟩
    change act.toSMul.smul (v' * v⁻¹) (act.toSMul.smul v 1) = act.toSMul.smul v' 1
    simp only [hact, map_mul, map_inv]
    group
  have hopen : IsOpenMap fun v : U => act.toSMul.smul v 1 :=
    @isOpenMap_smul_of_sigmaCompact U U _ _ _ _ act _ _ _ hcs htr 1
  have hτ : IsOpenMap fun u => (α u)⁻¹ * u := by
    have := (Homeomorph.inv U).isOpenMap.comp (hopen.comp (Homeomorph.inv U).isOpenMap)
    simpa [Function.comp_def, hact] using this
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (show Continuous fun u => (α u)⁻¹ * u by fun_prop) hτ, fun _ => rfl⟩

variable [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- **A regular measure that right translations multiply by the modular character is a multiple of
Haar measure**: weighted by the modular character, `ρ` and `μ` are right invariant, so they agree up
to a constant on sets with compact closure; then so do `ρ` and `μ`. -/
theorem eq_smul_of_map_mul_right_eq_modularCharacter_smul (μ ρ : Measure U) [μ.IsHaarMeasure]
    [μ.Regular] [ρ.Regular] (hρ : ∀ v, ρ.map (· * v) = modularCharacter v • ρ) :
    ∃ c : ℝ≥0, ρ = c • μ := by
  have hΔ : Measurable (modularCharacter : U → ℝ≥0) :=
    TauCeti.continuous_modularCharacter.measurable
  set ν := ρ.withDensity fun x => (modularCharacter x : ℝ≥0∞) with hν
  have : ν.IsMulRightInvariant := isMulRightInvariant_withDensity_of_map ρ hρ
  have : IsLocallyFiniteMeasure ν :=
    IsLocallyFiniteMeasure.withDensity_coe TauCeti.continuous_modularCharacter
  set c := haarScalarFactor ν.inv μ
  refine ⟨c, ?_⟩
  have hνμ : ∀ s : Set U, IsCompact (closure s) →
      ν s = c • (μ.withDensity fun x => (modularCharacter x : ℝ≥0∞)) s := fun s hs => by
    have h := measure_isMulInvariant_eq_smul_of_isCompact_closure ν.inv μ (s := s⁻¹)
      (by rw [← inv_closure]; exact hs.inv)
    have hi : μ s⁻¹ = (μ.withDensity fun x => (modularCharacter x : ℝ≥0∞)) s := by
      rw [← inv_eq_withDensity_modularCharacter_of_regular, Measure.inv_apply]
    rwa [Measure.inv_apply, inv_inv, hi] at h
  have hK : ∀ K : Set U, IsCompact K → ρ K = (c • μ) K := fun K hK => by
    have h1 : ν.restrict (closure K) =
        (c • μ.withDensity fun x => (modularCharacter x : ℝ≥0∞)).restrict (closure K) :=
      Measure.ext fun s hs => by
        rw [restrict_apply hs, restrict_apply hs]
        exact hνμ _ (hK.closure.of_isClosed_subset isClosed_closure
          (closure_minimal Set.inter_subset_right isClosed_closure))
    have h2 := congrArg (fun m : Measure U => m.withDensity
      fun x => (modularCharacter x⁻¹ : ℝ≥0∞)) h1
    rw [← restrict_withDensity measurableSet_closure, ← restrict_withDensity measurableSet_closure,
      hν, withDensity_withDensity_inv_of_monoidHom ρ hΔ.aemeasurable, ENNReal.smul_def,
      withDensity_smul_measure, withDensity_withDensity_inv_of_monoidHom μ hΔ.aemeasurable,
      ← ENNReal.smul_def] at h2
    simpa [Measure.restrict_eq_self _ subset_closure] using congrArg (fun m : Measure U => m K) h2
  refine OuterRegular.ext_isOpen fun V hV => ?_
  rw [hV.measure_eq_iSup_isCompact, hV.measure_eq_iSup_isCompact]
  exact iSup_congr fun K => iSup_congr fun _ => iSup_congr fun hKc => hK K hKc

/-- **A twisted-equivariant homeomorphism scales Haar measure**: let `τ` be a homeomorphism of a
locally compact group `U` with `τ(u v) = a(v) τ(u) v` for some function `a : U → U`.  Then `τ`
carries a regular Haar measure `μ` to a positive multiple of itself.  Indeed `μ` is invariant under
left translation by `a(v)`, so right translation by `v` multiplies `τ⁻¹_* μ` by the modular
character, as it does `μ`. -/
theorem exists_map_haar_eq_smul_of_twisted (μ : Measure U) [μ.IsHaarMeasure] [μ.Regular]
    (a : U → U) (τ : U ≃ₜ U) (hτ : ∀ u v, τ (u * v) = a v * τ u * v) :
    ∃ c : ℝ≥0, 0 < c ∧ μ.map τ = c • μ := by
  have hρr : (μ.map τ.symm).Regular := Regular.map τ.symm
  have hρ : ∀ v, (μ.map τ.symm).map (· * v) = modularCharacter v • μ.map τ.symm := fun v => by
    have e : (· * v) ∘ τ.symm = τ.symm ∘ (· * v) ∘ (a v * ·) := funext fun w =>
      τ.injective (by simp [hτ])
    rw [map_map (by fun_prop) τ.symm.measurable, e,
      ← map_map τ.symm.measurable (by fun_prop), ← map_map (by fun_prop) (by fun_prop),
      map_mul_left_eq_self, map_right_mul_eq_modularCharacter_smul_of_regular,
      Measure.map_smul _ τ.symm.measurable.aemeasurable]
  obtain ⟨c, hc⟩ := eq_smul_of_map_mul_right_eq_modularCharacter_smul μ (μ.map τ.symm) hρ
  have hμ : μ = c • μ.map τ := by
    have := congrArg (Measure.map τ) hc
    rwa [map_map τ.measurable τ.symm.measurable, τ.self_comp_symm, map_id,
      Measure.map_smul _ τ.measurable.aemeasurable] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact NeZero.ne μ (by rw [hμ, zero_smul])
  refine ⟨c⁻¹, by positivity, ?_⟩
  conv_rhs => rw [hμ]
  rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]

end GSpinGGP
