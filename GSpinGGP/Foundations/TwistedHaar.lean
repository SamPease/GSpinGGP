/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The twisted conjugation map `u ↦ (α u)⁻¹ u` and Haar measure

For a topological group `U` and a continuous endomorphism `α`, the map `τ(u) = (α u)⁻¹ u` is an
orbit map of the action `v • w = (α v) w v⁻¹` of `U` on itself.

* `exists_homeomorph_twistedConj_of_bijective`: if `U` is locally compact, Hausdorff and
  σ-compact and `τ` is bijective, then `τ` is a homeomorphism (open mapping theorem for orbits).
* `exists_map_haar_eq_smul_of_twisted`: if `U` is unimodular, a homeomorphism `τ` with
  `τ(u v) = (α v)⁻¹ τ(u) v` carries Haar measure to a positive multiple of itself.

For `U` the unipotent radical of a parabolic subgroup `P`, `x ∈ P` and `α(u) = x⁻¹ u x`, this is
the change of variables `u ↦ x⁻¹ u⁻¹ x u` in `∫_U f(u⁻¹ x u) du`; the constant is a Jacobian,
which is not computed here.  Everything is stated for general topological groups.
-/

open MeasureTheory MeasureTheory.Measure Topology

namespace GSpinGGP

variable {U : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [LocallyCompactSpace U]

/-- **A bijective twisted conjugation map is a homeomorphism**: for a continuous endomorphism `α`
of a σ-compact locally compact Hausdorff group `U` such that `u ↦ (α u)⁻¹ u` is bijective, this map
is a homeomorphism.  It is, up to inversion, the orbit map at `1` of the transitive action
`v • w = (α v) w v⁻¹`, which is open by `isOpenMap_smul_of_sigmaCompact`. -/
theorem exists_homeomorph_twistedConj_of_bijective [T2Space U] [SigmaCompactSpace U]
    {α : U →* U}
    (hα : Continuous α) (hbij : Function.Bijective fun u => (α u)⁻¹ * u) :
    ∃ τ : U ≃ₜ U, ∀ u, τ u = (α u)⁻¹ * u := by
  let act : MulAction U U :=
    { smul := fun v w => α v * w * v⁻¹
      one_smul := fun w => show α 1 * w * 1⁻¹ = w by simp
      mul_smul := fun v v' w => show α (v * v') * w * (v * v')⁻¹ =
        α v * (α v' * w * v'⁻¹) * v⁻¹ by simp [mul_assoc] }
  have hact : ∀ v w, act.toSMul.smul v w = α v * w * v⁻¹ := fun _ _ => rfl
  have hcs : @ContinuousSMul U U act.toSMul _ _ := by
    refine @ContinuousSMul.mk U U act.toSMul _ _ ?_
    change Continuous fun p : U × U => α p.1 * p.2 * p.1⁻¹
    fun_prop
  have horb : ∀ w, ∃ v, act.toSMul.smul v 1 = w := fun w => by
    obtain ⟨u, hu⟩ := hbij.2 w
    exact ⟨u⁻¹, by rw [hact, ← hu]; simp⟩
  have htr : @MulAction.IsPretransitive U U act.toSMul := by
    refine @MulAction.IsPretransitive.mk U U act.toSMul fun w w' => ?_
    obtain ⟨v, rfl⟩ := horb w
    obtain ⟨v', rfl⟩ := horb w'
    refine ⟨v' * v⁻¹, ?_⟩
    change act.toSMul.smul (v' * v⁻¹) (act.toSMul.smul v 1) = act.toSMul.smul v' 1
    simp only [hact, map_mul, map_inv]
    group
  have hopen : IsOpenMap fun v : U => α v * 1 * v⁻¹ :=
    @isOpenMap_smul_of_sigmaCompact U U _ _ _ _ act _ _ _ hcs htr 1
  have hτ : IsOpenMap fun u => (α u)⁻¹ * u := by
    have := hopen.comp (Homeomorph.inv U).isOpenMap
    simpa [Function.comp_def] using this
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (show Continuous fun u => (α u)⁻¹ * u by fun_prop) hτ, fun _ => rfl⟩

/-- **A twisted conjugation map carries Haar measure to a multiple of itself**: let `U` be a
unimodular locally compact second countable group, `α` an endomorphism and `τ` a
homeomorphism of `U` with `τ(u v) = (α v)⁻¹ τ(u) v`.  Then `τ_* du = c du` with `0 < c < ∞`.
Haar measure is invariant under `w ↦ α(v) w v⁻¹`, so its image under the inverse of
`u ↦ τ(u⁻¹)` is a left Haar measure. -/
theorem exists_map_haar_eq_smul_of_twisted [SecondCountableTopology U] [MeasurableSpace U]
    [BorelSpace U] [(haar : Measure U).IsMulRightInvariant] (α : U →* U) (τ : U ≃ₜ U)
    (hτ : ∀ u v, τ (u * v) = (α v)⁻¹ * τ u * v) :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ (haar : Measure U).map τ = c • haar := by
  have hinv : (haar : Measure U).IsInvInvariant :=
    Measure.isInvInvariant_of_isMulRightInvariant haar
  -- `σ(u) = τ(u⁻¹)` satisfies `σ(v u) = α(v) σ(u) v⁻¹`
  set σ : U ≃ₜ U := (Homeomorph.inv U).trans τ with hσ
  have hσmul : ∀ v w, v * σ.symm w = σ.symm (α v * w * v⁻¹) := fun v w => by
    rw [Homeomorph.eq_symm_apply]
    change τ (v * σ.symm w)⁻¹ = _
    rw [mul_inv_rev, hτ, map_inv, inv_inv]
    congr 2
    exact σ.apply_symm_apply w
  set ρ : Measure U := (haar : Measure U).map σ.symm with hρ
  have hleft : ρ.IsMulLeftInvariant := ⟨fun v => by
    have h1 : (haar : Measure U).map (fun w => α v * w * v⁻¹) = haar := by
      have e : (fun w => α v * w * v⁻¹) = (· * v⁻¹) ∘ (α v * ·) := rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self,
        map_mul_right_eq_self]
    calc ρ.map (v * ·) = (haar : Measure U).map ((v * ·) ∘ σ.symm) :=
          Measure.map_map (by fun_prop) σ.symm.continuous.measurable
      _ = (haar : Measure U).map (σ.symm ∘ fun w => α v * w * v⁻¹) := by
          congr 1; funext w; exact hσmul v w
      _ = ρ := by
          rw [← Measure.map_map σ.symm.continuous.measurable (by fun_prop), h1]⟩
  have hfin : IsFiniteMeasureOnCompacts ρ :=
    IsFiniteMeasureOnCompacts.map haar σ.symm
  have hopen : ρ.IsOpenPosMeasure := σ.symm.continuous.isOpenPosMeasure_map σ.symm.surjective
  have hH : ρ.IsHaarMeasure := ⟨⟩
  have hc := Measure.isMulLeftInvariant_eq_smul (haar : Measure U) ρ
  set c := haarScalarFactor (haar : Measure U) ρ
  have hc0 : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  refine ⟨c, by simpa using hc0, ENNReal.coe_ne_top, ?_⟩
  have h2 : (haar : Measure U).map τ = (haar : Measure U).map σ := by
    have e : (σ : U → U) = τ ∘ Inv.inv := rfl
    rw [e, ← Measure.map_map τ.continuous.measurable measurable_inv]
    congr 1
    exact (Measure.map_inv_eq_self (haar : Measure U)).symm
  have h3 : ρ.map σ = haar := by
    rw [hρ, Measure.map_map σ.continuous.measurable σ.symm.continuous.measurable,
      show (σ : U → U) ∘ σ.symm = id from funext σ.apply_symm_apply, Measure.map_id]
  rw [h2]
  conv_lhs => rw [hc]
  rw [Measure.map_smul, h3]
  · rfl
  · exact σ.continuous.measurable.aemeasurable

end GSpinGGP
