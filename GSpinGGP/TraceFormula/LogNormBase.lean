/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.TraceFormula.XiIntegralN

/-!
# The log-norm of `G₀` and of `G` on `A(F) G₀(F)`

* `GGPData.exists_logNormModAG_base_le`: `σ_{A_{G₀}\G₀}(g₀) ≤ C σ_{A_G\G}(a g₀)` for `a ∈ A(F)` and
  `g₀ ∈ G₀(F)` (BP, §1.2: log-norms on a Levi subgroup and on a direct factor).

On `Ḡ = SO(W) × SO(V)` the `V₀`-block of `a g₀` is that of `g₀`; and `A_G` is contained in the image
of `A_{G₀}`, also when `V` is a hyperbolic plane (then `r = 0` and `V₀ = V`).
-/

noncomputable section

open MeasureTheory QuadraticMap

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- `σ_{SO}(g₀) ≤ σ_{SO}(a g₀)` for `a ∈ A(F)`: `V₀`-block. -/
theorem logNormSO_base_le {a : ↥d.G} {τ : Fin d.r → Fˣ} (ha₁ : (d.Pbar a).1 = 1)
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) (g : ↥d.base.G) :
    d.base.logNormSO (d.base.Pbar g) ≤ d.logNormSO (d.Pbar (a * d.baseToG g)) := by
  have e1 : (d.Pbar (a * d.baseToG g)).1 = (d.base.Pbar g).1 := by
    rw [map_mul, Prod.fst_mul, ha₁, one_mul]; rfl
  have e2 : ((d.Pbar (a * d.baseToG g)).2 : d.V ≃ₗ[F] d.V) =
      d.torusZ τ * d.extV0 ((d.base.Pbar g).2 : d.V0 ≃ₗ[F] d.V0) := by
    rw [map_mul, Prod.snd_mul, Subgroup.coe_mul, ha₂]
    exact congrArg (_ * ·) (d.specP_inclV0 _)
  set φ := ((d.Pbar (a * d.baseToG g)).2 : d.V ≃ₗ[F] d.V)
  set ψ := ((d.base.Pbar g).2 : d.V0 ≃ₗ[F] d.V0)
  have hφ : ∀ x, ψ x = d.pi0 (φ (d.iota0 x)) := fun x => by
    rw [e2, mul_apply_eq_comp, pi0_torusZ, extV0_iota0, pi0_iota0]
  have hφ' : ∀ x, ψ⁻¹ x = d.pi0 (φ⁻¹ (d.iota0 x)) := fun x => by
    have h : φ (d.iota0 (ψ⁻¹ x)) = d.iota0 x := by
      rw [e2, mul_apply_eq_comp, extV0_iota0, torusZ_iota0, ← mul_apply_eq_comp, mul_inv_cancel]
      rfl
    rw [← h, ← mul_apply_eq_comp, inv_mul_cancel]
    exact (d.pi0_iota0 _).symm
  have hM := one_le_glMaxNorm φ
  have h : glMaxNorm ψ ≤ glMaxNorm φ := by
    refine glMaxNorm_le_of_bound _ hM (fun x => ?_) fun x => ?_
    · rw [hφ]
      exact (d.norm_pi0_le _).trans ((norm_apply_le_glMaxNorm φ _).trans
        (mul_le_mul_of_nonneg_left (d.norm_iota0_le x) (by linarith)))
    · rw [hφ']
      exact (d.norm_pi0_le _).trans ((norm_inv_apply_le_glMaxNorm φ _).trans
        (mul_le_mul_of_nonneg_left (d.norm_iota0_le x) (by linarith)))
  unfold logNormSO
  rw [e1]
  have h1 := le_max_of_le_left (c := glMaxNorm ψ)
    (one_le_glMaxNorm (((d.base.Pbar g).1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F))))
  exact add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le h1) (max_le_max le_rfl h))

/-- `A_G ⊆ G₀`, and it lies in `A_{G₀}`. -/
theorem exists_baseToG_eq_of_mem_AG {z : ↥d.G} (hz : z ∈ d.AG) :
    ∃ z₀ ∈ d.base.AG, d.baseToG z₀ = z := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz
  suffices h : ∃ y₀ ∈ splitCentralGSpin d.base.QV, d.inclV0 y₀ = y by
    obtain ⟨y₀, hy₀, rfl⟩ := h
    exact ⟨d.base.pair (x, y₀), ⟨(x, y₀), ⟨hx, hy₀⟩, rfl⟩, rfl⟩
  change y ∈ splitCentralGSpin d.QV at hy
  by_cases hV : IsHypPlane d.QV
  · -- then `dim V₀ = dim V`, and `V₀ → V` is an isometric isomorphism
    have hd : Module.finrank F d.V0 = Module.finrank F d.V := by
      have h1 : Module.finrank F d.V = d.m + (2 * d.r + 1) := by simp
      have h2 : Module.finrank F d.V0 = d.m + 1 := by simp
      have h3 := hV.1
      omega
    let φ : d.base.QV.IsometryEquiv d.QV :=
      { LinearMap.linearEquivOfInjective d.iota0
          (Function.LeftInverse.injective d.pi0_iota0) hd with
        map_app' := d.QV_iota0 }
    obtain ⟨y₀, hy₀⟩ := (GSpin.mapEquiv d.base.nondeg_QV d.nondeg_QV φ).surjective y
    refine ⟨y₀, ?_, hy₀⟩
    unfold splitCentralGSpin
    rw [ite_eq_left_of_eq_true _ _ (eq_true (isHypPlane_of_isometryEquiv φ.symm hV))]
    trivial
  · unfold splitCentralGSpin at hy
    rw [ite_eq_right_of_eq_false _ _ (eq_false hV)] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨_, scalarGSpin_mem_splitCentralGSpin _ c, map_scalarGSpin _ _ c⟩

/-- **`σ_{A_{G₀}\G₀}(g₀) ≤ C σ_{A_G\G}(a g₀)`** for `a ∈ A(F)` and `g₀ ∈ G₀(F)`. -/
theorem exists_logNormModAG_base_le : ∃ C : ℝ, 0 < C ∧ ∀ (a : ↥d.G) (τ : Fin d.r → Fˣ)
    (g : ↥d.base.G), (d.Pbar a).1 = 1 → ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ →
    d.base.logNormModAG g ≤ C * d.logNormModAG (a * d.baseToG g) := by
  obtain ⟨c, C, hc, hC, h₀⟩ := d.base.logNormModScalars_equiv
  obtain ⟨c', hc', h⟩ := d.exists_logNormSO_Pbar_le
  refine ⟨C * c' + 1, by positivity, fun a τ g ha₁ ha₂ => ?_⟩
  have hσ := d.isLogNorm_logNormModAG.nonneg (a * d.baseToG g)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hσ)
  refine le_mul_infLeft _ (by positivity) fun z hz => ?_
  obtain ⟨z₀, hz₀, rfl⟩ := d.exists_baseToG_eq_of_mem_AG hz
  have e : d.baseToG z₀ * (a * d.baseToG g) = a * d.baseToG (z₀ * g) := by
    rw [map_mul, ← mul_assoc, ← mul_assoc, (commute_baseToG ha₁ ha₂ z₀).eq]
  rw [e]
  calc d.base.logNormModAG g = d.base.logNormModAG (z₀ * g) :=
        (d.base.logNormModSub_mul_left _ hz₀ g).symm
    _ ≤ infLeft (logNorm F d.base.G) d.base.scalars (z₀ * g) :=
        le_ciInf fun s => d.base.isLogNorm_logNormG.infLeft_le_of_mem _ (d.base.scalars_le_AG s.2) _
    _ ≤ C * d.base.logNormSO (d.base.Pbar (z₀ * g)) := (h₀ _).2
    _ ≤ C * (c' * logNorm F d.G (a * d.baseToG (z₀ * g))) :=
        mul_le_mul_of_nonneg_left ((d.logNormSO_base_le ha₁ ha₂ _).trans (h _)) hC
    _ = _ := (mul_assoc _ _ _).symm

end GGPData

end GSpinGGP
