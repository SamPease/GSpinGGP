/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.ModularCharacterBound
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import GSpinGGP.HarmonicAnalysis.LogNorm

/-!
# `Ξ` moves by at most an exponential of the log-norm

For a closed subgroup `G ⊆ A^×` with an Iwasawa decomposition `G = P K` and the log-norm `σ` of
`G`: `δ_P(p) ≤ C e^{α σ(p)}` (`IwasawaDecomp.exists_delta_le_exp`), and
`Ξ(g g') ≤ C e^{α σ(g')} Ξ(g)`, `Ξ(g' g) ≤ C e^{α σ(g')} Ξ(g)`
(`IwasawaDecomp.exists_xi_mul_le_exp`). `isLogNorm_logNorm`: `σ` is a log-norm (`IsLogNorm`).
The case `g' = g⁻¹` contains the lower bound `Ξ(g) ≥ c e^{-α σ(g)}`.

The arguments are the same over every local field; the binder `[PAdicField F]` is that of `logNorm`.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F] {A : Type*} [Ring A] [Algebra F A]
  [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]

variable (F A) in
/-- Left multiplication `A^× → GL(F^n)`, `A ≅ F^n`. -/
private def lmulPiUnits :
    Aˣ →* ((Fin (Module.finrank F A) → F) →L[F] (Fin (Module.finrank F A) → F))ˣ :=
  Units.map { toFun := lmulPi F, map_one' := lmulPi_one F, map_mul' := lmulPi_mul F }

private theorem isInducing_lmulPiUnits : IsInducing (lmulPiUnits F A) := by
  have h : IsInducing (lmulPi F : A → _) :=
    (Function.LeftInverse.isEmbedding (lmulPiInv_lmulPi F) (lmulPiInv F).continuous
      (continuous_lmulPi F)).isInducing
  have h' : IsInducing fun x : Aᵐᵒᵖ => MulOpposite.op (lmulPi F x.unop) :=
    MulOpposite.opHomeomorph.isInducing.comp (h.comp MulOpposite.opHomeomorph.symm.isInducing)
  have h2 := (h.prodMap h').comp (Units.isInducing_embedProduct (M := A))
  have e : Units.embedProduct _ ∘ lmulPiUnits F A =
      Prod.map (lmulPi F) (fun x : Aᵐᵒᵖ => MulOpposite.op (lmulPi F x.unop)) ∘
        Units.embedProduct A := funext fun u => Prod.ext rfl rfl
  refine Units.isInducing_embedProduct.of_comp_iff.1 ?_
  rw [e]
  exact h2

/-- `σ` is continuous. -/
theorem continuous_logNorm (G : Subgroup Aˣ) [IsTopologicalGroup ↥G] :
    Continuous (logNorm F G) := by
  have hv : Continuous fun g : ↥G => ((g : Aˣ) : A) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact continuous_const.add ((continuous_const.max (((continuous_lmulPi F).comp hv).norm.max
    ((continuous_lmulPi F).comp (hv.comp continuous_inv)).norm)).log fun g =>
      (zero_lt_one.trans_le (one_le_maxNorm (F := F) G g)).ne')

/-- `σ` is a log-norm in the sense of `IsLogNorm`. -/
theorem isLogNorm_logNorm (G : Subgroup Aˣ) [IsTopologicalGroup ↥G] :
    IsLogNorm (logNorm F G) where
  one_le := one_le_logNorm G
  mul_le := logNorm_mul_le G
  inv_eq := logNorm_inv G
  bddAbove_image _ hK := hK.bddAbove_image (continuous_logNorm G).continuousOn

namespace IwasawaDecomp

variable {G : Subgroup Aˣ} [IsTopologicalGroup ↥G] [LocallyCompactSpace ↥G] (I : IwasawaDecomp ↥G)

/-- `δ_P(p) ≤ C e^{α σ(p)}`. -/
theorem exists_delta_le_exp : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ p : ↥I.P,
    I.delta p ≤ C * Real.exp (α * logNorm F G p) := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have := FiniteDimensional.proper F
    ((Fin (Module.finrank F A) → F) →L[F] (Fin (Module.finrank F A) → F))
  obtain ⟨C, α, hC, hα, h⟩ := exists_modularCharacter_le_rpow F
    (φ := (lmulPiUnits F A).comp (G.subtype.comp I.P.subtype))
    (isInducing_lmulPiUnits.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal))
  refine ⟨C, 2 * α, hC, by positivity, fun p => ?_⟩
  set m := maxNorm F G p
  have hm : 1 ≤ m := one_le_maxNorm _ _
  have h1 := h p (m * m) (one_le_mul_of_one_le_of_one_le hm hm)
    (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _) (by positivity))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine Real.exp_le_exp.2 ?_
  change _ ≤ 2 * α * (1 + Real.log m)
  nlinarith

variable [MeasurableSpace ↥G] [BorelSpace ↥G]

/-- **`Ξ` moves by at most an exponential**: `Ξ(g g') ≤ C e^{α σ(g')} Ξ(g)`. -/
theorem exists_xi_mul_right_le_exp :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ g g' : ↥G,
      I.xi (g * g') ≤ C * Real.exp (α * logNorm F G g') * I.xi g := by
  have hσ := isLogNorm_logNorm (F := F) G
  obtain ⟨C, α, hC, hα, hδ⟩ := I.exists_delta_le_exp (F := F)
  obtain ⟨M, hM0, hM⟩ := hσ.exists_le_of_isCompact I.isCompact_K
  -- `ρ(k g') ≤ C e^{α(2M + σ(g'))}` for `k ∈ K`
  have hρ : ∀ (k : ↥I.K) (g' : ↥G), I.rho (k * g') ≤
      C * Real.exp (α * (2 * M)) * Real.exp (α * logNorm F G g') := fun k g' => by
    refine (hδ _).trans ?_
    have h1 : (I.iwP (k * g') : ↥G) = k * g' * ((I.iwK (k * g'))⁻¹ : ↥I.K) := by
      rw [Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, I.iwP_mul_iwK]
    have h2 : logNorm F G (I.iwP (k * g')) ≤ 2 * M + logNorm F G g' := by
      rw [h1]
      linarith [hσ.mul_le (k * g') ((I.iwK (k * g'))⁻¹ : ↥I.K), hσ.mul_le k g', hM k k.2,
        hM _ ((I.iwK (k * g'))⁻¹).2]
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    gcongr
  refine ⟨√(C * Real.exp (α * (2 * M))), α / 2, by positivity, by positivity, fun g g' => ?_⟩
  set T := √(C * Real.exp (α * (2 * M))) * Real.exp (α / 2 * logNorm F G g')
  have hpt : ∀ k : ↥I.K, √(I.rho ((k : ↥G) * (g * g'))) ≤ T * √(I.rho ((k : ↥G) * g)) := fun k => by
    rw [← mul_assoc, I.rho_mul, Real.sqrt_mul (I.rho_pos _).le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_sqrt (hρ _ g')).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), ← Real.exp_half, mul_div_right_comm]
  have hint := integral_mono (I.integrable_sqrt_rho_mul (g * g'))
    ((I.integrable_sqrt_rho_mul g).const_mul T) hpt
  rw [integral_const_mul] at hint
  refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
  exact mul_left_comm _ _ _

/-- **`Ξ` moves by at most an exponential**, on both sides, for `G` unimodular. -/
theorem exists_xi_mul_le_exp [T2Space ↥G] [SecondCountableTopology ↥G]
    [(Measure.haar : Measure ↥G).IsMulRightInvariant] :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ g g' : ↥G,
      I.xi (g * g') ≤ C * Real.exp (α * logNorm F G g') * I.xi g ∧
      I.xi (g' * g) ≤ C * Real.exp (α * logNorm F G g') * I.xi g := by
  obtain ⟨C, α, hC, hα, h⟩ := I.exists_xi_mul_right_le_exp (F := F)
  refine ⟨C, α, hC, hα, fun g g' => ⟨h g g', ?_⟩⟩
  have := h g⁻¹ g'⁻¹
  rwa [← mul_inv_rev, I.xi_inv, I.xi_inv, logNorm_inv] at this

end IwasawaDecomp

end GSpinGGP
