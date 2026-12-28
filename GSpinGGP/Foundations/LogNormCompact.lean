/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpHaar

/-!
# Balls of the log-norm are compact

For a closed subgroup `G` of the units of a finite-dimensional algebra `A` over a `p`-adic field,
the sets `{g ∈ G ; σ(g) ≤ B}` of the log-norm `σ = logNorm F G` (BP §1.2, Thesis §2.2) are compact:
`σ(g) ≤ B` says that `g` and `g⁻¹` lie in a closed ball of `A`, and `Aˣ` carries the topology of
`A × Aᵐᵒᵖ` (`Units.embedProduct`). With the boundedness of `σ` on compact sets this says that `σ`
is proper; it supplies the compact sets of the polynomial growth estimates (BP (6.7.12)).
-/

noncomputable section

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F] {A : Type*} [Ring A] [Algebra F A]
  [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]

/-- **The balls `{σ ≤ B}` of the log-norm of a closed subgroup `G ⊆ Aˣ` are compact.** -/
theorem isCompact_logNorm_le {G : Subgroup Aˣ} (hG : IsClosed (G : Set Aˣ)) (B : ℝ) :
    IsCompact {g : ↥G | logNorm F G g ≤ B} := by
  have := t2Space_of_moduleTopology F A
  have := isTopologicalRing_of_moduleTopology F A
  by_cases hB : B < 1
  · have : {g : ↥G | logNorm F G g ≤ B} = ∅ := Set.eq_empty_of_forall_notMem fun g hg =>
      absurd ((one_le_logNorm (F := F) G g).trans hg) (not_le.2 hB)
    rw [this]
    exact isCompact_empty
  set s := Real.exp (B - 1)
  have hs : 1 ≤ s := Real.one_le_exp (by linarith)
  set S : Set A := {a | ‖lmulPi F a‖ ≤ s}
  have hS : IsCompact S := isCompact_lmulPi_ball F s
  convert hG.isClosedEmbedding_subtypeVal.isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hS.prod (hS.image MulOpposite.continuous_op))) using 1
  ext g
  have hpos : 0 < maxNorm F G g := zero_lt_one.trans_le (one_le_maxNorm G g)
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod,
    Set.mem_image, MulOpposite.op_inj, exists_eq_right, S]
  rw [logNorm, ← le_sub_iff_add_le', Real.log_le_iff_le_exp hpos, maxNorm, max_le_iff, max_le_iff,
    Subgroup.coe_inv]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hs, h.1, h.2⟩⟩

/-- **Comparison of log-norms along an affine map of the algebras**: if `g = f(g') + c` and
`g⁻¹ = f(g'⁻¹) + c` for a linear map `f : B → A` and `c : A`, then `σ(g) ≤ C σ(g')`, with `C`
depending only on `f` and `c` (`f` a retraction of an embedding of groups, for instance). -/
theorem exists_logNorm_le_of_affine {B : Type*} [Ring B] [Algebra F B] [Module.Finite F B]
    [TopologicalSpace B] [IsModuleTopology F B] (f : B →ₗ[F] A) (c : A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Subgroup Aˣ) (G' : Subgroup Bˣ) (g : ↥G) (g' : ↥G'),
      ((g : Aˣ) : A) = f ((g' : Bˣ) : B) + c →
      (((g⁻¹ : ↥G) : Aˣ) : A) = f (((g'⁻¹ : ↥G') : Bˣ) : B) + c →
      logNorm F G g ≤ C * logNorm F G' g' := by
  set T := LinearMap.toContinuousLinearMap
    (lmulPiₗ F (A := A) ∘ₗ f ∘ₗ (lmulPiInv F (A := B)).toLinearMap)
  have hT : ∀ b : B, ‖lmulPi F (f b + c)‖ ≤ ‖T‖ * ‖lmulPi F b‖ + ‖lmulPi F c‖ := fun b => by
    have h1 : lmulPi F (f b + c) = T (lmulPi F b) + lmulPi F c := by
      have h2 : T (lmulPi F b) = lmulPi F (f b) :=
        congrArg (fun x => lmulPi F (f x)) (lmulPiInv_lmulPi F b)
      rw [h2]; exact map_add (lmulPiₗ F) _ _
    rw [h1]
    exact (norm_add_le _ _).trans (by gcongr; exact T.le_opNorm _)
  set M := 1 + ‖T‖ + ‖lmulPi F c‖
  have hM : 1 ≤ M := by have := norm_nonneg T; have := norm_nonneg (lmulPi F c); linarith
  refine ⟨1 + Real.log M, by linarith [Real.log_nonneg hM], fun G G' g g' h h' => ?_⟩
  have h1 := one_le_maxNorm (F := F) G' g'
  have key : ∀ b : B, ‖lmulPi F b‖ ≤ maxNorm F G' g' →
      ‖lmulPi F (f b + c)‖ ≤ M * maxNorm F G' g' := fun b hb => by
    have := norm_nonneg T
    have := norm_nonneg (lmulPi F c)
    calc _ ≤ ‖T‖ * ‖lmulPi F b‖ + ‖lmulPi F c‖ := hT b
      _ ≤ ‖T‖ * maxNorm F G' g' + ‖lmulPi F c‖ * maxNorm F G' g' := by gcongr; nlinarith
      _ ≤ _ := by nlinarith
  have hmax : maxNorm F G g ≤ M * maxNorm F G' g' := by
    refine max_le (one_le_mul_of_one_le_of_one_le hM h1) (max_le ?_ ?_)
    · rw [h]; exact key _ ((le_max_left _ _).trans (le_max_right _ _))
    · rw [h']; exact key _ ((le_max_right _ _).trans (le_max_right _ _))
  have h2 := Real.log_le_log (zero_lt_one.trans_le (one_le_maxNorm (F := F) G g)) hmax
  rw [Real.log_mul (by positivity) (by positivity)] at h2
  have h3 := Real.log_nonneg h1
  have h4 := Real.log_nonneg hM
  unfold logNorm
  nlinarith

end GSpinGGP
