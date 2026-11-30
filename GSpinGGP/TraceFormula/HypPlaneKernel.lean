/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneW1Input
import GSpinGGP.TraceFormula.HypPlaneSliceNbhd
import GSpinGGP.TraceFormula.MeasH0Conj
import GSpinGGP.Foundations.IntegralImage
import GSpinGGP.TraceFormula.CentralCharKer
import GSpinGGP.TraceFormula.HypPlaneSoW

/-!
# The kernel identity of the descent when `W` is a hyperbolic plane

STATEMENTS ONLY (draft).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F)
  (d : GGPData F)

open LuoDatum

/-! ## The ξ bridge -/

/-- `ξ` of Waldspurger 2010 §7.2 with `ξ_i = 1` in the basis of `luoOf` is `λ`. -/
theorem xiArg_one_adV (X : d.ambient) :
    d.luoOf.xiArg (fun _ => 1) (adV d.QV X.2) = d.lamLie X := by
  rw [d.lam_toSO]
  unfold LuoDatum.xiArg LuoDatum.lam
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul, bform_comm, sndA_toSOLin]

/-- `ξ` does not see the `so(W)`-component. -/
theorem _root_.GSpinGGP.LuoDatum.xiArg_extLie_add {K : Type*} [Field K] [Invertible (2 : K)]
    (L : LuoDatum K) (ξc : Fin L.r → K) (A : Module.End K L.W) (N : Module.End K L.V) :
    L.xiArg ξc (L.extLie A + N) = L.xiArg ξc N := by
  unfold LuoDatum.xiArg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.add_apply, L.extLie_apply_of_fst_eq_zero A (L.fst_zV _), zero_add]

/-! ## The slice projection and the coordinates of `𝔥⁰` -/

/-- The slice projection `X ↦ (0, X_V)` of `𝔤⁰ = so(W) ⊕ so(V)`. -/
def sliceV (X : ↥d.lieZero) : ↥d.lieZero :=
  ⟨((0 : CliffordAlgebra d.QW), (X : d.ambient).2), ⟨(soSub d.QW).zero_mem, X.2.2⟩⟩

/-- `𝔥 = so(W) ⊕ 𝔫 ≅ so(W) × 𝔲`, `(A, B) ↦ (A, B − (A ⊕ 0))`. -/
def _root_.GSpinGGP.LuoDatum.lieHEquiv (L : LuoDatum F) : ↥L.lieH ≃ₗ[F] ↥L.soW × ↥L.lieU where
  toFun X := (⟨L.fstA X, X.2.1.1⟩, ⟨L.ofV (L.sndA X - L.extLie (L.fstA X)), X.2.2⟩)
  invFun p := ⟨L.pair (L.asW p.1) (L.extLie (L.asW p.1) + L.asV p.2),
    ⟨p.1.2, add_mem (L.extLie_mem_skewAdjoint p.1.2) p.2.2.1⟩, by
      show L.extLie (L.asW p.1) + L.asV p.2 - L.extLie (L.asW p.1) ∈ L.lieN
      rw [add_sub_cancel_left]; exact p.2.2⟩
  left_inv X := Subtype.ext <| by
    show L.pair (L.fstA X) (L.extLie (L.fstA X) + (L.sndA X - L.extLie (L.fstA X))) = X
    rw [add_sub_cancel]; rfl
  right_inv p := by
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    show L.ofV (L.extLie (L.asW p.1) + L.asV p.2 - L.extLie (L.asW p.1)) = p.2
    rw [add_sub_cancel_left]; rfl
  map_add' X Y := by
    refine Prod.ext (Subtype.ext (map_add L.fstA _ _)) (Subtype.ext ?_)
    show L.sndA (X + Y : L.Amb) - L.extLie (L.fstA (X + Y : L.Amb)) =
      (L.sndA X - L.extLie (L.fstA X)) + (L.sndA Y - L.extLie (L.fstA Y))
    simp only [map_add]; abel
  map_smul' c X := by
    refine Prod.ext (Subtype.ext (map_smul L.fstA _ _)) (Subtype.ext ?_)
    show L.sndA (c • X : L.Amb) - L.extLie (L.fstA (c • X : L.Amb)) =
      c • (L.sndA X - L.extLie (L.fstA X))
    simp only [map_smul, smul_sub]

/-- The coordinates `𝔥⁰ ≅ so(W) × 𝔲`, `X ↦ (ad X_W, ad X_V − (ad X_W ⊕ 0))`. -/
def toSoWLieU : ↥d.lieH0 ≃L[F] ↥d.luoOf.soW × ↥d.luoOf.lieU :=
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := IsModuleTopology.toContinuousSMul F d.ambient
  haveI := t2Space_of_moduleTopology F d.luoOf.EndW
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.EndW
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.EndV
  (d.toSOH.trans d.luoOf.lieHEquiv).toContinuousLinearEquiv

theorem toSoWLieU_fst (X : ↥d.lieH0) :
    d.luoOf.asW ((d.toSoWLieU X).1 : d.luoOf.EndW) = adV d.QW (X : d.ambient).1 := rfl

theorem toSoWLieU_snd (X : ↥d.lieH0) :
    d.luoOf.asV ((d.toSoWLieU X).2 : d.luoOf.EndV) =
      d.luoOf.sndA (d.toSOLin X) - d.luoOf.extLie (d.luoOf.fstA (d.toSOLin X)) := rfl

/-! ## The measures -/

/-- **`dX` on `𝔥⁰` is `dY dN` on `so(W) × 𝔲`** for the measures of a `W1Input` whose measure on
`U(F)SO(W)(F)` is the push-forward of the Haar measure of `H(F)/A_{G,H}(F)`. -/
theorem map_toSoWLieU_measH0 (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) :
    Measure.map d.toSoWLieU d.measH0 = I.μ𝔥.prod I.μ𝔲 := by
  sorry

/-- The compression to `W` of an element of `𝔲` is `0` (`𝔲` maps `W ⊆ Z_r^⊥` into `Z_r`). -/
theorem _root_.GSpinGGP.LuoDatum.comprLie_eq_zero_of_mem_lieN (L : LuoDatum F)
    {N : Module.End F L.V} (hN : N ∈ L.lieN) : L.comprLie N = 0 :=
  LinearMap.ext fun w => by
    rw [comprLie_apply]
    exact L.fst_eq_zero_of_mem_flagSub (hN.2.2 _ (L.inl_mem_orthogonal_flagSub w))

/-- `(Y, N) ↦ g⁻¹ (Y ⊕ 0 + N) g`, `so(W) × 𝔲 → so(V)`, a linear map. -/
private def conjSoWLieU (L : LuoDatum F) (g : ↥L.SOV) : ↥L.soW × ↥L.lieU →ₗ[F] ↥L.soV :=
  LinearMap.codRestrict L.soV.toSubmodule
    ((LinearMap.mulLeft F (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) ∘ₗ
      LinearMap.mulRight F (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) ∘ₗ
      (LinearMap.coprod (L.extLieV ∘ₗ L.soW.toSubmodule.subtype) L.lieU.subtype))
    (fun p => by
      have h := conj_mem_skewAdjoint (u := ((g : ↥L.SOV) : L.EndVˣ)) g.2
        (add_mem (L.extLie_mem_skewAdjoint p.1.2) p.2.2.1)
      show (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * ((L.extLieV (p.1 : L.EndW) + (p.2 : L.EndV)) *
        (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) ∈ skewAdjointLieSubalgebra (bform L.QV)
      rw [← mul_assoc]
      exact h)

private theorem coe_conjSoWLieU (L : LuoDatum F) (g : ↥L.SOV) (p : ↥L.soW × ↥L.lieU) :
    ((conjSoWLieU L g p : ↥L.soV) : L.EndV) = (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) *
      (L.ofV (L.extLie (L.asW (p.1 : L.EndW))) + (p.2 : L.EndV)) *
      (((g : ↥L.SOV) : L.EndVˣ) : L.EndV) := by
  show (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * ((L.extLieV (p.1 : L.EndW) + (p.2 : L.EndV)) *
    (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) = _
  rw [← mul_assoc]; rfl

private theorem conjSoWLieU_injective (L : LuoDatum F) (g : ↥L.SOV) :
    Function.Injective (conjSoWLieU L g) := by
  intro p q hpq
  have h1 := congrArg (fun Z : ↥L.soV => (((g : ↥L.SOV) : L.EndVˣ) : L.EndV) * Z *
    (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV)) hpq
  simp only [coe_conjSoWLieU] at h1
  have e : ∀ A : L.EndV, (((g : ↥L.SOV) : L.EndVˣ) : L.EndV) *
      ((((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * A * (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) *
      (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) = A := fun A => by
    simp [mul_assoc]
  rw [e, e] at h1
  have key : ∀ r : ↥L.soW × ↥L.lieU,
      L.comprLie (L.asV (L.ofV (L.extLie (L.asW r.1)) + (r.2 : L.EndV))) = L.asW r.1 := by
    intro r
    rw [show L.asV (L.ofV (L.extLie (L.asW r.1)) + (r.2 : L.EndV)) =
      L.extLie (L.asW r.1) + L.asV r.2 from rfl, map_add, comprLie_extLie,
      L.comprLie_eq_zero_of_mem_lieN (N := L.asV r.2) r.2.2, add_zero]
  have h1' : (p.1 : L.EndW) = q.1 := by
    have hc := congrArg (fun A : L.EndV => L.comprLie (L.asV A)) h1
    rw [key, key] at hc
    exact hc
  refine Prod.ext (Subtype.ext h1') (Subtype.ext ?_)
  rw [h1'] at h1
  exact add_left_cancel h1

/-- `I(1, φ, g)` as an integral over `so(W) × 𝔲` (Fubini). -/
theorem Ig_one_eq_integral_prod (I : d.luoOf.W1Input ψ) {φ : ↥d.luoOf.soV → ℂ} (hφ : IsTestFn φ)
    (g : ↥d.luoOf.SOV) :
    I.Ig (fun _ => 1) φ g = ∫ p : ↥d.luoOf.soW × ↥d.luoOf.lieU,
      d.luoOf.extV φ ((((g⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) *
        (d.luoOf.ofV (d.luoOf.extLie (d.luoOf.asW (p.1 : d.luoOf.EndW))) + (p.2 : d.luoOf.EndV)) *
        (((g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) *
      ψ (d.luoOf.xiArg I.ξc (d.luoOf.asV (p.2 : d.luoOf.EndV))) ∂(I.μ𝔥.prod I.μ𝔲) := by
  classical
  haveI := t2Space_of_moduleTopology F d.luoOf.EndW
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.EndW
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.EndV
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieU
  obtain ⟨hW1, _, hW3, hW4, _⟩ := submodule_topology d.luoOf.soW.toSubmodule
  haveI : LocallyCompactSpace ↥d.luoOf.soW := hW1
  haveI : SigmaCompactSpace ↥d.luoOf.soW := hW3
  haveI : SecondCountableTopology ↥d.luoOf.soW := hW4
  haveI := I.h𝔥.1
  haveI := I.h𝔲.1
  set T := conjSoWLieU d.luoOf g with hT
  have hTe : Topology.IsClosedEmbedding T :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (conjSoWLieU_injective d.luoOf g))
  -- the integrand is `φ ∘ T` times a character
  have hG : ∀ p : ↥d.luoOf.soW × ↥d.luoOf.lieU,
      d.luoOf.extV φ ((((g⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) *
        (d.luoOf.ofV (d.luoOf.extLie (d.luoOf.asW (p.1 : d.luoOf.EndW))) + (p.2 : d.luoOf.EndV)) *
        (((g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) = φ (T p) := by
    intro p
    rw [← coe_conjSoWLieU d.luoOf g p]
    unfold LuoDatum.extV
    rw [dite_eq_left_of_eq_true (eq_true (T p).2)]
  have hφT : Continuous (φ ∘ T) := hφ.1.continuous.comp hTe.continuous
  have hφTc : HasCompactSupport (φ ∘ T) := hφ.2.comp_isClosedEmbedding hTe
  have hξc : Continuous fun p : ↥d.luoOf.soW × ↥d.luoOf.lieU =>
      (ψ (d.luoOf.xiArg I.ξc (d.luoOf.asV (p.2 : d.luoOf.EndV))) : ℂ) := by
    have hlin : Continuous fun N : ↥d.luoOf.lieU => d.luoOf.xiArg I.ξc (d.luoOf.asV (N : d.luoOf.EndV)) := by
      let ℓ : d.luoOf.EndV →ₗ[F] F :=
        { toFun := fun N => d.luoOf.xiArg I.ξc (d.luoOf.asV N)
          map_add' := fun N N' => by
            unfold LuoDatum.xiArg
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show d.luoOf.asV (N + N') = d.luoOf.asV N + d.luoOf.asV N' from rfl, LinearMap.add_apply,
              map_add, LinearMap.add_apply, mul_add]
          map_smul' := fun c N => by
            unfold LuoDatum.xiArg
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show d.luoOf.asV (c • N) = c • d.luoOf.asV N from rfl, LinearMap.smul_apply, map_smul,
              LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
            ring }
      exact (IsModuleTopology.continuous_of_linearMap ℓ).comp continuous_subtypeVal
    exact (continuous_induced_dom.comp ψ.continuous).comp (hlin.comp _root_.continuous_snd) |>.congr
      fun _ => rfl
  have hint : Integrable (fun p : ↥d.luoOf.soW × ↥d.luoOf.lieU => φ (T p) *
      (ψ (d.luoOf.xiArg I.ξc (d.luoOf.asV (p.2 : d.luoOf.EndV))) : ℂ)) (I.μ𝔥.prod I.μ𝔲) := by
    refine Integrable.mul_bdd (c := 1) (hφT.integrable_of_hasCompactSupport hφTc)
      hξc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖((ψ.toAddChar _ : Circle) : ℂ)‖ ≤ 1
    rw [Circle.norm_coe]
  unfold W1Input.Ig LuoDatum.Ig LuoDatum.fXi
  simp_rw [one_mul]
  refine Eq.trans ?_ ((integral_prod _ hint).symm.trans
    (integral_congr_ae (Eventually.of_forall fun p => congrArg (· * _) (hG p).symm)))
  refine integral_congr_ae (Eventually.of_forall fun Y => integral_congr_ae
    (Eventually.of_forall fun N => ?_))
  exact congrArg (· * _) (hG (Y, N))

/-- The slice map `σ(Z) = ad⁻¹(0, Z)` at `ad` of the `V`-component of `X ∈ 𝔤⁰` is the slice
projection of `X`. -/
theorem toSO_symm_pair_zero_adV (X : ↥d.lieZero) :
    d.toSO.symm ⟨_, d.pair_zero_mem_lie ⟨adV d.QV (X : d.ambient).2,
      (d.toSO X).2.2⟩⟩ = d.sliceV X := by
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  show d.luoOf.pair 0 (adV d.QV (X : d.ambient).2) = d.toSOLin ((0, (X : d.ambient).2) : d.ambient)
  refine Prod.ext ?_ rfl
  show (0 : Module.End F d.luoOf.W) = adV d.QW 0
  exact (map_zero _).symm

/-- **`K^Lie(F ∘ slice, x) = I(1, F ∘ σ, P(x))`** given the identification of the measures
(`map_toSoWLieU_measH0`): change of variables `𝔥⁰ ≅ so(W) × 𝔲` (`toSoWLieU`),
`ad(x⁻¹ X x) = P(x)⁻¹ ad(X) P(x)` (`toSOLin_adLie0_inv`), `ξ` with `ξ_i = 1` is `λ`
(`xiArg_one_adV`, `xiArg_extLie_add`) and Fubini (`Ig_one_eq_integral_prod`). -/
theorem kernelLie_sliceV_eq_Ig_of_map (I : d.luoOf.W1Input ψ)
    (hmeas : Measure.map d.toSoWLieU d.measH0 = I.μ𝔥.prod I.μ𝔲) (hξ : I.ξc = fun _ => 1)
    (Φ : ↥d.lieZero → ℂ)
    (hΦ : IsTestFn fun Z : ↥d.luoOf.soV => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
    (x : ↥d.G) :
    d.kernelLie ψ (fun X => Φ (d.sliceV X)) x =
      I.Ig (fun _ => 1) (fun Z => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) (d.toSOV x) := by
  haveI := t2Space_of_moduleTopology F d.luoOf.EndW
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology d.luoOf.lieU
  obtain ⟨_, _, _, hW4, _⟩ := submodule_topology d.luoOf.soW.toSubmodule
  haveI : SecondCountableTopology ↥d.luoOf.soW := hW4
  have hme : MeasurableEmbedding (d.toSoWLieU : ↥d.lieH0 → ↥d.luoOf.soW × ↥d.luoOf.lieU) :=
    d.toSoWLieU.toHomeomorph.measurableEmbedding
  rw [d.Ig_one_eq_integral_prod ψ I hΦ, ← hmeas, hme.integral_map]
  unfold kernelLie
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  show Φ (d.sliceV (d.adLie0 x⁻¹ (d.lieH0Incl X))) * d.xiLie ψ (X : d.ambient) = _ * _
  set W := d.adLie0 x⁻¹ (d.lieH0Incl X) with hWdef
  have hsum : d.luoOf.ofV (d.luoOf.extLie (d.luoOf.asW ((d.toSoWLieU X).1 : d.luoOf.EndW))) +
      ((d.toSoWLieU X).2 : d.luoOf.EndV) = d.luoOf.ofV (d.luoOf.sndA (d.toSOLin X)) := by
    show d.luoOf.extLie (d.luoOf.fstA (d.toSOLin X)) + (d.luoOf.sndA (d.toSOLin X) -
      d.luoOf.extLie (d.luoOf.fstA (d.toSOLin X))) = _
    exact add_sub_cancel _ _
  have hconj : ((((d.toSOV x)⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) *
      d.luoOf.ofV (d.luoOf.sndA (d.toSOLin X)) *
      (((d.toSOV x : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) =
      adV d.QV (W : d.ambient).2 := by
    have h := congrArg d.luoOf.sndA (d.toSOLin_adLie0_inv x (d.lieH0Incl X))
    exact h.symm
  rw [hsum, hconj]
  congr 1
  · unfold LuoDatum.extV
    have hmem : adV d.QV (W : d.ambient).2 ∈ d.luoOf.soV := (d.toSO W).2.2
    split_ifs with h
    · exact congrArg Φ (d.toSO_symm_pair_zero_adV W).symm
    · exact absurd hmem h
  · have hx : d.luoOf.xiArg (fun _ => 1) (d.luoOf.asV ((d.toSoWLieU X).2 : d.luoOf.EndV)) =
        d.luoOf.xiArg (fun _ => 1) (adV d.QV (X : d.ambient).2) := by
      rw [← d.luoOf.xiArg_extLie_add (fun _ => 1) (adV d.QW (X : d.ambient).1)]
      congr 1
    rw [hξ, hx, d.xiArg_one_adV]
    rfl

/-- **`K^Lie(F ∘ slice, x) = I(1, F ∘ σ, P(x))`**, for `σ(Z) = ad⁻¹(0, Z)`. -/
theorem kernelLie_sliceV_eq_Ig (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) (hξ : I.ξc = fun _ => 1)
    (Φ : ↥d.lieZero → ℂ)
    (hΦ : IsTestFn fun Z : ↥d.luoOf.soV => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
    (x : ↥d.G) :
    d.kernelLie ψ (fun X => Φ (d.sliceV X)) x =
      I.Ig (fun _ => 1) (fun Z => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) (d.toSOV x) :=
  d.kernelLie_sliceV_eq_Ig_of_map ψ I (d.map_toSoWLieU_measH0 ψ I j hj hμ) hξ Φ hΦ x

/-! ## The group side -/

/-- `tr((A ⊕ 0 + N)²) = tr(A²)` for `N ∈ 𝔫`: `tr(N²) = 0` (`N` is nilpotent) and
`tr((A ⊕ 0) N) = tr(A · compr(N)) = 0` (`comprLie_eq_zero_of_mem_lieN`). -/
theorem _root_.GSpinGGP.LuoDatum.trace_sq_extLie_add (L : LuoDatum F) (A : Module.End F L.W)
    {N : Module.End F L.V} (hN : N ∈ L.lieN) :
    LinearMap.trace F L.V ((L.extLie A + N) * (L.extLie A + N)) =
      LinearMap.trace F L.W (A * A) := by
  have hext : ∀ B : Module.End F L.W, L.extLie B =
      LinearMap.inl F L.W L.Zs ∘ₗ B ∘ₗ LinearMap.fst F L.W L.Zs := fun B =>
    LinearMap.ext fun v => by rw [L.extLie_apply]; rfl
  have h1 : LinearMap.trace F L.V (L.extLie A * L.extLie A) = LinearMap.trace F L.W (A * A) := by
    rw [← L.extLie_mul, hext, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      LinearMap.fst_comp_inl, LinearMap.comp_id]
  have h2 : LinearMap.trace F L.V (N * L.extLie A) = 0 := by
    rw [hext, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    rw [show (A ∘ₗ LinearMap.fst F L.W L.Zs) ∘ₗ N ∘ₗ LinearMap.inl F L.W L.Zs =
      A ∘ₗ L.comprLie N from rfl, L.comprLie_eq_zero_of_mem_lieN hN, LinearMap.comp_zero,
      map_zero]
  have h3 : LinearMap.trace F L.V (N * N) = 0 := by
    have hnil : IsNilpotent (N * N) :=
      (Commute.refl N).isNilpotent_mul_left ⟨_, L.pow_eq_zero_of_mem_lieU (N := L.ofV N) hN⟩
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have h4 : LinearMap.trace F L.V (L.extLie A * N) = 0 := by
    rw [LinearMap.trace_mul_comm]; exact h2
  rw [mul_add, add_mul, add_mul, map_add, map_add, map_add, h1, h2, h3, h4, add_zero, add_zero,
    add_zero]

/-- **On `so(W)` for a hyperbolic plane, `tr(ad(T)²)` small forces `T` small**: in a hyperbolic
pair `f, f'`, `ad T = diag(α, −α)` with `α = polar(ad T f, f')` (`asW_hypPair_of_mem_soW`), so
`tr(ad(T)²) = 2α²`, and `T ↦ α` is injective and linear on `so(W)` (`eq_zero_of_mem_soW_of_polar`,
injectivity of `ad`), hence a closed embedding. -/
theorem exists_pos_trace_sq_lt (hW : IsHypPlane d.QW) {c : Set (CliffordAlgebra d.QW)}
    (hc : c ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ T ∈ soSub d.QW,
      ‖LinearMap.trace F d.luoOf.W (adV d.QW T * adV d.QW T)‖ < r → T ∈ c := by
  classical
  have hWL : IsHypPlane d.luoOf.QW := hW
  obtain ⟨f, f', hf, hf', hp⟩ := LuoDatum.exists_hypPair_W hWL
  haveI := t2Space_of_moduleTopology F (CliffordAlgebra d.QW)
  haveI := IsModuleTopology.toContinuousSMul F (CliffordAlgebra d.QW)
  haveI := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  set p := (soSub d.QW).toSubmodule
  -- `α : so(W) → F`
  let ℓ : CliffordAlgebra d.QW →ₗ[F] F :=
    (QuadraticMap.polarBilin d.QW).flip f' ∘ₗ (LinearMap.applyₗ f) ∘ₗ adV d.QW
  have hℓ : ∀ T, ℓ T = QuadraticMap.polar d.QW (adV d.QW T f) f' := fun T => rfl
  -- membership of `ad T` in `so(W)`
  have hso : ∀ T ∈ soSub d.QW, (adV d.QW T : d.luoOf.EndW) ∈ d.luoOf.soW := fun T hT =>
    adV_mem_skewAdjoint hT.1
  -- `ad` is injective on `so(W)`
  have hadinj : ∀ T ∈ soSub d.QW, adV d.QW T = 0 → T = 0 := by
    intro T hT h0
    have hmem : ((T, (0 : CliffordAlgebra d.QV)) : d.ambient) ∈ d.lieZero :=
      ⟨hT, (soSub d.QV).zero_mem⟩
    have := d.toSO_bijective.1 (a₁ := ⟨_, hmem⟩) (a₂ := 0) (Subtype.ext (Prod.ext (by
      show adV d.QW T = (d.toSOLin (0 : d.ambient)).1
      rw [h0, map_zero]; rfl) (by
      show adV d.QV 0 = (d.toSOLin (0 : d.ambient)).2
      rw [map_zero, map_zero]; rfl)))
    exact congrArg (fun Z : ↥d.lieZero => (Z : d.ambient).1) this
  have hinj : LinearMap.ker (ℓ ∘ₗ p.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro T hT
    have h0 := LuoDatum.eq_zero_of_mem_soW_of_polar hWL hf hf' hp (hso T T.2) hT
    exact Subtype.ext (hadinj T T.2 h0)
  have hemb := LinearMap.isClosedEmbedding_of_injective hinj
  -- `c ∩ so(W)` is the preimage of a neighbourhood of `0` in `F`
  have hcp : {T : ↥p | (T : CliffordAlgebra d.QW) ∈ c} ∈ 𝓝 (0 : ↥p) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hc)
  rw [hemb.isInducing.nhds_eq_comap, map_zero] at hcp
  obtain ⟨O, hO, hOc⟩ := hcp
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  have h2 : ‖(2 : F)‖ ≠ 0 := norm_ne_zero_iff.2 (Invertible.ne_zero 2)
  refine ⟨‖(2 : F)‖ * ε ^ 2, mul_pos (norm_pos_iff.2 (Invertible.ne_zero 2)) (pow_pos hε 2),
    fun T hT htr => ?_⟩
  -- `tr(ad(T)²) = 2 α²`
  set α := QuadraticMap.polar d.QW (adV d.QW T f) f' with hα
  have hsq : (adV d.QW T * adV d.QW T : Module.End F d.luoOf.W) = (α ^ 2) • (1 : Module.End F d.luoOf.W) := by
    obtain ⟨hYf, hYf'⟩ := LuoDatum.asW_hypPair_of_mem_soW hWL (hso T hT) hf hf' hp
    refine ext_hypPair hWL.1 hf hf' hp ?_ ?_
    · change adV d.QW T (adV d.QW T f) = (α ^ 2) • f
      have e1 : adV d.QW T f = α • f := hYf
      have e2 : adV d.QW T (α • f) = α • adV d.QW T f := LinearMap.map_smul _ _ _
      rw [e1, e2, e1]
      exact (smul_smul α α f).trans (congrArg (· • f) (sq α).symm)
    · change adV d.QW T (adV d.QW T f') = (α ^ 2) • f'
      have e1 : adV d.QW T f' = (-α) • f' := hYf'
      have e2 : adV d.QW T ((-α) • f') = (-α) • adV d.QW T f' := LinearMap.map_smul _ _ _
      rw [e1, e2, e1]
      exact (smul_smul (-α) (-α) f').trans (congrArg (· • f') (by rw [neg_mul_neg, sq]))
  have htr2 : LinearMap.trace F d.luoOf.W (adV d.QW T * adV d.QW T) = 2 * α ^ 2 := by
    rw [hsq, map_smul, LinearMap.trace_one, show Module.finrank F d.luoOf.W = 2 from hWL.1]
    simp [mul_comm]
  rw [htr2, norm_mul, norm_pow] at htr
  have hαε : ‖α‖ < ε := by
    have h' : ‖α‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left htr (norm_nonneg _)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h'
  have hαO : (ℓ ∘ₗ p.subtype) ⟨T, hT⟩ ∈ O := hεO (by simpa [hℓ] using hαε)
  exact hOc hαO

/-- For `X ∈ 𝔥⁰` whose slice part is conjugate to a small element, `X_W` is small (`W` a
hyperbolic plane: `tr(ad(X_V)²) = tr(ad(X_W)²)`, and `so(W)` is a line on which this quadratic
form is anisotropic). -/
theorem exists_nhds_fst_mem_of_sliceV_conj (hW : IsHypPlane d.QW) {c : Set (CliffordAlgebra d.QW)}
    (hc : c ∈ 𝓝 0) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ X ∈ d.lieH0,
      (∃ g : ↥d.G, ∃ Y ∈ ω₀, (((0 : CliffordAlgebra d.QW), X.2) : d.ambient) =
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      X.1 ∈ c := by
  classical
  obtain ⟨r, hr, hTr⟩ := d.exists_pos_trace_sq_lt hW hc
  haveI := isTopologicalRing_of_moduleTopology F (Module.End F d.luoOf.V)
  -- `τ(Y) = tr(ad(Y_V)²)`, continuous and conjugation invariant
  set τ : d.ambient → F := fun Y =>
    LinearMap.trace F d.luoOf.V (adV d.QV Y.2 * adV d.QV Y.2) with hτ
  have hτc : Continuous τ := by
    have h1 : Continuous fun Y : d.ambient => adV d.QV Y.2 :=
      (IsModuleTopology.continuous_of_linearMap (adV d.QV ∘ₗ
        LinearMap.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)))
    exact (IsModuleTopology.continuous_of_linearMap (LinearMap.trace F d.luoOf.V)).comp
      (h1.mul h1)
  have hτ0 : τ 0 = 0 := by
    show LinearMap.trace F d.luoOf.V (adV d.QV 0 * adV d.QV 0) = 0
    rw [map_zero, mul_zero]; exact map_zero _
  refine ⟨τ ⁻¹' Metric.ball 0 r, hτc.continuousAt.preimage_mem_nhds
    (by rw [hτ0]; exact Metric.ball_mem_nhds 0 hr), fun X hX ⟨g, Y, hY, hXY⟩ => ?_⟩
  -- `Y ∈ 𝔤`
  have hX0 : (((0 : CliffordAlgebra d.QW), X.2) : d.ambient) ∈ d.lie0 :=
    ⟨(soSub d.QW).zero_mem, hX.1.2⟩
  have hYl : Y ∈ d.lie := by
    have h := d.conj_mem_lie0 g⁻¹ hX0
    have e : ((g⁻¹ : ↥d.G) : d.ambientˣ) * (((0 : CliffordAlgebra d.QW), X.2) : d.ambient) *
        (((g⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) = Y := by
      rw [hXY]; simp [mul_assoc]
    rw [e] at h
    exact d.lie0_le_lie h
  -- `τ(0, X_V) = τ(Y)`
  have hconj : τ (((0 : CliffordAlgebra d.QW), X.2) : d.ambient) = τ Y := by
    have h := congrArg d.luoOf.sndA (d.toSOLin_conj g hYl)
    have e1 : d.luoOf.sndA (d.toSOLin (((g : d.ambientˣ) : d.ambient) * Y *
        (((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient))) = adV d.QV X.2 := by
      rw [← hXY]; rfl
    rw [e1, map_mul, map_mul] at h
    set a := d.luoOf.sndA ((d.toGbarU g : d.luoOf.Ambˣ) : d.luoOf.Amb)
    set b := d.luoOf.sndA (((d.toGbarU g)⁻¹ : d.luoOf.Ambˣ) : d.luoOf.Amb)
    set M : Module.End F d.luoOf.V := adV d.QV Y.2 with hM
    have hba : b * a = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    show LinearMap.trace F d.luoOf.V (adV d.QV X.2 * adV d.QV X.2) =
      LinearMap.trace F d.luoOf.V (M * M)
    rw [h, sndA_toSOLin, ← hM]
    have e2 : a * M * b * (a * M * b) = a * (M * M * b) := by
      rw [show a * M * b * (a * M * b) = a * M * (b * a) * M * b by simp only [mul_assoc], hba,
        mul_one]
      simp only [mul_assoc]
    exact (congrArg (LinearMap.trace F d.luoOf.V) e2).trans
      ((LinearMap.trace_mul_comm F a (M * M * b)).trans (by rw [mul_assoc, hba, mul_one]))
  -- `τ(0, X_V) = tr(ad(X_W)²)`
  set Mv : Module.End F d.luoOf.V := adV d.QV X.2 with hMv
  have hN : Mv - d.luoOf.extLie (adV d.QW X.1) ∈ d.luoOf.lieN := (d.toSOH ⟨X, hX⟩).2.2
  have htr : τ (((0 : CliffordAlgebra d.QW), X.2) : d.ambient) =
      LinearMap.trace F d.luoOf.W (adV d.QW X.1 * adV d.QW X.1) := by
    have := d.luoOf.trace_sq_extLie_add (adV d.QW X.1) hN
    rw [add_sub_cancel] at this
    exact this
  apply hTr X.1 hX.1.1
  rw [← htr, hconj]
  simpa using hY

/-- Near `0`, `e^{(T, 0)} ∈ A_G(F)` and `χ(e^{(T, 0)}) = 1` for `T ∈ so(W)` (`W` a hyperbolic plane). -/
theorem exists_nhds_expA_fst_mem_AG_chi (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ c ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ T ∈ c, T ∈ soSub d.QW →
      ∃ a : ↥d.AG, (((a : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((T, 0) : d.ambient) ∧ χ.toHom a = 1 := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  -- `ker χ` is open in `A_G(F)`, hence cut out by an open set of `A × Aᵐᵒᵖ`
  set ι : ↥d.AG → d.ambient × d.ambientᵐᵒᵖ := fun a =>
    Units.embedProduct d.ambient ((a : ↥d.G) : d.ambientˣ) with hιdef
  have hι : Topology.IsInducing ι :=
    Units.isEmbedding_embedProduct.isInducing.comp
      (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  obtain ⟨V, hVo, hV⟩ := hι.isOpen_iff.1 χ.isOpen_ker
  have h1V : ι 1 ∈ V := by
    have : (1 : ↥d.AG) ∈ (χ.toHom.ker : Set ↥d.AG) := χ.toHom.ker.one_mem
    rw [← hV] at this; exact this
  -- `T ↦ (e^{(T,0)}, e^{(-T,0)})` is continuous at `0` with value `ι 1`
  have hfst : Continuous fun T : CliffordAlgebra d.QW => ((T, 0) : d.ambient) :=
    continuous_id.prodMk continuous_const
  have hneg : Continuous fun T : CliffordAlgebra d.QW => ((-T, 0) : d.ambient) :=
    continuous_neg.prodMk continuous_const
  have e0 : ((-(0 : CliffordAlgebra d.QW), (0 : CliffordAlgebra d.QV)) : d.ambient) = 0 := by
    rw [neg_zero]; rfl
  have hexp0 : ContinuousAt (expA F : d.ambient → d.ambient) 0 :=
    HypVAux.continuousAt_expA_zero (F := F) (A := d.ambient)
  have hcont : ContinuousAt (fun T : CliffordAlgebra d.QW =>
      (expA F ((T, 0) : d.ambient), MulOpposite.op (expA F ((-T, 0) : d.ambient)))) 0 := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact ContinuousAt.comp_of_eq hexp0 hfst.continuousAt rfl
    · exact MulOpposite.continuous_op.continuousAt.comp
        (ContinuousAt.comp_of_eq hexp0 hneg.continuousAt e0)
  have hVn : (fun T : CliffordAlgebra d.QW =>
      (expA F ((T, 0) : d.ambient), MulOpposite.op (expA F ((-T, 0) : d.ambient)))) ⁻¹' V ∈
      𝓝 (0 : CliffordAlgebra d.QW) := by
    refine hcont.preimage_mem_nhds (hVo.mem_nhds ?_)
    convert h1V using 1
    simp [hιdef, Units.embedProduct, Prod.mk_zero_zero, expA_zero_eq_one]
  -- `e^{(T,0)} e^{(-T,0)} = 1` near `0`
  obtain ⟨U, hU, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  have hU1 : (fun T : CliffordAlgebra d.QW => ((T, 0) : d.ambient)) ⁻¹' U ∈
      𝓝 (0 : CliffordAlgebra d.QW) :=
    hfst.continuousAt.preimage_mem_nhds (by exact hU)
  have hU2 : (fun T : CliffordAlgebra d.QW => ((-T, 0) : d.ambient)) ⁻¹' U ∈
      𝓝 (0 : CliffordAlgebra d.QW) :=
    hneg.continuousAt.preimage_mem_nhds (by show U ∈ 𝓝 (((-(0 : CliffordAlgebra d.QW),
      (0 : CliffordAlgebra d.QV)) : d.ambient)); rw [e0]; exact hU)
  have hev : ∀ᶠ T in 𝓝 (0 : CliffordAlgebra d.QW), T ∈ soSub d.QW →
      ∃ a : ↥d.AG, (((a : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((T, 0) : d.ambient) ∧ χ.toHom a = 1 := by
    filter_upwards [hVn, hU1, hU2, d.eventually_expA_fst_mem_AG hW] with
      T hTV hTU1 hTU2 hAG hT
    obtain ⟨a, ha, he⟩ := hAG hT.1
    refine ⟨⟨a, ha⟩, he, ?_⟩
    have hinv : (((a⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((-T, 0) : d.ambient) := by
      have h1 : expA F ((T, 0) : d.ambient) * expA F ((-T, 0) : d.ambient) = 1 := by
        rw [← hadd _ hTU1 _ hTU2 (Commute.prod ((Commute.refl T).neg_right)
          (Commute.zero_left _))]
        rw [show ((T, 0) : d.ambient) + ((-T, 0) : d.ambient) = 0 by
          rw [Prod.mk_add_mk, add_neg_cancel, add_zero]; rfl, expA_zero_eq_one]
      rw [← he] at h1
      have := Units.inv_eq_of_mul_eq_one_right h1
      simpa using this
    have hιa : ι ⟨a, ha⟩ = (expA F ((T, 0) : d.ambient),
        MulOpposite.op (expA F ((-T, 0) : d.ambient))) := by
      simp only [hιdef, Units.embedProduct_apply]
      rw [he, ← hinv]
      rfl
    have : (⟨a, ha⟩ : ↥d.AG) ∈ (χ.toHom.ker : Set ↥d.AG) := by
      rw [← hV]; show ι ⟨a, ha⟩ ∈ V; rw [hιa]; exact hTV
    exact this
  exact ⟨_, hev, fun T hT => hT⟩

/-- **`H(F) ∩ A_G(F)·exp(slice)` near `1`** (`W` a hyperbolic plane): if `a e^B ∈ H(F)` with
`a ∈ A_G(F)` and `B = (0, B_V) ∈ 𝔤⁰` conjugate to a small element, then `B_V` is the
`V`-component of an element of `𝔥⁰`. -/
theorem exists_nhds_exists_lieH0_of_mul_AG_slice (hW : IsHypPlane d.QW) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ B ∈ d.lie0, B.1 = 0 →
      (∃ (g₀ : ↥d.G), ∃ Y ∈ ω₀,
        B = ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ a ∈ d.AG, ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F B → a * g ∈ d.H →
      ∃ X ∈ d.lieH0, X.2 = B.2 := by
  sorry

/-- **`K(f, x) = K^Lie(f_ω ∘ slice, x)`** for `W` a hyperbolic plane and a slice neighbourhood `ω`. -/
theorem kernelK_eq_kernelLie_sliceV (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) → IsClosed ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) →
      d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        ∀ x : ↥d.G, kernelK d ψ f x = d.kernelLie ψ (fun X => d.liftLie ω f (d.sliceV X)) x := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨ω₁, hω₁, hmeas⟩ := d.measurableSet_image_and_measH0_eq_haar_image_of_conj_small
  obtain ⟨ω₂, hω₂, hinj⟩ := d.exists_nhds_eq_of_expA_eq_mul_AGH
  obtain ⟨ω₃, hω₃, hlog⟩ := d.exists_nhds_exists_lieH0_of_mul_AG_slice hW
  obtain ⟨Ua, hUa, hexpadd⟩ := d.exists_nhds_expA_fst_add_conj hW
  obtain ⟨cχ, hcχ, hχ⟩ := d.exists_nhds_expA_fst_mem_AG_chi hW χ
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half (inter_mem hω₁ hω₂)
  have hfstc : Continuous fun T : CliffordAlgebra d.QW => ((T, 0) : d.ambient) :=
    continuous_id.prodMk continuous_const
  set c : Set (CliffordAlgebra d.QW) :=
    {T | ((T, 0) : d.ambient) ∈ V ∩ Ua} ∩ cχ with hcdef
  have hc : c ∈ 𝓝 (0 : CliffordAlgebra d.QW) :=
    inter_mem (hfstc.continuousAt.preimage_mem_nhds (by exact inter_mem hV hUa)) hcχ
  obtain ⟨ω₄, hω₄, hfst⟩ := d.exists_nhds_fst_mem_of_sliceV_conj hW hc
  refine ⟨V ∩ Ua ∩ ω₃ ∩ ω₄, inter_mem (inter_mem (inter_mem hV hUa) hω₃) hω₄,
    fun ω Ω₀ hω1 hωc hωinv ⟨eh, heh⟩ hcl hsmall f hf hsupp x => ?_⟩
  -- `j : H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` with `j(h) = P(h)`
  obtain ⟨eG, heG⟩ := d.exists_continuousMulEquiv_toSOV hW
  obtain ⟨j, hj0⟩ := d.exists_continuousMulEquiv_HmodAGH_UHbar hW eG heG
  have hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G) := by
    intro h
    rw [hj0, toGmodAG_mk, heG]
    exact d.toSOV_out_mk_of_hypW hW _
  -- the slice projection and `S = {X ∈ 𝔥⁰ : (0, X_V) ∈ ω}`
  have hsl : ∀ X : ↥d.lieZero, ((d.sliceV X : ↥d.lieZero) : d.ambient) =
      ((0 : CliffordAlgebra d.QW), (X : d.ambient).2) := fun _ => rfl
  have hslc : Continuous fun X : ↥d.lieH0 => d.sliceV (d.lieH0Incl X) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.prodMk (_root_.continuous_snd.comp continuous_subtypeVal)
  set S : Set ↥d.lieH0 := {X | d.sliceV (d.lieH0Incl X) ∈ ω} with hSdef
  have hSc : IsClosed S := hωc.preimage hslc
  have hSm : MeasurableSet S := hSc.measurableSet
  -- for `X ∈ S`: `X` is conjugate to `(X_W, 0) + Y` with `Y` small, and `e^X = a e^{(0, X_V)}`
  have hX : ∀ X ∈ S, ∃ g : ↥d.G, ∃ Y ∈ V ∩ Ua ∩ ω₃ ∩ ω₄,
      (((0 : CliffordAlgebra d.QW), (X : d.ambient).2) : d.ambient) =
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) :=
    fun X hXS => hsmall _ hXS
  have hYlie : ∀ X : ↥d.lieH0, ∀ (g : ↥d.G) (Y : d.ambient),
      (((0 : CliffordAlgebra d.QW), (X : d.ambient).2) : d.ambient) =
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) → Y ∈ d.lie := by
    intro X g Y hXY
    have hX0 : (((0 : CliffordAlgebra d.QW), (X : d.ambient).2) : d.ambient) ∈ d.lie0 :=
      ⟨(soSub d.QW).zero_mem, X.2.1.2⟩
    have h := d.conj_mem_lie0 g⁻¹ hX0
    have e : ((g⁻¹ : ↥d.G) : d.ambientˣ) *
        (((0 : CliffordAlgebra d.QW), (X : d.ambient).2) : d.ambient) *
        (((g⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) = Y := by
      rw [hXY]; simp [mul_assoc]
    rw [e] at h
    exact d.lie0_le_lie h
  have hfixW : ∀ (g : ↥d.G) (T : CliffordAlgebra d.QW), T ∈ CliffordAlgebra.evenOdd d.QW 0 →
      ((g : d.ambientˣ) : d.ambient) * ((T, 0) : d.ambient) * ((g⁻¹ : d.ambientˣ) : d.ambient) =
        ((T, 0) : d.ambient) := by
    intro g T hT
    refine Prod.ext (d.fst_conj_of_hypW hW g hT) ?_
    simp
  have hconjX : ∀ X ∈ S, ∃ g : ↥d.G, ∃ Y ∈ ω₁ ∩ ω₂,
      (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := by
    intro X hXS
    obtain ⟨g, Y, hY, hXY⟩ := hX X hXS
    have hX1c : (X : d.ambient).1 ∈ c := hfst _ X.2 ⟨g, Y, hY.2, hXY⟩
    have hev : (X : d.ambient).1 ∈ CliffordAlgebra.evenOdd d.QW 0 :=
      d.fst_mem_evenOdd_of_mem_lie (d.lie0_le_lie X.2.1)
    refine ⟨g, ((X : d.ambient).1, 0) + Y, hVV _ hX1c.1.1 _ hY.1.1.1, ?_⟩
    rw [mul_add, add_mul, hfixW g _ hev, ← hXY]
    exact Prod.ext (by simp) (by simp)
  have hexpX : ∀ (X : ↥d.lieH0) (hXS : X ∈ S), ∃ a : ↥d.AG, χ.toHom a = 1 ∧
      ((((a : ↥d.G) * ((eh ⟨d.sliceV (d.lieH0Incl X), hXS⟩ : ↥Ω₀) : ↥d.G) :
        ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by
    intro X hXS
    obtain ⟨g, Y, hY, hXY⟩ := hX X hXS
    have hX1c : (X : d.ambient).1 ∈ c := hfst _ X.2 ⟨g, Y, hY.2, hXY⟩
    have hev : (X : d.ambient).1 ∈ CliffordAlgebra.evenOdd d.QW 0 :=
      d.fst_mem_evenOdd_of_mem_lie (d.lie0_le_lie X.2.1)
    obtain ⟨a, ha, hχa⟩ := hχ _ hX1c.2 X.2.1.1
    refine ⟨a, hχa, ?_⟩
    have hw := heh ⟨d.sliceV (d.lieH0Incl X), hXS⟩
    rw [hsl] at hw
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [ha, hw]
    show expA F (((X : d.ambient).1, 0) : d.ambient) *
      expA F (((0 : CliffordAlgebra d.QW), (X : d.ambient).2) : d.ambient) = _
    rw [hXY, ← hexpadd _ hev hX1c.1.2 g Y hY.1.1.2 (hYlie X g Y hXY), ← hXY]
    exact congrArg (expA F) (Prod.ext (by simp) (by simp))
  -- `X ↦ e^X A_{G,H}(F)` on `S`, written through `j` (continuous)
  have hsplit : ∀ (X : ↥d.lieH0) (hXS : X ∈ S), ∃ a : ↥d.AG, χ.toHom a = 1 ∧ ∃ h : ↥d.H,
      (h : ↥d.G) = (a : ↥d.G) * ((eh ⟨d.sliceV (d.lieH0Incl X), hXS⟩ : ↥Ω₀) : ↥d.G) ∧
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by
    intro X hXS
    obtain ⟨a, hχa, hval⟩ := hexpX X hXS
    exact ⟨a, hχa, ⟨_, d.mem_H_of_expA X.2 hval⟩, rfl, hval⟩
  have hmemUH : ∀ (X : ↥d.lieH0) (hXS : X ∈ S),
      d.toSOV ((eh ⟨d.sliceV (d.lieH0Incl X), hXS⟩ : ↥Ω₀) : ↥d.G) ∈ d.luoOf.UHbar := by
    intro X hXS
    obtain ⟨a, -, h, hh, -⟩ := hsplit X hXS
    have := d.toSOV_mem_UHbar h
    rwa [hh, map_mul, (d.toSOV_eq_one_iff hW).2 a.2, one_mul] at this
  set e : ↥S → d.HmodAGH := fun X =>
    j.symm ⟨d.toSOV ((eh ⟨d.sliceV (d.lieH0Incl X), X.2⟩ : ↥Ω₀) : ↥d.G), hmemUH X X.2⟩
    with hedef
  have hec : Continuous e := by
    refine j.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    refine d.continuous_toSOV.comp (continuous_subtypeVal.comp (eh.continuous.comp ?_))
    exact (hslc.comp continuous_subtypeVal).subtype_mk _
  have heq : ∀ X : ↥S, ∃ a : ↥d.AG, χ.toHom a = 1 ∧ ∃ h : ↥d.H,
      (h : ↥d.G) = (a : ↥d.G) * ((eh ⟨d.sliceV (d.lieH0Incl X), X.2⟩ : ↥Ω₀) : ↥d.G) ∧
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieH0) : d.ambient) ∧
      e X = (h : d.HmodAGH) := by
    intro X
    obtain ⟨a, hχa, h, hh, hval⟩ := hsplit X X.2
    refine ⟨a, hχa, h, hh, hval, ?_⟩
    apply j.injective
    rw [hedef, ContinuousMulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [hj, hh, map_mul, (d.toSOV_eq_one_iff hW).2 a.2, one_mul]
  -- `e(T)` is the image of `T` in the measure identity
  have himg : ∀ T : Set ↥S, e '' T = {q : d.HmodAGH | ∃ X ∈ Subtype.val '' T, ∃ h : ↥d.H,
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : d.ambient)) ∧
      q = (h : d.HmodAGH)} := by
    intro T
    ext q
    constructor
    · rintro ⟨X, hX', rfl⟩
      obtain ⟨-, -, h, -, hval, he⟩ := heq X
      exact ⟨X.val, ⟨X, hX', rfl⟩, h, hval, he⟩
    · rintro ⟨_, ⟨X, hX', rfl⟩, h, hh, rfl⟩
      refine ⟨X, hX', ?_⟩
      obtain ⟨-, -, h', -, hval, he⟩ := heq X
      have : h' = h := Subtype.ext (Subtype.ext (Units.ext (hval.trans hh.symm)))
      rw [he, this]
  have hsmT : ∀ T : Set ↥S, ∀ X ∈ Subtype.val '' T, ∃ g : ↥d.G, ∃ Y ∈ ω₁,
      (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := by
    rintro T _ ⟨X, -, rfl⟩
    obtain ⟨g, Y, hY, hXY⟩ := hconjX X.val X.property
    exact ⟨g, Y, hY.1, hXY⟩
  have heinj : Function.Injective e := by
    intro X X' hXX
    obtain ⟨-, -, h, -, hval, he⟩ := heq X
    obtain ⟨-, -, h', -, hval', he'⟩ := heq X'
    have hsm2 : ∀ Z : ↥S, ∃ g : ↥d.G, ∃ Y ∈ ω₂,
        ((Z.val : ↥d.lieH0) : d.ambient) =
          ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := fun Z => by
      obtain ⟨g, Y, hY, hXY⟩ := hconjX Z.val Z.property
      exact ⟨g, Y, hY.2, hXY⟩
    exact Subtype.ext (Subtype.ext (hinj _ _ (d.lieH0_le_lie0 X.val.property)
      (d.lieH0_le_lie0 X'.val.property) (hsm2 X) (hsm2 X') h h' hval hval'
      (he.symm.trans (hXX.trans he'))))
  have hme : MeasurableEmbedding e :=
    { injective := heinj
      measurable := hec.measurable
      measurableSet_image' := fun T hT => by
        rw [himg]
        exact (hmeas _ (hSm.subtype_image hT) (hsmT T)).1 }
  have hμ : ∀ T : Set ↥S, MeasurableSet T →
      (Measure.haar : Measure d.HmodAGH) (e '' T) = d.measH0 (Subtype.val '' T) := by
    intro T hT
    rw [himg]
    exact (hmeas _ (hSm.subtype_image hT) (hsmT T)).2.symm
  -- `Ad(x⁻¹)` preserves `ω` and its complement
  have hadinv : ∀ Y : ↥d.lieZero, d.adLie0 x⁻¹ Y ∈ ω → Y ∈ ω := by
    intro Y hY
    have := hωinv x _ hY
    have e1 : d.adLie0 x (d.adLie0 x⁻¹ Y) = Y := by
      apply Subtype.ext
      simp only [coe_adLie0]
      simp [mul_assoc]
    rwa [e1] at this
  -- the slice projection commutes with `Ad(x⁻¹)`
  have hslad : ∀ X : ↥d.lieZero, d.sliceV (d.adLie0 x⁻¹ X) = d.adLie0 x⁻¹ (d.sliceV X) := by
    intro X
    apply Subtype.ext
    rw [hsl, coe_adLie0, coe_adLie0, hsl]
    refine Prod.ext ?_ rfl
    simp
  -- the integrand of `K(f, x)` vanishes off `e(S)`
  have hg : ∀ q ∉ Set.range e, kernelIntegrand d ψ f x (Quotient.out q) = 0 := by
    intro q hq
    by_contra hne
    set h := Quotient.out q with hhdef
    have hfne : f (x⁻¹ * (h : ↥d.G) * x) ≠ 0 := by
      intro h0; apply hne; simp [kernelIntegrand, h0]
    have hmemΩ : x⁻¹ * (h : ↥d.G) * x ∈ (d.AG : Set ↥d.G) * Ω₀ := hsupp hfne
    have hhΩ : (h : ↥d.G) ∈ (d.AG : Set ↥d.G) * Ω₀ := by
      have := hcl.2.2.1 x _ hmemΩ
      simpa [mul_assoc] using this
    obtain ⟨a, ha, w, hw, haw⟩ := hhΩ
    replace haw : a * w = (h : ↥d.G) := haw
    obtain ⟨Y, hY⟩ := eh.surjective ⟨w, hw⟩
    have hwY : ((w : d.ambientˣ) : d.ambient) = expA F ((Y : ↥d.lieZero) : d.ambient) := by
      rw [← heh Y, hY]
    obtain ⟨g₀, Y₀, hY₀, hYY₀⟩ := hsmall _ Y.property
    obtain ⟨X', hX'h, hX'2⟩ := hlog _ Y.val.property (hω1 _ Y.property)
      ⟨g₀, Y₀, hY₀.1.2, hYY₀⟩ a ha w hwY (by rw [haw]; exact h.property)
    have hX'S : (⟨X', hX'h⟩ : ↥d.lieH0) ∈ S := by
      have e2 : d.sliceV (d.lieH0Incl ⟨X', hX'h⟩) = Y.val := by
        apply Subtype.ext
        rw [hsl]
        exact Prod.ext (hω1 _ Y.property).symm hX'2
      show d.sliceV (d.lieH0Incl ⟨X', hX'h⟩) ∈ ω
      rw [e2]; exact Y.property
    apply hq
    refine ⟨⟨_, hX'S⟩, ?_⟩
    obtain ⟨a', -, h', hh', -, he'⟩ := heq ⟨_, hX'S⟩
    have hw' : ((eh ⟨d.sliceV (d.lieH0Incl ⟨X', hX'h⟩), hX'S⟩ : ↥Ω₀) : ↥d.G) = w := by
      have e2 : (⟨d.sliceV (d.lieH0Incl ⟨X', hX'h⟩), hX'S⟩ : ↥ω) = Y := by
        apply Subtype.ext; apply Subtype.ext
        rw [hsl]
        exact Prod.ext (hω1 _ Y.property).symm hX'2
      rw [e2, hY]
    rw [he', ← Quotient.out_eq q, QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.mpr ?_
    have hcent := Subgroup.mem_center_iff.mp (d.AG_le_center ha)
    have e3 : ((h'⁻¹ * h : ↥d.H) : ↥d.G) = (a' : ↥d.G)⁻¹ * a := by
      change (h' : ↥d.G)⁻¹ * (h : ↥d.G) = _
      have hc' := Subgroup.mem_center_iff.mp
        (d.AG_le_center (d.AG.mul_mem (d.AG.inv_mem a'.2) ha))
      rw [← haw, hh', hw']
      have e4 : ((a' : ↥d.G) * w)⁻¹ * (a * w) = w⁻¹ * (((a' : ↥d.G)⁻¹ * a) * w) := by group
      rw [e4, ← hc' w]
      group
    rw [e3]
    rw [← d.AG_inf_H]
    refine ⟨d.AG.mul_mem (d.AG.inv_mem a'.2) ha, ?_⟩
    rw [← e3]
    exact (h'⁻¹ * h).2
  -- the Lie integrand vanishes off `S`
  have hφ : ∀ X ∉ S, d.liftLie ω f (d.sliceV (d.adLie0 x⁻¹ (d.lieH0Incl X))) *
      d.xiLie ψ (X : d.ambient) = 0 := by
    intro X hX
    rw [hslad, d.liftLie_of_notMem f (fun h => hX (hadinv _ h)), zero_mul]
  -- the integrands agree along `e`
  have hgφ : ∀ X : ↥S, kernelIntegrand d ψ f x (Quotient.out (e X)) =
      d.liftLie ω f (d.sliceV (d.adLie0 x⁻¹ (d.lieH0Incl X.val))) *
        d.xiLie ψ ((X.val : ↥d.lieH0) : d.ambient) := by
    intro X
    obtain ⟨a, hχa, h, hh, hval, he⟩ := heq X
    rw [kernelIntegrand_eq_of_mk_eq d χ ψ f hf.2.1 x ((Quotient.out_eq (e X)).trans he)]
    unfold kernelIntegrand
    rw [d.xi_eq_xiLie_of_expA ψ X.val.property hval]
    congr 1
    have hcent := Subgroup.mem_center_iff.mp (d.AG_le_center a.2)
    have e1 : x⁻¹ * (h : ↥d.G) * x = (a : ↥d.G) *
        (x⁻¹ * ((eh ⟨d.sliceV (d.lieH0Incl X.val), X.2⟩ : ↥Ω₀) : ↥d.G) * x) := by
      rw [hh, ← mul_assoc x⁻¹, hcent x⁻¹]; group
    rw [e1, hf.2.1 a, hχa, inv_one, Circle.coe_one, one_mul, hslad]
    refine (d.liftLie_eq f (hωinv x⁻¹ _ X.2) ?_).symm
    rw [coe_adLie0]
    have := expA_conj_G d x⁻¹ ((d.sliceV (d.lieH0Incl X.val) : ↥d.lieZero) : d.ambient)
    rw [this, ← heh ⟨d.sliceV (d.lieH0Incl X.val), X.2⟩]
    simp only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, inv_inv]
  unfold kernelK kernelLie
  exact integral_eq_integral_of_measure_image_eq hSm hme hμ hg hφ hgφ

/-- **The kernel identity (iii)** for `W` a hyperbolic plane. -/
theorem kernelK_eq_Ig_of_hypW (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) → IsClosed ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) →
      d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
      IsTestFn (fun Z : ↥d.luoOf.soV => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) →
      ∀ (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar),
        (∀ h : ↥d.H,
          ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G)) →
        I.μUH = Measure.map j Measure.haar → I.ξc = (fun _ => 1) →
        ∀ x : ↥d.G, kernelK d ψ f x =
          I.Ig (fun _ => 1) (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
            (d.toSOV x) := by
  obtain ⟨ω₀, hω₀, hK⟩ := d.kernelK_eq_kernelLie_sliceV ψ hW χ
  refine ⟨ω₀, hω₀, fun ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs hφ I j hj hμ hξ x => ?_⟩
  rw [hK ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs x]
  exact d.kernelLie_sliceV_eq_Ig ψ I j hj hμ hξ _ hφ x

/-- **From the kernel identity to `J`** (`W` a hyperbolic plane): if `K(f, x) = Φ(P(x))` for all
`x ∈ G(F)`, then for the quotient measure `m` transported from `H(F)\G(F)/A_G(F)` by the
homeomorphism `E` of `exists_w1Input_of_hypW`, `J(f) = ∫ Φ dm`, and integrability of `K(f, ·)`
gives integrability of `Φ`.  `Φ` is left `U(F)SO(W)(F)`-invariant because `K(f, ·)` is left
`H(F)`-invariant (`kernelK_mul_left_H`, `map_H_toSOV`, `toSOV_surjective`). -/
theorem distribJ_eq_integral_of_kernelK_eq (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) (E : d.HGQuot ≃ₜ CosetSpace d.luoOf.UHbar.subtype)
    (hE : ∀ K : ↥d.luoOf.SOV → ℂ, (∀ s ∈ d.luoOf.UHbar, ∀ x, K (s * x) = K x) →
      ∀ q, K (CosetSpace.out d.luoOf.UHbar.subtype (E q)) = K (d.toSOV (d.repHG q)))
    (Φ : ↥d.luoOf.SOV → ℂ) (hK : ∀ x : ↥d.G, kernelK d ψ f x = Φ (d.toSOV x)) :
    distribJ d ψ f = ∫ q, Φ (CosetSpace.out d.luoOf.UHbar.subtype q) ∂(d.weilMeasureHG.map E) ∧
      (Integrable (fun q : d.HGQuot => kernelK d ψ f (d.repHG q)) d.weilMeasureHG →
        Integrable (fun q => Φ (CosetSpace.out d.luoOf.UHbar.subtype q))
          (d.weilMeasureHG.map E)) := by
  -- `Φ` is left `U(F)SO(W)(F)`-invariant
  have hinv : ∀ s ∈ d.luoOf.UHbar, ∀ y, Φ (s * y) = Φ y := by
    intro s hs y
    rw [← d.map_H_toSOV] at hs
    obtain ⟨h, hh, rfl⟩ := hs
    obtain ⟨x, rfl⟩ := d.toSOV_surjective y
    rw [← map_mul, ← hK, ← hK]
    exact kernelK_mul_left_H d χ ψ f hf ⟨h, hh⟩ x
  have hcomp : ∀ q, Φ (CosetSpace.out d.luoOf.UHbar.subtype (E q)) =
      kernelK d ψ f (d.repHG q) := fun q => by rw [hE Φ hinv q, hK]
  have hme : MeasurableEmbedding E := E.measurableEmbedding
  refine ⟨?_, fun hint => ?_⟩
  · rw [hme.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun q => (hcomp q).symm)
  · rw [hme.integrable_map_iff]
    exact hint.congr (Eventually.of_forall fun q => (hcomp q).symm)

/-- **Conclusions (i) and (ii) of `exists_hypW_descent`** (`W` a hyperbolic plane), in a form
whose smallness condition can be intersected with others: for a small slice neighbourhood `ω`,
`f ∈ 𝒞_scusp` supported in `A_G(F)·exp(ω)` and the data of `exists_w1Input_of_hypW`,
`J(f) = ∫ I(1, φ, g) dm(g)` with `φ = f_ω ∘ σ`, and integrability transfers. -/
theorem distribJ_eq_integral_Ig_of_hypW (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) → IsClosed ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) →
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) →
      d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
      IsTestFn (fun Z : ↥d.luoOf.soV => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) →
      ∀ (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
        (E : d.HGQuot ≃ₜ CosetSpace d.luoOf.UHbar.subtype),
        I.ξc = (fun _ => 1) →
        (∀ h : ↥d.H,
          ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G)) →
        I.μUH = Measure.map j Measure.haar → I.m = Measure.map E d.weilMeasureHG →
        (∀ K : ↥d.luoOf.SOV → ℂ, (∀ s ∈ d.luoOf.UHbar, ∀ x, K (s * x) = K x) →
          ∀ q, K (CosetSpace.out d.luoOf.UHbar.subtype (E q)) = K (d.toSOV (d.repHG q))) →
        distribJ d ψ f = ∫ q, I.Ig (fun _ => 1)
            (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
            (CosetSpace.out d.luoOf.UHbar.subtype q) ∂I.m ∧
          (Integrable (fun q : d.HGQuot => kernelK d ψ f (d.repHG q)) d.weilMeasureHG →
            Integrable (fun q => I.Ig (fun _ => 1)
              (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
              (CosetSpace.out d.luoOf.UHbar.subtype q)) I.m) := by
  obtain ⟨ω₀, hω₀, hK⟩ := d.kernelK_eq_Ig_of_hypW ψ hW χ
  refine ⟨ω₀, hω₀, fun ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs hφ I j E hξ hj hμ hm hE => ?_⟩
  rw [hm]
  exact d.distribJ_eq_integral_of_kernelK_eq ψ χ hf.2.1 E hE _
    (hK ω Ω₀ h1 h2 h3 h4 h5 h6 f hf hs hφ I j hj hμ hξ)

end GGPData

end GSpinGGP
