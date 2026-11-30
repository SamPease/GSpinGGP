/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneW1Input
import GSpinGGP.TraceFormula.HypPlaneSliceNbhd
import GSpinGGP.TraceFormula.MeasH0Conj
import GSpinGGP.Foundations.IntegralImage

/-!
# The kernel identity of the descent when `W` is a hyperbolic plane

STATEMENTS ONLY (draft).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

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

/-- `I(1, φ, g)` as an integral over `so(W) × 𝔲` (Fubini). -/
theorem Ig_one_eq_integral_prod (I : d.luoOf.W1Input ψ) {φ : ↥d.luoOf.soV → ℂ} (hφ : IsTestFn φ)
    (g : ↥d.luoOf.SOV) :
    I.Ig (fun _ => 1) φ g = ∫ p : ↥d.luoOf.soW × ↥d.luoOf.lieU,
      d.luoOf.extV φ ((((g⁻¹ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) *
        (d.luoOf.ofV (d.luoOf.extLie (d.luoOf.asW (p.1 : d.luoOf.EndW))) + (p.2 : d.luoOf.EndV)) *
        (((g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV)) *
      ψ (d.luoOf.xiArg I.ξc (d.luoOf.asV (p.2 : d.luoOf.EndV))) ∂(I.μ𝔥.prod I.μ𝔲) := by
  sorry

/-- **`K^Lie(F ∘ slice, x) = I(1, F ∘ σ, P(x))`**, for `σ(Z) = ad⁻¹(0, Z)`. -/
theorem kernelLie_sliceV_eq_Ig (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
    (hj : ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G))
    (hμ : I.μUH = Measure.map j Measure.haar) (hξ : I.ξc = fun _ => 1)
    (Φ : ↥d.lieZero → ℂ)
    (hΦ : IsTestFn fun Z : ↥d.luoOf.soV => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩))
    (x : ↥d.G) :
    d.kernelLie ψ (fun X => Φ (d.sliceV X)) x =
      I.Ig (fun _ => 1) (fun Z => Φ (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) (d.toSOV x) := by
  sorry

/-! ## The group side -/

/-- For `X ∈ 𝔥⁰` whose slice part is conjugate to a small element, `X_W` is small (`W` a
hyperbolic plane: `tr(ad(X_V)²) = tr(ad(X_W)²)`, and `so(W)` is a line on which this quadratic
form is anisotropic). -/
theorem exists_nhds_fst_mem_of_sliceV_conj (hW : IsHypPlane d.QW) {c : Set (CliffordAlgebra d.QW)}
    (hc : c ∈ 𝓝 0) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ X ∈ d.lieH0,
      (∃ g : ↥d.G, ∃ Y ∈ ω₀, (((0 : CliffordAlgebra d.QW), X.2) : d.ambient) =
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      X.1 ∈ c := by
  sorry

/-- Near `0`, `e^{(T, 0)} ∈ A_G(F)` and `χ(e^{(T, 0)}) = 1` for `T ∈ so(W)` (`W` a hyperbolic plane). -/
theorem exists_nhds_expA_fst_mem_AG_chi (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ c ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ T ∈ c, T ∈ soSub d.QW →
      ∃ a : ↥d.AG, (((a : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((T, 0) : d.ambient) ∧ χ.toHom a = 1 := by
  sorry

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
  sorry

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
  sorry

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
