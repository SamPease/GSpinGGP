/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1InputGeneral
import GSpinGGP.Foundations.TestFnFibre

/-!
# The inner `SO(W)(F)`-integral of `K^Lie` on tensors

For a Luo datum `L` and a tensor `f = f_W ⊗ f_V` of test functions on `𝔤 = so(W) ⊕ so(V)`, the
kernel `K^Lie(f, (a, g))` of `J^Lie` (Luo §4) at `(a, g) ∈ SO(W)(F) × SO(V)(F)` is an integral over
`so(W)(F)` of `f_W(a⁻¹ Y a)` against Waldspurger's `^g f_V^ξ(Y)` (Waldspurger 2010 §7.9,
p. 1219, with all `ξ_i = 1`), once the measure on `𝔥(F)` is the product `dY dN` on `so(W) × 𝔲`.
Integrating over `a ∈ SO(W)(F)` and using that `θ_W` represents the orbital pairing of `f_W`
(`IsThetaFW1W`) gives `I(θ_W, f_V, g)`.

* `lam_eq_xiArg_one`: Luo's `λ` is Waldspurger's `ξ` with `ξ_i = 1`;
* `isTestFn_fXi`: `Y ↦ ^g f^ξ(Y)` is a test function on `so(W)(F)`;
* `kernelLie_gbarProdEquiv_pureTensorLie`: `K^Lie(f_W ⊗ f_V, (a, g))` by Fubini;
* `integral_kernelLie_gbarProdEquiv_eq_Ig`: `∫_{SO(W)(F)} K^Lie(f_W ⊗ f_V, (a, g)) da =
  I(θ_W, f_V, g)`.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

section Lam

variable {K : Type*} [Field K] [Invertible (2 : K)] (L : LuoDatum K)

/-- Luo's `λ(X) = Σ_i q(z_{-i-1}, X_V z_i)` (Luo §2.1) is Waldspurger's
`Σ_i ξ_i q(X_V v_i, v_{-i-1})` (Waldspurger 2010 §7.2, p. 1212, and §7.9) with `ξ_i = 1`. -/
theorem lam_eq_xiArg_one (X : L.Amb) : L.lam X = L.xiArg (fun _ => 1) (L.sndA X) := by
  unfold LuoDatum.xiArg LuoDatum.lam
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul, bform_comm]

end Lam

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

section Fibre

/-- `N ↦ ψ(ξ(N))` is continuous on `𝔲(F)`. -/
theorem continuous_xiArg_lieU (ψ : NontrivialAddChar F) (ξc : Fin L.r → F) :
    Continuous fun N : ↥L.lieU => (ψ (L.xiArg ξc (L.asV (N : L.EndV))) : ℂ) := by
  have hlin : Continuous fun N : ↥L.lieU => L.xiArg ξc (L.asV (N : L.EndV)) := by
    let ℓ : L.EndV →ₗ[F] F :=
      { toFun := fun N => L.xiArg ξc (L.asV N)
        map_add' := fun N N' => by
          unfold LuoDatum.xiArg
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show L.asV (N + N') = L.asV N + L.asV N' from rfl, LinearMap.add_apply,
            map_add, LinearMap.add_apply, mul_add]
        map_smul' := fun c N => by
          unfold LuoDatum.xiArg
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show L.asV (c • N) = c • L.asV N from rfl, LinearMap.smul_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
          ring }
    exact (IsModuleTopology.continuous_of_linearMap ℓ).comp continuous_subtypeVal
  exact (continuous_induced_dom.comp ψ.continuous).comp hlin |>.congr fun _ => rfl

/-- On `g⁻¹ (Y ⊕ 0 + N) g`, the extension by `0` of `f` is `f ∘ conjSoWLieU g`. -/
theorem extV_conjSoWLieU (f : ↥L.soV → ℂ) (g : ↥L.SOV) (p : ↥L.soW × ↥L.lieU) :
    L.extV f ((((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) *
      (L.ofV (L.extLie (L.asW (p.1 : L.EndW))) + (p.2 : L.EndV)) *
      (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) = f (L.conjSoWLieU g p) := by
  rw [← L.coe_conjSoWLieU g p]
  exact dite_eq_left (L.conjSoWLieU g p).2

/-- `^g f^ξ(Y) = ∫_{𝔲(F)} f(g⁻¹ (Y + N) g) ξ(N) dN` (Waldspurger 2010 §7.9, p. 1219) through
`conjSoWLieU`. -/
theorem fXi_eq_integral (ψ : NontrivialAddChar F) (ξc : Fin L.r → F) (μU : Measure ↥L.lieU)
    (f : ↥L.soV → ℂ) (g : ↥L.SOV) (Y : ↥L.soW) :
    L.fXi ψ ξc μU f g (Y : L.EndW) =
      ∫ N : ↥L.lieU, f (L.conjSoWLieU g (Y, N)) * ψ (L.xiArg ξc (L.asV (N : L.EndV))) ∂μU :=
  integral_congr_ae (Eventually.of_forall fun N =>
    congrArg (· * _) (L.extV_conjSoWLieU f g (Y, N)))

theorem isClosedEmbedding_conjSoWLieU (g : ↥L.SOV) :
    IsClosedEmbedding (L.conjSoWLieU g) := by
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  haveI := IsModuleTopology.toContinuousSMul F L.EndW
  haveI := IsModuleTopology.toContinuousSMul F L.EndV
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  exact LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (L.conjSoWLieU_injective g))

/-- **`Y ↦ ^g f^ξ(Y)` is a test function on `so(W)(F)`** (Waldspurger 2010 §7.9; the group
version is stated in §7.8, p. 1219), for a test function `f` on `so(V)(F)`:
`(Y, N) ↦ f(g⁻¹ (Y + N) g)` is a test function on `so(W) × 𝔲` (`conjSoWLieU g` is an injective
linear map) and `ξ` is continuous. -/
theorem isTestFn_fXi (ψ : NontrivialAddChar F) (ξc : Fin L.r → F) (μU : Measure ↥L.lieU)
    [IsFiniteMeasureOnCompacts μU] {f : ↥L.soV → ℂ} (hf : IsTestFn f) (g : ↥L.SOV) :
    IsTestFn fun Y : ↥L.soW => L.fXi ψ ξc μU f g (Y : L.EndW) := by
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieU
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soW
  have h := (hf.comp_isClosedEmbedding (L.isClosedEmbedding_conjSoWLieU g)).integral_mul_right
    (L.continuous_xiArg_lieU ψ ξc) μU
  convert h using 1
  funext Y
  exact L.fXi_eq_integral ψ ξc μU f g Y

end Fibre

section Kernel

/-- `Y ↦ a⁻¹ Y a` on `so(W)(F)`, for `a ∈ SO(W)(F)`. -/
def conjSoW (a : ↥L.SOW) (Y : ↥L.soW) : ↥L.soW :=
  ⟨(((a⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) * (Y : L.EndW) * (((a : ↥L.SOW) : L.EndWˣ) : L.EndW),
    conj_mem_skewAdjoint (u := ((a : ↥L.SOW) : L.EndWˣ)) a.2 Y.2⟩

@[simp] theorem coe_conjSoW (a : ↥L.SOW) (Y : ↥L.soW) :
    ((L.conjSoW a Y : ↥L.soW) : L.EndW) =
      (((a⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) * (Y : L.EndW) *
        (((a : ↥L.SOW) : L.EndWˣ) : L.EndW) := rfl

theorem continuous_conjSoW (a : ↥L.SOW) : Continuous (L.conjSoW a) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _

theorem extW_conjSoW (f : ↥L.soW → ℂ) (a : ↥L.SOW) (Y : ↥L.soW) :
    L.extW f ((((a⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) * (Y : L.EndW) *
      (((a : ↥L.SOW) : L.EndWˣ) : L.EndW)) = f (L.conjSoW a Y) :=
  dite_eq_left (L.conjSoW a Y).2

/-- `(a, g)⁻¹ X (a, g)` for `X = (Y, Y ⊕ 0 + N) ∈ 𝔥` is `(a⁻¹ Y a, g⁻¹ (Y ⊕ 0 + N) g) ∈ 𝔤`. -/
theorem conjInv_gbarProdEquiv_lieHCLE_symm (a : ↥L.SOW) (g : ↥L.SOV) (p : ↥L.soW × ↥L.lieU) :
    L.conjInv (L.gbarProdEquiv (a, g)) ((L.lieHCLE.symm p : ↥L.lieH) : L.Amb) =
      ((L.soProdEquiv (L.conjSoW a p.1, L.conjSoWLieU g p) : ↥L.lie) : L.Amb) := by
  rw [coe_soProdEquiv]
  refine Prod.ext rfl ?_
  change L.asV (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) *
      (L.extLie (L.asW (p.1 : L.EndW)) + L.asV (p.2 : L.EndV)) *
      L.asV (((g : ↥L.SOV) : L.EndVˣ) : L.EndV) =
        L.asV ((L.conjSoWLieU g p : ↥L.soV) : L.EndV)
  rw [L.coe_conjSoWLieU]
  rfl

variable {L} {ψ : NontrivialAddChar F}

/-- **`K^Lie(f_W ⊗ f_V, (a, g)) = ∫_{so(W)(F)} f_W(a⁻¹ Y a) ^g f_V^ξ(Y) dY`** (Luo §4;
Waldspurger 2010 §7.9, p. 1219), when the measure on `𝔥(F)` is `dY dN` on `so(W) × 𝔲` and `ξ_i = 1`:
`(a, g)⁻¹ (Y, Y ⊕ 0 + N) (a, g) = (a⁻¹ Y a, g⁻¹ (Y ⊕ 0 + N) g)`, Luo's `ξ` at `(Y, Y ⊕ 0 + N)` is
Waldspurger's `ξ(N)`, and Fubini. -/
theorem kernelLie_gbarProdEquiv_pureTensorLie (I : L.W1Input ψ) (hξ : I.ξc = fun _ => 1)
    {μ : Measure ↥L.lieH} (hmeas : μ.map L.lieHCLE = I.μ𝔥.prod I.μ𝔲) {fW : ↥L.soW → ℂ}
    {fV : ↥L.soV → ℂ} (hfW : IsTestFn fW) (hfV : IsTestFn fV) (a : ↥L.SOW) (g : ↥L.SOV) :
    L.kernelLie ψ μ (L.pureTensorLie fW fV) (L.gbarProdEquiv (a, g)) =
      ∫ Y : ↥L.soW, L.extW fW ((((a⁻¹ : ↥L.SOW) : L.EndWˣ) : L.EndW) * (Y : L.EndW) *
        (((a : ↥L.SOW) : L.EndWˣ) : L.EndW)) * L.fXi ψ I.ξc I.μ𝔲 fV g (Y : L.EndW) ∂I.μ𝔥 := by
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieU
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soW
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieH
  haveI := I.h𝔥.1
  haveI := I.h𝔲.1
  set T := L.conjSoWLieU g
  set χ : ↥L.lieU → ℂ := fun N => ψ (L.xiArg I.ξc (L.asV (N : L.EndV))) with hχ
  have hχc : Continuous χ := L.continuous_xiArg_lieU ψ I.ξc
  -- the integrand on `so(W) × 𝔲`
  set G : ↥L.soW × ↥L.lieU → ℂ := fun p => fW (L.conjSoW a p.1) * fV (T p) * χ p.2 with hG
  have hpt : ∀ p : ↥L.soW × ↥L.lieU,
      L.extFn (L.pureTensorLie fW fV)
          (L.conjInv (L.gbarProdEquiv (a, g)) ((L.lieHCLE.symm p : ↥L.lieH) : L.Amb)) *
        L.xi ψ ((L.lieHCLE.symm p : ↥L.lieH) : L.Amb) = G p := by
    intro p
    rw [L.conjInv_gbarProdEquiv_lieHCLE_symm a g p]
    rw [show L.extFn (L.pureTensorLie fW fV)
        ((L.soProdEquiv (L.conjSoW a p.1, T p) : ↥L.lie) : L.Amb) =
          L.pureTensorLie fW fV (L.soProdEquiv (L.conjSoW a p.1, T p)) from
      dite_eq_left (L.soProdEquiv (L.conjSoW a p.1, T p)).2, pureTensorLie_soProdEquiv]
    unfold LuoDatum.xi
    rw [L.lam_eq_xiArg_one, L.sndA_lieHCLE_symm, L.xiArg_extLie_add, ← hξ]
  have h1 : Continuous fun p : ↥L.soW × ↥L.lieU => fW (L.conjSoW a p.1) * fV (T p) :=
    (hfW.1.continuous.comp ((L.continuous_conjSoW a).comp continuous_fst)).mul
      (hfV.1.continuous.comp (L.isClosedEmbedding_conjSoWLieU g).continuous)
  have h1c : HasCompactSupport fun p : ↥L.soW × ↥L.lieU => fW (L.conjSoW a p.1) * fV (T p) :=
    (hfV.2.comp_isClosedEmbedding (L.isClosedEmbedding_conjSoWLieU g)).mul_left
  have hint : Integrable G (I.μ𝔥.prod I.μ𝔲) := by
    refine Integrable.mul_bdd (c := 1) (h1.integrable_of_hasCompactSupport h1c)
      (hχc.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖((ψ.toAddChar _ : Circle) : ℂ)‖ ≤ 1
    rw [Circle.norm_coe]
  have hme := L.lieHCLE.toHomeomorph.measurableEmbedding
  unfold LuoDatum.kernelLie
  calc ∫ X : ↥L.lieH, L.extFn (L.pureTensorLie fW fV) (L.conjInv (L.gbarProdEquiv (a, g)) X) *
        L.xi ψ X ∂μ
      = ∫ X : ↥L.lieH, G (L.lieHCLE X) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        dsimp only
        rw [← hpt, ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫ p, G p ∂(μ.map L.lieHCLE) := (hme.integral_map G).symm
    _ = ∫ Y, ∫ N, G (Y, N) ∂I.μ𝔲 ∂I.μ𝔥 := by rw [hmeas, integral_prod _ hint]
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
        dsimp only
        rw [L.extW_conjSoW, L.fXi_eq_integral, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun N => ?_)
        simp only [hG, mul_assoc]
        rfl

/-- **`∫_{SO(W)(F)} K^Lie(f_W ⊗ f_V, (a, g)) da = I(θ_W, f_V, g)`** (Waldspurger 2010 §7.9,
p. 1219), for `θ_W` representing the orbital pairing of `f_W` with the Haar measure `da`
(`IsThetaFW1W`), when the measure on `𝔥(F)` is `dY dN` on `so(W) × 𝔲` and `ξ_i = 1`.
`IsThetaFW1W` uses the self-dual measure on `so(W)(F)`; `dY` is a multiple of it, and both sides
scale alike. -/
theorem integral_kernelLie_gbarProdEquiv_eq_Ig (I : L.W1Input ψ) (hξ : I.ξc = fun _ => 1)
    {μ : Measure ↥L.lieH} (hmeas : μ.map L.lieHCLE = I.μ𝔥.prod I.μ𝔲) {μW : Measure ↥L.SOW}
    {fW θ : ↥L.soW → ℂ} (hfW : IsTestFn fW) (hθ : L.IsThetaFW1W ψ μW fW θ) {fV : ↥L.soV → ℂ}
    (hfV : IsTestFn fV) (g : ↥L.SOV) :
    ∫ a : ↥L.SOW, L.kernelLie ψ μ (L.pureTensorLie fW fV) (L.gbarProdEquiv (a, g)) ∂μW =
      I.Ig θ fV g := by
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soW
  haveI := I.h𝔥.1
  haveI := I.h𝔲.1
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate L.soW L.restrictForm_bW_nondegenerate ψ).1
  set ν := selfDualHaar L.soW L.bW ψ
  set c := Measure.addHaarScalarFactor I.μ𝔥 ν
  have hc : I.μ𝔥 = c • ν := Measure.isAddLeftInvariant_eq_smul I.μ𝔥 ν
  have hf' := L.isTestFn_fXi ψ I.ξc I.μ𝔲 hfV g
  simp_rw [kernelLie_gbarProdEquiv_pureTensorLie I hξ hmeas hfW hfV]
  unfold W1Input.Ig LuoDatum.Ig
  rw [hc]
  simp_rw [integral_smul_nnreal_measure]
  simp only [NNReal.smul_def]
  rw [integral_smul]
  exact congrArg ((c : ℝ) • ·) (hθ.2.2.2 _ hf').symm

end Kernel

end LuoDatum

end GSpinGGP
