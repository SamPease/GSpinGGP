/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IrreducibleSubrep
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Foundations.OpenQuotientSection
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import GSpinGGP.HarmonicAnalysis.XiConjugate
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Normalized unitary induction, functoriality, independence of `K`, and conjugation

Let `G` be a locally compact, Hausdorff, second-countable, unimodular topological group with an
Iwasawa decomposition `I : IwasawaDecomp G` (`G = P K`, `P` closed, `K` compact; no openness of
`K` is assumed, so this covers non-archimedean, real, and complex groups alike).  Given a unitary
representation `σ : UnitaryRep ↥I.P`, the normalized unitary induction `unitaryInd I σ` is the
Hilbert-space completion of the space `UnitaryInd.contSpace I σ` of continuous functions
`f : G → σ.H` satisfying

  `f (p * g) = δ_P(p)^{1/2} • σ.ρ p (f g)`

with inner product `⟨f₁, f₂⟩ = ∫_K ⟨f₁(k), f₂(k)⟩ dk` and `G` acting by right translation
(Beuzart-Plessis, Astérisque 418, §2.3, pp. 44–45; Bernstein–Zelevinsky 1977, §2).
Induction in stages is proved in `HarmonicAnalysis/UnitaryIndStages.lean`.

## Main definitions and results

* `unitaryInd`: normalized unitary induction `IwasawaDecomp G → UnitaryRep ↥I.P → UnitaryRep G`.
* `UnitaryInd.extendPreEquiv`, `UnitaryInd.equivOfPreComap`, `UnitaryInd.equivOfPre`: extending
  intertwining linear isometric equivalences of pre-Hilbert spaces to `unitaryInd`.
* `UnitaryInd.mapIsometry`, `UnitaryInd.mapIsometry_intertwines`,
  `unitaryInd_isEquivalent_of_isEquivalent`: functoriality on isometric intertwiners and unitary
  equivalences.
* `UnitaryInd.changeKEquiv`, `UnitaryInd.changeKEquiv_rho`, `unitaryInd_isEquivalent_of_P_eq`:
  independence of the compact subgroup `K` (from `IwasawaDecomp.exists_integral_K_eq_mul`).
* `IwasawaDecomp.map`, `unitaryInd_comapCME`, `unitaryInd_conj`: transport along topological
  group isomorphisms and invariance under inner conjugation.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped InnerProductSpace NNReal ENNReal Pointwise

namespace GSpinGGP

universe u

/-! ## 1. General normalized unitary induction `unitaryInd I σ` -/

namespace UnitaryInd

section Defs

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P)

/-- The space of continuous induced functions `f : G → σ.H` with
`f (p * g) = δ_P(p)^{1/2} • σ.ρ p (f g)` (Beuzart-Plessis, Astérisque 418, §2.3, p. 45). -/
def contSpace : Submodule ℂ (G → σ.H) where
  carrier := {f | (∀ (p : ↥I.P) (g : G),
      f ((p : G) * g) = ((Real.sqrt (I.delta p) : ℝ) : ℂ) • σ.ρ p (f g)) ∧ Continuous f}
  zero_mem' := ⟨fun _ _ => by simp, continuous_const⟩
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, c₁⟩ ⟨h₂, c₂⟩
    refine ⟨fun p g => ?_, c₁.add c₂⟩
    simp only [Pi.add_apply, h₁ p g, h₂ p g, map_add, smul_add]
  smul_mem' := by
    rintro c f ⟨h, cf⟩
    refine ⟨fun p g => ?_, continuous_const.smul cf⟩
    simp only [Pi.smul_apply, h p g, map_smul, smul_comm c]

/-- Type synonym for `contSpace I σ` carrying the `L²(K)` pre-inner product rather than the
product topology. -/
def Pre : Type u := ↥(contSpace I σ)

instance : AddCommGroup (Pre I σ) := inferInstanceAs (AddCommGroup ↥(contSpace I σ))
instance : Module ℂ (Pre I σ) := inferInstanceAs (Module ℂ ↥(contSpace I σ))

/-- Construct an element of `Pre I σ` without unfolding the type synonym. -/
def mkPre (f : G → σ.H) (hf : f ∈ contSpace I σ) : Pre I σ := ⟨f, hf⟩

/-- Underlying function of an element of `Pre I σ`. -/
def toFun (f : Pre I σ) : G → σ.H := (f : ↥(contSpace I σ)).val

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem toFun_mkPre (f : G → σ.H) (hf : f ∈ contSpace I σ) :
    toFun I σ (mkPre I σ f hf) = f := rfl
omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem toFun_add (f₁ f₂ : Pre I σ) : toFun I σ (f₁ + f₂) = toFun I σ f₁ + toFun I σ f₂ :=
  rfl
omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem toFun_sub (f₁ f₂ : Pre I σ) : toFun I σ (f₁ - f₂) = toFun I σ f₁ - toFun I σ f₂ :=
  rfl
omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem toFun_smul (c : ℂ) (f : Pre I σ) : toFun I σ (c • f) = c • toFun I σ f := rfl

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem toFun_mem (f : Pre I σ) : toFun I σ f ∈ contSpace I σ := (f : ↥(contSpace I σ)).property

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_toFun (f : Pre I σ) : Continuous (toFun I σ f) := (toFun_mem I σ f).2

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem apply_mul_of_mem {f : G → σ.H} (hf : f ∈ contSpace I σ) (p : ↥I.P) (g : G) :
    f ((p : G) * g) = ((Real.sqrt (I.delta p) : ℝ) : ℂ) • σ.ρ p (f g) :=
  hf.1 p g

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A central element `a ∈ P` acts on the values of an induced function by `σ(a)`. -/
theorem toFun_mul_of_mem_center (f : Pre I σ) (x : G) {a : G} (ha : a ∈ Subgroup.center G)
    (haP : a ∈ I.P) : toFun I σ f (x * a) = σ.ρ ⟨a, haP⟩ (toFun I σ f x) := by
  have h1 := apply_mul_of_mem I σ (toFun_mem I σ f) ⟨a, haP⟩ x
  rw [I.delta_eq_one_of_central _ fun p => Subtype.ext (Subgroup.mem_center_iff.1 ha p),
    Real.sqrt_one, Complex.ofReal_one, one_smul] at h1
  rw [Subgroup.mem_center_iff.1 ha x]
  exact h1

/-- Pre-inner product `⟨f₁, f₂⟩ = ∫_K ⟨f₁(k), f₂(k)⟩ dk`. -/
def preInner (f₁ f₂ : Pre I σ) : ℂ :=
  ∫ k : ↥I.K, ⟪toFun I σ f₁ k, toFun I σ f₂ k⟫_ℂ ∂(Measure.haar : Measure ↥I.K)

omit [SecondCountableTopology G] in
theorem integrable_inner (f₁ f₂ : Pre I σ) :
    Integrable (fun k : ↥I.K => ⟪toFun I σ f₁ k, toFun I σ f₂ k⟫_ℂ)
      (Measure.haar : Measure ↥I.K) := by
  have hc : Continuous (fun k : ↥I.K => ⟪toFun I σ f₁ k, toFun I σ f₂ k⟫_ℂ) :=
    ((continuous_toFun I σ f₁).comp continuous_subtypeVal).inner
      ((continuous_toFun I σ f₂).comp continuous_subtypeVal)
  exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)

omit [T2Space G] [SecondCountableTopology G] in
theorem preInner_conj_symm (f₁ f₂ : Pre I σ) :
    (starRingEnd ℂ) (preInner I σ f₂ f₁) = preInner I σ f₁ f₂ := by
  unfold preInner
  refine (integral_conj (μ := (Measure.haar : Measure ↥I.K))
    (f := fun k : ↥I.K => ⟪toFun I σ f₂ k, toFun I σ f₁ k⟫_ℂ)).symm.trans ?_
  congr 1; funext k; exact inner_conj_symm _ _

omit [SecondCountableTopology G] in
theorem preInner_re_nonneg (f : Pre I σ) : 0 ≤ RCLike.re (preInner I σ f f) := by
  unfold preInner
  rw [← integral_re (integrable_inner I σ f f)]
  exact integral_nonneg fun _ => inner_self_nonneg

omit [SecondCountableTopology G] in
theorem preInner_add_left (f₁ f₂ f₃ : Pre I σ) :
    preInner I σ (f₁ + f₂) f₃ = preInner I σ f₁ f₃ + preInner I σ f₂ f₃ := by
  unfold preInner
  refine Eq.trans ?_ (integral_add (integrable_inner I σ f₁ f₃) (integrable_inner I σ f₂ f₃))
  congr 1; funext k; exact inner_add_left _ _ _

omit [T2Space G] [SecondCountableTopology G] in
theorem preInner_smul_left (f₁ f₂ : Pre I σ) (c : ℂ) :
    preInner I σ (c • f₁) f₂ = (starRingEnd ℂ) c * preInner I σ f₁ f₂ := by
  unfold preInner
  refine Eq.trans ?_ (integral_const_mul (μ := (Measure.haar : Measure ↥I.K)) ((starRingEnd ℂ) c)
    (fun k : ↥I.K => ⟪toFun I σ f₁ k, toFun I σ f₂ k⟫_ℂ))
  congr 1; funext k; exact inner_smul_left _ _ _

/-- The `PreInnerProductSpace.Core` on `Pre I σ`. -/
@[instance_reducible]
def core : PreInnerProductSpace.Core ℂ (Pre I σ) where
  inner := preInner I σ
  conj_inner_symm := preInner_conj_symm I σ
  re_inner_nonneg := preInner_re_nonneg I σ
  add_left := preInner_add_left I σ
  smul_left := preInner_smul_left I σ

instance seminormed : SeminormedAddCommGroup (Pre I σ) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (Pre I σ) _ _ _ (core I σ)

instance innerProductSpace : InnerProductSpace ℂ (Pre I σ) :=
  InnerProductSpace.ofCore (core I σ)

omit [SecondCountableTopology G] in
theorem inner_def (f₁ f₂ : Pre I σ) : ⟪f₁, f₂⟫_ℂ = preInner I σ f₁ f₂ := rfl

omit [SecondCountableTopology G] in
theorem norm_def (f : Pre I σ) : ‖f‖ = Real.sqrt (RCLike.re (preInner I σ f f)) := rfl

omit [SecondCountableTopology G] in
theorem norm_sq_eq (f : Pre I σ) :
    ‖f‖ ^ 2 = ∫ k : ↥I.K, ‖toFun I σ f k‖ ^ 2 ∂(Measure.haar : Measure ↥I.K) := by
  rw [norm_def, Real.sq_sqrt (preInner_re_nonneg I σ f), preInner,
    ← integral_re (integrable_inner I σ f f)]
  congr 1; funext k; exact inner_self_eq_norm_sq _

omit [SecondCountableTopology G] in
/-- Uniform bound on `K` controls the `L²(K)` norm on `Pre I σ`. -/
theorem norm_le_of_forall_mem_K {f : Pre I σ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k : ↥I.K, ‖toFun I σ f k‖ ≤ δ) :
    ‖f‖ ≤ δ * Real.sqrt ((Measure.haar : Measure ↥I.K).real Set.univ) := by
  let μ : Measure ↥I.K := Measure.haar
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have hcn : Continuous fun k : ↥I.K => ‖toFun I σ f k‖ ^ 2 :=
    (((continuous_toFun I σ f).comp continuous_subtypeVal).norm).pow 2
  have hint : Integrable (fun k : ↥I.K => ‖toFun I σ f k‖ ^ 2) μ :=
    integrableOn_univ.1 (hcn.continuousOn.integrableOn_compact isCompact_univ)
  have hle : ‖f‖ ^ 2 ≤ δ ^ 2 * μ.real Set.univ := by
    rw [norm_sq_eq]
    calc ∫ k : ↥I.K, ‖toFun I σ f k‖ ^ 2 ∂μ
        ≤ ∫ _ : ↥I.K, δ ^ 2 ∂μ :=
          integral_mono hint (integrable_const _) fun k =>
            pow_le_pow_left₀ (norm_nonneg _) (h k) 2
      _ = δ ^ 2 * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
    _ ≤ Real.sqrt (δ ^ 2 * μ.real Set.univ) := Real.sqrt_le_sqrt hle
    _ = δ * Real.sqrt (μ.real Set.univ) := by
      rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem rightTrans_mem (g : G) {f : G → σ.H} (hf : f ∈ contSpace I σ) :
    (fun x => f (x * g)) ∈ contSpace I σ :=
  ⟨fun p x => by simp only [mul_assoc, hf.1 p (x * g)],
    hf.2.comp (continuous_id.mul continuous_const)⟩

/-- Right translation `R_g f (x) = f (x * g)` on `Pre I σ`. -/
def rightTransLin (g : G) : Pre I σ →ₗ[ℂ] Pre I σ where
  toFun f := mkPre I σ (fun x => toFun I σ f (x * g)) (rightTrans_mem I σ g (toFun_mem I σ f))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem toFun_rightTransLin (g : G) (f : Pre I σ) (x : G) :
    toFun I σ (rightTransLin I σ g f) x = toFun I σ f (x * g) := rfl

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem rightTransLin_one (f : Pre I σ) : rightTransLin I σ 1 f = f := by
  apply Subtype.ext; funext x; exact congrArg (toFun I σ f) (mul_one x)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem rightTransLin_mul (g h : G) (f : Pre I σ) :
    rightTransLin I σ (g * h) f = rightTransLin I σ g (rightTransLin I σ h f) := by
  apply Subtype.ext; funext x; exact congrArg (toFun I σ f) (mul_assoc x g h).symm

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem inner_toFun_mul (f₁ f₂ : Pre I σ) (p : ↥I.P) (x : G) :
    ⟪toFun I σ f₁ ((p : G) * x), toFun I σ f₂ ((p : G) * x)⟫_ℂ =
      (I.delta p : ℂ) * ⟪toFun I σ f₁ x, toFun I σ f₂ x⟫_ℂ := by
  have hu : ⟪σ.ρ p (toFun I σ f₁ x), σ.ρ p (toFun I σ f₂ x)⟫_ℂ =
      ⟪toFun I σ f₁ x, toFun I σ f₂ x⟫_ℂ := σ.isUnitary p _ _
  rw [apply_mul_of_mem I σ (toFun_mem I σ f₁), apply_mul_of_mem I σ (toFun_mem I σ f₂),
    inner_smul_left, inner_smul_right, hu, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (I.delta_pos p).le]

variable [(Measure.haar : Measure G).IsMulRightInvariant]

theorem preInner_rightTrans (g : G) (f₁ f₂ : Pre I σ) :
    preInner I σ (rightTransLin I σ g f₁) (rightTransLin I σ g f₂) = preInner I σ f₁ f₂ :=
  I.integral_K_mul_right (φ := fun x => ⟪toFun I σ f₁ x, toFun I σ f₂ x⟫_ℂ)
    ((continuous_toFun I σ f₁).inner (continuous_toFun I σ f₂))
    (fun p x => inner_toFun_mul I σ f₁ f₂ p x) g

theorem norm_rightTransLin (g : G) (f : Pre I σ) : ‖rightTransLin I σ g f‖ = ‖f‖ := by
  rw [norm_def, norm_def, preInner_rightTrans]

/-- `R_g` as a continuous linear map on `Pre I σ`. -/
def rightTransCLM (g : G) : Pre I σ →L[ℂ] Pre I σ :=
  (rightTransLin I σ g).mkContinuous 1 fun f => by rw [one_mul, norm_rightTransLin]

theorem rightTransCLM_apply (g : G) (f : Pre I σ) :
    rightTransCLM I σ g f = rightTransLin I σ g f := rfl

/-- The Hilbert space of `unitaryInd I σ`. -/
abbrev Hil : Type u := UniformSpace.Completion (Pre I σ)

/-- The action of `g : G` on `Hil I σ`. -/
def rho (g : G) : Hil I σ →L[ℂ] Hil I σ := (rightTransCLM I σ g).completion

theorem rho_coe (g : G) (f : Pre I σ) :
    rho I σ g (f : Hil I σ) = ((rightTransLin I σ g f : Pre I σ) : Hil I σ) := by
  rw [rho, ContinuousLinearMap.completion_apply_coe, rightTransCLM_apply]

omit [SecondCountableTopology G] [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem rho_ext {A B : Hil I σ →L[ℂ] Hil I σ}
    (h : ∀ f : Pre I σ, A (f : Hil I σ) = B (f : Hil I σ)) : A = B := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq A.continuous B.continuous
  | ih f => exact h f

theorem rho_one : rho I σ 1 = 1 :=
  rho_ext I σ fun f => by rw [rho_coe, rightTransLin_one]; rfl

theorem rho_mul (g h : G) : rho I σ (g * h) = rho I σ g * rho I σ h :=
  rho_ext I σ fun f => by
    change rho I σ (g * h) f = rho I σ g (rho I σ h f)
    rw [rho_coe, rho_coe, rho_coe, rightTransLin_mul]

theorem inner_rho (g : G) (x y : Hil I σ) :
    ⟪rho I σ g x, rho I σ g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (((rho I σ g).continuous.comp continuous_fst).inner
      ((rho I σ g).continuous.comp continuous_snd)) (continuous_fst.inner continuous_snd)
  | ih f₁ f₂ =>
    rw [rho_coe, rho_coe, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
      inner_def, inner_def, preInner_rightTrans]

theorem rho_mem_unitary (g : G) : rho I σ g ∈ unitary (Hil I σ →L[ℂ] Hil I σ) := by
  have hstar : star (rho I σ g) * rho I σ g = 1 := by
    ext x
    refine ext_inner_left ℂ fun y => ?_
    change ⟪y, star (rho I σ g) (rho I σ g x)⟫_ℂ = ⟪y, x⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_rho]
  have hinv : rho I σ g * rho I σ g⁻¹ = 1 := by rw [← rho_mul, mul_inv_cancel, rho_one]
  have hs : star (rho I σ g) = rho I σ g⁻¹ := by
    calc star (rho I σ g) = star (rho I σ g) * (rho I σ g * rho I σ g⁻¹) := by rw [hinv, mul_one]
      _ = rho I σ g⁻¹ := by rw [← mul_assoc, hstar, one_mul]
  exact Unitary.mem_iff.2 ⟨hstar, by rw [hs, hinv]⟩

theorem norm_rho_apply (g : G) (v : Hil I σ) : ‖rho I σ g v‖ = ‖v‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_rho]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Uniform continuity on compact left-translates of a point `g₀`. -/
theorem eventually_forall_mem_K_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    {S : Set G} (hS : IsCompact S) {f : G → E} (hf : Continuous f) (g₀ : G) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝 g₀, ∀ k ∈ S, ‖f (k * g) - f (k * g₀)‖ < δ := by
  apply hS.eventually_forall_of_forall_eventually
  intro k _
  have hc : Continuous fun p : G × G => ‖f (p.2 * p.1) - f (p.2 * g₀)‖ :=
    ((hf.comp (continuous_snd.mul continuous_fst)).sub
      (hf.comp (continuous_snd.mul continuous_const))).norm
  exact (hc.continuousAt (x := (g₀, k))).preimage_mem_nhds (by simpa using Iio_mem_nhds hδ)

theorem continuous_rho_coe (f : Pre I σ) : Continuous fun g : G => rho I σ g (f : Hil I σ) := by
  refine continuous_iff_continuousAt.2 fun g₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  set M : ℝ := Real.sqrt ((Measure.haar : Measure ↥I.K).real Set.univ)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  set δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδM : δ * M < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  filter_upwards [eventually_forall_mem_K_norm_sub_lt I.isCompact_K (continuous_toFun I σ f) g₀ hδ]
    with g hg
  rw [dist_eq_norm, rho_coe, rho_coe, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe]
  exact (norm_le_of_forall_mem_K I σ (f := rightTransLin I σ g f - rightTransLin I σ g₀ f) hδ.le
    fun k => (hg k k.property).le).trans_lt hδM

theorem continuous_rho_apply (v : Hil I σ) : Continuous fun g : G => rho I σ g v := by
  let π : ContRepresentation ℂ G (Hil I σ) :=
    .ofMonoidHom { toFun := rho I σ, map_one' := rho_one I σ, map_mul' := rho_mul I σ }
  exact π.continuous_apply_of_dense UniformSpace.Completion.denseRange_coe
    (by rintro _ ⟨f, rfl⟩; exact continuous_rho_coe I σ f) v

end Defs

end UnitaryInd

/-- **Normalized unitary induction** `Ind_P^G(σ)` (Beuzart-Plessis, Astérisque 418, §2.3,
pp. 44–45) for a locally compact Hausdorff second-countable unimodular group `G` with an Iwasawa
decomposition `I : IwasawaDecomp G` (`G = P K`) and a unitary representation `σ` of `I.P`. -/
def unitaryInd {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P) : UnitaryRep G :=
  .ofMonoidHom (UnitaryInd.Hil I σ)
    { toFun := UnitaryInd.rho I σ
      map_one' := UnitaryInd.rho_one I σ
      map_mul' := UnitaryInd.rho_mul I σ }
    (UnitaryInd.rho_mem_unitary I σ) (UnitaryInd.continuous_rho_apply I σ)

open UnitaryInd in
/-- **The central action on an induced representation**: a central element `a ∈ P` which acts on
`σ` by a scalar acts on `Ind_P^G(σ)` by the same scalar. -/
theorem unitaryInd_rho_eq_smul_of_mem_center {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]
    (I : IwasawaDecomp G) (σ : UnitaryRep ↥I.P) {a : G} (ha : a ∈ Subgroup.center G)
    (haP : a ∈ I.P) {z : ℂ} (h : σ.ρ ⟨a, haP⟩ = z • 1) : (unitaryInd I σ).ρ a = z • 1 := by
  refine rho_ext I σ fun f => ?_
  change rho I σ a (f : Hil I σ) = z • (f : Hil I σ)
  rw [rho_coe, ← UniformSpace.Completion.coe_smul]
  congr 1
  refine Subtype.ext (funext fun g => ?_)
  change toFun I σ f (g * a) = z • toFun I σ f g
  rw [toFun_mul_of_mem_center I σ f g ha haP, h]
  rfl

/-! ## 2. Extending pre-Hilbert maps and equivalences -/

namespace UnitaryInd

section Extend

variable {G G₁ G₂ : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(Measure.haar : Measure G).IsMulRightInvariant]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [T2Space G₁]
  [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [(Measure.haar : Measure G₁).IsMulRightInvariant]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂] [T2Space G₂]
  [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
  [(Measure.haar : Measure G₂).IsMulRightInvariant]

/-- Extending a linear isometric equivalence of pre-Hilbert spaces `Pre I σ ≃ₗᵢ[ℂ] Pre J τ`
(possibly over two different groups `G₁`, `G₂`) to the completed Hilbert spaces. -/
def extendPreEquiv {I : IwasawaDecomp G₁} {J : IwasawaDecomp G₂}
    {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P}
    (φ : Pre I σ ≃ₗᵢ[ℂ] Pre J τ) :
    (unitaryInd I σ).H ≃ₗᵢ[ℂ] (unitaryInd J τ).H :=
  φ.toLinearEquiv.extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := Pre I σ)).toLinearMap
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := Pre J τ)).toLinearMap
    UniformSpace.Completion.denseRange_coe UniformSpace.Completion.denseRange_coe
    fun x => (UniformSpace.Completion.norm_coe _).trans
      ((φ.norm_map x).trans (UniformSpace.Completion.norm_coe _).symm)

theorem extendPreEquiv_coe {I : IwasawaDecomp G₁} {J : IwasawaDecomp G₂}
    {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P}
    (φ : Pre I σ ≃ₗᵢ[ℂ] Pre J τ) (u : Pre I σ) :
    extendPreEquiv φ (u : Hil I σ) = (φ u : Hil J τ) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ u

/-- Extending an intertwining linear isometric equivalence `Pre J τ ≃ₗᵢ[ℂ] Pre I σ` along a
continuous homomorphism `e : G₁ →* G₂` yields a unitary equivalence
`(unitaryInd J τ).comap e he ≃ unitaryInd I σ`. -/
theorem equivOfPreComap {I : IwasawaDecomp G₁} {J : IwasawaDecomp G₂}
    {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P} (e : G₁ →* G₂) (he : Continuous e)
    (φ : Pre J τ ≃ₗᵢ[ℂ] Pre I σ)
    (hφ : ∀ g u, φ (rightTransLin J τ (e g) u) = rightTransLin I σ g (φ u)) :
    ((unitaryInd J τ).comap e he).IsEquivalent (unitaryInd I σ) := by
  refine ⟨extendPreEquiv φ, fun g v => ?_⟩
  change extendPreEquiv φ (rho J τ (e g) v) = rho I σ g (extendPreEquiv φ v)
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((extendPreEquiv φ).continuous.comp (rho J τ (e g)).continuous)
      ((rho I σ g).continuous.comp (extendPreEquiv φ).continuous)
  | ih u => rw [rho_coe, extendPreEquiv_coe, extendPreEquiv_coe, rho_coe, hφ]

/-- One-group specialization of `equivOfPreComap`: an intertwining linear isometric equivalence on
pre-Hilbert spaces gives a unitary equivalence of induced representations. -/
theorem equivOfPre {I J : IwasawaDecomp G} {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P}
    (φ : Pre I σ ≃ₗᵢ[ℂ] Pre J τ)
    (hφ : ∀ g u, φ (rightTransLin I σ g u) = rightTransLin J τ g (φ u)) :
    (unitaryInd I σ).IsEquivalent (unitaryInd J τ) :=
  equivOfPreComap (MonoidHom.id G) continuous_id φ hφ

/-- Extending a linear isometry `φ : Pre I σ →ₗᵢ[ℂ] Pre J τ` to the completed Hilbert spaces via
Mathlib's `LinearIsometry.fromCompletion` composed with the completion embedding
(`LinearIsometry.completion` requires `[NormedAddCommGroup]` on the codomain, whereas `Pre J τ`
carries a `SeminormedAddCommGroup`). -/
abbrev extendPreIsom {I : IwasawaDecomp G₁} {J : IwasawaDecomp G₂}
    {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P}
    (φ : Pre I σ →ₗᵢ[ℂ] Pre J τ) : Hil I σ →ₗᵢ[ℂ] Hil J τ :=
  ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := Pre J τ)).comp φ).fromCompletion

omit [SecondCountableTopology G₁] [(Measure.haar : Measure G₁).IsMulRightInvariant]
  [SecondCountableTopology G₂] [(Measure.haar : Measure G₂).IsMulRightInvariant] in
theorem extendPreIsom_coe {I : IwasawaDecomp G₁} {J : IwasawaDecomp G₂}
    {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P}
    (φ : Pre I σ →ₗᵢ[ℂ] Pre J τ) (u : Pre I σ) :
    extendPreIsom φ (u : Hil I σ) = (φ u : Hil J τ) :=
  LinearIsometry.fromCompletion_apply_coe _ u

/-- Extending an intertwining linear isometry `φ : Pre I σ →ₗᵢ[ℂ] Pre J τ` via `extendPreIsom`
preserves the `G`-action. -/
theorem extendPreIsom_intertwines {I J : IwasawaDecomp G} {σ : UnitaryRep ↥I.P}
    {τ : UnitaryRep ↥J.P} (φ : Pre I σ →ₗᵢ[ℂ] Pre J τ)
    (hφ : ∀ g u, φ (rightTransLin I σ g u) = rightTransLin J τ g (φ u))
    (g : G) (v : Hil I σ) :
    extendPreIsom φ (rho I σ g v) = rho J τ g (extendPreIsom φ v) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((extendPreIsom φ).continuous.comp (rho I σ g).continuous)
      ((rho J τ g).continuous.comp (extendPreIsom φ).continuous)
  | ih u => rw [rho_coe, extendPreIsom_coe, extendPreIsom_coe, rho_coe, hφ]

end Extend

/-! ## 3. Functoriality and independence of `K` -/

section Functoriality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]

/-- Pushforward on `Pre I` along an isometric intertwiner `T : σ → τ`. -/
private def mapPre (I : IwasawaDecomp G) {σ τ : UnitaryRep ↥I.P}
    (T : σ.H →ₗᵢ[ℂ] τ.H) (hT : ∀ p v, T (σ.ρ p v) = τ.ρ p (T v)) :
    Pre I σ →ₗᵢ[ℂ] Pre I τ where
  toFun f := mkPre I τ (fun g => T (toFun I σ f g))
    ⟨fun p g => by
      dsimp only
      rw [apply_mul_of_mem I σ (toFun_mem I σ f), map_smul, hT],
     T.continuous.comp (continuous_toFun I σ f)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add T _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul T _ _)
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq, norm_sq_eq]
    congr 1; funext k; exact congrArg (· ^ 2) (T.norm_map _)

/-- **Functoriality on isometric intertwiners**: an isometric intertwiner `T : σ.H →ₗᵢ[ℂ] τ.H`
lifts to a linear isometry `(unitaryInd I σ).H →ₗᵢ[ℂ] (unitaryInd I τ).H`. -/
def mapIsometry (I : IwasawaDecomp G) {σ τ : UnitaryRep ↥I.P}
    (T : σ.H →ₗᵢ[ℂ] τ.H) (hT : ∀ p v, T (σ.ρ p v) = τ.ρ p (T v)) :
    (unitaryInd I σ).H →ₗᵢ[ℂ] (unitaryInd I τ).H :=
  extendPreIsom (mapPre I T hT)

theorem mapIsometry_intertwines (I : IwasawaDecomp G) {σ τ : UnitaryRep ↥I.P}
    (T : σ.H →ₗᵢ[ℂ] τ.H) (hT : ∀ p v, T (σ.ρ p v) = τ.ρ p (T v))
    (g : G) (v : (unitaryInd I σ).H) :
    mapIsometry I T hT ((unitaryInd I σ).ρ g v) =
      (unitaryInd I τ).ρ g (mapIsometry I T hT v) :=
  extendPreIsom_intertwines (mapPre I T hT) (fun _ _ => rfl) g v

/-- **Functoriality on unitary equivalences**: unitarily equivalent inducing representations give
unitarily equivalent induced representations. -/
theorem _root_.GSpinGGP.unitaryInd_isEquivalent_of_isEquivalent (I : IwasawaDecomp G)
    {σ τ : UnitaryRep ↥I.P} (h : σ.IsEquivalent τ) :
    (unitaryInd I σ).IsEquivalent (unitaryInd I τ) := by
  obtain ⟨e, he⟩ := h
  have he_symm : ∀ p v, e.symm (τ.ρ p v) = σ.ρ p (e.symm v) := fun p v => e.injective <| by
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let fwd := mapPre I e.toLinearIsometry he
  let bwd := mapPre I e.symm.toLinearIsometry he_symm
  let φ : Pre I σ ≃ₗᵢ[ℂ] Pre I τ :=
    { toLinearEquiv :=
        { toFun := fwd
          invFun := bwd
          left_inv := fun f => Subtype.ext (funext fun g => e.symm_apply_apply _)
          right_inv := fun f => Subtype.ext (funext fun g => e.apply_symm_apply _)
          map_add' := map_add fwd
          map_smul' := map_smul fwd }
      norm_map' := fwd.norm_map }
  exact equivOfPre φ fun _ _ => rfl

/-- Replace the compact subgroup `I.K` in an Iwasawa decomposition while keeping `I.P`
definitionally unchanged. -/
abbrev _root_.GSpinGGP.IwasawaDecomp.withK (I : IwasawaDecomp G) (K₀ : Subgroup G)
    (hK₀ : IsCompact (K₀ : Set G)) (hPK : ∀ g : G, ∃ p ∈ I.P, ∃ k ∈ K₀, g = p * k) :
    IwasawaDecomp G :=
  { I with K := K₀, isCompact_K := hK₀, mul_eq := hPK }

/-- The positive scalar `√c` relating the `L²(I.K)` and `L²(J.K)` norms when `I.P = J.P`
(depends only on `I`, `J`, `hP`, not on the inducing representation `σ`). -/
def changeKRatio (I J : IwasawaDecomp G) (hP : I.P = J.P) : ℝ :=
  Real.sqrt (I.exists_integral_K_eq_mul J hP).choose

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
theorem changeKRatio_pos (I J : IwasawaDecomp G) (hP : I.P = J.P) :
    0 < changeKRatio I J hP :=
  Real.sqrt_pos.2 (I.exists_integral_K_eq_mul J hP).choose_spec.1

/-- `f ↦ (changeKRatio I (I.withK K₀ …) rfl) • f` as a linear isometric equivalence
`Pre I σ ≃ₗᵢ[ℂ] Pre (I.withK K₀ hK₀ hPK) σ`. -/
def changeKPre (I : IwasawaDecomp G) (K₀ : Subgroup G) (hK₀ : IsCompact (K₀ : Set G))
    (hPK : ∀ g : G, ∃ p ∈ I.P, ∃ k ∈ K₀, g = p * k) (σ : UnitaryRep ↥I.P) :
    Pre I σ ≃ₗᵢ[ℂ] Pre (I.withK K₀ hK₀ hPK) σ := by
  let J := I.withK K₀ hK₀ hPK
  set c := (I.exists_integral_K_eq_mul J rfl).choose
  have hc : 0 < c := (I.exists_integral_K_eq_mul J rfl).choose_spec.1
  have hK := (I.exists_integral_K_eq_mul J rfl).choose_spec.2
  let s : ℝ := changeKRatio I J rfl
  have hs : 0 < s := changeKRatio_pos I J rfl
  have hss : s ^ 2 = c := Real.sq_sqrt hc.le
  exact
    { toLinearEquiv :=
        (LinearEquiv.smulOfNeZero ℂ ↥(contSpace I σ) (s : ℂ) (Complex.ofReal_ne_zero.2 hs.ne') :
          ↥(contSpace I σ) ≃ₗ[ℂ] ↥(contSpace J σ))
      norm_map' := fun f => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        have h1 := hK (fun x => ((‖toFun I σ f x‖ ^ 2 : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp ((continuous_toFun I σ f).norm.pow 2)) fun p x => by
            have := inner_toFun_mul I σ f f p x
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
            rw [Complex.ofReal_pow, Complex.ofReal_pow]
            exact this
        rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_mul] at h1
        rw [norm_sq_eq, norm_sq_eq, Complex.ofReal_injective h1, ← integral_const_mul]
        congr 1; funext k
        change ‖(s : ℂ) • toFun I σ f k‖ ^ 2 = c * ‖toFun I σ f k‖ ^ 2
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow, hss] }

/-- **Change of compact subgroup `K` as an explicit unitary equivalence**: scaling by
`changeKRatio` extends to a linear isometric equivalence between the completions for `I.K` and
`K₀` (`changeKEquiv_rho` for `G`-equivariance). -/
def changeKEquiv (I : IwasawaDecomp G) (K₀ : Subgroup G) (hK₀ : IsCompact (K₀ : Set G))
    (hPK : ∀ g : G, ∃ p ∈ I.P, ∃ k ∈ K₀, g = p * k) (σ : UnitaryRep ↥I.P) :
    (unitaryInd I σ).H ≃ₗᵢ[ℂ] (unitaryInd (I.withK K₀ hK₀ hPK) σ).H :=
  extendPreEquiv (changeKPre I K₀ hK₀ hPK σ)

theorem changeKEquiv_coe (I : IwasawaDecomp G) (K₀ : Subgroup G) (hK₀ : IsCompact (K₀ : Set G))
    (hPK : ∀ g : G, ∃ p ∈ I.P, ∃ k ∈ K₀, g = p * k) (σ : UnitaryRep ↥I.P) (f : Pre I σ) :
    changeKEquiv I K₀ hK₀ hPK σ (f : Hil I σ) =
      (changeKPre I K₀ hK₀ hPK σ f : Hil (I.withK K₀ hK₀ hPK) σ) :=
  extendPreEquiv_coe (changeKPre I K₀ hK₀ hPK σ) f

theorem changeKEquiv_rho (I : IwasawaDecomp G) (K₀ : Subgroup G) (hK₀ : IsCompact (K₀ : Set G))
    (hPK : ∀ g : G, ∃ p ∈ I.P, ∃ k ∈ K₀, g = p * k) (σ : UnitaryRep ↥I.P)
    (g : G) (v : (unitaryInd I σ).H) :
    changeKEquiv I K₀ hK₀ hPK σ ((unitaryInd I σ).ρ g v) =
      (unitaryInd (I.withK K₀ hK₀ hPK) σ).ρ g (changeKEquiv I K₀ hK₀ hPK σ v) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((changeKEquiv I K₀ hK₀ hPK σ).continuous.comp ((unitaryInd I σ).ρ g).continuous)
      (((unitaryInd (I.withK K₀ hK₀ hPK) σ).ρ g).continuous.comp
        (changeKEquiv I K₀ hK₀ hPK σ).continuous)
  | ih f =>
    change changeKEquiv I K₀ hK₀ hPK σ (rho I σ g (f : Hil I σ)) =
      rho (I.withK K₀ hK₀ hPK) σ g (changeKEquiv I K₀ hK₀ hPK σ (f : Hil I σ))
    rw [rho_coe, changeKEquiv_coe, changeKEquiv_coe, rho_coe]; rfl

/-- **Independence of the compact subgroup `K`**: two Iwasawa decompositions `G = P K = P K'` with
the same closed subgroup `P` produce unitarily equivalent induced representations. -/
theorem _root_.GSpinGGP.unitaryInd_isEquivalent_of_P_eq {I J : IwasawaDecomp G} (hP : I.P = J.P)
    (σ : UnitaryRep ↥I.P) :
    (unitaryInd I σ).IsEquivalent (unitaryInd J (σ.comap (subgroupEquivOfEqCME hP.symm).toMonoidHom
      (subgroupEquivOfEqCME hP.symm).continuous)) := by
  rcases I with ⟨P, K₁, hPc, hK₁, hmul₁⟩
  rcases J with ⟨P', K₂, hP'c, hK₂, hmul₂⟩
  dsimp only at hP
  subst hP
  let I : IwasawaDecomp G := ⟨P, K₁, hPc, hK₁, hmul₁⟩
  have h1 : (unitaryInd I σ).IsEquivalent (unitaryInd (I.withK K₂ hK₂ hmul₂) σ) :=
    ⟨changeKEquiv I K₂ hK₂ hmul₂ σ, changeKEquiv_rho I K₂ hK₂ hmul₂ σ⟩
  exact h1.trans (unitaryInd_isEquivalent_of_isEquivalent (I.withK K₂ hK₂ hmul₂)
    ⟨LinearIsometryEquiv.refl ℂ σ.H, fun _ _ => rfl⟩)

end Functoriality

end UnitaryInd

/-! ## 4. Transport along topological group isomorphisms and inner conjugation -/

section Transport

variable {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [LocallyCompactSpace G'] [T2Space G'] [SecondCountableTopology G']
  [MeasurableSpace G'] [BorelSpace G'] [(Measure.haar : Measure G').IsMulRightInvariant]

/-- Pushforward of an Iwasawa decomposition along a topological group isomorphism `e : G ≃ₜ* G'`. -/
def IwasawaDecomp.map (I : IwasawaDecomp G) (e : G ≃ₜ* G') : IwasawaDecomp G' where
  P := I.P.map e.toMulEquiv.toMonoidHom
  K := I.K.map e.toMulEquiv.toMonoidHom
  isClosed_P := by
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isClosedMap _ I.isClosed_P
  isCompact_K := by
    rw [Subgroup.coe_map]
    exact I.isCompact_K.image e.continuous
  mul_eq g' := by
    obtain ⟨p, hp, k, hk, h⟩ := I.mul_eq (e.symm g')
    refine ⟨e p, ⟨p, hp, rfl⟩, e k, ⟨k, hk, rfl⟩, ?_⟩
    rw [← map_mul, ← h, e.apply_symm_apply]

/-- **Transport of `unitaryInd` along a topological group isomorphism** `e : G ≃ₜ* G'`. -/
theorem unitaryInd_comapCME (I : IwasawaDecomp G) (e : G ≃ₜ* G')
    (σ' : UnitaryRep ↥(I.map e).P) :
    ((unitaryInd (I.map e) σ').comap e.toMonoidHom e.continuous).IsEquivalent
      (unitaryInd I (σ'.comap (e.subgroupMap I.P).toMonoidHom
        (e.subgroupMap I.P).continuous)) := by
  let eP : ↥I.P ≃ₜ* ↥(I.map e).P := e.subgroupMap I.P
  let σ : UnitaryRep ↥I.P := σ'.comap eP.toMonoidHom eP.continuous
  have hδ : ∀ p : ↥I.P, I.delta p = (I.map e).delta (eP p) := fun p =>
    congrArg NNReal.toReal (eP.modularCharacter_apply p).symm
  set mK : ℝ := ((Measure.haar : Measure ↥I.K) Set.univ).toReal
  set mK' : ℝ := ((Measure.haar : Measure ↥(I.map e).K) Set.univ).toReal
  have hmK : 0 < mK := I.haar_K_toReal_pos
  have hmK' : 0 < mK' := (I.map e).haar_K_toReal_pos
  let s : ℝ := Real.sqrt (mK' / mK)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hmK' hmK)
  have hss : s ^ 2 = mK' / mK := Real.sq_sqrt (div_nonneg hmK'.le hmK.le)
  have hfwd : ∀ f : UnitaryInd.Pre (I.map e) σ',
      (fun g => (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e g)) ∈ UnitaryInd.contSpace I σ :=
    fun f => ⟨fun p g => by
      change (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e ((p : G) * g)) = _
      rw [map_mul, show e p = ((eP p : ↥(I.map e).P) : G') from rfl,
        UnitaryInd.apply_mul_of_mem (I.map e) σ' (UnitaryInd.toFun_mem _ _ f), ← hδ p,
        map_smul, smul_comm (s : ℂ)]; rfl,
     continuous_const.smul ((UnitaryInd.continuous_toFun (I.map e) σ' f).comp e.continuous)⟩
  have hbwd : ∀ f : UnitaryInd.Pre I σ,
      (fun g' => (s⁻¹ : ℂ) • UnitaryInd.toFun I σ f (e.symm g')) ∈
        UnitaryInd.contSpace (I.map e) σ' := fun f => ⟨fun p' g' => by
      change (s⁻¹ : ℂ) • UnitaryInd.toFun I σ f (e.symm ((p' : G') * g')) = _
      rw [map_mul, show e.symm p' = ((eP.symm p' : ↥I.P) : G) from rfl,
        UnitaryInd.apply_mul_of_mem I σ (UnitaryInd.toFun_mem I σ f), hδ, eP.apply_symm_apply]
      change (s⁻¹ : ℂ) • _ • σ'.ρ (eP (eP.symm p')) _ = _
      rw [eP.apply_symm_apply, map_smul, smul_comm (s⁻¹ : ℂ)],
     continuous_const.smul ((UnitaryInd.continuous_toFun I σ f).comp e.symm.continuous)⟩
  let φ : UnitaryInd.Pre (I.map e) σ' ≃ₗᵢ[ℂ] UnitaryInd.Pre I σ :=
    { toFun := fun f => UnitaryInd.mkPre I σ
        (fun g => (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e g)) (hfwd f)
      invFun := fun f => UnitaryInd.mkPre (I.map e) σ'
        (fun g' => (s⁻¹ : ℂ) • UnitaryInd.toFun I σ f (e.symm g')) (hbwd f)
      left_inv := fun f => Subtype.ext (funext fun g' => by
        change (s⁻¹ : ℂ) • (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e (e.symm g')) =
          UnitaryInd.toFun (I.map e) σ' f g'
        rw [e.apply_symm_apply, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne'),
          one_smul])
      right_inv := fun f => Subtype.ext (funext fun g => by
        change (s : ℂ) • (s⁻¹ : ℂ) • UnitaryInd.toFun I σ f (e.symm (e g)) =
          UnitaryInd.toFun I σ f g
        rw [e.symm_apply_apply, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne'),
          one_smul])
      map_add' := fun _ _ => Subtype.ext (funext fun _ => smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => smul_comm _ _ _)
      norm_map' := fun f => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        have havg := I.average_K_comp (I.map e) e.toMonoidHom e.continuous rfl
          ((UnitaryInd.continuous_toFun (I.map e) σ' f).norm.pow 2)
        rw [UnitaryInd.norm_sq_eq, UnitaryInd.norm_sq_eq]
        have hscale : ∫ k : ↥I.K, ‖(s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e k)‖ ^ 2
              ∂Measure.haar =
            s ^ 2 * ∫ k : ↥I.K, ‖UnitaryInd.toFun (I.map e) σ' f (e k)‖ ^ 2 ∂Measure.haar := by
          rw [← integral_const_mul]; congr 1; funext k
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow]
        change ∫ k : ↥I.K, ‖(s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e k)‖ ^ 2
          ∂Measure.haar = _
        rw [hscale, hss, div_eq_mul_inv, mul_assoc]
        have havg' : mK⁻¹ * ∫ k : ↥I.K, ‖UnitaryInd.toFun (I.map e) σ' f (e k)‖ ^ 2
              ∂Measure.haar =
            mK'⁻¹ * ∫ k : ↥(I.map e).K, ‖UnitaryInd.toFun (I.map e) σ' f k‖ ^ 2
              ∂Measure.haar := havg.symm
        rw [havg', ← mul_assoc, mul_inv_cancel₀ hmK'.ne', one_mul] }
  exact UnitaryInd.equivOfPreComap e.toMonoidHom e.continuous φ fun g u =>
    Subtype.ext (funext fun x => by
      change (s : ℂ) • UnitaryInd.toFun (I.map e) σ' u (e x * e g) =
        (s : ℂ) • UnitaryInd.toFun (I.map e) σ' u (e (x * g))
      rw [map_mul])

/-- **Conjugation invariance of `unitaryInd`**: conjugating the parabolic `I.P` by `g : G` (with
any compact `I'.K` giving `G = (g P g⁻¹) K'`) and transporting `σ` preserves `unitaryInd` up to
unitary equivalence. -/
theorem unitaryInd_conj (I I' : IwasawaDecomp G) (g : G)
    (hP : I'.P = I.P.map (MulAut.conj g).toMonoidHom) (σ' : UnitaryRep ↥I'.P) :
    let eP : ↥I.P ≃ₜ* ↥I'.P :=
      ((TauCeti.ContinuousAut.conj g).subgroupMap I.P).trans (subgroupEquivOfEqCME hP.symm)
    (unitaryInd I (σ'.comap eP.toMonoidHom eP.continuous)).IsEquivalent (unitaryInd I' σ') := by
  intro eP
  let cg := TauCeti.ContinuousAut.conj g
  let I₁ := I.map cg
  have hP₁ : I₁.P = I'.P := hP.symm
  let e1 : ↥I₁.P ≃ₜ* ↥I'.P := subgroupEquivOfEqCME hP₁
  let σ₁ : UnitaryRep ↥I₁.P := σ'.comap e1.toMonoidHom e1.continuous
  have h1 : (unitaryInd I (σ'.comap eP.toMonoidHom eP.continuous)).IsEquivalent
      ((unitaryInd I₁ σ₁).comap cg.toMonoidHom cg.continuous) :=
    (unitaryInd_comapCME I cg σ₁).symm
  have h2 : ((unitaryInd I₁ σ₁).comap cg.toMonoidHom cg.continuous).IsEquivalent
      (unitaryInd I₁ σ₁) :=
    ((unitaryInd I₁ σ₁).isEquivalent_comap_conj g).symm
  have h3 : (unitaryInd I₁ σ₁).IsEquivalent (unitaryInd I' σ') :=
    (unitaryInd_isEquivalent_of_P_eq (I := I₁) (J := I') hP₁ σ₁).trans
      (unitaryInd_isEquivalent_of_isEquivalent I'
        ⟨LinearIsometryEquiv.refl ℂ σ'.H, fun p v => by
          change σ'.ρ (e1 (⟨(p : G), hP₁.symm ▸ p.property⟩ : ↥I₁.P)) v = σ'.ρ p v
          congr 2⟩)
  exact h1.trans (h2.trans h3)

end Transport

end GSpinGGP
