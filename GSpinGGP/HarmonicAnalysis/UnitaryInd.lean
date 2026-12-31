/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IrreducibleSubrep
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Normalized unitary induction, functoriality, conjugation, and induction in stages

Let `G` be a locally compact, Hausdorff, second-countable, unimodular topological group with an
Iwasawa decomposition `I : IwasawaDecomp G` (`G = P K`, `P` closed, `K` compact; no openness of
`K` is assumed, so this covers non-archimedean, real, and complex groups alike).  Given a unitary
representation `σ : UnitaryRep ↥I.P`, the normalized unitary induction `unitaryInd I σ` is the
Hilbert-space completion of the space `UnitaryInd.contSpace I σ` of continuous functions
`f : G → σ.H` satisfying

  `f (p * g) = δ_P(p)^{1/2} • σ.ρ p (f g)`

with inner product `⟨f₁, f₂⟩ = ∫_K ⟨f₁(k), f₂(k)⟩ dk` and `G` acting by right translation
(Beuzart-Plessis, Astérisque 418, §2.3, pp. 44–45; Bernstein–Zelevinsky 1977, §2).

## Main definitions and results

* `unitaryInd`: normalized unitary induction `IwasawaDecomp G → UnitaryRep ↥I.P → UnitaryRep G`.
* `UnitaryRep.exists_directSummand_of_isometry`: an isometric intertwiner embeds a unitary
  representation as an orthogonal direct summand (closed invariant range `W`, invariant complement
  `Wᗮ`, and intertwining left-inverse `T†`).
* `unitaryInd_map_isometry`, `unitaryInd_isEquivalent_of_isEquivalent`: functoriality on isometric
  intertwiners and unitary equivalences.
* `unitaryInd_isEquivalent_of_P_eq`: independence of the compact subgroup `K` (from
  `IwasawaDecomp.exists_integral_K_eq_mul`).
* `IwasawaDecomp.map`, `unitaryInd_comapCME`, `UnitaryRep.isEquivalent_comap_conj`,
  `unitaryInd_conj`: transport along topological group isomorphisms and invariance under inner
  conjugation.
* `IwasawaDecomp.delta_eq_mul_of_isOpenQuotientMap`: for `U ≤ P ≤ Q` with `U ◁ Q` closed and an
  open quotient homomorphism `π : Q → M` onto a unimodular group `M` with kernel `U`,
  `δ_P(p) = δ_{P/U}(π p) · δ_Q(p)`.
* `unitaryInd_stages`, `unitaryInd_stages_of_iwasawaDecomp`: **induction in stages**, a unitary
  equivalence between induction from `P` to `G` and induction from `Q` to `G` of induction from
  `P/U` to `M = Q/U` (for any compact subgroups giving Iwasawa decompositions).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped InnerProductSpace NNReal ENNReal Pointwise

namespace GSpinGGP

universe u

/-! ## 1. Direct summands and inner conjugation for unitary representations -/

namespace UnitaryRep

/-- **Orthogonal direct summand from an isometric intertwiner**: if `T : ρ.H →ₗᵢ[ℂ] π.H`
intertwines two unitary representations, then `W = range T` is a closed `π`-invariant subspace
complemented by its closed `π`-invariant orthogonal complement `Wᗮ`, `ρ` is unitarily equivalent
to `π|_W`, and `T†` is an intertwining left-inverse of `T`. -/
theorem exists_directSummand_of_isometry {G : Type u} [Group G] [TopologicalSpace G]
    {ρ π : UnitaryRep G} (T : ρ.H →ₗᵢ[ℂ] π.H) (hT : ∀ g v, T (ρ.ρ g v) = π.ρ g (T v)) :
    ∃ (W : Submodule ℂ π.H) (hWc : IsClosed (W : Set π.H))
      (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W),
      ρ.IsEquivalent (π.subrep W hWc hWi) ∧
      IsCompl W Wᗮ ∧
      (∀ g, ∀ v ∈ Wᗮ, π.ρ g v ∈ Wᗮ) ∧
      ∃ S : π.H →L[ℂ] ρ.H, (∀ v, S (T v) = v) ∧ (∀ g v, S (π.ρ g v) = ρ.ρ g (S v)) := by
  let W : Submodule ℂ π.H := T.toLinearMap.range
  have hWc : IsClosed (W : Set π.H) := T.isometry.isClosedEmbedding.isClosed_range
  have hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨ρ.ρ g x, hT g x⟩
  have : CompleteSpace ↥W := hWc.completeSpace_coe
  let T' : ρ.H →ₗᵢ[ℂ] (π.subrep W hWc hWi).H :=
    { toLinearMap := T.toLinearMap.codRestrict W fun x => ⟨x, rfl⟩
      norm_map' := T.norm_map }
  let e : ρ.H ≃ₗᵢ[ℂ] (π.subrep W hWc hWi).H :=
    LinearIsometryEquiv.ofSurjective T' fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have he : ∀ g v, e (ρ.ρ g v) = (π.subrep W hWc hWi).ρ g (e v) := fun g v =>
    Subtype.ext (hT g v)
  let S : π.H →L[ℂ] ρ.H := T.toContinuousLinearMap.adjoint
  have hST : ∀ v : ρ.H, S (T v) = v := fun v =>
    ext_inner_left ℂ fun u => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact T.inner_map_map u v
  have hS : ∀ g (v : π.H), S (π.ρ g v) = ρ.ρ g (S v) := fun g v =>
    ext_inner_left ℂ fun u => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪T u, π.ρ g v⟫_ℂ = ⟪u, ρ.ρ g (S v)⟫_ℂ
      have h1 : ⟪T u, π.ρ g v⟫_ℂ = ⟪π.ρ g⁻¹ (T u), v⟫_ℂ := π.isUnitary.inner_map_right g (T u) v
      have h2 : ⟪u, ρ.ρ g (S v)⟫_ℂ = ⟪ρ.ρ g⁻¹ u, S v⟫_ℂ := ρ.isUnitary.inner_map_right g u (S v)
      rw [h1, h2, ← hT g⁻¹ u]
      exact (ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap (ρ.ρ g⁻¹ u) v).symm
  exact ⟨W, hWc, hWi, ⟨e, he⟩, W.isCompl_orthogonal,
    fun g _ hv => π.isUnitary.apply_mem_orthogonal hWi g hv, S, hST, hS⟩

/-- Pulling back a unitary representation along inner conjugation `x ↦ g * x * g⁻¹` gives a
unitarily equivalent representation (via `π.ρ g`). -/
theorem isEquivalent_comap_conj {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (π : UnitaryRep G) (g : G) :
    π.IsEquivalent (π.comap (TauCeti.ContinuousAut.conj g).toMonoidHom
      (TauCeti.ContinuousAut.conj g).continuous) := by
  let U : π.H ≃ₗᵢ[ℂ] π.H :=
    { toLinearEquiv :=
        { toFun := π.ρ g
          invFun := π.ρ g⁻¹
          left_inv := fun v => by
            change (π.ρ g⁻¹ * π.ρ g) v = v
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
          right_inv := fun v => by
            change (π.ρ g * π.ρ g⁻¹) v = v
            rw [← map_mul, mul_inv_cancel, map_one]; rfl
          map_add' := map_add (π.ρ g)
          map_smul' := map_smul (π.ρ g) }
      norm_map' := π.isUnitary.norm_map g }
  refine ⟨U, fun x v => ?_⟩
  change (π.ρ g * π.ρ x) v = (π.ρ (g * x * g⁻¹) * π.ρ g) v
  rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

end UnitaryRep

/-- Topological group isomorphism between equal subgroups `H₁ = H₂`. -/
def subgroupEquivOfEqCME {G : Type*} [Group G] [TopologicalSpace G]
    {H₁ H₂ : Subgroup G} (h : H₁ = H₂) : ↥H₁ ≃ₜ* ↥H₂ where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun x := ⟨x.val, h.symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-! ## 2. General normalized unitary induction `unitaryInd I σ` -/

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
theorem toFun_rightTransLin (g : G) (f : Pre I σ) (x : G) :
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
private theorem eventually_forall_mem_K_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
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
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    refine isClosed_of_closure_subset fun v hv => ?_
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv ε hε
    refine ⟨fun g => rho I σ g w, hw, fun g => hεu ?_⟩
    rw [dist_eq_norm, ← map_sub, norm_rho_apply, ← dist_eq_norm]
    exact hvw
  | ih f => exact continuous_rho_coe I σ f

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

/-! ## 3. Functoriality and independence of `K` -/

section Functoriality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [(Measure.haar : Measure G).IsMulRightInvariant]

/-- Extending a linear isometry between pre-Hilbert spaces `Pre I σ → Pre J τ` to a linear
isometry of the completed `unitaryInd` Hilbert spaces (possibly over two different groups `G₁`,
`G₂`). -/
private def extendPreIsometry {G₁ G₂ : Type u}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [T2Space G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [(Measure.haar : Measure G₁).IsMulRightInvariant]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [T2Space G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    [(Measure.haar : Measure G₂).IsMulRightInvariant]
    {I : IwasawaDecomp G₁} {J : IwasawaDecomp G₂}
    {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P}
    (φ : UnitaryInd.Pre I σ →ₗᵢ[ℂ] UnitaryInd.Pre J τ) :
    (unitaryInd I σ).H →ₗᵢ[ℂ] (unitaryInd J τ).H where
  toLinearMap := φ.toContinuousLinearMap.completion.toLinearMap
  norm_map' x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq φ.toContinuousLinearMap.completion.continuous.norm continuous_norm)
      fun u => ?_
    change ‖φ.toContinuousLinearMap.completion (u : UnitaryInd.Hil I σ)‖ =
      ‖(u : UnitaryInd.Hil I σ)‖
    rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact φ.norm_map u

private theorem extendPreIsometry_coe {G₁ G₂ : Type u}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [T2Space G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [(Measure.haar : Measure G₁).IsMulRightInvariant]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [T2Space G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    [(Measure.haar : Measure G₂).IsMulRightInvariant]
    {I : IwasawaDecomp G₁} {J : IwasawaDecomp G₂}
    {σ : UnitaryRep ↥I.P} {τ : UnitaryRep ↥J.P}
    (φ : UnitaryInd.Pre I σ →ₗᵢ[ℂ] UnitaryInd.Pre J τ)
    (u : UnitaryInd.Pre I σ) :
    extendPreIsometry φ (u : UnitaryInd.Hil I σ) = (φ u : UnitaryInd.Hil J τ) :=
  ContinuousLinearMap.completion_apply_coe φ.toContinuousLinearMap u

private theorem extendPreIsometry_intertwines {I J : IwasawaDecomp G} {σ : UnitaryRep ↥I.P}
    {τ : UnitaryRep ↥J.P} (φ : UnitaryInd.Pre I σ →ₗᵢ[ℂ] UnitaryInd.Pre J τ)
    (hφ : ∀ g u, φ (UnitaryInd.rightTransLin I σ g u) = UnitaryInd.rightTransLin J τ g (φ u))
    (g : G) (v : (unitaryInd I σ).H) :
    extendPreIsometry φ ((unitaryInd I σ).ρ g v) =
      (unitaryInd J τ).ρ g (extendPreIsometry φ v) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((extendPreIsometry φ).continuous.comp ((unitaryInd I σ).ρ g).continuous)
      (((unitaryInd J τ).ρ g).continuous.comp (extendPreIsometry φ).continuous)
  | ih u =>
    change extendPreIsometry φ (UnitaryInd.rho I σ g (u : UnitaryInd.Hil I σ)) =
      UnitaryInd.rho J τ g (extendPreIsometry φ (u : UnitaryInd.Hil I σ))
    rw [UnitaryInd.rho_coe, extendPreIsometry_coe, extendPreIsometry_coe,
      UnitaryInd.rho_coe, hφ]

/-- **Functoriality on isometric intertwiners**: an isometric intertwiner `T : σ.H →ₗᵢ[ℂ] τ.H`
lifts to an isometric intertwiner `(unitaryInd I σ).H →ₗᵢ[ℂ] (unitaryInd I τ).H`. -/
def unitaryInd_map_isometry (I : IwasawaDecomp G) {σ τ : UnitaryRep ↥I.P}
    (T : σ.H →ₗᵢ[ℂ] τ.H) (hT : ∀ p v, T (σ.ρ p v) = τ.ρ p (T v)) :
    { S : (unitaryInd I σ).H →ₗᵢ[ℂ] (unitaryInd I τ).H //
      ∀ g v, S ((unitaryInd I σ).ρ g v) = (unitaryInd I τ).ρ g (S v) } := by
  have hmem : ∀ f : UnitaryInd.Pre I σ,
      (fun g => T (UnitaryInd.toFun I σ f g)) ∈ UnitaryInd.contSpace I τ := fun f =>
    ⟨fun p g => by
      dsimp only
      rw [UnitaryInd.apply_mul_of_mem I σ (UnitaryInd.toFun_mem I σ f), map_smul, hT],
     T.continuous.comp (UnitaryInd.continuous_toFun I σ f)⟩
  let φ : UnitaryInd.Pre I σ →ₗᵢ[ℂ] UnitaryInd.Pre I τ :=
    { toFun := fun f => UnitaryInd.mkPre I τ (fun g => T (UnitaryInd.toFun I σ f g)) (hmem f)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add T _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul T _ _)
      norm_map' := fun f => by
        have hsq : ‖UnitaryInd.mkPre I τ (fun g => T (UnitaryInd.toFun I σ f g)) (hmem f)‖ ^ 2 =
            ‖f‖ ^ 2 := by
          rw [UnitaryInd.norm_sq_eq, UnitaryInd.norm_sq_eq]
          congr 1; funext k; exact congrArg (· ^ 2) (T.norm_map _)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
  exact ⟨extendPreIsometry φ, extendPreIsometry_intertwines φ fun _ _ => rfl⟩

/-- **Functoriality on unitary equivalences**: unitarily equivalent inducing representations give
unitarily equivalent induced representations. -/
theorem unitaryInd_isEquivalent_of_isEquivalent (I : IwasawaDecomp G) {σ τ : UnitaryRep ↥I.P}
    (h : σ.IsEquivalent τ) : (unitaryInd I σ).IsEquivalent (unitaryInd I τ) := by
  obtain ⟨e, he⟩ := h
  have hmem : ∀ f : UnitaryInd.Pre I σ,
      (fun g => e (UnitaryInd.toFun I σ f g)) ∈ UnitaryInd.contSpace I τ := fun f =>
    ⟨fun p g => by
      dsimp only
      rw [UnitaryInd.apply_mul_of_mem I σ (UnitaryInd.toFun_mem I σ f), map_smul, he],
     e.continuous.comp (UnitaryInd.continuous_toFun I σ f)⟩
  let φ : UnitaryInd.Pre I σ →ₗᵢ[ℂ] UnitaryInd.Pre I τ :=
    { toFun := fun f => UnitaryInd.mkPre I τ (fun g => e (UnitaryInd.toFun I σ f g)) (hmem f)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul e _ _)
      norm_map' := fun f => by
        have hsq : ‖UnitaryInd.mkPre I τ (fun g => e (UnitaryInd.toFun I σ f g)) (hmem f)‖ ^ 2 =
            ‖f‖ ^ 2 := by
          rw [UnitaryInd.norm_sq_eq, UnitaryInd.norm_sq_eq]
          congr 1; funext k; exact congrArg (· ^ 2) (e.norm_map _)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
  let S := extendPreIsometry φ
  have hsurj : Function.Surjective S := by
    have hcl : IsClosed (Set.range S) := S.isometry.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    refine Dense.closure_eq ?_
    refine (UniformSpace.Completion.denseRange_coe).mono ?_
    rintro _ ⟨f, rfl⟩
    let f' : UnitaryInd.Pre I σ := UnitaryInd.mkPre I σ
      (fun g => e.symm (UnitaryInd.toFun I τ f g))
      ⟨fun p g => by
        dsimp only
        rw [UnitaryInd.apply_mul_of_mem I τ (UnitaryInd.toFun_mem I τ f), map_smul]
        congr 1
        apply e.injective
        rw [e.apply_symm_apply, he, e.apply_symm_apply],
       e.symm.continuous.comp (UnitaryInd.continuous_toFun I τ f)⟩
    refine ⟨(f' : UnitaryInd.Hil I σ), ?_⟩
    rw [extendPreIsometry_coe]
    congr 1; apply Subtype.ext; funext g
    exact e.apply_symm_apply _
  exact ⟨LinearIsometryEquiv.ofSurjective S hsurj,
    extendPreIsometry_intertwines φ fun _ _ => rfl⟩

/-- **Independence of the compact subgroup `K`**: two Iwasawa decompositions `G = P K = P K'` with
the same closed subgroup `P` produce unitarily equivalent induced representations (via
`IwasawaDecomp.exists_integral_K_eq_mul`). -/
theorem unitaryInd_isEquivalent_of_P_eq {I J : IwasawaDecomp G} (hP : I.P = J.P)
    (σ : UnitaryRep ↥I.P) :
    (unitaryInd I σ).IsEquivalent (unitaryInd J (σ.comap (subgroupEquivOfEqCME hP.symm).toMonoidHom
      (subgroupEquivOfEqCME hP.symm).continuous)) := by
  let eP : ↥J.P ≃ₜ* ↥I.P := subgroupEquivOfEqCME hP.symm
  let τ : UnitaryRep ↥J.P := σ.comap eP.toMonoidHom eP.continuous
  have hδ : ∀ p : ↥J.P, J.delta p = I.delta (eP p) := fun p => by
    unfold IwasawaDecomp.delta
    exact congrArg NNReal.toReal (eP.modularCharacter_apply p).symm
  obtain ⟨c, hc, hK⟩ := I.exists_integral_K_eq_mul J hP
  let s : ℝ := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hss : s ^ 2 = c := Real.sq_sqrt hc.le
  have hmem : ∀ f : UnitaryInd.Pre I σ,
      (fun g => (s : ℂ) • UnitaryInd.toFun I σ f g) ∈ UnitaryInd.contSpace J τ := fun f =>
    ⟨fun p g => by
      change (s : ℂ) • UnitaryInd.toFun I σ f ((eP p : G) * g) = _
      rw [UnitaryInd.apply_mul_of_mem I σ (UnitaryInd.toFun_mem I σ f), hδ p, map_smul,
        smul_comm (s : ℂ)]
      rfl,
     continuous_const.smul (UnitaryInd.continuous_toFun I σ f)⟩
  let φ : UnitaryInd.Pre I σ →ₗᵢ[ℂ] UnitaryInd.Pre J τ :=
    { toFun := fun f => UnitaryInd.mkPre J τ (fun g => (s : ℂ) • UnitaryInd.toFun I σ f g) (hmem f)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => smul_comm _ _ _)
      norm_map' := fun f => by
        have h1 := hK (fun x => ((‖UnitaryInd.toFun I σ f x‖ ^ 2 : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp
            (Continuous.pow (UnitaryInd.continuous_toFun I σ f).norm 2))
          (fun p x => by
            have := UnitaryInd.inner_toFun_mul I σ f f p x
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
            rw [Complex.ofReal_pow, Complex.ofReal_pow]
            exact this)
        rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_mul] at h1
        have h1R := Complex.ofReal_injective h1
        have hsq : ‖UnitaryInd.mkPre J τ
            (fun g => (s : ℂ) • UnitaryInd.toFun I σ f g) (hmem f)‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [UnitaryInd.norm_sq_eq, UnitaryInd.norm_sq_eq, h1R]
          calc ∫ k : ↥J.K, ‖(s : ℂ) • UnitaryInd.toFun I σ f k‖ ^ 2 ∂Measure.haar
              = ∫ k : ↥J.K, c * ‖UnitaryInd.toFun I σ f k‖ ^ 2 ∂Measure.haar := by
                congr 1; funext k
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow, hss]
            _ = c * ∫ k : ↥J.K, ‖UnitaryInd.toFun I σ f k‖ ^ 2 ∂Measure.haar :=
                integral_const_mul _ _
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
  let S := extendPreIsometry φ
  have hsurj : Function.Surjective S := by
    have hcl : IsClosed (Set.range S) := S.isometry.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    refine Dense.closure_eq ?_
    refine (UniformSpace.Completion.denseRange_coe).mono ?_
    rintro _ ⟨f, rfl⟩
    let f' : UnitaryInd.Pre I σ := UnitaryInd.mkPre I σ
      (fun g => (s⁻¹ : ℂ) • UnitaryInd.toFun J τ f g)
      ⟨fun p g => by
        change (s⁻¹ : ℂ) • UnitaryInd.toFun J τ f (((eP.symm p : ↥J.P) : G) * g) = _
        rw [UnitaryInd.apply_mul_of_mem J τ (UnitaryInd.toFun_mem J τ f), hδ, eP.apply_symm_apply]
        change (s⁻¹ : ℂ) • _ • σ.ρ p _ = _
        rw [map_smul, smul_comm (s⁻¹ : ℂ)],
       continuous_const.smul (UnitaryInd.continuous_toFun J τ f)⟩
    refine ⟨(f' : UnitaryInd.Hil I σ), ?_⟩
    rw [extendPreIsometry_coe]
    congr 1; apply Subtype.ext; funext g
    change (s : ℂ) • (s⁻¹ : ℂ) • UnitaryInd.toFun J τ f g = UnitaryInd.toFun J τ f g
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne'), one_smul]
  exact ⟨LinearIsometryEquiv.ofSurjective S hsurj,
    extendPreIsometry_intertwines φ fun _ _ => rfl⟩

end Functoriality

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

/-- Restriction of `e : G ≃ₜ* G'` to a subgroup `H ≤ G`, as a topological group isomorphism onto
`H.map e`. -/
def subgroupMapCME {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (e : A ≃ₜ* B) (H : Subgroup A) : ↥H ≃ₜ* ↥(H.map e.toMulEquiv.toMonoidHom) where
  toFun h := ⟨e h, ⟨h, h.property, rfl⟩⟩
  invFun h' := ⟨e.symm h', by
    obtain ⟨a, ha, he⟩ := h'.property
    rw [← he]
    change e.symm (e a) ∈ H
    rw [e.symm_apply_apply]; exact ha⟩
  left_inv h := Subtype.ext (e.symm_apply_apply h)
  right_inv h' := Subtype.ext (e.apply_symm_apply h')
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- **Transport of `unitaryInd` along a topological group isomorphism** `e : G ≃ₜ* G'`. -/
theorem unitaryInd_comapCME (I : IwasawaDecomp G) (e : G ≃ₜ* G')
    (σ' : UnitaryRep ↥(I.map e).P) :
    ((unitaryInd (I.map e) σ').comap e.toMonoidHom e.continuous).IsEquivalent
      (unitaryInd I (σ'.comap (subgroupMapCME e I.P).toMonoidHom
        (subgroupMapCME e I.P).continuous)) := by
  let eP : ↥I.P ≃ₜ* ↥(I.map e).P := subgroupMapCME e I.P
  let eK : ↥I.K ≃ₜ* ↥(I.map e).K := subgroupMapCME e I.K
  let σ : UnitaryRep ↥I.P := σ'.comap eP.toMonoidHom eP.continuous
  have hδ : ∀ p : ↥I.P, I.delta p = (I.map e).delta (eP p) := fun p => by
    unfold IwasawaDecomp.delta
    exact congrArg NNReal.toReal (eP.modularCharacter_apply p).symm
  -- Haar scalar factor between `I.K` and `(I.map e).K`
  have hKmap : Measure.map eK (Measure.haar : Measure ↥I.K) =
      (Measure.haarScalarFactor (Measure.map eK (Measure.haar : Measure ↥I.K))
        (Measure.haar : Measure ↥(I.map e).K) : ℝ≥0∞) • (Measure.haar : Measure ↥(I.map e).K) := by
    have : (Measure.map eK (Measure.haar : Measure ↥I.K)).IsHaarMeasure := eK.isHaarMeasure_map _
    exact Measure.isMulLeftInvariant_eq_smul _ _
  set c : ℝ := (Measure.haarScalarFactor (Measure.map eK (Measure.haar : Measure ↥I.K))
    (Measure.haar : Measure ↥(I.map e).K) : ℝ)
  have hc : 0 < c := by
    have : (Measure.map eK (Measure.haar : Measure ↥I.K)).IsHaarMeasure := eK.isHaarMeasure_map _
    exact NNReal.coe_pos.2 (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _)
  let s : ℝ := (Real.sqrt c)⁻¹
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hc)
  have hss : s ^ 2 * c = 1 := by
    rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  have hmem : ∀ f : UnitaryInd.Pre (I.map e) σ',
      (fun g => (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e g)) ∈ UnitaryInd.contSpace I σ :=
    fun f =>
      ⟨fun p g => by
        dsimp only
        rw [map_mul]
        change (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (((eP p : ↥(I.map e).P) : G') * e g) = _
        rw [UnitaryInd.apply_mul_of_mem (I.map e) σ' (UnitaryInd.toFun_mem _ _ f), ← hδ p,
          map_smul, smul_comm (s : ℂ)]
        rfl,
       continuous_const.smul ((UnitaryInd.continuous_toFun (I.map e) σ' f).comp e.continuous)⟩
  let φ : UnitaryInd.Pre (I.map e) σ' →ₗᵢ[ℂ] UnitaryInd.Pre I σ :=
    { toFun := fun f => UnitaryInd.mkPre I σ
        (fun g => (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e g)) (hmem f)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => smul_comm _ _ _)
      norm_map' := fun f => by
        have hint := integral_map_equiv (μ := (Measure.haar : Measure ↥I.K))
          eK.toHomeomorph.toMeasurableEquiv
          (fun k' : ↥(I.map e).K => ‖UnitaryInd.toFun (I.map e) σ' f k'‖ ^ 2)
        rw [Homeomorph.toMeasurableEquiv_coe] at hint
        change ∫ k' : ↥(I.map e).K, ‖UnitaryInd.toFun (I.map e) σ' f k'‖ ^ 2
            ∂Measure.map eK Measure.haar =
          ∫ k : ↥I.K, ‖UnitaryInd.toFun (I.map e) σ' f (e k)‖ ^ 2 ∂Measure.haar at hint
        rw [hKmap, integral_smul_measure] at hint
        have hsq : ‖UnitaryInd.mkPre I σ
            (fun g => (s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e g)) (hmem f)‖ ^ 2 =
            ‖f‖ ^ 2 := by
          rw [UnitaryInd.norm_sq_eq, UnitaryInd.norm_sq_eq]
          calc ∫ k : ↥I.K, ‖(s : ℂ) • UnitaryInd.toFun (I.map e) σ' f (e k)‖ ^ 2 ∂Measure.haar
              = s ^ 2 * ∫ k : ↥I.K, ‖UnitaryInd.toFun (I.map e) σ' f (e k)‖ ^ 2 ∂Measure.haar := by
                rw [← integral_const_mul]; congr 1; funext k
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow]
            _ = s ^ 2 * (c * ∫ k' : ↥(I.map e).K,
                ‖UnitaryInd.toFun (I.map e) σ' f k'‖ ^ 2 ∂Measure.haar) := by
                rw [← hint]; rfl
            _ = ∫ k' : ↥(I.map e).K, ‖UnitaryInd.toFun (I.map e) σ' f k'‖ ^ 2 ∂Measure.haar := by
                rw [← mul_assoc, hss, one_mul]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
  let S := extendPreIsometry φ
  have hsurj : Function.Surjective S := by
    have hcl : IsClosed (Set.range S) := S.isometry.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    refine Dense.closure_eq ?_
    refine (UniformSpace.Completion.denseRange_coe).mono ?_
    rintro _ ⟨u, rfl⟩
    let u' : UnitaryInd.Pre (I.map e) σ' := UnitaryInd.mkPre (I.map e) σ'
      (fun g' => (s⁻¹ : ℂ) • UnitaryInd.toFun I σ u (e.symm g'))
      ⟨fun p' g' => by
        dsimp only
        rw [map_mul]
        have hp' : eP (eP.symm p') = p' := eP.apply_symm_apply p'
        change (s⁻¹ : ℂ) • UnitaryInd.toFun I σ u (((eP.symm p' : ↥I.P) : G) * e.symm g') = _
        rw [UnitaryInd.apply_mul_of_mem I σ (UnitaryInd.toFun_mem I σ u), hδ, hp']
        change (s⁻¹ : ℂ) • ((Real.sqrt ((I.map e).delta p') : ℝ) : ℂ) •
            σ'.ρ (eP (eP.symm p')) _ = _
        rw [hp', map_smul, smul_comm (s⁻¹ : ℂ)],
       continuous_const.smul ((UnitaryInd.continuous_toFun I σ u).comp e.symm.continuous)⟩
    refine ⟨(u' : UnitaryInd.Hil (I.map e) σ'), ?_⟩
    rw [extendPreIsometry_coe]
    congr 1; apply Subtype.ext; funext g
    change (s : ℂ) • (s⁻¹ : ℂ) • UnitaryInd.toFun I σ u (e.symm (e g)) = UnitaryInd.toFun I σ u g
    rw [e.symm_apply_apply, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne'), one_smul]
  refine ⟨LinearIsometryEquiv.ofSurjective S hsurj, fun g v => ?_⟩
  change S ((unitaryInd (I.map e) σ').ρ (e g) v) = (unitaryInd I σ).ρ g (S v)
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (S.continuous.comp ((unitaryInd (I.map e) σ').ρ (e g)).continuous)
      (((unitaryInd I σ).ρ g).continuous.comp S.continuous)
  | ih u =>
    change S (UnitaryInd.rho (I.map e) σ' (e g) (u : UnitaryInd.Hil (I.map e) σ')) =
      UnitaryInd.rho I σ g (S (u : UnitaryInd.Hil (I.map e) σ'))
    rw [UnitaryInd.rho_coe, extendPreIsometry_coe, extendPreIsometry_coe, UnitaryInd.rho_coe]
    congr 1; apply Subtype.ext; funext x
    change (s : ℂ) • UnitaryInd.toFun (I.map e) σ' u (e x * e g) =
      (s : ℂ) • UnitaryInd.toFun (I.map e) σ' u (e (x * g))
    rw [map_mul]

/-- **Conjugation invariance of `unitaryInd`**: conjugating the parabolic `I.P` by `g : G` (with
any compact `I'.K` giving `G = (g P g⁻¹) K'`) and transporting `σ` preserves `unitaryInd` up to
unitary equivalence. -/
theorem unitaryInd_conj (I I' : IwasawaDecomp G) (g : G)
    (hP : I'.P = I.P.map (MulAut.conj g).toMonoidHom) (σ' : UnitaryRep ↥I'.P) :
    let eP : ↥I.P ≃ₜ* ↥I'.P :=
      (subgroupMapCME (TauCeti.ContinuousAut.conj g) I.P).trans (subgroupEquivOfEqCME hP.symm)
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
  have h3 : (unitaryInd I₁ σ₁).IsEquivalent (unitaryInd I' σ') := by
    have hK := unitaryInd_isEquivalent_of_P_eq (I := I₁) (J := I') hP₁ σ₁
    have hτ : (σ₁.comap (subgroupEquivOfEqCME hP₁.symm).toMonoidHom
        (subgroupEquivOfEqCME hP₁.symm).continuous).IsEquivalent σ' :=
      ⟨LinearIsometryEquiv.refl ℂ σ'.H, fun p v => by
        change σ'.ρ (e1 (⟨(p : G), hP₁.symm ▸ p.property⟩ : ↥I₁.P)) v = σ'.ρ p v
        congr 2⟩
    exact hK.trans (unitaryInd_isEquivalent_of_isEquivalent I' hτ)
  exact h1.trans (h2.trans h3)

end Transport

/-! ## 5. Induction in stages -/

section Stages

variable {G M : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Coarsen an Iwasawa decomposition `G = P K` to `G = Q K` for a closed `Q ≥ P`. -/
def IwasawaDecomp.of_le (I : IwasawaDecomp G) {Q : Subgroup G} (hQc : IsClosed (Q : Set G))
    (hPQ : I.P ≤ Q) : IwasawaDecomp G where
  P := Q
  K := I.K
  isClosed_P := hQc
  isCompact_K := I.isCompact_K
  mul_eq g := let ⟨p, hp, k, hk, h⟩ := I.mul_eq g; ⟨p, hPQ hp, k, hk, h⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- The image `(P ∩ Q) / U` of `P ≤ Q` under an open quotient `π : Q → M` with kernel `U ≤ P` is
closed in `M`. -/
theorem isClosed_map_of_ker_le {P Q U : Subgroup G} (hPc : IsClosed (P : Set G))
    (hUP : U ≤ P) {π : ↥Q →* M} (hπ : IsOpenQuotientMap π)
    (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    IsClosed (((P.subgroupOf Q).map π : Subgroup M) : Set M) := by
  rw [← hπ.isQuotientMap.isClosed_preimage]
  have hpre : π ⁻¹' (((P.subgroupOf Q).map π : Subgroup M) : Set M) =
      (P.subgroupOf Q : Set ↥Q) := by
    ext q
    simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨p, hp, hpq⟩
      have h1 : π (p⁻¹ * q) = 1 := by rw [map_mul, map_inv, hpq, inv_mul_cancel]
      have hu : ((p⁻¹ * q : ↥Q) : G) ∈ U := (hker _).1 h1
      have : (q : G) = (p : G) * ((p⁻¹ * q : ↥Q) : G) := by simp
      rw [this]
      exact P.mul_mem hp (hUP hu)
    · intro hq; exact ⟨q, hq, rfl⟩
  rw [hpre]
  exact hPc.preimage continuous_subtypeVal

/-- The induced Iwasawa decomposition `M = (P/U) · (π(K ∩ Q))` on the quotient `M = Q / U`. -/
def IwasawaDecomp.quotientDecomp (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    IwasawaDecomp M where
  P := (I.P.subgroupOf Q).map π
  K := (I.K.subgroupOf Q).map π
  isClosed_P := isClosed_map_of_ker_le I.isClosed_P hUP hπ hker
  isCompact_K := by
    rw [Subgroup.coe_map]
    have hKQ : IsCompact ((I.K.subgroupOf Q : Subgroup ↥Q) : Set ↥Q) :=
      hQc.isClosedEmbedding_subtypeVal.isCompact_preimage I.isCompact_K
    exact hKQ.image hπ.continuous
  mul_eq m := by
    obtain ⟨q, rfl⟩ := hπ.surjective m
    obtain ⟨p, hp, k, hk, hq⟩ := I.mul_eq q
    have hkQ : k ∈ Q := by
      have := Q.mul_mem (Q.inv_mem (hPQ hp)) q.property
      rwa [hq, inv_mul_cancel_left] at this
    refine ⟨π ⟨p, hPQ hp⟩, ⟨⟨p, hPQ hp⟩, hp, rfl⟩, π ⟨k, hkQ⟩, ⟨⟨k, hkQ⟩, hk, rfl⟩, ?_⟩
    rw [← map_mul]; congr 1; exact Subtype.ext hq

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- Restriction of `π : Q → M` to `P → P/U` is an open quotient map when `ker π = U ≤ P`. -/
theorem isOpenQuotientMap_restrict_of_ker_le {P Q U : Subgroup G} (hPQ : P ≤ Q) (hUP : U ≤ P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    let πP : ↥P →* ↥((P.subgroupOf Q).map π) :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun p =>
        ⟨⟨p, hPQ p.property⟩, p.property, rfl⟩
    IsOpenQuotientMap πP := by
  intro πP
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, Subtype.ext rfl⟩
  · exact (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  · intro V hV
    rw [isOpen_induced_iff] at hV ⊢
    obtain ⟨W, hW, rfl⟩ := hV
    refine ⟨π '' (Subtype.val ⁻¹' W : Set ↥Q),
      hπ.isOpenMap _ (hW.preimage continuous_subtypeVal), ?_⟩
    ext ⟨m, q₀, hq₀, hm⟩
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨q, hqW, hqm⟩
      have h1 : π (q₀⁻¹ * q) = 1 := by rw [map_mul, map_inv, hqm, hm, inv_mul_cancel]
      have hu : ((q₀⁻¹ * q : ↥Q) : G) ∈ U := (hker _).1 h1
      have hqP : (q : G) ∈ P := by
        have : (q : G) = (q₀ : G) * ((q₀⁻¹ * q : ↥Q) : G) := by simp
        rw [this]; exact P.mul_mem hq₀ (hUP hu)
      exact ⟨⟨q, hqP⟩, hqW, Subtype.ext hqm⟩
    · rintro ⟨p, hpW, hpm⟩
      exact ⟨⟨p, hPQ p.property⟩, hpW, congrArg Subtype.val hpm⟩

omit [SecondCountableTopology G] [T2Space M] [SecondCountableTopology M] in
/-- **Two-step modular character formula for an open quotient onto a unimodular group**:
for closed `U ≤ P ≤ Q` with `U ◁ Q` and an open quotient homomorphism `π : Q → M` onto a
unimodular group `M` with kernel `U`, `δ_P(p) = δ_{P/U}(π p) · δ_Q(p)` for every `p ∈ P`. -/
theorem IwasawaDecomp.delta_eq_mul_of_isOpenQuotientMap (I : IwasawaDecomp G)
    {Q U : Subgroup G} (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    [(Measure.haar : Measure M).IsMulRightInvariant] (p : ↥I.P) :
    let IQ := I.of_le hQc hPQ
    let IM := I.quotientDecomp hQc hPQ hUP hπ hker
    let πP : ↥I.P →* ↥IM.P :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
        ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
    I.delta p = IM.delta (πP p) * IQ.delta ⟨p, hPQ p.property⟩ := by
  intro IQ IM πP
  have : LocallyCompactSpace ↥U := hUc.locallyCompactSpace
  have : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
  have : LocallyCompactSpace ↥((I.P.subgroupOf Q).map π) := IM.isClosed_P.locallyCompactSpace
  -- `p` normalizes `U` since `U = ker π ◁ Q`
  have hnorm : (p : G) ∈ Subgroup.normalizer (U : Set G) := by
    intro u
    have hconj : ∀ {x : ↥Q} {y : G}, y ∈ U → (x : G) * y * (x : G)⁻¹ ∈ U := fun {x y} hy => by
      have hyQ : y ∈ Q := hPQ (hUP hy)
      have := (hker (x * ⟨y, hyQ⟩ * x⁻¹)).1 (by
        rw [map_mul, map_mul, map_inv, (hker ⟨y, hyQ⟩).2 hy, mul_one, mul_inv_cancel])
      simpa using this
    constructor
    · intro hu; exact hconj (x := ⟨p, hPQ p.property⟩) hu
    · intro hu
      have := hconj (x := ⟨p, hPQ p.property⟩⁻¹) hu
      simpa [mul_assoc] using this
  let α : ↥U ≃ₜ* ↥U := U.normalizerConj ⟨p, hnorm⟩
  have hα : ∀ a : ↥U, (α a : G) = (p : G) * a * (p : G)⁻¹ :=
    fun a => Subgroup.coe_normalizerConj_apply U ⟨p, hnorm⟩ a
  have hUQ : U ≤ Q := hUP.trans hPQ
  have hQ := TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar_of_le
    hUc hUQ hπ hker ⟨p, hPQ p.property⟩ α hα
  have hM1 : Measure.modularCharacter (π ⟨p, hPQ p.property⟩) = 1 :=
    DFunLike.congr_fun
      (Measure.modularCharacter_eq_one_of_isMulRightInvariant (Measure.haar : Measure M)) _
  rw [hM1, one_mul] at hQ
  have hπP := isOpenQuotientMap_restrict_of_ker_le hPQ hUP hπ hker
  have hkerP : ∀ x : ↥I.P, πP x = 1 ↔ (x : G) ∈ U := fun x =>
    Subtype.ext_iff.trans (hker ⟨x, hPQ x.property⟩)
  have hP := TopologicalGroup.IsSES.modularCharacter_eq_mul_mulEquivHaarChar_of_le
    hUc hUP hπP hkerP p α hα
  rw [← hQ] at hP
  unfold IwasawaDecomp.delta
  exact_mod_cast congrArg NNReal.toReal hP

/-- **Continuous partition-of-unity approximation**: given a nonnegative compactly supported
continuous `β : X → ℝ`, continuous `F : X → E` into a normed space, a dense subset `D ⊆ E`, and
`δ > 0`, there exist finitely many continuous `αᵢ : X → ℂ` with `tsupport αᵢ ⊆ tsupport β` and
`hᵢ ∈ D` such that `‖∑ i, αᵢ x • hᵢ - (β x : ℂ) • F x‖ ≤ β x * δ` for all `x`. -/
private theorem exists_approx_of_dense {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : X → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β) (hβ0 : ∀ x, 0 ≤ β x)
    {F : X → E} (hFc : Continuous F) {D : Set E} (hD : Dense D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (α : Fin n → X → ℂ) (h : Fin n → E),
      (∀ i, Continuous (α i) ∧ tsupport (α i) ⊆ tsupport β ∧ h i ∈ D) ∧
      ∀ x : X, ‖(∑ i, α i x • h i) - (β x : ℂ) • F x‖ ≤ β x * δ := by
  classical
  set S : Set X := tsupport β
  have hSc : IsCompact S := hβs
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => ?_⟩
    have hx : β x = 0 := by
      by_contra hne
      have : x ∈ S := subset_tsupport β hne
      rw [hSe] at this; exact this
    simp [hx]
  -- Step 1: cover `S` by finitely many bump functions supported in `{‖hᵢ - F y‖ < δ}`.
  have hpt : ∀ x ∈ S, ∃ (hx : E) (ψ : C(X, ℝ)), hx ∈ D ∧
      (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) ∧ ψ x = 1 ∧
      (∀ y, 0 < ψ y → ‖hx - F y‖ < δ) := by
    intro x _
    obtain ⟨hx, hxD, hdist⟩ := Metric.mem_closure_iff.1 (hD (F x)) δ hδ
    set U : Set X := {y | ‖hx - F y‖ < δ}
    have hUo : IsOpen U := isOpen_lt (continuous_const.sub hFc).norm continuous_const
    have hxU : x ∈ U := by
      change ‖hx - F x‖ < δ; rw [← dist_eq_norm, dist_comm]; exact hdist
    obtain ⟨ψ, hψ0, hψ1, hψ01⟩ := exists_continuous_zero_one_of_isCompact'
      (isCompact_singleton (x := x)) hUo.isClosed_compl (Set.disjoint_singleton_left.2 (by simpa))
    refine ⟨hx, ψ, hxD, hψ01, hψ1 rfl, fun y hy => ?_⟩
    by_contra hnot
    have := hψ0 hnot
    simp only [Pi.zero_apply] at this
    linarith
  choose h_fn ψ_fn hhD hψ01 hψ1 hψU using hpt
  have hcov : S ⊆ ⋃ (x : S), {y : X | 0 < ψ_fn x.val x.property y} := fun x hx =>
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, by change 0 < ψ_fn x hx x; rw [hψ1 x hx]; exact zero_lt_one⟩
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun x : S => {y : X | 0 < ψ_fn x.val x.property y})
    (fun x => isOpen_lt continuous_const (ψ_fn x.val x.property).continuous) hcov
  -- Step 2: form the smooth-denominator partition of unity `ρᵢ = ψᵢ / max (∑ ψⱼ) m_s`.
  let n : ℕ := Fintype.card ↥t
  let e : Fin n ≃ ↥t := (Fintype.equivFin ↥t).symm
  let ψ : Fin n → C(X, ℝ) := fun i => ψ_fn (e i).val.val (e i).val.property
  let h : Fin n → E := fun i => h_fn (e i).val.val (e i).val.property
  let s : X → ℝ := fun y => ∑ i : Fin n, ψ i y
  have hsc : Continuous s := by fun_prop
  have hs_pos : ∀ y ∈ S, 0 < s y := fun y hy => by
    obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.1 (ht hy)
    refine Finset.sum_pos' (fun i _ => (hψ01 _ _ y).1) ⟨e.symm ⟨x, hxt⟩, Finset.mem_univ _, ?_⟩
    simpa [ψ, e] using hxy
  obtain ⟨y₀, hy₀S, hy₀min⟩ := hSc.exists_isMinOn hSne hsc.continuousOn
  set m : ℝ := s y₀
  have hm : 0 < m := hs_pos y₀ hy₀S
  let ρ : Fin n → X → ℝ := fun i y => ψ i y / max (s y) m
  let α : Fin n → X → ℂ := fun i y => ((β y * ρ i y : ℝ) : ℂ)
  refine ⟨n, α, h, fun i => ⟨?_, ?_, hhD _ _⟩, fun y => ?_⟩
  · exact Complex.continuous_ofReal.comp
      (hβc.mul ((ψ i).continuous.div (hsc.max continuous_const) fun y =>
        (lt_of_lt_of_le hm (le_max_right _ _)).ne'))
  · refine closure_minimal (fun y hy => subset_tsupport β fun hβy => hy ?_) isClosed_closure
    simp [α, hβy]
  · by_cases hyS : y ∈ S
    · have hmax : max (s y) m = s y := max_eq_left (hy₀min hyS)
      have hsumρ : ∑ i : Fin n, ρ i y = 1 := by
        simp only [ρ, hmax, ← Finset.sum_div]
        exact div_self (hs_pos y hyS).ne'
      have hdiff : (∑ i, α i y • h i) - (β y : ℂ) • F y =
          ∑ i, α i y • (h i - F y) := by
        have hsumα : ∑ i, α i y = (β y : ℂ) := by
          simp only [α, ← Complex.ofReal_sum, ← Finset.mul_sum, hsumρ, mul_one]
        rw [← hsumα, Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
      rw [hdiff]
      calc ‖∑ i, α i y • (h i - F y)‖
          ≤ ∑ i, ‖α i y • (h i - F y)‖ := norm_sum_le _ _
        _ ≤ ∑ i, β y * ρ i y * δ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hρ0 : 0 ≤ ρ i y := div_nonneg (hψ01 _ _ y).1 (le_trans hm.le (le_max_right _ _))
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hβ0 y) hρ0)]
            by_cases hψp : 0 < ψ i y
            · exact mul_le_mul_of_nonneg_left (hψU _ _ y hψp).le (mul_nonneg (hβ0 y) hρ0)
            · have hψz : ψ i y = 0 := le_antisymm (not_lt.1 hψp) (hψ01 _ _ y).1
              simp [ρ, hψz]
        _ = β y * δ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hsumρ, mul_one]
    · have hβy : β y = 0 := by
        by_contra hne; exact hyS (subset_tsupport β hne)
      simp [α, hβy]

variable [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant]

section StagesHelpers

private abbrev stagesPiP (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    ↥I.P →* ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P :=
  (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
    ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [(Measure.haar : Measure G).IsMulRightInvariant]
  [(Measure.haar : Measure M).IsMulRightInvariant] in
private theorem continuous_stagesPiP (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U) :
    Continuous (stagesPiP I hQc hPQ hUP hπ hker) :=
  (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _

/-- The fibre function `ψ_f(g) ∈ Pre IM σ` defined by `ψ_f(g)(π q) = δ_Q(q)^{-1/2} f(q g)`. -/
private def stagesFibre (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P)
    (f : UnitaryInd.Pre I (σ.comap (stagesPiP I hQc hPQ hUP hπ hker)
      (continuous_stagesPiP I hQc hPQ hUP hπ hker))) (g : G) :
    UnitaryInd.Pre (I.quotientDecomp hQc hPQ hUP hπ hker) σ := by
  let IQ := I.of_le hQc hPQ
  let IM := I.quotientDecomp hQc hPQ hUP hπ hker
  let πP := stagesPiP I hQc hPQ hUP hπ hker
  let σP := σ.comap πP (continuous_stagesPiP I hQc hPQ hUP hπ hker)
  have hδ : ∀ p : ↥I.P, I.delta p = IM.delta (πP p) * IQ.delta ⟨p, hPQ p.property⟩ :=
    fun p => I.delta_eq_mul_of_isOpenQuotientMap hQc hUc hPQ hUP hπ hker p
  have hδQ_mul : ∀ q₁ q₂ : ↥Q, IQ.delta (q₁ * q₂) = IQ.delta q₁ * IQ.delta q₂ := IQ.delta_mul
  have hδQ_pos : ∀ q : ↥Q, 0 < IQ.delta q := IQ.delta_pos
  have hdesc : ∀ (q₁ q₂ : ↥Q), π q₁ = π q₂ →
      (((Real.sqrt (IQ.delta q₁))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun I σP f ((q₁ : G) * g) =
        (((Real.sqrt (IQ.delta q₂))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun I σP f ((q₂ : G) * g) := by
    intro q₁ q₂ h12
    have hu : ((q₁ * q₂⁻¹ : ↥Q) : G) ∈ U :=
      (hker _).1 (by rw [map_mul, map_inv, h12, mul_inv_cancel])
    let u : ↥I.P := ⟨(q₁ * q₂⁻¹ : ↥Q), hUP hu⟩
    have hπPu : πP u = 1 := Subtype.ext ((hker ⟨u, hPQ u.property⟩).2 hu)
    have hδu : I.delta u = IQ.delta ⟨u, hPQ u.property⟩ := by
      have := hδ u
      rw [hπPu] at this
      have h1 : IM.delta 1 = 1 := by unfold IwasawaDecomp.delta; simp
      rw [h1, one_mul] at this; exact this
    have hq1 : (q₁ : G) = (u : G) * (q₂ : G) := by simp [u]
    have hq1' : q₁ = (⟨u, hPQ u.property⟩ : ↥Q) * q₂ := Subtype.ext hq1
    rw [hq1, mul_assoc, UnitaryInd.apply_mul_of_mem I σP (UnitaryInd.toFun_mem I σP f), hq1',
      hδQ_mul, Real.sqrt_mul (hδQ_pos _).le, mul_inv, Complex.ofReal_mul, hδu]
    change ((((Real.sqrt (IQ.delta ⟨u, hPQ u.property⟩))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (IQ.delta q₂))⁻¹ : ℝ) : ℂ)) •
      ((Real.sqrt (IQ.delta ⟨u, hPQ u.property⟩) : ℝ) : ℂ) • σ.ρ (πP u) _ = _
    rw [hπPu, map_one]
    change _ • _ • UnitaryInd.toFun I σP f _ = _
    have hpos_u : Real.sqrt (IQ.delta (⟨u, hPQ u.property⟩ : ↥IQ.P)) ≠ 0 :=
      (Real.sqrt_pos.2 (IQ.delta_pos _)).ne'
    rw [smul_smul, mul_assoc, mul_comm (((Real.sqrt (IQ.delta q₂))⁻¹ : ℝ) : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hpos_u, Complex.ofReal_one, one_mul]
  let rawFibre : M → σ.H := fun m =>
    let q : ↥Q := Function.surjInv hπ.surjective m
    (((Real.sqrt (IQ.delta q))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun I σP f ((q : G) * g)
  have hraw_apply : ∀ q : ↥Q,
      rawFibre (π q) =
        (((Real.sqrt (IQ.delta q))⁻¹ : ℝ) : ℂ) • UnitaryInd.toFun I σP f ((q : G) * g) :=
    fun q => hdesc _ q (Function.surjInv_eq hπ.surjective (π q))
  refine UnitaryInd.mkPre IM σ rawFibre ⟨fun pm m => ?_, ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p : ↥I.P, πP p = pm := by
      obtain ⟨q, hq, hqm⟩ := pm.property; exact ⟨⟨q, hq⟩, Subtype.ext hqm⟩
    obtain ⟨q, rfl⟩ := hπ.surjective m
    subst hp
    have hmul : ((πP p : M) * π q) = π ((⟨p, hPQ p.property⟩ : ↥Q) * q) := (map_mul π _ _).symm
    rw [hmul, hraw_apply, hraw_apply, Subgroup.coe_mul, mul_assoc,
      hδQ_mul, Real.sqrt_mul (hδQ_pos _).le, mul_inv,
      UnitaryInd.apply_mul_of_mem I σP (UnitaryInd.toFun_mem I σP f), hδ p,
      Real.sqrt_mul (IM.delta_pos _).le, map_smul, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; congr 1
    have hpos : Real.sqrt (IQ.delta (⟨p, hPQ p.property⟩ : ↥IQ.P)) ≠ 0 :=
      (Real.sqrt_pos.2 (IQ.delta_pos _)).ne'
    have hpos_q : Real.sqrt (IQ.delta (q : ↥IQ.P)) ≠ 0 :=
      (Real.sqrt_pos.2 (IQ.delta_pos _)).ne'
    change (Real.sqrt (IQ.delta (⟨p, hPQ p.property⟩ : ↥IQ.P)))⁻¹ *
        (Real.sqrt (IQ.delta (q : ↥IQ.P)))⁻¹ *
        (Real.sqrt (IM.delta (πP p)) * Real.sqrt (IQ.delta (⟨p, hPQ p.property⟩ : ↥IQ.P))) =
      Real.sqrt (IM.delta (πP p)) * (Real.sqrt (IQ.delta (q : ↥IQ.P)))⁻¹
    field_simp
  · exact hπ.isQuotientMap.continuous_iff.2 ((continuous_congr fun q => (hraw_apply q).symm).1
      ((Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp IQ.continuous_delta).inv₀
          fun q => (Real.sqrt_pos.2 (IQ.delta_pos q)).ne')).smul
        ((UnitaryInd.continuous_toFun I σP f).comp
          (continuous_subtypeVal.mul continuous_const))))

omit [SecondCountableTopology G] [T2Space M] [SecondCountableTopology M]
  [(Measure.haar : Measure G).IsMulRightInvariant] in
private theorem stagesFibre_apply (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P)
    (f : UnitaryInd.Pre I (σ.comap (stagesPiP I hQc hPQ hUP hπ hker)
      (continuous_stagesPiP I hQc hPQ hUP hπ hker))) (g : G) (q : ↥Q) :
    UnitaryInd.toFun (I.quotientDecomp hQc hPQ hUP hπ hker) σ
      (stagesFibre I hQc hUc hPQ hUP hπ hker σ f g) (π q) =
    (((Real.sqrt ((I.of_le hQc hPQ).delta q))⁻¹ : ℝ) : ℂ) •
      UnitaryInd.toFun I _ f ((q : G) * g) := by
  let IQ := I.of_le hQc hPQ
  let IM := I.quotientDecomp hQc hPQ hUP hπ hker
  let πP := stagesPiP I hQc hPQ hUP hπ hker
  let σP := σ.comap πP (continuous_stagesPiP I hQc hPQ hUP hπ hker)
  have hδ : ∀ p : ↥I.P, I.delta p = IM.delta (πP p) * IQ.delta ⟨p, hPQ p.property⟩ :=
    fun p => I.delta_eq_mul_of_isOpenQuotientMap hQc hUc hPQ hUP hπ hker p
  have hδQ_mul : ∀ q₁ q₂ : ↥Q, IQ.delta (q₁ * q₂) = IQ.delta q₁ * IQ.delta q₂ := IQ.delta_mul
  have hδQ_pos : ∀ q : ↥Q, 0 < IQ.delta q := IQ.delta_pos
  let q₁ : ↥Q := Function.surjInv hπ.surjective (π q)
  change (((Real.sqrt (IQ.delta q₁))⁻¹ : ℝ) : ℂ) •
      UnitaryInd.toFun I σP f ((q₁ : G) * g) = _
  have h12 : π q₁ = π q := Function.surjInv_eq hπ.surjective (π q)
  have hu : ((q₁ * q⁻¹ : ↥Q) : G) ∈ U :=
    (hker _).1 (by rw [map_mul, map_inv, h12, mul_inv_cancel])
  let u : ↥I.P := ⟨(q₁ * q⁻¹ : ↥Q), hUP hu⟩
  have hπPu : πP u = 1 := Subtype.ext ((hker ⟨u, hPQ u.property⟩).2 hu)
  have hδu : I.delta u = IQ.delta ⟨u, hPQ u.property⟩ := by
    have := hδ u
    rw [hπPu] at this
    have h1 : IM.delta 1 = 1 := by unfold IwasawaDecomp.delta; simp
    rw [h1, one_mul] at this; exact this
  have hq1 : (q₁ : G) = (u : G) * (q : G) := by simp [u]
  have hq1' : q₁ = (⟨u, hPQ u.property⟩ : ↥Q) * q := Subtype.ext hq1
  rw [hq1, mul_assoc, UnitaryInd.apply_mul_of_mem I σP (UnitaryInd.toFun_mem I σP f), hq1',
    hδQ_mul, Real.sqrt_mul (hδQ_pos _).le, mul_inv, Complex.ofReal_mul, hδu]
  change ((((Real.sqrt (IQ.delta ⟨u, hPQ u.property⟩))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (IQ.delta q))⁻¹ : ℝ) : ℂ)) •
    ((Real.sqrt (IQ.delta ⟨u, hPQ u.property⟩) : ℝ) : ℂ) • σ.ρ (πP u) _ = _
  rw [hπPu, map_one]
  change _ • _ • UnitaryInd.toFun I σP f _ = _
  have hpos_u : Real.sqrt (IQ.delta (⟨u, hPQ u.property⟩ : ↥IQ.P)) ≠ 0 :=
    (Real.sqrt_pos.2 (IQ.delta_pos _)).ne'
  rw [smul_smul, mul_assoc, mul_comm (((Real.sqrt (IQ.delta q))⁻¹ : ℝ) : ℂ), ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hpos_u, Complex.ofReal_one, one_mul]

/-- The normalized linear isometry `Φ : Pre I σP →ₗᵢ[ℂ] Pre IQ τQ` of induction in stages. -/
private def stagesMap (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P) :
    UnitaryInd.Pre I (σ.comap (stagesPiP I hQc hPQ hUP hπ hker)
      (continuous_stagesPiP I hQc hPQ hUP hπ hker)) →ₗᵢ[ℂ]
    UnitaryInd.Pre (I.of_le hQc hPQ)
      ((unitaryInd (I.quotientDecomp hQc hPQ hUP hπ hker) σ).comap π hπ.continuous) := by
  let IQ := I.of_le hQc hPQ
  let IM := I.quotientDecomp hQc hPQ hUP hπ hker
  let πP := stagesPiP I hQc hPQ hUP hπ hker
  let σP := σ.comap πP (continuous_stagesPiP I hQc hPQ hUP hπ hker)
  let τ : UnitaryRep M := unitaryInd IM σ
  let τQ : UnitaryRep ↥IQ.P := τ.comap π hπ.continuous
  let fibre := stagesFibre I hQc hUc hPQ hUP hπ hker σ
  have hraw := stagesFibre_apply I hQc hUc hPQ hUP hπ hker σ
  have hδQ_mul : ∀ q₁ q₂ : ↥Q, IQ.delta (q₁ * q₂) = IQ.delta q₁ * IQ.delta q₂ := IQ.delta_mul
  have hδQ_pos : ∀ q : ↥Q, 0 < IQ.delta q := IQ.delta_pos
  have : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
  have : SecondCountableTopology ↥Q := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let KQ : Subgroup ↥Q := I.K.subgroupOf Q
  have hKQc : IsCompact (KQ : Set ↥Q) :=
    hQc.isClosedEmbedding_subtypeVal.isCompact_preimage I.isCompact_K
  have hδKQ : ∀ k : ↥KQ, IQ.delta k.val = 1 := fun k => IQ.delta_eq_one_of_mem k.val k.property
  have hfibre_cont : ∀ f : UnitaryInd.Pre I σP,
      Continuous fun g : G => (fibre f g : UnitaryInd.Hil IM σ) := fun f => by
    refine continuous_iff_continuousAt.2 fun g₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    set C : ℝ := Real.sqrt ((Measure.haar : Measure ↥IM.K).real Set.univ)
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    set δ : ℝ := ε / (C + 1)
    have hδp : 0 < δ := div_pos hε (by linarith)
    have hδC : δ * C < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    have hKsub : IsCompact ((Subtype.val : ↥Q → G) '' (KQ : Set ↥Q)) :=
      hKQc.image continuous_subtypeVal
    filter_upwards [UnitaryInd.eventually_forall_mem_K_norm_sub_lt hKsub
      (UnitaryInd.continuous_toFun I σP f) g₀ hδp] with g hg
    rw [dist_eq_norm, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
    refine (UnitaryInd.norm_le_of_forall_mem_K IM σ (f := fibre f g - fibre f g₀) hδp.le
      fun kM => ?_).trans_lt hδC
    obtain ⟨k, hk, hkm⟩ := kM.property
    change ‖UnitaryInd.toFun IM σ (fibre f g) kM - UnitaryInd.toFun IM σ (fibre f g₀) kM‖ ≤ δ
    rw [← hkm, hraw, hraw, hδKQ ⟨k, hk⟩, Real.sqrt_one, inv_one,
      Complex.ofReal_one, one_smul, one_smul]
    exact (hg k ⟨k, hk, rfl⟩).le
  have hfibre_eqv : ∀ (f : UnitaryInd.Pre I σP) (q₀ : ↥Q) (g : G),
      (fibre f ((q₀ : G) * g) : UnitaryInd.Hil IM σ) =
        ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) • τQ.ρ q₀ (fibre f g : UnitaryInd.Hil IM σ) := by
    intro f q₀ g
    change (fibre f ((q₀ : G) * g) : UnitaryInd.Hil IM σ) =
      ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) •
        UnitaryInd.rho IM σ (π q₀) (fibre f g : UnitaryInd.Hil IM σ)
    rw [UnitaryInd.rho_coe]
    refine Eq.trans ?_ (UniformSpace.Completion.coe_smul _ _)
    congr 1; apply Subtype.ext; funext m
    obtain ⟨q, rfl⟩ := hπ.surjective m
    change UnitaryInd.toFun IM σ (fibre f ((q₀ : G) * g)) (π q) =
      ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) • UnitaryInd.toFun IM σ (fibre f g) (π q * π q₀)
    rw [← map_mul, hraw, hraw, Subgroup.coe_mul, mul_assoc,
      hδQ_mul q q₀, Real.sqrt_mul (hδQ_pos q).le, mul_inv, smul_smul, ← Complex.ofReal_mul]
    congr 2
    have hpos : Real.sqrt (IQ.delta q₀) ≠ 0 := (Real.sqrt_pos.2 (hδQ_pos q₀)).ne'
    dsimp only [IQ] at hpos ⊢
    field_simp
  have : CompactSpace ↥KQ := isCompact_iff_compactSpace.1 hKQc
  have : SecondCountableTopology ↥KQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥IM.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let qK : ↥KQ →* ↥IM.K := (π.comp KQ.subtype).codRestrict _ fun k => ⟨k.val, k.property, rfl⟩
  have hqKc : Continuous qK := (hπ.continuous.comp continuous_subtypeVal).subtype_mk _
  have hqKs : Function.Surjective qK := by
    rintro ⟨m, q, hq, rfl⟩; exact ⟨⟨q, hq⟩, Subtype.ext rfl⟩
  let μKQ : Measure ↥KQ := Measure.haar
  let μKM : Measure ↥IM.K := Measure.haar
  have hμKM_pos : 0 < (μKM Set.univ).toReal := IM.haar_K_toReal_pos
  have hmap_haar : (μKQ.map qK).IsHaarMeasure := by
    have : (μKQ.map qK).IsMulLeftInvariant := ⟨fun m => by
      obtain ⟨k, rfl⟩ := hqKs m
      rw [Measure.map_map (continuous_const_mul (qK k)).measurable hqKc.measurable]
      have hcomp : ((qK k * ·) ∘ qK) = (qK ∘ (k * ·)) := funext fun x => (map_mul qK k x).symm
      rw [hcomp, ← Measure.map_map hqKc.measurable (continuous_const_mul k).measurable,
        map_mul_left_eq_self]⟩
    have : IsFiniteMeasure (μKQ.map qK) := Measure.isFiniteMeasure_map μKQ qK
    have : (μKQ.map qK).IsOpenPosMeasure := ⟨fun U hUo hUne => by
      rw [Measure.map_apply hqKc.measurable hUo.measurableSet]
      obtain ⟨m, hm⟩ := hUne
      obtain ⟨k, rfl⟩ := hqKs m
      exact ((hUo.preimage hqKc).measure_pos μKQ ⟨k, hm⟩).ne'⟩
    exact ⟨⟩
  have hmap_eq : μKQ.map qK =
      (Measure.haarScalarFactor (μKQ.map qK) μKM : ℝ≥0∞) • μKM :=
    Measure.isMulLeftInvariant_eq_smul _ _
  set cK : ℝ := (Measure.haarScalarFactor (μKQ.map qK) μKM : ℝ)
  have hcK : 0 < cK := NNReal.coe_pos.2 (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _)
  have hcK_univ : (μKQ Set.univ).toReal = cK * (μKM Set.univ).toReal := by
    have h := congrArg (fun μ : Measure ↥IM.K => (μ Set.univ).toReal) hmap_eq
    rw [Measure.map_apply hqKc.measurable MeasurableSet.univ, Set.preimage_univ] at h
    simpa [cK, ENNReal.toReal_mul] using h
  let sK : ℝ := (Real.sqrt (μKM Set.univ).toReal)⁻¹
  have hsK : 0 < sK := inv_pos.2 (Real.sqrt_pos.2 hμKM_pos)
  have hsK_sq : sK ^ 2 * (μKM Set.univ).toReal = 1 := by
    rw [inv_pow, Real.sq_sqrt hμKM_pos.le, inv_mul_cancel₀ hμKM_pos.ne']
  have hΦ_mem : ∀ f : UnitaryInd.Pre I σP,
      (fun g => (sK : ℂ) • (fibre f g : UnitaryInd.Hil IM σ)) ∈ UnitaryInd.contSpace IQ τQ :=
    fun f => ⟨fun q₀ g => by
      dsimp only
      let v : τQ.H := (fibre f g : UnitaryInd.Hil IM σ)
      have h1 : (sK : ℂ) • (fibre f ((q₀ : G) * g) : UnitaryInd.Hil IM σ) =
          (sK : ℂ) • ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) • τQ.ρ q₀ v :=
        congrArg ((sK : ℂ) • ·) (hfibre_eqv f q₀ g)
      have h2 : τQ.ρ q₀ ((sK : ℂ) • v) = (sK : ℂ) • τQ.ρ q₀ v := (τQ.ρ q₀).map_smul (sK : ℂ) v
      have h3 : (sK : ℂ) • ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) • τQ.ρ q₀ v =
          ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) • (sK : ℂ) • τQ.ρ q₀ v := smul_comm (sK : ℂ) _ _
      exact h1.trans (h3.trans (congrArg (((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) • ·) h2.symm)),
      (continuous_const (y := (sK : ℂ))).smul (hfibre_cont f)⟩
  exact
    { toFun := fun f => UnitaryInd.mkPre IQ τQ
        (fun g => (sK : ℂ) • (fibre f g : UnitaryInd.Hil IM σ)) (hΦ_mem f)
      map_add' := fun f₁ f₂ => Subtype.ext (funext fun g => by
        change (sK : ℂ) • (fibre (f₁ + f₂) g : UnitaryInd.Hil IM σ) =
          (sK : ℂ) • (fibre f₁ g : UnitaryInd.Hil IM σ) +
            (sK : ℂ) • (fibre f₂ g : UnitaryInd.Hil IM σ)
        rw [← smul_add, ← UniformSpace.Completion.coe_add]
        congr 2; apply Subtype.ext; funext m
        obtain ⟨q, rfl⟩ := hπ.surjective m
        change UnitaryInd.toFun IM σ (fibre (f₁ + f₂) g) (π q) =
          UnitaryInd.toFun IM σ (fibre f₁ g) (π q) + UnitaryInd.toFun IM σ (fibre f₂ g) (π q)
        rw [hraw, hraw, hraw, UnitaryInd.toFun_add, Pi.add_apply, smul_add])
      map_smul' := fun c f => Subtype.ext (funext fun g => by
        change (sK : ℂ) • (fibre (c • f) g : UnitaryInd.Hil IM σ) =
          c • (sK : ℂ) • (fibre f g : UnitaryInd.Hil IM σ)
        rw [smul_comm c (sK : ℂ)]
        congr 1
        refine Eq.trans ?_ (UniformSpace.Completion.coe_smul c (fibre f g))
        congr 1; apply Subtype.ext; funext m
        obtain ⟨q, rfl⟩ := hπ.surjective m
        change UnitaryInd.toFun IM σ (fibre (c • f) g) (π q) =
          c • UnitaryInd.toFun IM σ (fibre f g) (π q)
        rw [hraw, hraw, UnitaryInd.toFun_smul, Pi.smul_apply, smul_comm])
      norm_map' := fun f => by
        have hfib_int : ∀ k : ↥I.K,
            cK * ‖fibre f k‖ ^ 2 =
              ∫ k' : ↥KQ, ‖UnitaryInd.toFun I σP f ((k'.val : G) * k)‖ ^ 2 ∂μKQ := fun k => by
          rw [UnitaryInd.norm_sq_eq]
          have h1 := integral_map hqKc.aemeasurable
            (((UnitaryInd.continuous_toFun IM σ (fibre f k)).comp continuous_subtypeVal).norm.pow
              2).aestronglyMeasurable (μ := μKQ)
          rw [hmap_eq, integral_smul_measure] at h1
          refine h1.trans (integral_congr_ae (.of_forall fun k' => ?_))
          change ‖UnitaryInd.toFun IM σ (fibre f k) (π k'.val)‖ ^ 2 = _
          rw [hraw, hδKQ k', Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
        have hcont_prod : Continuous (Function.uncurry fun (k : ↥I.K) (k' : ↥KQ) =>
            ‖UnitaryInd.toFun I σP f ((k'.val : G) * k)‖ ^ 2) :=
          ((UnitaryInd.continuous_toFun I σP f).comp
            ((continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)).mul
              (continuous_subtypeVal.comp continuous_fst))).norm.pow 2
        have hfub := integral_integral_swap_of_hasCompactSupport
          (μ := (Measure.haar : Measure ↥I.K)) (ν := μKQ) hcont_prod
          (HasCompactSupport.of_compactSpace _)
        have hswap : ∫ k : ↥I.K, ∫ k' : ↥KQ, ‖UnitaryInd.toFun I σP f ((k'.val : G) * k)‖ ^ 2
            ∂μKQ ∂Measure.haar = (μKQ Set.univ).toReal * ‖f‖ ^ 2 := by
          rw [hfub]
          have hin : ∀ k' : ↥KQ,
              ∫ k : ↥I.K, ‖UnitaryInd.toFun I σP f ((k'.val : G) * k)‖ ^ 2 ∂Measure.haar =
                ‖f‖ ^ 2 := fun k' => by
            rw [UnitaryInd.norm_sq_eq]
            simpa only [Subgroup.coe_mul] using
              integral_mul_left_eq_self (μ := (Measure.haar : Measure ↥I.K))
                (fun k : ↥I.K => ‖UnitaryInd.toFun I σP f k‖ ^ 2) ⟨k'.val, k'.property⟩
          simp_rw [hin]
          rw [integral_const, smul_eq_mul, Measure.real]
        have hnorm_fib : ∫ k : ↥I.K, ‖fibre f k‖ ^ 2 ∂Measure.haar =
            (μKM Set.univ).toReal * ‖f‖ ^ 2 := by
          refine mul_left_cancel₀ hcK.ne' ?_
          rw [← integral_const_mul]
          simp_rw [hfib_int]
          rw [hswap, hcK_univ, mul_assoc]
        have hsq : ‖UnitaryInd.mkPre IQ τQ
            (fun g => (sK : ℂ) • (fibre f g : UnitaryInd.Hil IM σ)) (hΦ_mem f)‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [UnitaryInd.norm_sq_eq]
          calc ∫ k : ↥I.K, ‖(sK : ℂ) • (fibre f k : UnitaryInd.Hil IM σ)‖ ^ 2 ∂Measure.haar
              = sK ^ 2 * ∫ k : ↥I.K, ‖fibre f k‖ ^ 2 ∂Measure.haar := by
                rw [← integral_const_mul]; congr 1; funext k
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsK.le, mul_pow,
                  UniformSpace.Completion.norm_coe]
            _ = ‖f‖ ^ 2 := by rw [hnorm_fib, ← mul_assoc, hsK_sq, one_mul]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }

/-- Construction of the elementary fibre-integral lift `f_{α, h} ∈ Pre I σP` for `α ∈ C_c(G)` and
`h ∈ Pre IM σ`. -/
private noncomputable def stagesElemPre (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P)
    (α : G → ℂ) (hαc : Continuous α) (hαs : HasCompactSupport α)
    (h : UnitaryInd.Pre (I.quotientDecomp hQc hPQ hUP hπ hker) σ) :
    UnitaryInd.Pre I (σ.comap (stagesPiP I hQc hPQ hUP hπ hker)
      (continuous_stagesPiP I hQc hPQ hUP hπ hker)) := by
  let IQ := I.of_le hQc hPQ
  let IM := I.quotientDecomp hQc hPQ hUP hπ hker
  let πP := stagesPiP I hQc hPQ hUP hπ hker
  let σP := σ.comap πP (continuous_stagesPiP I hQc hPQ hUP hπ hker)
  have : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
  have : SecondCountableTopology ↥Q := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hδ : ∀ p : ↥I.P, I.delta p = IM.delta (πP p) * IQ.delta ⟨p, hPQ p.property⟩ :=
    fun p => I.delta_eq_mul_of_isOpenQuotientMap hQc hUc hPQ hUP hπ hker p
  have hδQ_mul : ∀ q₁ q₂ : ↥Q, IQ.delta (q₁ * q₂) = IQ.delta q₁ * IQ.delta q₂ := IQ.delta_mul
  have hδQ_pos : ∀ q : ↥Q, 0 < IQ.delta q := IQ.delta_pos
  have hδQc : Continuous (fun q : ↥Q => IQ.delta q) := IQ.continuous_delta
  let f0 : G → σ.H := fun g =>
    ∫ q : ↥Q, (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
      UnitaryInd.toFun IM σ h (π q)⁻¹ ∂(Measure.haar : Measure ↥Q)
  -- Continuity of `f0` via dominated convergence on a compact neighbourhood.
  have hf0c : Continuous f0 := by
    refine continuous_iff_continuousAt.2 fun g₀ => ?_
    obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds g₀
    let C : Set ↥Q := Subtype.val ⁻¹' (tsupport α * N⁻¹)
    have hCc : IsCompact C :=
      hQc.isClosedEmbedding_subtypeVal.isCompact_preimage (hαs.mul hNc.inv)
    have hjoint : Continuous fun p : G × ↥Q =>
        (α ((p.2 : G) * p.1) * ((Real.sqrt (IQ.delta p.2) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h (π p.2)⁻¹ :=
      ((hαc.comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (hδQc.comp continuous_snd)))).smul
        ((UnitaryInd.continuous_toFun IM σ h).comp
          (continuous_inv.comp (hπ.continuous.comp continuous_snd)))
    obtain ⟨M0, hM0⟩ := (hNc.prod hCc).exists_bound_of_continuousOn hjoint.continuousOn
    let B : ↥Q → ℝ := C.indicator fun _ => max M0 0
    have hBint : Integrable B (Measure.haar : Measure ↥Q) :=
      (integrableOn_const (hs := hCc.measure_lt_top.ne)).integrable_indicator hCc.measurableSet
    refine continuousAt_of_dominated (bound := B)
      (Eventually.of_forall fun g =>
        (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.mem_of_superset hN fun g hg => ae_of_all _ fun q => ?_)
      hBint (.of_forall fun q =>
        (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt)
    by_cases hqC : q ∈ C
    · simp only [B, Set.indicator_of_mem hqC]
      exact (hM0 (g, q) ⟨hg, hqC⟩).trans (le_max_left _ _)
    · have hα0 : α ((q : G) * g) = 0 := by
        by_contra hne
        refine hqC ⟨(q : G) * g, subset_tsupport α hne, g⁻¹, Set.inv_mem_inv.2 hg, ?_⟩
        simp
      simp only [B, Set.indicator_of_notMem hqC, hα0, zero_mul, zero_smul, norm_zero, le_rfl]
  -- `P`-equivariance of `f0`.
  have hf0P : ∀ (p : ↥I.P) (g : G),
      f0 ((p : G) * g) = ((Real.sqrt (I.delta p) : ℝ) : ℂ) • σP.ρ p (f0 g) := by
    intro p g
    let qP : ↥Q := ⟨p, hPQ p.property⟩
    let cP : ℂ := ((Real.sqrt (IM.delta (πP p)) * (Real.sqrt (IQ.delta qP))⁻¹ : ℝ) : ℂ)
    let T : σ.H →L[ℂ] σ.H := cP • σ.ρ (πP p)
    have hT_apply : ∀ v : σ.H, T v = cP • σ.ρ (πP p) v := fun _ => rfl
    have hpt : ∀ q : ↥Q,
        (α ((q : G) * ((p : G) * g)) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h (π q)⁻¹ =
        T ((α (((q * qP : ↥Q) : G) * g) *
            ((Real.sqrt (IQ.delta (q * qP)) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h (π (q * qP))⁻¹) := fun q => by
      have hinv : (π q)⁻¹ = (πP p : M) * (π (q * qP))⁻¹ := by
        rw [map_mul, mul_inv_rev]; change _ = π qP * ((π qP)⁻¹ * (π q)⁻¹)
        rw [mul_inv_cancel_left]
      have hmulG : ((q * qP : ↥Q) : G) * g = (q : G) * ((p : G) * g) := by
        simp [qP, mul_assoc]
      rw [hT_apply, hinv, UnitaryInd.apply_mul_of_mem IM σ (UnitaryInd.toFun_mem IM σ h),
        map_smul, smul_smul, smul_smul, hmulG, hδQ_mul, Real.sqrt_mul (hδQ_pos q).le]
      congr 1
      have hpos : Real.sqrt (IQ.delta qP) ≠ 0 := (Real.sqrt_pos.2 (hδQ_pos qP)).ne'
      dsimp only [cP]; push_cast; field_simp
    have hsuppR : HasCompactSupport fun q : ↥Q =>
        (α (((q * qP : ↥Q) : G) * g) * ((Real.sqrt (IQ.delta (q * qP)) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h (π (q * qP))⁻¹ := by
      let SR : Set ↥Q := Homeomorph.mulRight qP ⁻¹' (Subtype.val ⁻¹' (tsupport α * {g⁻¹}))
      have hSRc : IsCompact SR :=
        (Homeomorph.mulRight qP).isClosedEmbedding.isCompact_preimage
          (hQc.isClosedEmbedding_subtypeVal.isCompact_preimage (hαs.mul isCompact_singleton))
      refine HasCompactSupport.of_support_subset_isCompact hSRc fun q hq => ?_
      change ((q * qP : ↥Q) : G) ∈ tsupport α * {g⁻¹}
      have hαne : α (((q * qP : ↥Q) : G) * g) ≠ 0 := fun h0 => by
        rw [Function.mem_support, h0, zero_mul, zero_smul] at hq
        exact hq rfl
      exact ⟨((q * qP : ↥Q) : G) * g, subset_tsupport α hαne, g⁻¹, rfl, by simp⟩
    have hintR : Integrable (fun q : ↥Q =>
        (α (((q * qP : ↥Q) : G) * g) * ((Real.sqrt (IQ.delta (q * qP)) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h (π (q * qP))⁻¹) (Measure.haar : Measure ↥Q) :=
      ((((hαc.comp (continuous_subtypeVal.mul continuous_const)).mul
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hδQc))).smul
        ((UnitaryInd.continuous_toFun IM σ h).comp
          (continuous_inv.comp hπ.continuous))).comp
        (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport hsuppR
    change ∫ q : ↥Q, _ ∂(Measure.haar : Measure ↥Q) = _
    simp_rw [hpt]
    rw [T.integral_comp_comm hintR,
      TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular
        (μ := (Measure.haar : Measure ↥Q))
        (fun q : ↥Q => (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h (π q)⁻¹) qP,
      hT_apply, ← Complex.coe_smul, map_smul, smul_smul,
      hδ p, Real.sqrt_mul (IM.delta_pos _).le]
    change _ • σ.ρ (πP p) (f0 g) = _ • σ.ρ (πP p) (f0 g)
    congr 1
    have hdp : 0 < IQ.delta qP := hδQ_pos qP
    have hpos : Real.sqrt (IQ.delta qP) ≠ 0 := (Real.sqrt_pos.2 hdp).ne'
    have hmod : ((Measure.modularCharacter qP : NNReal) : ℝ) =
        Real.sqrt (IQ.delta qP) * Real.sqrt (IQ.delta qP) := by
      change IQ.delta qP = _
      exact (Real.mul_self_sqrt hdp.le).symm
    dsimp only [cP]; rw [hmod]; push_cast; field_simp; rfl
  exact UnitaryInd.mkPre I σP f0 ⟨hf0P, hf0c⟩

omit [T2Space M] [SecondCountableTopology M] [(Measure.haar : Measure G).IsMulRightInvariant] in
private theorem stagesElemPre_toFun (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P)
    (α : G → ℂ) (hαc : Continuous α) (hαs : HasCompactSupport α)
    (h : UnitaryInd.Pre (I.quotientDecomp hQc hPQ hUP hπ hker) σ) (g : G) :
    let IQ := I.of_le hQc hPQ
    let IM := I.quotientDecomp hQc hPQ hUP hπ hker
    let σP := σ.comap (stagesPiP I hQc hPQ hUP hπ hker)
      (continuous_stagesPiP I hQc hPQ hUP hπ hker)
    let : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
    UnitaryInd.toFun I σP
        (stagesElemPre I hQc hUc hPQ hUP hπ hker σ α hαc hαs h) g =
      ∫ q : ↥Q, (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
        UnitaryInd.toFun IM σ h (π q)⁻¹ ∂(Measure.haar : Measure ↥Q) := rfl

omit [(Measure.haar : Measure G).IsMulRightInvariant] in
/-- Elementary fibre-integral lift `f_{α, h} ∈ Pre I σP` for `α ∈ C_c(G)` and `h ∈ Pre IM σ`,
satisfying `stagesFibre f_{α, h} g = ∫_Q α(q g) δ_Q(q)^{1/2} τ(π q)⁻¹ h d_L q`. -/
private theorem stagesElem (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P)
    (α : G → ℂ) (hαc : Continuous α) (hαs : HasCompactSupport α)
    (h : UnitaryInd.Pre (I.quotientDecomp hQc hPQ hUP hπ hker) σ) :
    let IQ := I.of_le hQc hPQ
    let IM := I.quotientDecomp hQc hPQ hUP hπ hker
    let σP := σ.comap (stagesPiP I hQc hPQ hUP hπ hker)
      (continuous_stagesPiP I hQc hPQ hUP hπ hker)
    let τ : UnitaryRep M := unitaryInd IM σ
    let : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
    ∃ f : UnitaryInd.Pre I σP, ∀ g : G,
      (stagesFibre I hQc hUc hPQ hUP hπ hker σ f g : UnitaryInd.Hil IM σ) =
        ∫ q : ↥Q, (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
          τ.ρ (π q)⁻¹ (h : UnitaryInd.Hil IM σ) ∂(Measure.haar : Measure ↥Q) := by
  intro IQ IM σP τ _
  have : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
  have : SecondCountableTopology ↥Q := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ↥IM.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hδQ_mul : ∀ q₁ q₂ : ↥Q, IQ.delta (q₁ * q₂) = IQ.delta q₁ * IQ.delta q₂ := IQ.delta_mul
  have hδQ_pos : ∀ q : ↥Q, 0 < IQ.delta q := IQ.delta_pos
  have hδQc : Continuous (fun q : ↥Q => IQ.delta q) := IQ.continuous_delta
  have hraw := stagesFibre_apply I hQc hUc hPQ hUP hπ hker σ
  let f : UnitaryInd.Pre I σP := stagesElemPre I hQc hUc hPQ hUP hπ hker σ α hαc hαs h
  refine ⟨f, fun g => ?_⟩
  -- Identify `(stagesFibre f g : Hil IM σ)` with the Bochner integral in `Hil IM σ` by pairing
  -- with every `w ∈ Pre IM σ` and applying Fubini on `KM × Q`.
  have hfib_pt : ∀ m : M,
      UnitaryInd.toFun IM σ (stagesFibre I hQc hUc hPQ hUP hπ hker σ f g) m =
      ∫ q : ↥Q, (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
        UnitaryInd.toFun IM σ h (m * (π q)⁻¹) ∂(Measure.haar : Measure ↥Q) := fun m => by
    obtain ⟨q₀, rfl⟩ := hπ.surjective m
    rw [hraw, stagesElemPre_toFun]
    change (((Real.sqrt (IQ.delta q₀))⁻¹ : ℝ) : ℂ) •
      ∫ q : ↥Q, (α ((q : G) * ((q₀ : G) * g)) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
        UnitaryInd.toFun IM σ h (π q)⁻¹ ∂Measure.haar = _
    rw [← integral_smul]
    have hstep : ∀ q : ↥Q,
        (((Real.sqrt (IQ.delta q₀))⁻¹ : ℝ) : ℂ) •
          ((α ((q : G) * ((q₀ : G) * g)) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
            UnitaryInd.toFun IM σ h (π q)⁻¹) =
        ((IQ.delta q₀ : ℝ)⁻¹ : ℂ) •
          ((α (((q * q₀ : ↥Q) : G) * g) * ((Real.sqrt (IQ.delta (q * q₀)) : ℝ) : ℂ)) •
            UnitaryInd.toFun IM σ h (π q₀ * (π (q * q₀))⁻¹)) := fun q => by
      have hinv : (π q)⁻¹ = π q₀ * (π (q * q₀))⁻¹ := by
        rw [map_mul, mul_inv_rev, mul_inv_cancel_left]
      rw [hinv, Subgroup.coe_mul, mul_assoc, hδQ_mul, Real.sqrt_mul (hδQ_pos q).le,
        smul_smul, smul_smul]
      congr 1
      have hdp : 0 < IQ.delta q₀ := hδQ_pos q₀
      have hpos : ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hdp).ne'
      have hsq : ((IQ.delta q₀ : ℝ) : ℂ) =
          ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) * ((Real.sqrt (IQ.delta q₀) : ℝ) : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt hdp.le).symm
      push_cast; rw [hsq]; field_simp
    simp_rw [hstep]
    rw [integral_smul,
      TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular
        (μ := (Measure.haar : Measure ↥Q))
        (fun q : ↥Q => (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h (π q₀ * (π q)⁻¹)) q₀]
    have hdp : (IQ.delta q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hδQ_pos q₀).ne'
    have hmod_smul : ∀ v : σ.H,
        ((Measure.modularCharacter q₀ : NNReal) : ℝ) • v = ((IQ.delta q₀ : ℝ) : ℂ) • v :=
      fun v => (Complex.coe_smul (IQ.delta q₀) v).symm
    rw [hmod_smul, smul_smul, inv_mul_cancel₀ hdp, one_smul]
  set Ivec : UnitaryInd.Hil IM σ :=
    ∫ q : ↥Q, (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
      τ.ρ (π q)⁻¹ (h : UnitaryInd.Hil IM σ) ∂(Measure.haar : Measure ↥Q)
  have hint_vec : Integrable (fun q : ↥Q =>
      (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
        τ.ρ (π q)⁻¹ (h : UnitaryInd.Hil IM σ)) (Measure.haar : Measure ↥Q) :=
    (((hαc.comp (continuous_subtypeVal.mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hδQc))).smul
      ((τ.strongCont _).comp (continuous_inv.comp hπ.continuous))).integrable_of_hasCompactSupport
      (((hαs.comp_homeomorph (Homeomorph.mulRight g)).comp_isClosedEmbedding
        hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right)
  refine ext_inner_left ℂ fun v => ?_
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
  | ih w =>
    change ⟪(w : UnitaryInd.Hil IM σ),
        (stagesFibre I hQc hUc hPQ hUP hπ hker σ f g : UnitaryInd.Hil IM σ)⟫_ℂ =
      innerSL ℂ (w : UnitaryInd.Hil IM σ) Ivec
    dsimp only [Ivec]
    rw [← (innerSL ℂ (w : UnitaryInd.Hil IM σ)).integral_comp_comm hint_vec]
    change ⟪(w : UnitaryInd.Hil IM σ),
        (stagesFibre I hQc hUc hPQ hUP hπ hker σ f g : UnitaryInd.Hil IM σ)⟫_ℂ =
      ∫ q : ↥Q, ⟪(w : UnitaryInd.Hil IM σ),
        (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.rho IM σ (π q)⁻¹ (h : UnitaryInd.Hil IM σ)⟫_ℂ ∂Measure.haar
    rw [UniformSpace.Completion.inner_coe, UnitaryInd.inner_def, UnitaryInd.preInner]
    have hker_int : ∀ q : ↥Q,
        ⟪(w : UnitaryInd.Hil IM σ),
          (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
            UnitaryInd.rho IM σ (π q)⁻¹ (h : UnitaryInd.Hil IM σ)⟫_ℂ =
        ∫ kM : ↥IM.K, (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) *
          ⟪UnitaryInd.toFun IM σ w kM, UnitaryInd.toFun IM σ h ((kM : M) * (π q)⁻¹)⟫_ℂ
          ∂Measure.haar := fun q => by
      rw [inner_smul_right, UnitaryInd.rho_coe, UniformSpace.Completion.inner_coe,
        UnitaryInd.inner_def, UnitaryInd.preInner, integral_const_mul]
      rfl
    simp_rw [hker_int]
    have hcont2 : Continuous (Function.uncurry fun (q : ↥Q) (kM : ↥IM.K) =>
        (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) *
          ⟪UnitaryInd.toFun IM σ w kM, UnitaryInd.toFun IM σ h ((kM : M) * (π q)⁻¹)⟫_ℂ) :=
      (((hαc.comp ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (hδQc.comp continuous_fst)))).mul
        (((UnitaryInd.continuous_toFun IM σ w).comp
          (continuous_subtypeVal.comp continuous_snd)).inner
          ((UnitaryInd.continuous_toFun IM σ h).comp
            ((continuous_subtypeVal.comp continuous_snd).mul
              (continuous_inv.comp (hπ.continuous.comp continuous_fst))))))
    have hsupp2 : HasCompactSupport (Function.uncurry fun (q : ↥Q) (kM : ↥IM.K) =>
        (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) *
          ⟪UnitaryInd.toFun IM σ w kM, UnitaryInd.toFun IM σ h ((kM : M) * (π q)⁻¹)⟫_ℂ) := by
      let S2 : Set (↥Q × ↥IM.K) := (Subtype.val ⁻¹' (tsupport α * {g⁻¹})) ×ˢ Set.univ
      have hS2c : IsCompact S2 :=
        (hQc.isClosedEmbedding_subtypeVal.isCompact_preimage
          (hαs.mul isCompact_singleton)).prod isCompact_univ
      refine HasCompactSupport.of_support_subset_isCompact hS2c ?_
      rintro ⟨q, kM⟩ hq
      refine ⟨?_, trivial⟩
      change (q : G) ∈ tsupport α * {g⁻¹}
      have hαne : α ((q : G) * g) ≠ 0 := fun h0 => by
        rw [Function.mem_support, Function.uncurry_apply_pair, h0, zero_mul, zero_mul] at hq
        exact hq rfl
      exact ⟨(q : G) * g, subset_tsupport α hαne, g⁻¹, rfl, by simp⟩
    rw [integral_integral_swap_of_hasCompactSupport hcont2 hsupp2]
    refine integral_congr_ae (.of_forall fun kM => ?_)
    dsimp only
    change ⟪UnitaryInd.toFun IM σ w kM,
        UnitaryInd.toFun IM σ (stagesFibre I hQc hUc hPQ hUP hπ hker σ f g) kM⟫_ℂ = _
    rw [hfib_pt kM]
    have hint_pt : Integrable (fun q : ↥Q =>
        (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h ((kM : M) * (π q)⁻¹)) (Measure.haar : Measure ↥Q) :=
      (((hαc.comp (continuous_subtypeVal.mul continuous_const)).mul
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hδQc))).smul
        ((UnitaryInd.continuous_toFun IM σ h).comp
          (continuous_const.mul
            (continuous_inv.comp hπ.continuous)))).integrable_of_hasCompactSupport
        (((hαs.comp_homeomorph (Homeomorph.mulRight g)).comp_isClosedEmbedding
          hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right)
    change innerSL ℂ (UnitaryInd.toFun IM σ w kM)
        (∫ q : ↥Q, (α ((q : G) * g) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
          UnitaryInd.toFun IM σ h ((kM : M) * (π q)⁻¹) ∂Measure.haar) = _
    rw [← (innerSL ℂ (UnitaryInd.toFun IM σ w kM)).integral_comp_comm hint_pt]
    refine integral_congr_ae (.of_forall fun q => ?_)
    exact inner_smul_right _ _ _

end StagesHelpers

/-- **Induction in stages** (Beuzart-Plessis, Astérisque 418, §2.3; Casselman 1995, §3.1):
for an Iwasawa decomposition `I : IwasawaDecomp G` (`G = P K`), a closed `Q ≥ P`, a closed normal
subgroup `U ≤ P` of `Q`, an open quotient homomorphism `π : Q → M` onto a unimodular group `M`
with kernel `U`, the induced decomposition `IM` of `M = (P/U)(π(K ∩ Q))`, and `σ : UnitaryRep (P/U)`:
`unitaryInd I (σ ∘ π|_P)` is unitarily equivalent to
`unitaryInd (I.of_le Q) ((unitaryInd IM σ) ∘ π)`. -/
theorem unitaryInd_stages (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (σ : UnitaryRep ↥(I.quotientDecomp hQc hPQ hUP hπ hker).P) :
    let IQ := I.of_le hQc hPQ
    let IM := I.quotientDecomp hQc hPQ hUP hπ hker
    let πP : ↥I.P →* ↥IM.P :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
        ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
    let hπPc : Continuous πP :=
      (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
    (unitaryInd I (σ.comap πP hπPc)).IsEquivalent
      (unitaryInd IQ ((unitaryInd IM σ).comap π hπ.continuous)) := by
  intro IQ IM πP hπPc
  let σP : UnitaryRep ↥I.P := σ.comap πP hπPc
  let τ : UnitaryRep M := unitaryInd IM σ
  let τQ : UnitaryRep ↥IQ.P := τ.comap π hπ.continuous
  have : LocallyCompactSpace ↥Q := hQc.locallyCompactSpace
  have : SecondCountableTopology ↥Q := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hδQ_pos : ∀ q : ↥Q, 0 < IQ.delta q := IQ.delta_pos
  have hδQc : Continuous (fun q : ↥Q => IQ.delta q) := IQ.continuous_delta
  have hraw := stagesFibre_apply I hQc hUc hPQ hUP hπ hker σ
  let Φ : UnitaryInd.Pre I σP →ₗᵢ[ℂ] UnitaryInd.Pre IQ τQ :=
    stagesMap I hQc hUc hPQ hUP hπ hker σ
  let μKM : Measure ↥IM.K := Measure.haar
  have hμKM_pos : 0 < (μKM Set.univ).toReal := IM.haar_K_toReal_pos
  let sK : ℝ := (Real.sqrt (μKM Set.univ).toReal)⁻¹
  have hsK : 0 < sK := inv_pos.2 (Real.sqrt_pos.2 hμKM_pos)
  let S := extendPreIsometry Φ
  have hS_int : ∀ g v, S ((unitaryInd I σP).ρ g v) = (unitaryInd IQ τQ).ρ g (S v) :=
    extendPreIsometry_intertwines Φ fun g f => Subtype.ext (funext fun x => by
      change (sK : ℂ) • (stagesFibre I hQc hUc hPQ hUP hπ hker σ
          (UnitaryInd.rightTransLin I σP g f) x : UnitaryInd.Hil IM σ) =
        (sK : ℂ) • (stagesFibre I hQc hUc hPQ hUP hπ hker σ f (x * g) : UnitaryInd.Hil IM σ)
      congr 2; apply Subtype.ext; funext m
      obtain ⟨q, rfl⟩ := hπ.surjective m
      change UnitaryInd.toFun IM σ
          (stagesFibre I hQc hUc hPQ hUP hπ hker σ (UnitaryInd.rightTransLin I σP g f) x) (π q) =
        UnitaryInd.toFun IM σ (stagesFibre I hQc hUc hPQ hUP hπ hker σ f (x * g)) (π q)
      rw [hraw, hraw, UnitaryInd.toFun_rightTransLin, mul_assoc])
  -- Prove `S` is surjective by approximating every `F ∈ Pre IQ τQ` via `stagesElem` + partition
  -- of unity.
  have hsurj : Function.Surjective S := by
    have hcl : IsClosed (Set.range S) := S.isometry.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    refine Set.eq_univ_of_univ_subset ?_
    change (Set.univ : Set (UnitaryInd.Hil IQ τQ)) ⊆ closure (Set.range S)
    have hdense : closure (Set.range ((↑) : UnitaryInd.Pre IQ τQ → UnitaryInd.Hil IQ τQ)) =
        Set.univ := UniformSpace.Completion.denseRange_coe.closure_eq
    rw [← hdense]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨F, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- Step 1: build the right-`K`-invariant cutoff `β₀` with `∫_Q β₀(q k) δ_Q(q) d_L q = 1`.
    have hmk := QuotientGroup.isProperMap_mk_of_isCompact IQ.isCompact_K
    obtain ⟨f0, hf0s, hf0n, hf01⟩ := exists_continuous_nonneg_pos ((1 : G) : G ⧸ IQ.K)
    set F0 : G → ℝ := fun g => f0 (g : G ⧸ IQ.K)
    have hF0c : Continuous F0 := f0.continuous.comp hmk.continuous
    have hF0s : HasCompactSupport F0 :=
      .of_support_subset_isCompact (hmk.isCompact_preimage hf0s) fun _ hx => subset_tsupport f0 hx
    have hF0K : ∀ x, ∀ k ∈ IQ.K, F0 (x * k) = F0 x :=
      fun x k hk => congrArg f0 (QuotientGroup.mk_mul_of_mem x hk)
    set m0 : ℝ := ∫ q : ↥Q, F0 q * IQ.delta q ∂(Measure.haar : Measure ↥Q)
    have hm0 : 0 < m0 :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1)
        ((hF0c.comp continuous_subtypeVal).mul hδQc)
        (hF0s.comp_isClosedEmbedding hQc.isClosedEmbedding_subtypeVal).mul_right
        (fun q => mul_nonneg (hf0n _) (hδQ_pos q).le) (mul_ne_zero hf01 (hδQ_pos 1).ne')
    let β0 : G → ℝ := fun g => m0⁻¹ * F0 g
    have hβ0c : Continuous β0 := continuous_const.mul hF0c
    have hβ0s : HasCompactSupport β0 := hF0s.mul_left
    have hβ0n : ∀ g, 0 ≤ β0 g := fun g => mul_nonneg (inv_nonneg.2 hm0.le) (hf0n _)
    have hβ0K : ∀ g, ∀ k ∈ IQ.K, β0 (g * k) = β0 g := fun g k hk => by
      simp only [β0, hF0K g k hk]
    have hβ0_int : ∀ k : ↥IQ.K,
        ∫ q : ↥Q, β0 ((q : G) * k) * IQ.delta q ∂(Measure.haar : Measure ↥Q) = 1 := fun k => by
      have : (fun q : ↥Q => β0 ((q : G) * k) * IQ.delta q) =
          fun q : ↥Q => m0⁻¹ * (F0 q * IQ.delta q) := funext fun q => by
        rw [hβ0K q k k.property]; simp only [β0, mul_assoc]
      rw [this, integral_const_mul, inv_mul_cancel₀ hm0.ne']
    set B0 : ℝ := ∫ q : ↥Q, β0 q * Real.sqrt (IQ.delta q) ∂(Measure.haar : Measure ↥Q)
    have hB0 : 0 ≤ B0 := integral_nonneg fun q => mul_nonneg (hβ0n q) (Real.sqrt_nonneg _)
    set MK : ℝ := Real.sqrt ((Measure.haar : Measure ↥IQ.K).real Set.univ)
    have hMK : 0 ≤ MK := Real.sqrt_nonneg _
    set δ : ℝ := ε / ((B0 + 1) * (MK + 1))
    have hδp : 0 < δ := div_pos hε (mul_pos (by linarith) (by linarith))
    -- Step 2: approximate `β0 • F` on `tsupport β0` by `∑ αᵢ • hᵢ` (`hᵢ ∈ Pre IM σ`).
    obtain ⟨n, α, h, hprop, happrox⟩ := exists_approx_of_dense hβ0c hβ0s hβ0n
      (UnitaryInd.continuous_toFun IQ τQ F) UniformSpace.Completion.denseRange_coe hδp
    choose hpre hhpre using fun i => (hprop i).2.2
    choose fi hfi using fun i => stagesElem I hQc hUc hPQ hUP hπ hker σ (α i) (hprop i).1
      (HasCompactSupport.of_support_subset_isCompact hβ0s
        ((subset_tsupport (α i)).trans (hprop i).2.1)) (hpre i)
    let fSum : UnitaryInd.Pre I σP := (sK⁻¹ : ℂ) • ∑ i : Fin n, fi i
    let xSum : (unitaryInd I σP).H := (fSum : UnitaryInd.Hil I σP)
    let yF : (unitaryInd IQ τQ).H := (F : UnitaryInd.Hil IQ τQ)
    let ySum : (unitaryInd IQ τQ).H := (Φ fSum : UnitaryInd.Hil IQ τQ)
    refine ⟨S xSum, ⟨xSum, rfl⟩, ?_⟩
    have hS_eq : S xSum = ySum := extendPreIsometry_coe Φ fSum
    change dist yF (S xSum) < ε
    rw [hS_eq, dist_comm, dist_eq_norm]
    change ‖(Φ fSum : UnitaryInd.Hil IQ τQ) - (F : UnitaryInd.Hil IQ τQ)‖ < ε
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
    refine (UnitaryInd.norm_le_of_forall_mem_K IQ τQ (f := Φ fSum - F) (mul_nonneg hB0 hδp.le)
      fun k => ?_).trans_lt ?_
    · -- Pointwise bound `‖(Φ fSum)(k) - F(k)‖ ≤ B0 * δ` for `k ∈ K`.
      have hΦsum : UnitaryInd.toFun IQ τQ (Φ fSum) k =
          ∫ q : ↥Q, ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
            τ.ρ (π q)⁻¹ (∑ i : Fin n, α i ((q : G) * k) • h i) ∂(Measure.haar : Measure ↥Q) := by
        change UnitaryInd.toFun IQ τQ (Φ ((sK⁻¹ : ℂ) • ∑ i, fi i)) k = _
        rw [map_smul, map_sum]
        simp only [UnitaryInd.toFun_smul, Pi.smul_apply]
        have hsum_val : UnitaryInd.toFun IQ τQ (∑ i : Fin n, Φ (fi i)) k =
            ∑ i : Fin n, (sK : ℂ) •
              (stagesFibre I hQc hUc hPQ hUP hπ hker σ (fi i) k : UnitaryInd.Hil IM σ) := by
          have : ∀ s : Finset (Fin n), UnitaryInd.toFun IQ τQ (∑ i ∈ s, Φ (fi i)) k =
              ∑ i ∈ s, UnitaryInd.toFun IQ τQ (Φ (fi i)) k := fun s => by
            induction s using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, UnitaryInd.toFun_add,
                Pi.add_apply, ih]
          exact this Finset.univ
        rw [hsum_val, ← Finset.smul_sum]
        change (sK⁻¹ : ℂ) • (sK : ℂ) •
          (∑ i : Fin n, (stagesFibre I hQc hUc hPQ hUP hπ hker σ (fi i) k :
            UnitaryInd.Hil IM σ)) = _
        rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hsK.ne'), one_smul]
        simp_rw [hfi]
        change ∑ i : Fin n, ∫ q : ↥Q, (α i ((q : G) * k) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
            τ.ρ (π q)⁻¹ (hpre i : UnitaryInd.Hil IM σ) ∂(Measure.haar : Measure ↥Q) = _
        rw [← integral_finsetSum Finset.univ]
        · refine integral_congr_ae (.of_forall fun q => ?_)
          dsimp only
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hhpre i, map_smul, smul_smul, mul_comm]
        · intro i _
          have hαis : HasCompactSupport (α i) :=
            HasCompactSupport.of_support_subset_isCompact hβ0s
              ((subset_tsupport (α i)).trans (hprop i).2.1)
          exact ((((hprop i).1.comp (continuous_subtypeVal.mul continuous_const)).mul
            (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hδQc))).smul
            ((τ.strongCont _).comp (continuous_inv.comp hπ.continuous))).integrable_of_hasCompactSupport
            (((hαis.comp_homeomorph (Homeomorph.mulRight (k : G))).comp_isClosedEmbedding
              hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right)
      have hFmul : ∀ q : ↥Q, UnitaryInd.toFun IQ τQ F ((q : G) * k) =
          ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) • τ.ρ (π q) (UnitaryInd.toFun IQ τQ F k) :=
        fun q => UnitaryInd.apply_mul_of_mem IQ τQ (UnitaryInd.toFun_mem IQ τQ F) q k
      have hptF : ∀ q : ↥Q,
          ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
            τ.ρ (π q)⁻¹ ((β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k)) =
          (β0 ((q : G) * k) * IQ.delta q : ℝ) • UnitaryInd.toFun IQ τQ F k := fun q => by
        rw [hFmul q, map_smul, map_smul]
        have hinv : τ.ρ (π q)⁻¹ (τ.ρ (π q) (UnitaryInd.toFun IQ τQ F k)) =
            UnitaryInd.toFun IQ τQ F k := by
          change (τ.ρ (π q)⁻¹ * τ.ρ (π q)) _ = _; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        have hsc : ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) * (β0 ((q : G) * k) : ℂ) *
            ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) =
            ((β0 ((q : G) * k) * IQ.delta q : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          calc Real.sqrt (IQ.delta q) * β0 ((q : G) * k) * Real.sqrt (IQ.delta q)
              = β0 ((q : G) * k) * (Real.sqrt (IQ.delta q) * Real.sqrt (IQ.delta q)) := by ring
            _ = β0 ((q : G) * k) * IQ.delta q := by rw [Real.mul_self_sqrt (hδQ_pos q).le]
        rw [hinv, smul_smul, smul_smul]
        exact (congrArg (· • UnitaryInd.toFun IQ τQ F k) hsc).trans (Complex.coe_smul _ _)
      have hFk : UnitaryInd.toFun IQ τQ F k =
          ∫ q : ↥Q, ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
            τ.ρ (π q)⁻¹ ((β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k))
            ∂(Measure.haar : Measure ↥Q) := by
        simp_rw [hptF]
        rw [integral_smul_const, hβ0_int k, one_smul]
      have hdiff_int : UnitaryInd.toFun IQ τQ (Φ fSum - F) k =
          ∫ q : ↥Q, ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
            τ.ρ (π q)⁻¹ ((∑ i : Fin n, α i ((q : G) * k) • h i) -
              (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k))
            ∂(Measure.haar : Measure ↥Q) := by
        rw [UnitaryInd.toFun_sub, Pi.sub_apply, hΦsum, hFk]
        have hint1 : Integrable (fun q : ↥Q => ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
            τ.ρ (π q)⁻¹ (∑ i : Fin n, α i ((q : G) * k) • h i)) (Measure.haar : Measure ↥Q) := by
          have : (fun q : ↥Q => ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
              τ.ρ (π q)⁻¹ (∑ i : Fin n, α i ((q : G) * k) • h i)) =
            fun q : ↥Q => ∑ i : Fin n, (α i ((q : G) * k) * ((Real.sqrt (IQ.delta q) : ℝ) : ℂ)) •
              τ.ρ (π q)⁻¹ (h i) := funext fun q => by
            rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_smul, mul_comm]
          rw [this]
          refine integrable_finsetSum _ fun i _ => ?_
          have hαis : HasCompactSupport (α i) :=
            HasCompactSupport.of_support_subset_isCompact hβ0s
              ((subset_tsupport (α i)).trans (hprop i).2.1)
          exact ((((hprop i).1.comp (continuous_subtypeVal.mul continuous_const)).mul
            (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hδQc))).smul
            ((τ.strongCont _).comp (continuous_inv.comp hπ.continuous))).integrable_of_hasCompactSupport
            (((hαis.comp_homeomorph (Homeomorph.mulRight (k : G))).comp_isClosedEmbedding
              hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right)
        have hint2 : Integrable (fun q : ↥Q => ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
            τ.ρ (π q)⁻¹ ((β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k)))
            (Measure.haar : Measure ↥Q) := by
          have hpt : (fun q : ↥Q => ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
              τ.ρ (π q)⁻¹ ((β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k))) =
            fun q : ↥Q => (β0 ((q : G) * k) * IQ.delta q : ℝ) • UnitaryInd.toFun IQ τQ F k :=
            funext hptF
          rw [hpt]
          exact (((hβ0c.comp (continuous_subtypeVal.mul continuous_const)).mul
            hδQc).smul continuous_const).integrable_of_hasCompactSupport
            (((hβ0s.comp_homeomorph (Homeomorph.mulRight (k : G))).comp_isClosedEmbedding
              hQc.isClosedEmbedding_subtypeVal).mul_right.smul_right)
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (.of_forall fun q => ?_)
        dsimp only
        rw [← smul_sub, ← map_sub]
      rw [hdiff_int]
      have hBint : Integrable (fun q : ↥Q => β0 q * Real.sqrt (IQ.delta q) * δ)
          (Measure.haar : Measure ↥Q) :=
        (((hβ0c.comp continuous_subtypeVal).mul
          (Real.continuous_sqrt.comp hδQc)).mul
          continuous_const).integrable_of_hasCompactSupport
          ((hβ0s.comp_isClosedEmbedding hQc.isClosedEmbedding_subtypeVal).mul_right.mul_right)
      calc ‖∫ q : ↥Q, ((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
              τ.ρ (π q)⁻¹ ((∑ i : Fin n, α i ((q : G) * k) • h i) -
                (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k))
              ∂Measure.haar‖
          ≤ ∫ q : ↥Q, ‖((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
              τ.ρ (π q)⁻¹ ((∑ i : Fin n, α i ((q : G) * k) • h i) -
                (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k))‖
              ∂Measure.haar := norm_integral_le_integral_norm _
        _ ≤ ∫ q : ↥Q, β0 q * Real.sqrt (IQ.delta q) * δ ∂Measure.haar := by
            refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hBint
              (.of_forall fun q => ?_)
            dsimp only
            have hnorm_q : ‖((Real.sqrt (IQ.delta q) : ℝ) : ℂ) •
                τ.ρ (π q)⁻¹ ((∑ i : Fin n, α i ((q : G) * k) • h i) -
                  (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k))‖ =
                Real.sqrt (IQ.delta q) *
                  ‖(∑ i : Fin n, α i ((q : G) * k) • h i) -
                    (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k)‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              congr 1
              exact τ.isUnitary.norm_map (π q)⁻¹ _
            rw [hnorm_q]
            have ha : ‖(∑ i : Fin n, α i ((q : G) * k) • h i) -
                (β0 ((q : G) * k) : ℂ) • UnitaryInd.toFun IQ τQ F ((q : G) * k)‖ ≤ β0 q * δ :=
              (happrox ((q : G) * k)).trans_eq (by rw [hβ0K q k k.property])
            calc Real.sqrt (IQ.delta q) * ‖_‖
                ≤ Real.sqrt (IQ.delta q) * (β0 q * δ) :=
                  mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
              _ = β0 q * Real.sqrt (IQ.delta q) * δ := by ring
        _ = B0 * δ := integral_mul_const _ _
    · -- `B0 * δ * MK < ε`
      have hden : 0 < (B0 + 1) * (MK + 1) := mul_pos (by linarith) (by linarith)
      have hnum : B0 * MK < (B0 + 1) * (MK + 1) := by nlinarith
      calc B0 * δ * MK = (B0 * MK) * ε / ((B0 + 1) * (MK + 1)) := by dsimp [δ]; ring
        _ < ((B0 + 1) * (MK + 1)) * ε / ((B0 + 1) * (MK + 1)) := by gcongr
        _ = ε := mul_div_cancel_left₀ ε hden.ne'
  exact ⟨LinearIsometryEquiv.ofSurjective S hsurj, hS_int⟩

/-- **Induction in stages for arbitrary compact subgroups `KQ`, `KM`**: given `IQ'` with `IQ'.P = Q`
and `IM'` with `IM'.P = (P.subgroupOf Q).map π`, `unitaryInd I (σ ∘ π|_P)` is unitarily equivalent
to `unitaryInd IQ' ((unitaryInd IM' σ) ∘ π)`. -/
theorem unitaryInd_stages_of_iwasawaDecomp (I : IwasawaDecomp G) {Q U : Subgroup G}
    (hQc : IsClosed (Q : Set G)) (hUc : IsClosed (U : Set G))
    (hPQ : I.P ≤ Q) (hUP : U ≤ I.P)
    {π : ↥Q →* M} (hπ : IsOpenQuotientMap π) (hker : ∀ q : ↥Q, π q = 1 ↔ (q : G) ∈ U)
    (IQ' : IwasawaDecomp G) (hIQ' : IQ'.P = Q)
    (IM' : IwasawaDecomp M) (hIM' : IM'.P = (I.P.subgroupOf Q).map π)
    (σ : UnitaryRep ↥IM'.P) :
    let πP : ↥I.P →* ↥IM'.P :=
      (π.comp (Subgroup.inclusion hPQ)).codRestrict _ fun x =>
        hIM'.symm ▸ ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩
    let hπPc : Continuous πP :=
      (hπ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
    let πQ : ↥IQ'.P →* M := π.comp (subgroupEquivOfEqCME hIQ').toMonoidHom
    let hπQc : Continuous πQ := hπ.continuous.comp (subgroupEquivOfEqCME hIQ').continuous
    (unitaryInd I (σ.comap πP hπPc)).IsEquivalent
      (unitaryInd IQ' ((unitaryInd IM' σ).comap πQ hπQc)) := by
  intro πP hπPc πQ hπQc
  let IQ := I.of_le hQc hPQ
  let IM := I.quotientDecomp hQc hPQ hUP hπ hker
  let ePM : ↥IM.P ≃ₜ* ↥IM'.P := subgroupEquivOfEqCME hIM'.symm
  let σ₀ : UnitaryRep ↥IM.P := σ.comap ePM.toMonoidHom ePM.continuous
  have h1 := unitaryInd_stages I hQc hUc hPQ hUP hπ hker σ₀
  have hM : (unitaryInd IM σ₀).IsEquivalent (unitaryInd IM' σ) := by
    have hK := unitaryInd_isEquivalent_of_P_eq (I := IM) (J := IM') hIM'.symm σ₀
    refine hK.trans (unitaryInd_isEquivalent_of_isEquivalent IM' ⟨LinearIsometryEquiv.refl ℂ σ.H,
      fun p v => ?_⟩)
    change σ.ρ (ePM (ePM.symm p)) v = σ.ρ p v
    rw [ePM.apply_symm_apply]
  have hM_comap : ((unitaryInd IM σ₀).comap π hπ.continuous).IsEquivalent
      ((unitaryInd IM' σ).comap π hπ.continuous) := by
    obtain ⟨U, hU⟩ := hM
    exact ⟨U, fun q v => hU (π q) v⟩
  have h2 := unitaryInd_isEquivalent_of_isEquivalent IQ hM_comap
  have h3 := unitaryInd_isEquivalent_of_P_eq (I := IQ) (J := IQ') hIQ'.symm
    ((unitaryInd IM' σ).comap π hπ.continuous)
  have h4 : (((unitaryInd IM' σ).comap π hπ.continuous).comap
      (subgroupEquivOfEqCME hIQ').toMonoidHom (subgroupEquivOfEqCME hIQ').continuous).IsEquivalent
      ((unitaryInd IM' σ).comap πQ hπQc) :=
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
  exact h1.trans (h2.trans (h3.trans (unitaryInd_isEquivalent_of_isEquivalent IQ' h4)))

end Stages

end GSpinGGP
