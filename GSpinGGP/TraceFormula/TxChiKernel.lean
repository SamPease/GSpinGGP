/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.TxHarmonic
import GSpinGGP.TraceFormula.TxChiCut
import GSpinGGP.TraceFormula.TxSlices

/-!
# The kernel of `J^A` on `T_x` with central character

Let `χ` be a central character of `G(F)`, with factors `χ_W`, `χ_V = χ_W⁻¹` on `F^×`, and let
`f₁`, `f₂` be strongly cuspidal functions on `T_x(F)`, equivariant for `χ_W`, `χ_V` and supported in
`F^× Ω''` (`IsDiagProductDomain`, `IsDiagScalarDomain`).  This file gives the convergence and the
geometric expansion of

`∫_{T_x(F)/F^×} ∫_{T_x(F)/F^×} f₁(q⁻¹ t q) f₂(t) dt dq`,

from Beuzart-Plessis, Astérisque 418, Theorem 5.5.1 (ii) and (iv), p. 116, for the functions
`1_{Ω''} f₁`, `1_{Ω''} f₂ ∈ C_c^∞(T_x(F))` (`bp_thm_5_5_1_ii_tx`, `bp_thm_5_5_1_iv_tx_ell`).  Both
sides for `1_{Ω''} fᵢ` are `vol(C)` times the sides for `fᵢ`.

* `txKernelChi`: the inner integral.
* `txEllInt`, `TxEllIntegrable`: `Σ_S |W(T_x, S)|⁻¹ ∫_{S(F)/F^×} D^{T_x}(s) a(s) b(s) ds`, `S` over
  the elliptic maximal tori of `T_x` up to conjugacy, and its convergence.
* `txKernelChi_spec`: the kernel is integrable, `txEllInt` converges for `a = θ_{f₁}`, `b = θ_{f₂}`,
  and the two are equal.
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-! ## Definitions -/

/-- **`Σ_S |W(T_x, S)|⁻¹ ∫_{S(F)/F^×} D^{T_x}(s) a(s) b(s) ds`**, `S` over the `T_x(F)`-conjugacy
classes of elliptic maximal tori of `T_x`, for the measures of mass `1` on `S(F)/F^×`: the geometric
side of Beuzart-Plessis, Astérisque 418, Theorem 5.5.1 (iv), p. 116, for `T_x` modulo `F^×`.  For
`a b` invariant under `F^×` the integrand does not depend on the representative.

Non-archimedean only through the binder of `txWeylCardOf`; the real counterpart is the same
expression. -/
def txEllInt {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) (x : ↥(GSpin d.QW)) (a b : ↥(d.torusOf x) → ℂ) : ℂ :=
  letI : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
  haveI : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
  ∑' c : d.TxEllTorusClass x, ((d.txWeylCardOf x (Quot.out c).val : ℂ))⁻¹ *
    ∫ q : d.TorusQuot (Quot.out c).val,
      d.txExt x (fun t => (weylDisc (d.lieTx x)
        ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℂ) * a t * b t)
        ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) ∂(probHaar _)

/-- Every integral in `txEllInt x a b` converges absolutely.

Unified: stated over every local field. -/
def TxEllIntegrable (d : GGPData F) (x : ↥(GSpin d.QW)) (a b : ↥(d.torusOf x) → ℂ) : Prop :=
  letI : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
  haveI : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
  ∀ c : d.TxEllTorusClass x, Integrable (fun q : d.TorusQuot (Quot.out c).val =>
      d.txExt x (fun t => (weylDisc (d.lieTx x)
        ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℂ) * a t * b t)
        ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW))) (probHaar _)

/-- **`∫_{T_x(F)/F^×} f₁(q⁻¹ t q) f₂(t) dt`**, the kernel of `J^A` on `T_x` (Beuzart-Plessis,
Astérisque 418, §5.5, p. 115) for `f₁`, `f₂` with inverse central characters on `F^×`; the integrand
then does not depend on the representative `t`.

Non-archimedean only through the normalization of the measure `txQuotMeasure`; the real counterpart
is the same integral. -/
def txKernelChi {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) (x : ↥(GSpin d.QW)) (f₁ f₂ : ↥(d.torusOf x) → ℂ)
    (q : d.TorusQuot (d.torusOf x)) : ℂ :=
  ∫ t : d.TorusQuot (d.torusOf x),
    f₁ ((Quotient.out q)⁻¹ * Quotient.out t * Quotient.out q) * f₂ (Quotient.out t)
      ∂(d.txQuotMeasure x)

variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-! ## Products of functions with inverse central characters -/

section Invariant

variable {χ : CentralCharOn d} {a b : ↥(d.torusOf x) → ℂ}

/-- `a b` is invariant under `F^×` for `a`, `b` equivariant for `χ_W`, `χ_V`. -/
theorem mul_txScalar_invariant (ha : d.IsTxChiEquivariant x χ.chiW a)
    (hb : d.IsTxChiEquivariant x χ.chiV b) (c : Fˣ) (s t : ↥(d.torusOf x)) :
    a (d.txScalar x c * s) * b (d.txScalar x c * t) = a s * b t := by
  have h : (((χ.chiW c)⁻¹ : Circle) : ℂ) * (((χ.chiV c)⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← mul_inv, χ.chiW_mul_chiV, inv_one, Circle.coe_one]
  rw [ha c s, hb c t, mul_mul_mul_comm, h, one_mul]

/-- `D^{T_x} a b` is invariant under `F^×` for `a`, `b` equivariant for `χ_W`, `χ_V`. -/
theorem weylDisc_mul_mul_txScalar_invariant (ha : d.IsTxChiEquivariant x χ.chiW a)
    (hb : d.IsTxChiEquivariant x χ.chiV b) (c : Fˣ) (t : ↥(d.torusOf x)) :
    (weylDisc (d.lieTx x) ((d.txAmbEquiv x (d.txScalar x c * t) : ↥(d.txAmb x)) :
        (CliffordAlgebra d.QW)ˣ) : ℂ) * a (d.txScalar x c * t) * b (d.txScalar x c * t) =
      (weylDisc (d.lieTx x) ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℂ) *
        a t * b t := by
  rw [mul_assoc, mul_txScalar_invariant ha hb, map_mul, Subgroup.coe_mul,
    weylDisc_units_central_mul (d.lieTx x) _ _ fun z => (Algebra.commutes (c : F) z), mul_assoc]

variable [IsUltrametricDist F]

/-- **`θ_{f₁} θ_{f₂}` is measurable on `T_x(F)/F^×`**: it is the integral over
`(q₁, q₂) ∈ (T_x(F)/F^×)²` of `f₁(q₁⁻¹ t q₁) f₂(q₂⁻¹ t q₂)`, which is continuous in
`(t, q₁, q₂) ∈ (T_x(F)/F^×)³`. -/
theorem stronglyMeasurable_txThetaEll_mul_out {f₁ f₂ : ↥(d.torusOf x) → ℂ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (h₁ : d.IsTxChiEquivariant x χ.chiW f₁)
    (h₂ : d.IsTxChiEquivariant x χ.chiV f₂) :
    StronglyMeasurable fun q : d.TorusQuot (d.torusOf x) =>
      d.txThetaEll x f₁ (Quotient.out q) * d.txThetaEll x f₂ (Quotient.out q) := by
  let Q := d.TorusQuot (d.torusOf x)
  have : SecondCountableTopology Q := QuotientGroup.instSecondCountableTopology _
  let φ : ↥(d.torusOf x) × (Q × Q) → ℂ := fun p =>
    d.txOrbitFn x f₁ p.1 p.2.1 * d.txOrbitFn x f₂ p.1 p.2.2
  have hφ : Continuous φ :=
    ((continuous_uncurry_txOrbitFn hf₁).comp (by fun_prop :
      Continuous fun p : ↥(d.torusOf x) × (Q × Q) => (p.1, p.2.1))).mul
    ((continuous_uncurry_txOrbitFn hf₂).comp (by fun_prop :
      Continuous fun p : ↥(d.torusOf x) × (Q × Q) => (p.1, p.2.2)))
  have hinv : ∀ (c : Fˣ) t r, φ (d.txScalar x c * t, r) = φ (t, r) := by
    rintro c t ⟨q₁, q₂⟩
    induction q₁ using QuotientGroup.induction_on with | H y₁ => ?_
    induction q₂ using QuotientGroup.induction_on with | H y₂ => ?_
    have e : ∀ y : ↥(d.torusOf x), y⁻¹ * (d.txScalar x c * t) * y =
        d.txScalar x c * (y⁻¹ * t * y) := fun y => by
      rw [← mul_assoc, ← (d.txScalar_commute c y⁻¹).eq, mul_assoc, mul_assoc, mul_assoc]
    change f₁ (y₁⁻¹ * _ * y₁) * f₂ (y₂⁻¹ * _ * y₂) = f₁ (y₁⁻¹ * t * y₁) * f₂ (y₂⁻¹ * t * y₂)
    rw [e, e, mul_txScalar_invariant h₁ h₂]
  let ψ : Q × (Q × Q) → ℂ := fun p => φ (Quotient.out p.1, p.2)
  have hψ : Continuous ψ := by
    have hq : IsOpenQuotientMap (Prod.map QuotientGroup.mk id :
        ↥(d.torusOf x) × (Q × Q) → Q × (Q × Q)) :=
      QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    refine hq.isQuotientMap.continuous_iff.2 (hφ.congr fun p => ?_)
    exact (apply_out_mk_of_invariant (φ := fun t => φ (t, p.2)) (fun c t => hinv c t p.2) p.1).symm
  convert hψ.stronglyMeasurable.integral_prod_right'
    (ν := (d.txQuotMeasure x).prod (d.txQuotMeasure x)) using 2 with q
  exact (integral_prod_mul (d.txOrbitFn x f₁ (Quotient.out q))
    (d.txOrbitFn x f₂ (Quotient.out q))).symm

end Invariant

variable [IsUltrametricDist F]

/-! ## The two sides for `1_{Ω''} f₁`, `1_{Ω''} f₂` -/

section Spec

variable {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
  {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
  {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
  {χ : CentralCharOn d} {f₁ f₂ : ↥(d.torusOf x) → ℂ}

/-- The kernel of `1_{Ω''} f₁`, `1_{Ω''} f₂` over `T_x(F)` is `vol(C)` times the kernel of `f₁`,
`f₂` over `T_x(F)/F^×`. -/
private theorem integral_kernel_indicator (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂)
    (hfc : d.HasCompactSupportModTxScalars x f₂)
    (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'')
    (q : d.TorusQuot (d.torusOf x)) :
    ∫ g : ↥(d.torusOf x), Ω''.indicator f₁ ((Quotient.out q)⁻¹ * g * Quotient.out q) *
        Ω''.indicator f₂ g ∂Measure.haar =
      (d.txCutVol x C : ℂ) * d.txKernelChi x f₁ f₂ q := by
  classical
  set y : ↥(d.torusOf x) := Quotient.out q with hy
  have hmem : ∀ t : ↥(d.torusOf x), t ∈ Ω'' → y⁻¹ * t * y ∈ Ω'' := fun t ht => by
    simpa using hp.conj_mem_right y⁻¹ t ht
  have e : (fun g => Ω''.indicator f₁ (y⁻¹ * g * y) * Ω''.indicator f₂ g) =
      Ω''.indicator fun t => f₁ (y⁻¹ * t * y) * f₂ t := by
    funext t
    by_cases ht : t ∈ Ω''
    · simp [ht, hmem t ht]
    · simp [ht]
  rw [e]
  refine integral_indicator_eq hp hc
    ((hf₁.comp (by fun_prop : Continuous fun t => y⁻¹ * t * y)).mul hf₂) (fun c t => ?_) ?_
    fun t ht => hs₂ t (right_ne_zero_of_mul ht)
  · rw [show y⁻¹ * (d.txScalar x c * t) * y = d.txScalar x c * (y⁻¹ * t * y) by
      rw [← mul_assoc, ← (d.txScalar_commute c y⁻¹).eq, mul_assoc, mul_assoc, mul_assoc]]
    exact mul_txScalar_invariant h₁ h₂ c _ _
  · obtain ⟨K, hK, hfK⟩ := hfc
    exact ⟨K, hK, fun t ht => hfK (right_ne_zero_of_mul ht)⟩

/-- `D^{T_x} θ_{1_{Ω''} f₁} θ_{1_{Ω''} f₂} = 1_{Ω''} D^{T_x} θ_{f₁} θ_{f₂}`. -/
private theorem txEllIntegrand_indicator
    (hconj : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'') :
    d.txEllIntegrand x (Ω''.indicator f₁) (Ω''.indicator f₂) =
      Ω''.indicator (d.txEllIntegrand x f₁ f₂) := by
  funext t
  by_cases ht : t ∈ Ω'' <;> simp [txEllIntegrand, txThetaEll_indicator hconj, ht]

/-- `t ↦ D^{T_x}(t) θ_{f₁}(t) θ_{f₂}(t)` is measurable on `S(F)/F^×`, `S ⊆ T_x`, if its absolute
value is: it is `|D^{T_x} θ_{f₁} θ_{f₂}|` times the phase of `θ_{f₁} θ_{f₂}`, which is measurable on
`T_x(F)/F^×`. -/
private theorem aestronglyMeasurable_txExt_txEllIntegrand {S : Subgroup ↥(GSpin d.QW)}
    [MeasurableSpace (d.TorusQuot S)] [BorelSpace (d.TorusQuot S)] (hS : S ≤ d.torusOf x)
    {μ : Measure (d.TorusQuot S)} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂)
    (hn : AEStronglyMeasurable (fun q : d.TorusQuot S =>
      ‖d.txExt x (d.txEllIntegrand x f₁ f₂) ((Quotient.out q : ↥S) : ↥(GSpin d.QW))‖) μ) :
    AEStronglyMeasurable (fun q : d.TorusQuot S =>
      d.txExt x (d.txEllIntegrand x f₁ f₂) ((Quotient.out q : ↥S) : ↥(GSpin d.QW))) μ := by
  let θθ : ↥(d.torusOf x) → ℂ := fun t => d.txThetaEll x f₁ t * d.txThetaEll x f₂ t
  -- `S(F)/F^× → T_x(F)/F^×` is continuous
  let j : d.TorusQuot S → d.TorusQuot (d.torusOf x) := fun q =>
    QuotientGroup.mk ⟨(Quotient.out q : ↥S), hS (Quotient.out q : ↥S).property⟩
  have hj : Continuous j := by
    refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
      ((QuotientGroup.continuous_mk.comp (continuous_subtypeVal.subtype_mk
        fun s : ↥S => hS s.property)).congr fun s => ?_)
    obtain ⟨⟨h, hh⟩, he⟩ := QuotientGroup.mk_out_eq_mul (d.scalarsIn S) s
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hh
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨c, hc.trans ?_⟩)
    have he' := congrArg (Subtype.val : ↥S → ↥(GSpin d.QW)) he
    change (h : ↥(GSpin d.QW)) = (s : ↥(GSpin d.QW))⁻¹ *
      ((Quotient.out (QuotientGroup.mk s : d.TorusQuot S) : ↥S) : ↥(GSpin d.QW))
    exact eq_inv_mul_of_mul_eq he'.symm
  have hθ := (stronglyMeasurable_txThetaEll_mul_out hf₁ hf₂ h₁ h₂).comp_measurable hj.measurable
  have hinv : ∀ (c : Fˣ) t, θθ (d.txScalar x c * t) = θθ t := fun c t =>
    mul_txScalar_invariant (txThetaEll_txScalar_mul h₁) (txThetaEll_txScalar_mul h₂) c t t
  -- the phase
  have hph : ∀ t, d.txEllIntegrand x f₁ f₂ t =
      (‖d.txEllIntegrand x f₁ f₂ t‖ : ℂ) * (θθ t / (‖θθ t‖ : ℂ)) := fun t => by
    have h0 : 0 ≤ weylDisc (d.lieTx x)
        ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) := by
      unfold weylDisc; split_ifs <;> simp [absF_nonneg]
    rw [txEllIntegrand, mul_assoc]
    change _ * θθ t = (‖_ * θθ t‖ : ℂ) * _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Complex.ofReal_mul]
    by_cases h : θθ t = 0
    · simp [h]
    · rw [mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
  refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable hn).mul
    (hθ.measurable.div (Complex.measurable_ofReal.comp
      hθ.measurable.norm)).aestronglyMeasurable).congr (.of_forall fun q => ?_)
  have e := apply_out_mk_of_invariant hinv
    ⟨(Quotient.out q : ↥S), hS (Quotient.out q : ↥S).property⟩
  have e' : ∀ φ, d.txExt x φ ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) =
      φ ⟨(Quotient.out q : ↥S), hS (Quotient.out q : ↥S).property⟩ := fun φ =>
    txExt_of_mem φ ⟨(Quotient.out q : ↥S), hS (Quotient.out q : ↥S).property⟩
  change (‖d.txExt x _ _‖ : ℂ) * (θθ (Quotient.out (j q)) / (‖θθ (Quotient.out (j q))‖ : ℂ)) = _
  rw [show θθ (Quotient.out (j q)) = _ from e, e', ← hph]
  exact (e' _).symm

/-- `θ_f(t) ≠ 0` only on `F^× Ω''` if `f` is supported there. -/
theorem mem_txSat_of_txThetaEll_ne_zero
    (hconj : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'') {f : ↥(d.torusOf x) → ℂ}
    (hs : ∀ t, f t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') {t : ↥(d.torusOf x)}
    (ht : d.txThetaEll x f t ≠ 0) : (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' := by
  by_contra hn
  refine ht (integral_eq_zero_of_ae (.of_forall fun q => ?_))
  induction q using QuotientGroup.induction_on with | H y => ?_
  by_contra hne
  obtain ⟨c, hc⟩ := coe_mem_txSat_iff.1 (hs _ hne)
  refine hn (coe_mem_txSat_iff.2 ⟨c, ?_⟩)
  have h := hconj y _ hc
  rwa [← mul_assoc, ← mul_assoc, ← mul_assoc, ← (d.txScalar_commute c y).eq,
    mul_assoc (d.txScalar x c), mul_inv_cancel, mul_one, mul_inv_cancel_right] at h

/-- **Convergence and geometric expansion of `J^A` on `T_x` with central character**
(Beuzart-Plessis, Astérisque 418, Theorem 5.5.1 (ii) and (iv), p. 116): for `f₁`, `f₂` strongly
cuspidal, equivariant for `χ_W`, `χ_V = χ_W⁻¹`, and `f₂` supported in `F^× Ω''`, the kernel
`q ↦ ∫_{T_x/F^×} f₁(q⁻¹ t q) f₂(t) dt` is integrable on `T_x(F)/F^×`, the integrals of
`D^{T_x} θ_{f₁} θ_{f₂}` over the elliptic maximal tori modulo `F^×` converge, and
`∫_{T_x/F^×} ∫_{T_x/F^×} f₁(q⁻¹ t q) f₂(t) dt dq =
  Σ_S |W(T_x, S)|⁻¹ ∫_{S/F^×} D^{T_x} θ_{f₁} θ_{f₂}`.

The source is applied to `1_{Ω''} f₁`, `1_{Ω''} f₂ ∈ C_c^∞(T_x(F))`; both sides are then `vol(C)`
times the sides above.

Non-archimedean, as `Ω''` is open and closed.  Real counterpart: the same statement for Schwartz
functions modulo `F^×`, with a smooth cutoff in place of `1_{Ω''}`. -/
theorem txKernelChi_spec
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty)
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (h₁ : f₁ ∈ d.TxScuspTestFn x χ.chiW) (h₂ : f₂ ∈ d.TxScuspTestFn x χ.chiV)
    (hs₂ : ∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') :
    Integrable (d.txKernelChi x f₁ f₂) (d.txQuotMeasure x) ∧
      d.TxEllIntegrable x (d.txThetaEll x f₁) (d.txThetaEll x f₂) ∧
      ∫ q, d.txKernelChi x f₁ f₂ q ∂(d.txQuotMeasure x) =
        d.txEllInt x (d.txThetaEll x f₁) (d.txThetaEll x f₂) := by
  let _ : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
  have hv := txCutVol_pos (d := d) (x := x) hc.isOpen_scalars hc.isCompact_scalars
  set v := d.txCutVol x C
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  -- the functions `1_{Ω''} fᵢ` satisfy the hypotheses of the source
  have hg₁ := hp.indicator_mem_testFunctions h₁.1 h₁.2.2.1
  have hg₂ := hp.indicator_mem_testFunctions h₂.1 h₂.2.2.1
  have hsc₁ := h₁.2.2.2.indicator hxss hp.isOpen_right hp.isClosed_right hp.conj_mem_right
  have hsc₂ := h₂.2.2.2.indicator hxss hp.isOpen_right hp.isClosed_right hp.conj_mem_right
  -- the kernels
  have hK := integral_kernel_indicator hp hc h₁.1.continuous h₂.1.continuous h₁.2.1 h₂.2.1 h₂.2.2.1
    hs₂
  have hii := bp_thm_5_5_1_ii_tx d x hxss hell _ _ hg₁ hg₂ hsc₁
  obtain ⟨-, hiv, -, heq⟩ := bp_thm_5_5_1_iv_tx_ell d x hxss hell _ _ hg₁ hg₂ hsc₁ hsc₂
  simp only [hK] at hii heq
  -- the integrals over the scalars on the elliptic maximal tori
  set Φ := d.txEllIntegrand x f₁ f₂ with hΦ
  have hθ₁ : d.IsTxChiEquivariant x χ.chiW (d.txThetaEll x f₁) := txThetaEll_txScalar_mul h₁.2.1
  have hθ₂ : d.IsTxChiEquivariant x χ.chiV (d.txThetaEll x f₂) := txThetaEll_txScalar_mul h₂.2.1
  have hΦinv : ∀ (c : Fˣ) t, Φ (d.txScalar x c * t) = Φ t :=
    weylDisc_mul_mul_txScalar_invariant hθ₁ hθ₂
  have hΦsat : ∀ t, Φ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' := fun t ht =>
    mem_txSat_of_txThetaEll_ne_zero hp.conj_mem_right hs₂ (right_ne_zero_of_mul ht)
  rw [txEllIntegrand_indicator hp.conj_mem_right, ← hΦ] at hiv heq
  have hS : ∀ (c : d.TxEllTorusClass x) (s : ↥(Quot.out c).val),
      (s : ↥(GSpin d.QW)) ∈ d.torusOf x :=
    fun c s => le_torusOf_of_txEllTorus _ s.property
  have hext : ∀ (c : d.TxEllTorusClass x) (s : ↥(Quot.out c).val)
      (a : ↥(d.scalarsIn (d.torusOf x))), d.txExt x (Ω''.indicator Φ)
        ((s : ↥(GSpin d.QW)) * ((a : ↥(d.torusOf x)) : ↥(GSpin d.QW))) =
      Ω''.indicator Φ ((⟨s, hS c s⟩ : ↥(d.torusOf x)) * a) := fun c s a =>
    txExt_of_mem _ ((⟨s, hS c s⟩ : ↥(d.torusOf x)) * (a : ↥(d.torusOf x)))
  have hext' : ∀ (c : d.TxEllTorusClass x) (s : ↥(Quot.out c).val),
      d.txExt x Φ (s : ↥(GSpin d.QW)) = Φ ⟨s, hS c s⟩ := fun c s =>
    txExt_of_mem Φ ⟨s, hS c s⟩
  have hin : ∀ (c : d.TxEllTorusClass x) (s : ↥(Quot.out c).val),
      ∫ a : ↥(d.scalarsIn (d.torusOf x)),
          Ω''.indicator Φ ((⟨s, hS c s⟩ : ↥(d.torusOf x)) * a) ∂(d.txDcA x) =
        (v : ℂ) * d.txExt x Φ (s : ↥(GSpin d.QW)) := fun c s => by
    rw [hc.integral_indicator_mul hΦinv hΦsat, hext', Complex.real_smul]
  have hnorm : ∀ (c : d.TxEllTorusClass x) (s : ↥(Quot.out c).val),
      ∫ a : ↥(d.scalarsIn (d.torusOf x)),
          ‖Ω''.indicator Φ ((⟨s, hS c s⟩ : ↥(d.torusOf x)) * a)‖ ∂(d.txDcA x) =
        v * ‖d.txExt x Φ (s : ↥(GSpin d.QW))‖ := fun c s => by
    simp only [norm_indicator_eq_indicator_norm]
    rw [hc.integral_indicator_mul (φ := fun t => ‖Φ t‖) (fun c t => congrArg _ (hΦinv c t))
      fun t ht => hΦsat t (norm_ne_zero_iff.1 ht), hext', smul_eq_mul]
  simp only [hext, hin, hnorm] at hiv heq
  refine ⟨?_, fun c => ?_, ?_⟩
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hv') _).1 hii
  · have hn := (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hv.ne') _).1 (hiv c)
    exact (integrable_norm_iff (aestronglyMeasurable_txExt_txEllIntegrand
      (le_torusOf_of_txEllTorus _) h₁.1.continuous h₂.1.continuous h₁.2.1 h₂.2.1 hn.1)).1 hn
  · rw [integral_const_mul] at heq
    refine mul_left_cancel₀ hv' (heq.trans ?_)
    rw [txEllInt, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [integral_const_mul]
    exact mul_left_comm _ _ _

end Spec

end GGPData

end GSpinGGP
