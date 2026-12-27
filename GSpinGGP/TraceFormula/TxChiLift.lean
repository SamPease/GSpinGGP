/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.TxHarmonic
import GSpinGGP.TraceFormula.DxTransport
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.TraceFormula.TxChiCut
import GSpinGGP.TraceFormula.TxExpDomain

/-!
# Lifting quasi-characters of `𝔱_x` to `T_x(F)` with central character

Let `Ω'' = x exp(ω'')` be a domain in `T_x(F)` (`IsDiagProductDomain`, `IsTxExpDomain`) with scalars
`C = exp(U_C)` (`IsDiagScalarDomain`), and let `b` be a quasi-character of `𝔱_x(F)`, zero off `ω''`,
with `b(Y + r) = η(e^r)⁻¹ b(Y)` for `r ∈ U_C`, where `η` is a unitary character of `F^×`.  Then `b`
is `Y ↦ θ_f(x e^Y)` for a strongly cuspidal `f` on `T_x(F)`, supported in `F^× Ω''`, with
`f(c t) = η(c)⁻¹ f(t)` (`exists_nhds_txLift_chi`).  Indeed `b(Y) = θ_{f₀}(x e^Y)` for some strongly
cuspidal `f₀ ∈ C_c^∞(T_x(F))` (Waldspurger 2010, Prop. 6.4 and Lemme 6.2;
`waldspurger2010_lift_tx_ell`), and one takes

`f(t) = vol(C)⁻¹ ∫_{F^×} η(c) (1_{Ω''} f₀)(c t) d_c c`.

* `txChiProj`: the average `∫_{F^×} η(c) f₀(c t) d_c c` over the scalars of `T_x(F)`;
  `txChiProj_mem_txScuspTestFn`: it maps strongly cuspidal functions of `C_c^∞(T_x(F))` into
  `TxScuspTestFn x η`.
* `txThetaEll_txChiProj`: `θ` commutes with the average at elliptic regular points.
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-- **`∫_{F^×} η(c) f₀(c t) d_c c`**: the projection of `f₀ ∈ C_c^∞(T_x(F))` to the functions with
`f(c t) = η(c)⁻¹ f(t)` (the analogue on `T_x` of `chiProj`), for the measure `d_c c` on the scalars
of `T_x(F)`.

Non-archimedean only through the normalization of `txDcA`; the real counterpart is the same
integral. -/
def txChiProj {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) (x : ↥(GSpin d.QW)) (η : Fˣ →* Circle) (f₀ : ↥(d.torusOf x) → ℂ)
    (t : ↥(d.torusOf x)) : ℂ :=
  ∫ a : ↥(d.scalarsIn (d.torusOf x)), (η ((d.txScalarsEquiv x).symm a) : ℂ) * f₀ (a * t)
    ∂(d.txDcA x)

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {d : GGPData F} {x : ↥(GSpin d.QW)} {η : Fˣ →* Circle} {f₀ : ↥(d.torusOf x) → ℂ}

omit [IsUltrametricDist F] in
theorem scalarsIn_commute (a : ↥(d.scalarsIn (d.torusOf x))) (t : ↥(d.torusOf x)) :
    (a : ↥(d.torusOf x)) * t = t * a :=
  (Subgroup.mem_center_iff.1 (d.scalarsIn_le_center _ a.property) t).symm

theorem exists_mem_of_txChiProj_ne_zero {t : ↥(d.torusOf x)} (h : d.txChiProj x η f₀ t ≠ 0) :
    ∃ c : Fˣ, f₀ (d.txScalar x c * t) ≠ 0 := by
  by_contra! h0
  refine h (integral_eq_zero_of_ae (.of_forall fun a => ?_))
  obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
  exact mul_eq_zero_of_right _ (h0 c)

/-! ## Compactness -/

/-- For `K ⊆ T_x(F)` compact and `r > 0`, the scalars `a` and the `t` with `a t ∈ K`, `‖N(t)‖ = r`
lie in compact sets. -/
private theorem exists_isCompact_scalars_mul_mem {K : Set ↥(d.torusOf x)} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) :
    ∃ A : Set ↥(d.scalarsIn (d.torusOf x)), IsCompact A ∧ ∃ K' : Set ↥(d.torusOf x), IsCompact K' ∧
      ∀ (a : ↥(d.scalarsIn (d.torusOf x))) (t : ↥(d.torusOf x)), txNormAbs t = r →
        (a : ↥(d.torusOf x)) * t ∈ K → a ∈ A ∧ t ∈ K' := by
  obtain ⟨A, hA, h⟩ := exists_isCompact_scalars_of_txNormAbs_eq hK hr
  obtain ⟨K', hK', h'⟩ := exists_isCompact_of_txNormAbs_eq hK hr
  refine ⟨d.txScalarsMk x '' A⁻¹, hA.inv.image (d.continuous_txScalarsMk x), K', hK',
    fun a t ht hat => ?_⟩
  obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
  have e : d.txScalar x c⁻¹ * (d.txScalar x c * t) = t := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  exact ⟨⟨c, Set.mem_inv.2 (h c⁻¹ _ hat ((congrArg txNormAbs e).trans ht)), rfl⟩,
    h' t ⟨_, ⟨c⁻¹, rfl⟩, _, hat, e⟩ ht⟩

/-- `‖N(p u)‖ = ‖N(p)‖` for `p ∈ T_x ∩ P_Fl` and `u ∈ T_x ∩ N_Fl`. -/
private theorem txNormAbs_mul_of_mem_txUnip
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Fl : IsotropicFlag d.QW} (hFl : d.IsXStableFlag x Fl) {p u : ↥(d.torusOf x)}
    (hp : p ∈ d.txParabolic x Fl) (hu : u ∈ d.txUnip x Fl) :
    txNormAbs (p * u) = txNormAbs p :=
  (mul_mem_iff_of_mem_txUnip hxss (Ω'' := {t | txNormAbs t = txNormAbs p}) (isOpen_txNormAbs_eq p)
    (isClosed_eq continuous_txNormAbs continuous_const)
    (fun s t ht => (txNormAbs_conj s t).trans ht) hFl hp hu).2 rfl

/-! ## The average of a strongly cuspidal function -/

theorem isTxChiEquivariant_txChiProj : d.IsTxChiEquivariant x η (d.txChiProj x η f₀) := by
  intro c t
  have h := integral_char_mul_central (d.txDcA x) (d.scalarsIn (d.torusOf x)).subtype
    (a' := d.txScalarsMk x c) (fun a => scalarsIn_commute a _)
    (fun a => (η ((d.txScalarsEquiv x).symm a) : ℂ)) (fun a b => by simp)
    (fun a => Circle.coe_ne_zero _) f₀ t
  have e : (d.txScalarsEquiv x).symm (d.txScalarsMk x c) = c :=
    (d.txScalarsEquiv x).symm_apply_apply c
  rw [e, ← Circle.coe_inv] at h
  exact h

omit [IsUltrametricDist F] in
private theorem continuous_txChar (hη : Continuous η) :
    Continuous fun a : ↥(d.scalarsIn (d.torusOf x)) => (η ((d.txScalarsEquiv x).symm a) : ℂ) :=
  continuous_subtypeVal.comp (hη.comp (d.txScalarsEquiv x).symm.continuous)

/-- **The average over `F^×` of a strongly cuspidal `f₀ ∈ C_c^∞(T_x(F))` lies in
`TxScuspTestFn x η`** (the analogue on `T_x` of `chiProj_mem_scusp`); the constant terms vanish by
Fubini's theorem over `F^× × (T_x ∩ N_Fl)`. -/
theorem txChiProj_mem_txScuspTestFn
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (hη : Continuous η)
    (hf₀ : f₀ ∈ testFunctions ↥(d.torusOf x)) (hsc : d.IsTxStronglyCuspidal x f₀) :
    d.txChiProj x η f₀ ∈ d.TxScuspTestFn x η := by
  have hloc : IsLocallyConstant (d.txChiProj x η f₀) :=
    isLocallyConstant_integral_central (d.txDcA x) (d.scalarsIn (d.torusOf x)).subtype
      scalarsIn_commute _ hf₀.1 hf₀.2
  refine ⟨hloc, isTxChiEquivariant_txChiProj, ⟨_, hf₀.2, fun t ht => ?_⟩, fun Fl hFl p hp => ?_⟩
  · obtain ⟨c, hc⟩ := exists_mem_of_txChiProj_ne_zero ht
    exact ⟨_, ⟨c⁻¹, rfl⟩, _, subset_tsupport _ hc, by
      change d.txScalar x c⁻¹ * (d.txScalar x c * t) = t
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
  -- the support of `(a, u) ↦ f₀(a p u)`
  obtain ⟨A, hA, K', hK', hsupp⟩ :=
    exists_isCompact_scalars_mul_mem hf₀.2.isCompact (txNormAbs_pos p)
  have hemb : IsClosedEmbedding fun u : ↥(d.txUnip x Fl) => p * (u : ↥(d.torusOf x)) :=
    (Homeomorph.mulLeft p).isClosedEmbedding.comp
      (d.isClosed_txUnip x Fl).isClosedEmbedding_subtypeVal
  have hU := hemb.isCompact_preimage hK'
  have hmem : ∀ (a : ↥(d.scalarsIn (d.torusOf x))) (u : ↥(d.txUnip x Fl)),
      f₀ (a * (p * u)) ≠ 0 → a ∈ A ∧ p * (u : ↥(d.torusOf x)) ∈ K' := fun a u h =>
    hsupp a _ (txNormAbs_mul_of_mem_txUnip hxss hFl.1 hp u.property) (subset_tsupport _ h)
  refine ⟨(hloc.continuous.comp hemb.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hU fun u hu => ?_), ?_⟩
  · by_contra h
    obtain ⟨c, hc⟩ := exists_mem_of_txChiProj_ne_zero h
    exact hu (hmem (d.txScalarsMk x c) u hc).2
  -- Fubini
  let Φ : ↥(d.scalarsIn (d.torusOf x)) → ↥(d.txUnip x Fl) → ℂ := fun a u =>
    (η ((d.txScalarsEquiv x).symm a) : ℂ) * f₀ (a * (p * u))
  have hint : Integrable (Function.uncurry Φ) ((d.txDcA x).prod Measure.haar) := by
    refine Continuous.integrable_of_hasCompactSupport
      (((continuous_txChar hη).comp _root_.continuous_fst).mul
        (hf₀.1.continuous.comp (by fun_prop)))
      (HasCompactSupport.intro (hA.prod hU) fun q hq => ?_)
    by_contra h
    exact hq (hmem q.1 q.2 (right_ne_zero_of_mul h))
  change ∫ u, ∫ a, Φ a u ∂(d.txDcA x) ∂Measure.haar = 0
  rw [← integral_integral_swap hint]
  refine integral_eq_zero_of_ae (.of_forall fun a => ?_)
  have hap : (a : ↥(d.torusOf x)) * p ∈ d.txParabolic x Fl := by
    obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
    exact (d.txParabolic x Fl).mul_mem (mem_txParabolic.2 (splitCentralGSpin_le_flagStab d.QW Fl
      (scalarGSpin_mem_splitCentralGSpin d.QW c))) hp
  have h0 := (hsc Fl hFl _ hap).2
  simp only [mul_assoc] at h0
  change ∫ u, Φ a u ∂Measure.haar = 0
  rw [integral_const_mul, h0, mul_zero]

/-- **`θ` commutes with the average over `F^×`** at elliptic regular points of `T_x(F)`: Fubini's
theorem over `F^× × T_x(F)/F^×`, where the integrand has compact support
(`exists_isCompact_torusQuot_conj_mem`). -/
theorem txThetaEll_txChiProj (hη : Continuous η) (hf₀ : f₀ ∈ testFunctions ↥(d.torusOf x))
    {t : ↥(d.torusOf x)} (ht : t ∈ d.txEllRegSet x) :
    d.txThetaEll x (d.txChiProj x η f₀) t =
      ∫ a : ↥(d.scalarsIn (d.torusOf x)), (η ((d.txScalarsEquiv x).symm a) : ℂ) *
        d.txThetaEll x f₀ (a * t) ∂(d.txDcA x) := by
  let Φ : ↥(d.scalarsIn (d.torusOf x)) → d.TorusQuot (d.torusOf x) → ℂ := fun a q =>
    (η ((d.txScalarsEquiv x).symm a) : ℂ) * d.txOrbitFn x f₀ (a * t) q
  have horb : ∀ (a : ↥(d.scalarsIn (d.torusOf x))) (y : ↥(d.torusOf x)),
      y⁻¹ * (a * t) * y = a * (y⁻¹ * t * y) := fun a y => by
    rw [← mul_assoc, ← scalarsIn_commute a y⁻¹]; simp only [mul_assoc]
  have : SecondCountableTopology (d.TorusQuot (d.torusOf x)) :=
    QuotientGroup.instSecondCountableTopology _
  have hint : Integrable (Function.uncurry Φ) ((d.txDcA x).prod (d.txQuotMeasure x)) := by
    obtain ⟨A, hA, K', hK', hsupp⟩ :=
      exists_isCompact_scalars_mul_mem hf₀.2.isCompact (txNormAbs_pos t)
    obtain ⟨L, hL, hLy⟩ := exists_isCompact_torusQuot_conj_mem ht hK'
    refine Continuous.integrable_of_hasCompactSupport
      (((continuous_txChar hη).comp _root_.continuous_fst).mul
        ((continuous_uncurry_txOrbitFn hf₀.1.continuous).comp (by fun_prop :
          Continuous fun q : ↥(d.scalarsIn (d.torusOf x)) × d.TorusQuot (d.torusOf x) =>
            ((q.1 : ↥(d.torusOf x)) * t, q.2))))
      (HasCompactSupport.intro (hA.prod hL) fun ⟨a, q⟩ hq => ?_)
    induction q using QuotientGroup.induction_on with | H y => ?_
    by_contra h
    have h' : f₀ (y⁻¹ * (a * t) * y) ≠ 0 := right_ne_zero_of_mul h
    rw [horb] at h'
    have h2 := hsupp a _ (by simpa using txNormAbs_conj y⁻¹ t) (subset_tsupport _ h')
    exact hq ⟨h2.1, hLy y h2.2⟩
  have e : ∀ q, d.txOrbitFn x (d.txChiProj x η f₀) t q = ∫ a, Φ a q ∂(d.txDcA x) := fun q => by
    induction q using QuotientGroup.induction_on with | H y => ?_
    refine integral_congr_ae (.of_forall fun a => ?_)
    change _ * f₀ (a * (y⁻¹ * t * y)) = _ * f₀ (y⁻¹ * (a * t) * y)
    rw [horb]
  unfold txThetaEll
  simp only [e]
  rw [← integral_integral_swap hint]
  exact integral_congr_ae (.of_forall fun a => integral_const_mul _ _)

/-! ## The lift -/

/-- **The average of `1_{Ω''} f₀` at `t ∈ Ω''`**: if `θ_{f₀}(c t) = η(c)⁻¹ z` for `c ∈ C`, then `θ`
of the average of `1_{Ω''} f₀` at `t` is `vol(C) z`, since `c t ∈ Ω''` exactly for `c ∈ C`. -/
private theorem txThetaEll_txChiProj_indicator {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (hη : Continuous η) (hf₀ : f₀ ∈ testFunctions ↥(d.torusOf x)) {t : ↥(d.torusOf x)}
    (htΩ : t ∈ Ω'') (ht : t ∈ d.txEllRegSet x) {z : ℂ}
    (hz : ∀ c ∈ C, d.txThetaEll x f₀ (d.txScalar x c * t) = (((η c)⁻¹ : Circle) : ℂ) * z) :
    d.txThetaEll x (d.txChiProj x η (Ω''.indicator f₀)) t = (d.txCutVol x C : ℂ) * z := by
  classical
  have hg := indicator_mem_testFunctions_of_isClopen ⟨hp.isClosed_right, hp.isOpen_right⟩ hf₀
  have hval : ∀ a : ↥(d.scalarsIn (d.torusOf x)), (η ((d.txScalarsEquiv x).symm a) : ℂ) *
      d.txThetaEll x (Ω''.indicator f₀) (a * t) =
        (d.txScalarsMk x '' (C : Set Fˣ)).indicator (fun _ => z) a := fun a => by
    obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
    have ec : (d.txScalarsEquiv x).symm (d.txScalarsMk x c) = c :=
      (d.txScalarsEquiv x).symm_apply_apply c
    have hiff : d.txScalarsMk x c ∈ d.txScalarsMk x '' (C : Set Fˣ) ↔ c ∈ C :=
      (d.txScalarsEquiv x).injective.mem_set_image
    change _ * d.txThetaEll x _ (d.txScalar x c * t) = _
    rw [ec, txThetaEll_indicator hp.conj_mem_right]
    by_cases hcC : c ∈ C
    · rw [Set.indicator_of_mem (hc.txScalar_mul_mem_right c hcC t htΩ),
        Set.indicator_of_mem (hiff.2 hcC), hz c hcC, ← mul_assoc, ← Circle.coe_mul,
        mul_inv_cancel, Circle.coe_one, one_mul]
    · rw [Set.indicator_of_notMem fun h => hcC (hc.mem_of_txScalar_mul_mem_right c t htΩ h),
        Set.indicator_of_notMem fun h => hcC (hiff.1 h), mul_zero]
  rw [txThetaEll_txChiProj hη hg ht, integral_congr_ae (.of_forall hval),
    integral_indicator_const _ (isOpen_txScalarsMk_image hc.isOpen_scalars).measurableSet,
    Complex.real_smul, txCutVol]

/-- **Lift of Lie quasi-characters to strongly cuspidal functions on `T_x(F)` with central
character** (Waldspurger 2010, Prop. 6.4, p. 1209, and Lemme 6.2, p. 1205, for `T_x`, averaged over
`F^×`; used in Beuzart-Plessis, Astérisque 418, proof of Prop. 11.6.1, pp. 250–252).  There are a
neighbourhood `ω₀` of `0` in `C(W)` and an invariant neighbourhood `ω_t` of `0` in `𝔱_x` such that,
for every domain `Ω'' = x exp(ω'')` with scalars `C = exp(U_C)`, `ω''` in the conjugates of `ω₀` and
in `ω_t`, every unitary character `η` of `F^×` and every quasi-character `b` of `𝔱_x`, zero off
`ω''`, with `b(Y + r) = η(e^r)⁻¹ b(Y)` for `r ∈ U_C` and `Y` regular, there is a strongly cuspidal
`f` on `T_x(F)`, supported in `F^× Ω''`, with `f(c t) = η(c)⁻¹ f(t)` and `θ_f(x e^Y) = b(Y)` for
`Y ∈ ω''` with `x e^Y` elliptic regular.

Non-archimedean, as `Ω''` is open and closed.  Real counterpart: the same statement on a
`T_x`-excellent open set, for `b` with support compact modulo conjugation and `F^×`. -/
theorem exists_nhds_txLift_chi (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∃ ω_t : Set (CliffordAlgebra d.QW),
      (Subtype.val ⁻¹' ω_t : Set ↥(d.lieTx x)) ∈ 𝓝 (0 : ↥(d.lieTx x)) ∧
      (∀ s : ↥(d.torusOf x), ∀ Y ∈ ω_t, d.torusConj x s Y ∈ ω_t) ∧
      ∀ {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
        {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
        {ω'' : Set (CliffordAlgebra d.QW)} {U_C : Set F},
        d.IsDiagProductDomain hx N N' N'' Ω' Ω'' → d.IsDiagScalarDomain hx C Ω' Ω'' →
        d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C → ω'' ⊆ ω_t →
        ∀ (η : Fˣ →* Circle), Continuous η → ∀ b : ↥(d.lieTx x) → ℂ,
        (∀ ψ : NontrivialAddChar F,
          IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ b) →
        (∀ Y : ↥(d.lieTx x), (Y : CliffordAlgebra d.QW) ∉ ω'' → b Y = 0) →
        (∀ r ∈ U_C, ∀ c₀ : Fˣ, (c₀ : F) = expA F r →
          ∀ Y : ↥(d.lieTx x), IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW) →
            b (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
              (((η c₀)⁻¹ : Circle) : ℂ) * b Y) →
        ∃ f ∈ d.TxScuspTestFn x η, (∀ t, f t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') ∧
          ∀ (Y : ↥(d.lieTx x)) (t : ↥(d.torusOf x)), (Y : CliffordAlgebra d.QW) ∈ ω'' →
            d.IsTxExp x t Y → t ∈ d.txEllRegSet x → d.txThetaEll x f t = b Y := by
  obtain ⟨ω₀, hω₀, hreg⟩ := d.exists_nhds_isRegularSS_of_isTxExp hxss
  obtain ⟨ω_t, hωt, hωconj, -, hlift⟩ := waldspurger2010_lift_tx_ell d x hxss hell hω₀
  refine ⟨ω₀, hω₀, ω_t, hωt, hωconj, ?_⟩
  intro N N' N'' C Ω' Ω'' ω'' U_C hp hc hE hsub η hη b hb hb0 hbC
  obtain ⟨f₀, hf₀, hsc₀, hθ₀⟩ := hlift b hb fun Y hY => hb0 Y fun h => hY (hsub h)
  have hv := txCutVol_pos (d := d) (x := x) hc.isOpen_scalars hc.isCompact_scalars
  -- the cut function `g = 1_{Ω''} f₀` and its average
  have hg := indicator_mem_testFunctions_of_isClopen ⟨hp.isClosed_right, hp.isOpen_right⟩ hf₀
  have hgsc := hsc₀.indicator hxss hp.isOpen_right hp.isClosed_right hp.conj_mem_right
  refine ⟨(d.txCutVol x C : ℂ)⁻¹ • d.txChiProj x η (Ω''.indicator f₀),
    smul_mem_txScuspTestFn (txChiProj_mem_txScuspTestFn hxss hη hg hgsc) _, fun t ht => ?_,
    fun Y t hY hYt ht => ?_⟩
  · obtain ⟨c, hc'⟩ := exists_mem_of_txChiProj_ne_zero (right_ne_zero_of_mul ht)
    exact coe_mem_txSat_iff.2 ⟨c, Set.mem_of_indicator_ne_zero hc'⟩
  -- the value at `t = x e^Y ∈ Ω''`
  have htΩ : t ∈ Ω'' := by
    obtain ⟨t', ht', hYt'⟩ := hE.exp_mem _ hY
    rwa [hYt.eq hYt']
  have hYreg : IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW) :=
    hreg _ Y.property (hE.isTxNbhd.small _ hY) t hYt ⟨ht.1.1, ht.1.2⟩
  rw [txThetaEll_smul,
    txThetaEll_txChiProj_indicator hp hc hη hf₀ htΩ ht (z := b Y) fun c hcC => ?_]
  · exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hv.ne') _
  obtain ⟨r, hr, hcr⟩ := hE.scalars_exp c hcC
  rw [← hbC r hr c hcr Y hYreg]
  exact hθ₀ _ _ (hsub ((hE.add_mem_iff r hr Y).2 hY)) (hYt.txScalar_mul hcr (hE.exp_add r hr Y hY))
    ((d.txScalar_mul_mem_txEllRegSet_iff x c t).2 ht)

end GGPData

end GSpinGGP
