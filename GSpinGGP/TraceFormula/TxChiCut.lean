/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdScalar
import GSpinGGP.TraceFormula.GxSaturation
import GSpinGGP.TraceFormula.TxOrbitIntegrable

/-!
# Cutting `χ`-equivariant functions on `T_x(F)` by a compact set of scalars

Let `(Ω', Ω'')` be a product domain at `diag x` (`IsDiagProductDomain`) with scalars `C`
(`IsDiagScalarDomain`): `Ω'' ⊆ T_x(F)` is open, closed and conjugation invariant, and for `t ∈ Ω''`,
`c t ∈ Ω''` exactly when `c ∈ C`.  Multiplication by `1_{Ω''}` turns a function on `T_x(F)` with a
central character, supported in `F^× Ω''`, into a compactly supported function, and integration
over `F^×` undoes it up to the factor `vol(C)`.

* `txSat`: the set `F^× Ω''`.
* `mul_mem_iff_of_mem_txUnip`: `p u ∈ Ω'' ↔ p ∈ Ω''` for `p ∈ T_x ∩ P_Fl`, `u ∈ T_x ∩ N_Fl`; hence
  `IsTxStronglyCuspidal.indicator`: `1_{Ω''} f` is strongly cuspidal if `f` is.
* `indicator_mem_testFunctions`: `1_{Ω''} f ∈ C_c^∞(T_x(F))` for `f` locally constant and compactly
  supported modulo `F^×`.
* `txThetaEll_indicator`: `θ_{1_{Ω''} f} = 1_{Ω''} θ_f`.
* `txCutVol`: `vol(C)` for `d_c a`; `integral_indicator_scalars`:
  `∫_{F^×} 1_{Ω''}(t a) d_c a = vol(C) 1_{F^× Ω''}(t)`.
* `integral_indicator_eq_mul_integral_quot`: `∫_{T_x} 1_{Ω''} φ = vol(C) ∫_{T_x/F^×} φ` for `φ`
  invariant under `F^×`, supported in `F^× Ω''`.

Non-archimedean by nature: over `ℝ` and `ℂ` there is no open and closed `Ω''` of this kind.  Real
counterpart: a smooth cutoff `κ` with `∫_{F^×} κ(c t) dc = 1` on the support.
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- **`F^× Ω''`** as a subset of `GSpin(W)(F)`, for `Ω'' ⊆ T_x(F)`.

Unified: the definition makes sense over every local field. -/
def txSat (d : GGPData F) (x : ↥(GSpin d.QW)) (Ω'' : Set ↥(d.torusOf x)) : Set ↥(GSpin d.QW) :=
  {u | ∃ c : Fˣ, ∃ t ∈ Ω'', u = scalarGSpin d.QW c * (t : ↥(GSpin d.QW))}

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {Ω'' : Set ↥(d.torusOf x)}

theorem coe_mem_txSat_iff {t : ↥(d.torusOf x)} :
    (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'' ↔ ∃ c : Fˣ, d.txScalar x c * t ∈ Ω'' := by
  constructor
  · rintro ⟨c, s, hs, h⟩
    refine ⟨c⁻¹, ?_⟩
    rwa [show t = d.txScalar x c * s from Subtype.ext h, ← mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, one_mul]
  · rintro ⟨c, hc⟩
    refine ⟨c⁻¹, _, hc, ?_⟩
    change _ = ((d.txScalar x c⁻¹ * (d.txScalar x c * t) : ↥(d.torusOf x)) : ↥(GSpin d.QW))
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-! ## Saturation and strong cuspidality -/

/-- **An open and closed invariant subset of `T_x(F)` is saturated along unipotent radicals**:
`p u ∈ Ω'' ↔ p ∈ Ω''` for `p ∈ T_x ∩ P_Fl`, `u ∈ T_x ∩ N_Fl`.  Some `c ∈ T_x(F)` contracts both to
the same limit (`exists_tendsto_conj_txParabolic`; Beuzart-Plessis, Astérisque 418, p. 108). -/
theorem mul_mem_iff_of_mem_txUnip
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ho : IsOpen Ω'') (hc : IsClosed Ω'') (hconj : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' →
      s * t * s⁻¹ ∈ Ω'') {Fl : IsotropicFlag d.QW} (hFl : d.IsXStableFlag x Fl)
    {p u : ↥(d.torusOf x)} (hp : p ∈ d.txParabolic x Fl) (hu : u ∈ d.txUnip x Fl) :
    p * u ∈ Ω'' ↔ p ∈ Ω'' := by
  obtain ⟨c, h⟩ := exists_tendsto_conj_txParabolic (isNondeg_fixedSub_of_isSS d.nondeg x hxss)
    hxss Fl hFl
  obtain ⟨L, hL⟩ := h p hp
  refine mem_iff_of_tendsto_of_isClopen ho hc (φ := fun k t => c ^ k * t * (c ^ k)⁻¹)
    (fun k t => ⟨fun h => ?_, hconj _ t⟩) (hL u hu) (by simpa using hL 1 (Subgroup.one_mem _))
  simpa [mul_assoc] using hconj (c ^ k)⁻¹ _ h

/-- `1_{Ω''} f` is strongly cuspidal if `f` is, for `Ω''` open, closed and conjugation invariant
(Waldspurger 2010, §5.1, p. 1195: "Si `Ω` est un `G`-domaine dans `G(F)` et si `f` est très
cuspidale, alors `f 1_Ω` est très cuspidale"). -/
theorem IsTxStronglyCuspidal.indicator
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (ho : IsOpen Ω'') (hc : IsClosed Ω'') (hconj : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' →
      s * t * s⁻¹ ∈ Ω'') {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (Ω''.indicator f) := by
  classical
  intro Fl hFl p hp
  have e : ∀ u : ↥(d.txUnip x Fl),
      Ω''.indicator f (p * u) = if p ∈ Ω'' then f (p * u) else 0 := fun u => by
    simp only [Set.indicator_apply, mul_mem_iff_of_mem_txUnip hxss ho hc hconj hFl.1 hp u.2]
  simp only [e]
  split_ifs
  · exact hf Fl hFl p hp
  · simp

/-! ## The cut function -/

variable [IsUltrametricDist F]

section Cut

variable {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
  {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
  {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G}

/-- `1_{Ω''} f` has compact support if `supp f ⊆ F^× K` with `K` compact: `‖N‖` is constant on
`Ω''`. -/
theorem IsDiagProductDomain.hasCompactSupport_indicator
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') {E : Type*} [Zero E] {f : ↥(d.torusOf x) → E}
    {K : Set ↥(d.torusOf x)} (hK : IsCompact K)
    (hfK : Function.support f ⊆ ((d.txScalar x).range : Set ↥(d.torusOf x)) * K) :
    HasCompactSupport (Ω''.indicator f) := by
  obtain ⟨K', hK', h⟩ := exists_isCompact_of_txNormAbs_eq hK
    (txNormAbs_pos (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)))
  refine HasCompactSupport.intro hK' fun t ht => ?_
  by_contra hne
  obtain ⟨htΩ, hft⟩ := Set.indicator_apply_ne_zero.1 hne
  exact ht (h t (hfK hft) (hp.txNormAbs_right t htΩ))

/-- `1_{Ω''} f ∈ C_c^∞(T_x(F))` for `f` locally constant and compactly supported modulo `F^×`. -/
theorem IsDiagProductDomain.indicator_mem_testFunctions
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') {f : ↥(d.torusOf x) → ℂ}
    (hf : IsLocallyConstant f) (hfc : d.HasCompactSupportModTxScalars x f) :
    Ω''.indicator f ∈ testFunctions ↥(d.torusOf x) :=
  ⟨(LocallyConstant.indicator ⟨f, hf⟩ ⟨hp.isClosed_right, hp.isOpen_right⟩).2,
    let ⟨_, hK, hfK⟩ := hfc; hp.hasCompactSupport_indicator hK hfK⟩

/-- `θ_{1_{Ω''} f} = 1_{Ω''} θ_f` for `Ω''` conjugation invariant. -/
theorem txThetaEll_indicator (hconj : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'')
    (f : ↥(d.torusOf x) → ℂ) :
    d.txThetaEll x (Ω''.indicator f) = Ω''.indicator (d.txThetaEll x f) := by
  classical
  have hiff : ∀ y t : ↥(d.torusOf x), y⁻¹ * t * y ∈ Ω'' ↔ t ∈ Ω'' := fun y t =>
    ⟨fun h => by simpa [mul_assoc] using hconj y _ h, fun h => by simpa using hconj y⁻¹ t h⟩
  funext t
  have e : d.txOrbitFn x (Ω''.indicator f) t =
      fun q => if t ∈ Ω'' then d.txOrbitFn x f t q else 0 := by
    funext q
    induction q using QuotientGroup.induction_on with | H y => ?_
    simp only [txOrbitFn_mk, Set.indicator_apply, hiff]
  rw [txThetaEll, e, Set.indicator_apply]
  split_ifs <;> simp [txThetaEll]

/-! ## Integration over the scalars -/

end Cut

/-! ## The scalars of `T_x(F)` and the volume of `C` -/

variable (d x) in
/-- `F^× ≃ {c · 1}` as topological groups, onto the scalars of `T_x(F)` (open mapping theorem).

Unified. -/
def txScalarsEquiv : Fˣ ≃ₜ* ↥(d.scalarsIn (d.torusOf x)) :=
  have := properSpace_F (F := F)
  have : SecondCountableTopology Fˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hinj : Function.Injective (d.txScalarsMk x) := fun _ _ h =>
    scalarGSpin_injective d.QW (congrArg (fun s : ↥(d.scalarsIn (d.torusOf x)) =>
      ((s : ↥(d.torusOf x)) : ↥(GSpin d.QW))) h)
  let e := MulEquiv.ofBijective (d.txScalarsMk x) ⟨hinj, d.surjective_txScalarsMk x⟩
  { e with
    continuous_toFun := d.continuous_txScalarsMk x
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen (d.continuous_txScalarsMk x)
      ((d.txScalarsMk x).isOpenMap_of_sigmaCompact (d.surjective_txScalarsMk x)
        (d.continuous_txScalarsMk x))).symm.continuous }

@[simp] theorem txScalarsEquiv_apply (c : Fˣ) : d.txScalarsEquiv x c = d.txScalarsMk x c := rfl

/-- The volume of `C ⊆ F^×` for the measure `d_c a` on the scalars of `T_x(F)` (`txDcA`).

Non-archimedean, as `txDcA`; it enters through the characteristic function of `Ω''`. -/
def txCutVol {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) (x : ↥(GSpin d.QW)) (C : Subgroup Fˣ) : ℝ :=
  (d.txDcA x).real (d.txScalarsMk x '' (C : Set Fˣ))

theorem isOpen_txScalarsMk_image {A : Set Fˣ} (hA : IsOpen A) : IsOpen (d.txScalarsMk x '' A) :=
  (d.txScalarsEquiv x).toHomeomorph.isOpenMap A hA

theorem txCutVol_pos {C : Subgroup Fˣ} (ho : IsOpen (C : Set Fˣ)) (hc : IsCompact (C : Set Fˣ)) :
    0 < d.txCutVol x C :=
  ENNReal.toReal_pos ((isOpen_txScalarsMk_image ho).measure_pos _ ⟨_, 1, C.one_mem, rfl⟩).ne'
    (hc.image (d.continuous_txScalarsMk x)).measure_lt_top.ne

/-! ## Functions on `T_x(F)/F^×` -/

omit [IsUltrametricDist F] in
/-- The chosen representative of the class of `t` is `c t` for some `c ∈ F^×`. -/
theorem exists_out_mk_eq (t : ↥(d.torusOf x)) : ∃ c : Fˣ,
    (Quotient.out (QuotientGroup.mk t : d.TorusQuot (d.torusOf x)) : ↥(d.torusOf x)) =
      d.txScalar x c * t := by
  obtain ⟨⟨h, hh⟩, he⟩ := QuotientGroup.mk_out_eq_mul (d.scalarsIn (d.torusOf x)) t
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hh
  refine ⟨c, he.trans (Eq.trans ?_ (d.txScalar_commute c t).eq.symm)⟩
  exact congrArg (fun s => t * s) (Subtype.ext hc.symm)

section Invariant

variable {E : Type*} {φ : ↥(d.torusOf x) → E}

omit [IsUltrametricDist F] in
theorem apply_out_mk_of_invariant (hinv : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t)
    (t : ↥(d.torusOf x)) :
    φ (Quotient.out (QuotientGroup.mk t : d.TorusQuot (d.torusOf x))) = φ t := by
  obtain ⟨c, hc⟩ := exists_out_mk_eq t
  exact (congrArg φ hc).trans (hinv c t)

omit [IsUltrametricDist F] in
/-- A continuous `F^×`-invariant function on `T_x(F)` descends to a continuous function on
`T_x(F)/F^×`. -/
theorem continuous_comp_out [TopologicalSpace E] (hφ : Continuous φ)
    (hinv : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t) :
    Continuous fun q : d.TorusQuot (d.torusOf x) => φ (Quotient.out q) :=
  QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (hφ.congr fun t => (apply_out_mk_of_invariant hinv t).symm)

omit [IsUltrametricDist F] in
theorem hasCompactSupport_comp_out [Zero E] (hinv : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t)
    {K : Set ↥(d.torusOf x)} (hK : IsCompact K)
    (hφK : Function.support φ ⊆ ((d.txScalar x).range : Set ↥(d.torusOf x)) * K) :
    HasCompactSupport fun q : d.TorusQuot (d.torusOf x) => φ (Quotient.out q) := by
  refine HasCompactSupport.intro (hK.image QuotientGroup.continuous_mk) fun q hq => ?_
  induction q using QuotientGroup.induction_on with | H t => ?_
  rw [apply_out_mk_of_invariant hinv]
  by_contra hne
  obtain ⟨_, ⟨c, rfl⟩, k, hk, rfl⟩ := hφK hne
  refine hq ⟨k, hk, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨c, ?_⟩)⟩
  change _ = ((k⁻¹ * (d.txScalar x c * k) : ↥(d.torusOf x)) : ↥(GSpin d.QW))
  rw [(d.txScalar_commute c k).eq, inv_mul_cancel_left, coe_txScalar]

/-! ## Integration of `1_{Ω''} φ` -/

variable {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
  {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
  {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G}

/-- **`∫_{F^×} 1_{Ω''}(t a) φ(t a) d_c a = vol(C) φ(t)`** for `φ` invariant under `F^×` and
supported in `F^× Ω''`: if `c₀ t ∈ Ω''`, then `t a ∈ Ω''` exactly for `a ∈ c₀ C`. -/
theorem IsDiagScalarDomain.integral_indicator_mul [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hc : d.IsDiagScalarDomain hx C Ω' Ω'')
    (hinv : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t)
    (hsat : ∀ t, φ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') (t : ↥(d.torusOf x)) :
    ∫ a : ↥(d.scalarsIn (d.torusOf x)), Ω''.indicator φ (t * a) ∂(d.txDcA x) =
      d.txCutVol x C • φ t := by
  classical
  have hφ : ∀ a : ↥(d.scalarsIn (d.torusOf x)), φ (t * a) = φ t := fun a => by
    obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
    exact (congrArg φ (d.txScalar_commute c t).eq.symm).trans (hinv c t)
  have hinj : Function.Injective (d.txScalarsMk x) := (d.txScalarsEquiv x).injective
  by_cases h0 : φ t = 0
  · simp [Set.indicator_apply, hφ, h0]
  obtain ⟨c₀, hc₀⟩ := coe_mem_txSat_iff.1 (hsat t h0)
  have hmem : ∀ a : ↥(d.scalarsIn (d.torusOf x)), t * (a : ↥(d.torusOf x)) ∈ Ω'' ↔
      d.txScalarsMk x c₀⁻¹ * a ∈ d.txScalarsMk x '' (C : Set Fˣ) := fun a => by
    obtain ⟨c, rfl⟩ := d.surjective_txScalarsMk x a
    have e : t * ((d.txScalarsMk x c : ↥(d.scalarsIn (d.torusOf x))) : ↥(d.torusOf x)) =
        d.txScalar x (c₀⁻¹ * c) * (d.txScalar x c₀ * t) := by
      rw [← mul_assoc, ← map_mul, mul_right_comm, inv_mul_cancel, one_mul]
      exact (d.txScalar_commute c t).eq.symm
    rw [e, ← map_mul, hinj.mem_set_image]
    exact ⟨hc.mem_of_txScalar_mul_mem_right _ _ hc₀,
      fun h => hc.txScalar_mul_mem_right _ h _ hc₀⟩
  have e : ∀ a : ↥(d.scalarsIn (d.torusOf x)), Ω''.indicator φ (t * a) =
      (d.txScalarsMk x '' (C : Set Fˣ)).indicator (fun _ => φ t) (d.txScalarsMk x c₀⁻¹ * a) :=
    fun a => by simp only [Set.indicator_apply, hmem, hφ]
  simp only [e]
  rw [integral_mul_left_eq_self
    (fun a => (d.txScalarsMk x '' (C : Set Fˣ)).indicator (fun _ => φ t) a),
    integral_indicator_const _ (isOpen_txScalarsMk_image hc.isOpen_scalars).measurableSet, txCutVol]

/-- `∫_{T_x} 1_{Ω''} φ = vol(C) ∫_{T_x/F^×} φ`, for real `φ`. -/
private theorem integral_indicator_eq_real (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {φ : ↥(d.torusOf x) → ℝ} (hφ : Continuous φ)
    (hinv : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t)
    {K : Set ↥(d.torusOf x)} (hK : IsCompact K)
    (hφK : Function.support φ ⊆ ((d.txScalar x).range : Set ↥(d.torusOf x)) * K)
    (hsat : ∀ t, φ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') :
    ∫ t, Ω''.indicator φ t ∂Measure.haar =
      d.txCutVol x C * ∫ q, φ (Quotient.out q) ∂(d.txQuotMeasure x) := by
  obtain ⟨μ, hμ, hW⟩ := d.isTxDcQuotient_txQuotMeasure x
  obtain rfl := hμ.unique (d.isTxDcMeasure_txDcA x)
  rw [hW _ (hφ.indicator (by simp [IsClopen.frontier_eq ⟨hp.isClosed_right, hp.isOpen_right⟩]))
    (hp.hasCompactSupport_indicator hK hφK), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q => hc.integral_indicator_mul hinv hsat _)

/-- **`∫_{T_x} 1_{Ω''} φ = vol(C) ∫_{T_x/F^×} φ`** for `φ` continuous, invariant under `F^×`,
compactly supported modulo `F^×`, and supported in `F^× Ω''`. -/
theorem integral_indicator_eq (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {φ : ↥(d.torusOf x) → ℂ} (hφ : Continuous φ)
    (hinv : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t)
    (hφc : d.HasCompactSupportModTxScalars x φ)
    (hsat : ∀ t, φ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') :
    ∫ t, Ω''.indicator φ t ∂Measure.haar =
      (d.txCutVol x C : ℂ) * ∫ q, φ (Quotient.out q) ∂(d.txQuotMeasure x) := by
  obtain ⟨K, hK, hφK⟩ := hφc
  have hi : Integrable (Ω''.indicator φ) Measure.haar :=
    (hφ.indicator (by simp [IsClopen.frontier_eq ⟨hp.isClosed_right, hp.isOpen_right⟩]))
      |>.integrable_of_hasCompactSupport (hp.hasCompactSupport_indicator hK hφK)
  have hq : Integrable (fun q : d.TorusQuot (d.torusOf x) => φ (Quotient.out q))
      (d.txQuotMeasure x) :=
    (continuous_comp_out hφ hinv).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_out hinv hK hφK)
  -- the real and imaginary parts, each the image of `φ` under a real linear form `ℓ`
  have key : ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ (∫ t, Ω''.indicator φ t ∂Measure.haar) =
      d.txCutVol x C * ℓ (∫ q, φ (Quotient.out q) ∂(d.txQuotMeasure x)) := fun ℓ => by
    have hℓ : ∀ t, ℓ (φ t) ≠ 0 → φ t ≠ 0 := fun t h h0 => h (by rw [h0, map_zero])
    rw [← ℓ.integral_comp_comm hi, ← ℓ.integral_comp_comm hq]
    refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_))
      (integral_indicator_eq_real hp hc (φ := fun t => ℓ (φ t)) (ℓ.continuous.comp hφ)
        (fun c t => congrArg ℓ (hinv c t)) hK (fun t ht => hφK (hℓ t ht))
        fun t ht => hsat t (hℓ t ht))
    exact congrFun (Set.indicator_comp_of_zero (map_zero ℓ)).symm t
  refine Complex.ext ?_ ?_
  · simpa using key Complex.reCLM
  · simpa using key Complex.imCLM

end Invariant

end GGPData

end GSpinGGP
