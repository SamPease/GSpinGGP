/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieGeomCompare
import GSpinGGP.Literature.WaldspurgerLie

/-!
# Luo's torus integrals against Waldspurger's, and the limit `s → 0⁺`

For a torus `T` of Waldspurger's `𝒯` (2010 §7.3, p. 1213) and its image `(T, T ⊕ 1)` in Luo's
`𝒯` (Luo §7.1):

* `LuoDatum.lieTorusDiagCLE`: `Y ↦ (Y, Y ⊕ 0)` is a linear homeomorphism from `𝔱_W(F)` onto
  Luo's `𝔱(F)`, carrying `𝔱_♮` onto `𝔱_♮` (`isNat_diagLie_iff`);
* `LuoDatum.gammaIntegrand_diagLie`: on it, Luo's integrand
  `D^Ḡ(X)^{1/2} c_θ(X) Δ(X)^{s − 1/2}` for `θ = θ_W ⊗ θ_V` is Waldspurger's
  `c_{θ_W}(Y) c_{θ_V}(Y) D^H(Y) Δ(Y)^r` (2010 §7.9, p. 1219) times `Δ(Y)^s`;
* `LuoDatum.tendsto_integral_geomIntegrand_mul_deltaW_rpow`: on `𝔱_W(F)`,
  `∫ c_{θ_W} c_{θ_V} D^H Δ^r Δ^s dY → ∫ c_{θ_W} c_{θ_V} D^H Δ^r dY` as `s → 0⁺` (dominated
  convergence; local integrability is Waldspurger 2010 §7.9,
  `waldspurger2010_7_9_locallyIntegrable`);
* `LuoDatum.isExpCompatT_map_lieTorusDiagCLE`, `isExpCompatTW_map_lieTorusDiagCLE_symm`:
  `Y ↦ (Y, Y ⊕ 0)` carries `ν(T) dY` to `ν((T, T ⊕ 1)) dX`, and back
  (`exists_nhds_map_eq_probHaar`);
* `LuoDatum.tendsto_integral_gammaIntegrand_diagU`: hence Luo's torus integral on `(T, T ⊕ 1)`
  tends to Waldspurger's on `T`.
-/

noncomputable section

open Module MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## `Y ↦ (Y, Y ⊕ 0)` from `𝔱_W` to Luo's `𝔱` -/

section Transport

variable (T : Subgroup L.EndWˣ)

/-- The fixed space of `(T, T ⊕ 1)` in `W` is that of `T`. -/
theorem fixedOf_map_diagU : L.fixedOf (T.map L.diagU) = L.fixedW T := by
  apply le_antisymm
  · refine le_iInf fun t => ?_
    exact iInf_le_of_le ⟨L.diagU (t : L.EndWˣ), (t : L.EndWˣ), t.2, rfl⟩ le_rfl
  · refine le_iInf fun t => ?_
    obtain ⟨_, g, hg, rfl⟩ := t
    exact iInf_le_of_le ⟨g, hg⟩ le_rfl

/-- **`(Y, Y ⊕ 0) ∈ 𝔱` iff `Y ∈ 𝔱_W`**, for the tori `(T, T ⊕ 1)` and `T`. -/
theorem diagLie_mem_lieTorus_iff (Y : L.EndW) :
    L.pair (L.asW Y) (L.extLie (L.asW Y)) ∈ L.lieTorus (T.map L.diagU) ↔ Y ∈ L.lieTorusW T := by
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨h1, fun t ht => h2 _ ⟨t, ht, rfl⟩, fun w hw => h3 w ?_⟩
    rw [L.fixedOf_map_diagU T]
    exact hw
  · rintro ⟨h1, h2, h3⟩
    refine ⟨rfl, h1, ?_, fun w hw => h3 w ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact h2 t ht
    · rw [← L.fixedOf_map_diagU T]
      exact hw

theorem fstA_mem_lieTorusW {X : L.Amb} (hX : X ∈ L.lieTorus (T.map L.diagU)) :
    L.ofW (L.fstA X) ∈ L.lieTorusW T := by
  have e : X = L.pair (L.asW (L.ofW (L.fstA X))) (L.extLie (L.asW (L.ofW (L.fstA X)))) :=
    Prod.ext rfl hX.1
  rw [e] at hX
  exact (L.diagLie_mem_lieTorus_iff T _).mp hX

/-- `Y ↦ (Y, Y ⊕ 0)`, `𝔱_W(F) ≃ 𝔱(F)`. -/
def lieTorusDiagEquiv : ↥(L.lieTorusW T) ≃ₗ[F] ↥(L.lieTorus (T.map L.diagU)) where
  toFun Y := ⟨L.pair (L.asW Y.1) (L.extLie (L.asW Y.1)),
    (L.diagLie_mem_lieTorus_iff T Y.1).2 Y.2⟩
  invFun X := ⟨L.ofW (L.fstA X.1), L.fstA_mem_lieTorusW T X.2⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (map_add L.extLie _ _))
  map_smul' c _ := Subtype.ext (Prod.ext rfl (map_smul L.extLie c _))
  left_inv _ := rfl
  right_inv X := Subtype.ext (Prod.ext rfl X.2.1.symm)

@[simp] theorem coe_lieTorusDiagEquiv (Y : ↥(L.lieTorusW T)) :
    ((L.lieTorusDiagEquiv T Y : ↥(L.lieTorus (T.map L.diagU))) : L.Amb) =
      L.pair (L.asW Y.1) (L.extLie (L.asW Y.1)) := rfl

/-- `Y ↦ (Y, Y ⊕ 0)` is a homeomorphism (finite dimension). -/
def lieTorusDiagCLE : ↥(L.lieTorusW T) ≃L[F] ↥(L.lieTorus (T.map L.diagU)) :=
  haveI : IsModuleTopology F L.EndW := ⟨rfl⟩
  haveI := submodule_isModuleTopology (L.lieTorusW T)
  haveI := submodule_isModuleTopology (L.lieTorus (T.map L.diagU))
  { L.lieTorusDiagEquiv T with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap (L.lieTorusDiagEquiv T).toLinearMap
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMap (L.lieTorusDiagEquiv T).symm.toLinearMap }

@[simp] theorem coe_lieTorusDiagCLE :
    ⇑(L.lieTorusDiagCLE T) = ⇑(L.lieTorusDiagEquiv T) := rfl

/-- **`(Y, Y ⊕ 0) ∈ 𝔱_♮` iff `Y ∈ 𝔱_{W,♮}`.** -/
theorem isNat_diagLie_iff (Y : L.EndW) :
    L.IsNat (T.map L.diagU) (L.pair (L.asW Y) (L.extLie (L.asW Y))) ↔ L.IsNatW T Y := by
  unfold IsNat IsNatW
  rw [L.diagLie_mem_lieTorus_iff T, L.fixedOf_map_diagU T]
  rfl

end Transport

/-! ## The integrands -/

section Integrand

variable (ψ : NontrivialAddChar F)

/-- **Luo's integrand on `(T, T ⊕ 1)` is Waldspurger's times `Δ^s`**: for a torus `T` of
Waldspurger's `𝒯` and quasi-characters `θ_W`, `θ_V` (neither `W` nor `V` a hyperbolic plane),
at `X = (Y, Y ⊕ 0)`,
`D^Ḡ(X)^{1/2} c_{θ_W ⊗ θ_V}(X) Δ(X)^{s − 1/2} = c_{θ_W}(Y) c_{θ_V}(Y) D^H(Y) Δ(Y)^r · Δ(Y)^s`
(`cTheta_pureTensorLie_of_isNatW`, `sqrt_weylDiscLie_mul_delta_rpow`); both sides vanish off
`𝔱_♮` (`isNat_diagLie_iff`). -/
theorem gammaIntegrand_diagLie (hW : ¬ IsHypPlane L.QW) (hV : ¬ IsHypPlane L.QV)
    {θW : ↥L.soW → ℂ} {θV : ↥L.soV → ℂ}
    (hθW : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θW)
    (hθV : IsLieQuasiCharacter L.SOV L.soV L.bV ψ θV) (T : L.W1Torus) (s : ℝ) (Y : L.EndW) :
    L.gammaIntegrand ψ (L.pureTensorLie θW θV) (T.1.map L.diagU) s
        (L.pair (L.asW Y) (L.extLie (L.asW Y))) =
      L.geomIntegrand ψ θW θV T.1 Y * ((L.deltaW Y ^ s : ℝ) : ℂ) := by
  unfold gammaIntegrand geomIntegrand
  by_cases hN : L.IsNatW T.1 Y
  · simp only [(L.isNat_diagLie_iff T.1 Y).mpr hN, hN, ↓reduceIte]
    rw [L.cTheta_pureTensorLie_of_isNatW ψ hW hV hθW hθV T hN]
    have hss : IsSS F Y := L.isSS_of_mem_lieTorusW T hN.1
    have h := L.sqrt_weylDiscLie_mul_delta_rpow hN.1.1 hss s
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    simp only [Complex.ofReal_mul] at h'
    linear_combination (L.cThetaW ψ θW Y * L.cFW ψ θV Y) * h'
  · have hN' : ¬ L.IsNat (T.1.map L.diagU) (L.pair (L.asW Y) (L.extLie (L.asW Y))) :=
      fun h => hN ((L.isNat_diagLie_iff T.1 Y).mp h)
    simp only [hN, hN', ↓reduceIte, zero_mul]

end Integrand

/-! ## The limit `s → 0⁺` on one torus -/

section Limit

variable (ψ : NontrivialAddChar F)

/-- `𝔱_W` stabilizes `(W''_T)^⊥`. -/
private theorem mapsTo_orthogonal_fixedW (T : Subgroup L.EndWˣ) {Y : L.EndW}
    (hY : Y ∈ L.lieTorusW T) : ∀ v ∈ (bform L.QW).orthogonal (L.fixedW T),
      L.asW Y v ∈ (bform L.QW).orthogonal (L.fixedW T) := by
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢
  intro w hw
  have h1 := (L.mem_soW_iff_skew Y).mp hY.1 w v
  rw [hY.2.2 w hw, map_zero, LinearMap.zero_apply] at h1
  show bform L.QW w (L.asW Y v) = 0
  exact neg_eq_zero.mp h1.symm

/-- `Y ↦ |det(Y|_{(W''_T)^⊥})|_F` on `𝔱_W`: a continuous function equal to `Δ` on `𝔱_{W,♮}`. -/
private def deltaT (T : Subgroup L.EndWˣ) (Y : ↥(L.lieTorusW T)) : ℝ :=
  absF (LinearMap.det ((L.asW Y.1).restrict (L.mapsTo_orthogonal_fixedW T Y.2)))

private theorem continuous_deltaT (T : Subgroup L.EndWˣ) : Continuous (L.deltaT T) := by
  refine continuous_absF.comp ?_
  refine continuous_det_restrict_of_continuous (A := L.W) LinearMap.id Function.injective_id
    (fun Y : ↥(L.lieTorusW T) => L.asW Y.1) (fun v => ?_) _
    (fun Y => L.mapsTo_orthogonal_fixedW T Y.2)
  let ev : L.EndW →ₗ[F] L.W :=
    { toFun := fun X => L.asW X v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (IsModuleTopology.continuous_of_linearMap ev).comp continuous_subtypeVal

private theorem deltaW_eq_deltaT (T : L.W1Torus) {Y : L.EndW} (hN : L.IsNatW T.1 Y) :
    L.deltaW Y = L.deltaT T.1 ⟨Y, hN.1⟩ := by
  have hss : IsSS F Y := L.isSS_of_mem_lieTorusW T hN.1
  have hr := (orthogonal_ker_eq_range_of_skew_isSemisimple L.nondeg
    ((L.mem_soW_iff_skew Y).mp hN.1.1) (isSS_iff_isSemisimple.mp hss)).1
  rw [hN.2.1] at hr
  exact congrArg absF (det_restrict_congr rfl hr.symm _ _)

/-- `c_{θ_W} c_{θ_V} D^H Δ^r` vanishes off `𝔱_{W,♮}`. -/
private theorem isNatW_of_geomIntegrand_ne_zero {θW : ↥L.soW → ℂ} {θV : ↥L.soV → ℂ}
    {T : Subgroup L.EndWˣ} {Y : L.EndW} (hY : L.geomIntegrand ψ θW θV T Y ≠ 0) :
    L.IsNatW T Y := by
  by_contra h
  exact hY (by simp [geomIntegrand, h])

/-- On a torus of Waldspurger's `𝒯`, `c_{θ_W} c_{θ_V} D^H Δ^r` has compact support
(`hasCompactSupport_cThetaW_lieTorusW`), for `θ_W = θ_{f_W}` with `f_W` a test function. -/
theorem hasCompactSupport_geomIntegrand (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW) {θV : ↥L.soV → ℂ} (T : L.W1Torus) :
    HasCompactSupport (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ θW θV T.1 Y) :=
  (L.hasCompactSupport_cThetaW_lieTorusW ψ hW hV2 hfW hθW T).mono fun Y hY h0 =>
    hY (by simp [geomIntegrand, h0])

/-- **Integrability on one torus of Waldspurger's `𝒯`**: for `θ_W = θ_{f_W}` (`f_W` a test
function), `θ_V = θ_{f_V}` (`f_V` very cuspidal) and an additive Haar measure on `𝔱(F)`,
`c_{θ_W} c_{θ_V} D^H Δ^r` is integrable: it is locally integrable (Waldspurger 2010 §7.9,
p. 1219, `waldspurger2010_7_9_locallyIntegrable`) and compactly supported
(`hasCompactSupport_geomIntegrand`). -/
theorem integrable_geomIntegrand (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (T : L.W1Torus) (μ : Measure ↥(L.lieTorusW T.1))
    [μ.IsAddHaarMeasure] :
    Integrable (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ θW θV T.1 Y) μ :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    ((waldspurger2010_7_9_locallyIntegrable L L.isNondeg_QV hV2 ψ θW hθW.1 fV hfV μG hμG θV hθV
      T μ).integrableOn_isCompact (L.hasCompactSupport_geomIntegrand ψ hW hV2 hfW hθW T))

/-- On a torus of Waldspurger's `𝒯`, `|c_{θ_W} c_{θ_V} D^H Δ^r Δ^s| ≤ C |c_{θ_W} c_{θ_V} D^H Δ^r|`
for `s ∈ [0, 1]` and one constant `C`: `Δ` is bounded on the compact support, where it agrees
with the continuous `|det(Y|_{(W''_T)^⊥})|_F`. -/
private theorem exists_bound_geomIntegrand_mul_deltaW_rpow (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (T : L.W1Torus)
    (μ : Measure ↥(L.lieTorusW T.1)) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun Y : ↥(L.lieTorusW T.1) =>
        L.geomIntegrand ψ θW θV T.1 Y * ((L.deltaW Y ^ s : ℝ) : ℂ)) μ ∧
      ∀ Y : ↥(L.lieTorusW T.1), ‖L.geomIntegrand ψ θW θV T.1 Y * ((L.deltaW Y ^ s : ℝ) : ℂ)‖ ≤
        C * ‖L.geomIntegrand ψ θW θV T.1 Y‖ := by
  set g : ↥(L.lieTorusW T.1) → ℂ := fun Y => L.geomIntegrand ψ θW θV T.1 Y with hg
  have hint : Integrable g μ := L.integrable_geomIntegrand ψ hW hV2 hfW hθW hfV hμG hθV T μ
  have hcs : HasCompactSupport g := L.hasCompactSupport_geomIntegrand ψ hW hV2 hfW hθW T
  obtain ⟨M, hM⟩ := hcs.isCompact.bddAbove_image (L.continuous_deltaT T.1).continuousOn
  have hΔ : ∀ Y, g Y ≠ 0 →
      L.deltaW Y = L.deltaT T.1 Y ∧ 0 < L.deltaW Y ∧ L.deltaW Y ≤ M := fun Y hY => by
    have hN := L.isNatW_of_geomIntegrand_ne_zero ψ hY
    have he := L.deltaW_eq_deltaT T hN
    refine ⟨he, L.deltaW_pos (L.isSS_of_mem_lieTorusW T hN.1), ?_⟩
    rw [he]
    exact hM ⟨Y, subset_tsupport g hY, rfl⟩
  refine ⟨max 1 M, fun s hs => ⟨?_, fun Y => ?_⟩⟩
  · have hfun : (fun Y : ↥(L.lieTorusW T.1) => g Y * ((L.deltaW Y ^ s : ℝ) : ℂ)) =
        fun Y => g Y * ((L.deltaT T.1 Y ^ s : ℝ) : ℂ) := funext fun Y => by
      by_cases h : g Y = 0
      · simp [h]
      · rw [(hΔ Y h).1]
    show AEStronglyMeasurable (fun Y : ↥(L.lieTorusW T.1) => g Y * ((L.deltaW Y ^ s : ℝ) : ℂ)) μ
    rw [hfun]
    exact hint.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const hs.1).comp (L.continuous_deltaT T.1))).aestronglyMeasurable
  · show ‖g Y * ((L.deltaW Y ^ s : ℝ) : ℂ)‖ ≤ max 1 M * ‖g Y‖
    by_cases h : g Y = 0
    · simp [h]
    obtain ⟨-, hpos, hle⟩ := hΔ Y h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : (1 : ℝ) ≤ max 1 M := le_max_left _ _
    calc L.deltaW Y ^ s ≤ max 1 M ^ s :=
          Real.rpow_le_rpow hpos.le (hle.trans (le_max_right _ _)) hs.1
      _ ≤ max 1 M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hs.2
      _ = max 1 M := Real.rpow_one _

/-- **Integrability of `c_{θ_W} c_{θ_V} D^H Δ^r Δ^s` on one torus of Waldspurger's `𝒯`**, for
`s ∈ [0, 1]`, under the hypotheses of `integrable_geomIntegrand`. -/
theorem integrable_geomIntegrand_mul_deltaW_rpow (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (T : L.W1Torus)
    (μ : Measure ↥(L.lieTorusW T.1)) [μ.IsAddHaarMeasure] {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun Y : ↥(L.lieTorusW T.1) =>
      L.geomIntegrand ψ θW θV T.1 Y * ((L.deltaW Y ^ s : ℝ) : ℂ)) μ := by
  obtain ⟨C, hC⟩ := L.exists_bound_geomIntegrand_mul_deltaW_rpow ψ hW hV2 hfW hθW hfV hμG hθV T μ
  exact ((L.integrable_geomIntegrand ψ hW hV2 hfW hθW hfV hμG hθV T μ).norm.const_mul C).mono'
    (hC s hs).1 (Eventually.of_forall (hC s hs).2)

/-- **Dominated convergence on one torus of Waldspurger's `𝒯`**: for `θ_W` with
`θ_W = θ_{f_W}` (`f_W` a test function), `θ_V = θ_{f_V}` (`f_V` very cuspidal) and an additive
Haar measure on `𝔱(F)`,
`∫_{𝔱(F)} c_{θ_W}(Y) c_{θ_V}(Y) D^H(Y) Δ(Y)^r Δ(Y)^s dY → ∫_{𝔱(F)} c_{θ_W} c_{θ_V} D^H Δ^r dY`
as `s → 0⁺`.  The integrand is locally integrable (Waldspurger 2010 §7.9, p. 1219,
`waldspurger2010_7_9_locallyIntegrable`) and compactly supported
(`hasCompactSupport_cThetaW_lieTorusW`); `Δ` is bounded on its support, where it agrees with the
continuous `|det(Y|_{(W''_T)^⊥})|_F`. -/
theorem tendsto_integral_geomIntegrand_mul_deltaW_rpow (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (T : L.W1Torus) (μ : Measure ↥(L.lieTorusW T.1)) [μ.IsAddHaarMeasure] :
    Tendsto (fun s : ℝ => ∫ Y : ↥(L.lieTorusW T.1),
        L.geomIntegrand ψ θW θV T.1 Y * ((L.deltaW Y ^ s : ℝ) : ℂ) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ Y : ↥(L.lieTorusW T.1), L.geomIntegrand ψ θW θV T.1 Y ∂μ)) := by
  set g : ↥(L.lieTorusW T.1) → ℂ := fun Y => L.geomIntegrand ψ θW θV T.1 Y with hg
  have hint : Integrable g μ := L.integrable_geomIntegrand ψ hW hV2 hfW hθW hfV hμG hθV T μ
  obtain ⟨C, hC⟩ := L.exists_bound_geomIntegrand_mul_deltaW_rpow ψ hW hV2 hfW hθW hfV hμG hθV T μ
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num)) Set.Ioo_subset_Icc_self
  refine tendsto_integral_filter_of_dominated_convergence (fun Y => C * ‖g Y‖) ?_ ?_
    (hint.norm.const_mul _) ?_
  · filter_upwards [hev] with s hs using (hC s hs).1
  · filter_upwards [hev] with s hs using Eventually.of_forall (hC s hs).2
  · refine Eventually.of_forall fun Y => ?_
    show Tendsto (fun s : ℝ => g Y * ((L.deltaW Y ^ s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (g Y))
    by_cases h : g Y = 0
    · simp only [h, zero_mul]
      exact tendsto_const_nhds
    have hpos : 0 < L.deltaW Y :=
      L.deltaW_pos (L.isSS_of_mem_lieTorusW T (L.isNatW_of_geomIntegrand_ne_zero ψ h).1)
    have hc : Tendsto (fun s : ℝ => L.deltaW Y ^ s) (𝓝[>] 0) (𝓝 (L.deltaW Y ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow hpos.ne').tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Real.rpow_zero] at hc
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).const_mul (g Y)

end Limit

/-! ## The measures -/

section Measure

/-- A torus of Waldspurger's `𝒯` is compact (`IsW1Elt`). -/
theorem compactSpace_w1Torus (T : L.W1Torus) : CompactSpace ↥T.1 := by
  obtain ⟨_, Y, hY, rfl⟩ := T
  exact hY.2.2.2.1

/-- **`e^{(Y, Y ⊕ 0)} = (e^Y, e^Y ⊕ 1)`** for `Y ∈ End W` near `0`. -/
theorem eventually_expA_diagLie :
    ∀ᶠ Y in 𝓝 (0 : L.EndW), expA F (L.pair (L.asW Y) (L.extLie (L.asW Y))) =
      L.pair (L.asW (expA F Y)) (L.extGrp (L.asW (expA F Y))) := by
  let ℓ := L.diagLieLin
  have ht : Tendsto ℓ (𝓝 0) (𝓝 0) :=
    (IsModuleTopology.continuous_of_linearMap ℓ).tendsto' 0 0 (map_zero ℓ)
  have h1 := eventually_map_expA (F := F) (A := L.Amb) L.fstA.toLinearMap
    (fun X n => map_pow L.fstA X n)
  have h2 := eventually_map_expA (F := F) (A := L.Amb) L.sndA.toLinearMap
    (fun X n => map_pow L.sndA X n)
  filter_upwards [ht.eventually h1, ht.eventually h2, L.eventually_expA_extLie]
    with Y hY1 hY2 hY3
  refine Prod.ext ?_ ?_
  · exact hY1
  · exact hY2.trans hY3

variable (T : Subgroup L.EndWˣ)

/-- `g ↦ (g, g ⊕ 1)`, `T ≃ (T, T ⊕ 1)`, as topological groups. -/
def torusDiagEquiv : ↥T ≃ₜ* ↥(T.map L.diagU) :=
  { Subgroup.equivMapOfInjective T L.diagU L.diagU_injective with
    continuous_toFun := (L.continuous_diagU.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk ((L.continuous_unitFst.comp continuous_subtypeVal).congr
        fun t => ?_) _
      obtain ⟨_, g, hg, rfl⟩ := t
      simp only [Function.comp_apply]
      exact congrArg Subtype.val ((Subgroup.equivMapOfInjective T L.diagU
        L.diagU_injective).symm_apply_apply ⟨g, hg⟩).symm }

@[simp] theorem coe_torusDiagEquiv (t : ↥T) :
    ((L.torusDiagEquiv T t : ↥(T.map L.diagU)) : L.Ambˣ) = L.diagU (t : L.EndWˣ) := rfl

/-- Near `0`, `(t, t ⊕ 1) = e^{(Y, Y ⊕ 0)}` iff `t = e^Y`, for `t ∈ T`, `Y ∈ 𝔱_W(T)`. -/
theorem coe_torusDiagEquiv_eq_expA_iff {Y : ↥(L.lieTorusW T)}
    (hY : expA F (L.pair (L.asW Y.1) (L.extLie (L.asW Y.1))) =
      L.pair (L.asW (expA F Y.1)) (L.extGrp (L.asW (expA F Y.1)))) (t : ↥T) :
    (((L.torusDiagEquiv T t : ↥(T.map L.diagU)) : L.Ambˣ) : L.Amb) =
        expA F ((L.lieTorusDiagCLE T Y : ↥(L.lieTorus (T.map L.diagU))) : L.Amb) ↔
      ((t : L.EndWˣ) : L.EndW) = expA F (Y : L.EndW) := by
  change L.pair (L.asW (t : L.EndW)) (L.extGrp (L.asW (t : L.EndW))) =
    expA F (L.pair (L.asW Y.1) (L.extLie (L.asW Y.1))) ↔ _
  rw [hY]
  constructor
  · intro h
    exact congrArg L.fstA h
  · intro h
    rw [h]

theorem eventually_expA_diagLie_lieTorusW :
    ∀ᶠ Y in 𝓝 (0 : ↥(L.lieTorusW T)), expA F (L.pair (L.asW Y.1) (L.extLie (L.asW Y.1))) =
      L.pair (L.asW (expA F Y.1)) (L.extGrp (L.asW (expA F Y.1))) :=
  (continuous_subtypeVal.tendsto' 0 0 rfl).eventually L.eventually_expA_diagLie

/-- **`Y ↦ (Y, Y ⊕ 0)` carries `ν(T) dY` to `ν((T, T ⊕ 1)) dX`**: if `μ` on `𝔱_W(F)` is compatible
through `exp` with the probability Haar measure of `T(F)`, its image on Luo's `𝔱(F)` is compatible
with that of `(T, T ⊕ 1)(F)`: `T ≃ (T, T ⊕ 1)` (`torusDiagEquiv`) and
`e^{(Y, Y ⊕ 0)} = (e^Y, e^Y ⊕ 1)` near `0` (`eventually_expA_diagLie`). -/
theorem isExpCompatT_map_lieTorusDiagCLE [CompactSpace ↥T] {μ : Measure ↥(L.lieTorusW T)}
    (hμ : L.IsExpCompatTW T μ) :
    L.IsExpCompatT (T.map L.diagU) (μ.map (L.lieTorusDiagCLE T)) := by
  let _ : MeasurableSpace ↥T := borel _
  have _ : BorelSpace ↥T := ⟨rfl⟩
  let _ : MeasurableSpace ↥(T.map L.diagU) := borel _
  have _ : BorelSpace ↥(T.map L.diagU) := ⟨rfl⟩
  have := submodule_isTopologicalAddGroup (L.lieTorusW T)
  have := submodule_isTopologicalAddGroup (L.lieTorus (T.map L.diagU))
  obtain ⟨hμH, U, hU, hUS⟩ := hμ
  let e := L.lieTorusDiagCLE T
  let E := L.torusDiagEquiv T
  have : CompactSpace ↥(T.map L.diagU) := E.toHomeomorph.compactSpace
  exact ⟨e.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map _ e.continuous e.symm.continuous,
    exists_nhds_map_eq_probHaar e.toHomeomorph (map_zero e) E
      (ρQ := fun t Y => ((t : L.EndWˣ) : L.EndW) = expA F (Y : L.EndW))
      (ρR := fun u X => ((u : L.Ambˣ) : L.Amb) = expA F (X : L.Amb))
      (L.eventually_expA_diagLie_lieTorusW T)
      (fun t _ hY => L.coe_torusDiagEquiv_eq_expA_iff T hY t) hU hUS⟩

/-- **`(Y, Y ⊕ 0) ↦ Y` carries `ν((T, T ⊕ 1)) dX` to `ν(T) dY`**, the converse of
`isExpCompatT_map_lieTorusDiagCLE`: if `μ` on Luo's `𝔱(F)` is compatible through `exp` with the
probability Haar measure of `(T, T ⊕ 1)(F)`, its image on `𝔱_W(F)` is compatible with that of
`T(F)`. -/
theorem isExpCompatTW_map_lieTorusDiagCLE_symm [CompactSpace ↥T]
    {μ : Measure ↥(L.lieTorus (T.map L.diagU))} (hμ : L.IsExpCompatT (T.map L.diagU) μ) :
    L.IsExpCompatTW T (μ.map (L.lieTorusDiagCLE T).symm) := by
  let _ : MeasurableSpace ↥T := borel _
  have _ : BorelSpace ↥T := ⟨rfl⟩
  let _ : MeasurableSpace ↥(T.map L.diagU) := borel _
  have _ : BorelSpace ↥(T.map L.diagU) := ⟨rfl⟩
  have := submodule_isTopologicalAddGroup (L.lieTorusW T)
  have := submodule_isTopologicalAddGroup (L.lieTorus (T.map L.diagU))
  obtain ⟨hμH, U, hU, hUS⟩ := hμ
  let e := L.lieTorusDiagCLE T
  let E := L.torusDiagEquiv T
  have : CompactSpace ↥(T.map L.diagU) := E.toHomeomorph.compactSpace
  have hO : e.symm ⁻¹' {Y | expA F (L.pair (L.asW Y.1) (L.extLie (L.asW Y.1))) =
      L.pair (L.asW (expA F Y.1)) (L.extGrp (L.asW (expA F Y.1)))} ∈ 𝓝 0 :=
    e.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact L.eventually_expA_diagLie_lieTorusW T)
  refine ⟨e.symm.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map _ e.symm.continuous e.continuous,
    exists_nhds_map_eq_probHaar e.symm.toHomeomorph (map_zero e.symm) E.symm
      (ρQ := fun u X => ((u : L.Ambˣ) : L.Amb) = expA F (X : L.Amb))
      (ρR := fun t Y => ((t : L.EndWˣ) : L.EndW) = expA F (Y : L.EndW)) hO
      (fun u X hX => ?_) hU hUS⟩
  obtain ⟨t, rfl⟩ := E.surjective u
  obtain ⟨Y, rfl⟩ := e.surjective X
  have hY : expA F (L.pair (L.asW Y.1) (L.extLie (L.asW Y.1))) =
      L.pair (L.asW (expA F Y.1)) (L.extGrp (L.asW (expA F Y.1))) := by
    have h := hX
    simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  have h := (L.coe_torusDiagEquiv_eq_expA_iff T hY t).symm
  simp only [ContinuousMulEquiv.symm_apply_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.symm_apply_apply]
  exact h

end Measure

/-! ## The limit `s → 0⁺` on one torus, Luo's side -/

section LuoLimit

variable (ψ : NontrivialAddChar F)

/-- **Luo's torus integral on `(T, T ⊕ 1)` tends to Waldspurger's on `T`**: for a torus `T` of
Waldspurger's `𝒯`, measures `ν(T) dY` on `𝔱_W(F)` and `ν((T, T ⊕ 1)) dX` on Luo's `𝔱(F)`
(compatible through `exp` with the probability Haar measures), and `θ_W`, `θ_V` as in
`tendsto_integral_geomIntegrand_mul_deltaW_rpow`,
`∫_{𝔱(F)} D^Ḡ(X)^{1/2} c_{θ_W ⊗ θ_V}(X) Δ(X)^{s − 1/2} dX →
∫_{𝔱_W(F)} c_{θ_W}(Y) c_{θ_V}(Y) D^H(Y) Δ(Y)^r dY` as `s → 0⁺`. -/
theorem tendsto_integral_gammaIntegrand_diagU (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (T : L.W1Torus) {μW : Measure ↥(L.lieTorusW T.1)} (hμW : L.IsExpCompatTW T.1 μW)
    {μ : Measure ↥(L.lieTorus (T.1.map L.diagU))} (hμ : L.IsExpCompatT (T.1.map L.diagU) μ) :
    Tendsto (fun s : ℝ => ∫ X : ↥(L.lieTorus (T.1.map L.diagU)),
        L.gammaIntegrand ψ (L.pureTensorLie θW θV) (T.1.map L.diagU) s X ∂μ)
      (𝓝[>] 0) (𝓝 (∫ Y : ↥(L.lieTorusW T.1), L.geomIntegrand ψ θW θV T.1 Y ∂μW)) := by
  have := L.compactSpace_w1Torus T
  have hμ' := L.isExpCompatT_map_lieTorusDiagCLE T.1 hμW
  have := submodule_isTopologicalAddGroup (L.lieTorus (T.1.map L.diagU))
  obtain ⟨_, _, _, _, _⟩ := submodule_topology (L.lieTorus (T.1.map L.diagU))
  have := hμ.1
  have := hμ'.1
  have he : μ = μW.map (L.lieTorusDiagCLE T.1) :=
    Measure.eq_of_isAddHaarMeasure_of_eq_near_zero _ hμ.2 hμ'.2
  have := hμW.1
  subst he
  let e := (L.lieTorusDiagCLE T.1).toHomeomorph.toMeasurableEquiv
  have hint : ∀ s : ℝ, ∫ X, L.gammaIntegrand ψ (L.pureTensorLie θW θV) (T.1.map L.diagU) s X
      ∂(μW.map (L.lieTorusDiagCLE T.1)) =
      ∫ Y : ↥(L.lieTorusW T.1), L.geomIntegrand ψ θW θV T.1 Y * ((L.deltaW Y ^ s : ℝ) : ℂ)
        ∂μW := fun s => by
    rw [show μW.map (L.lieTorusDiagCLE T.1) = μW.map e from rfl, MeasureTheory.integral_map_equiv]
    exact integral_congr_ae (Eventually.of_forall fun Y =>
      L.gammaIntegrand_diagLie ψ hW hV2 hθW.1 hθV.1 T s Y)
  simp only [hint]
  exact L.tendsto_integral_geomIntegrand_mul_deltaW_rpow ψ hW hV2 hfW hθW hfV hμG hθV T μW

end LuoLimit

end LuoDatum

end GSpinGGP
