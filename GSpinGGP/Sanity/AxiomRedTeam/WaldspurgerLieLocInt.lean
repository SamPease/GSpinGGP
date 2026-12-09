/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.WaldspurgerLie
import GSpinGGP.TraceFormula.LuoJHatExists
import GSpinGGP.TraceFormula.SOVGermUnique
import GSpinGGP.TraceFormula.SOLieTensor
import GSpinGGP.TraceFormula.SOLieCThetaSupport
import GSpinGGP.TraceFormula.SOLieCThetaTensor

/-!
# Checks of `waldspurger2010_7_9_locallyIntegrable`

* **Degenerate tori (V).**  When `𝔱(F)` is a point, the conclusion holds for every function,
  without the axiom (`locallyIntegrable_of_subsingleton_lieTorusW`).  This covers every `T` when
  `W = 0` (`locallyIntegrable_L0` at `L0`) and when `W` is a hyperbolic plane
  (`locallyIntegrable_of_isHypPlane_W`).
* **Junk values (V).**  For `f = 0` and every `τ` representing the zero orbital pairing, and for
  every `θ` vanishing on `so(W)_reg(F)` (arbitrary elsewhere, e.g. `θ = 0`) and every `τ`, the
  integrand is `0`, so the conclusion holds without the axiom
  (`locallyIntegrable_geomIntegrand_f_zero`, `locallyIntegrable_geomIntegrand_theta_junk`,
  `locallyIntegrable_geomIntegrand_theta_zero`; they
  use the axioms `germLie_unique_SO` (through `germLie_unique_SOV_of_not_isHypPlane` and
  `germLie_unique_SOW_of_not_isHypPlane`), `exists_isSelfDual` and
  `hc_exists_isOrbitMeasure_isJHat`, not `waldspurger2010_7_9_locallyIntegrable`). For `f = 0`, `τ`
  vanishes on `so(V)_reg(F)` (`eq_zero_of_isThetaFW1_zero`), so it has the zero local expansion at
  every semisimple point (`hasGermExpansionLie_soV_zero`), and the chosen germ is `0` by
  uniqueness.  The hypotheses are satisfiable (`isVeryCuspidal_zero`, `isThetaFW1_zero`,
  `isLieQuasiCharacter_zero_soW`).  These theorems assume that `W` is not a hyperbolic plane;
  when `W` is a hyperbolic plane, `𝔱 = 0` for every `T ∈ 𝒯` (`eq_zero_of_isW1Elt`, `torusH_zero`,
  `subsingleton_lieTorusW`) and `locallyIntegrable_of_isHypPlane_W` covers every integrand without
  any axiom.
* **Consistency (C)** with `waldspurger2010_lemme_6_1_exists_thetaF` and
  `waldspurger2010_thm_7_9` at `L0`: the three axioms applied together give the limit computed
  without them and the local integrability, also proved without them
  (`locallyIntegrable_with_thm_7_9_L0`).
* **Automation** (`automation_probe_locallyIntegrable`): on an arbitrary Luo datum, with the axiom
  instantiated and `τ` supplied by `waldspurger2010_lemme_6_1_exists_thetaF`, `simp_all` does not
  prove `False`; the probe is live (a planted false fact makes it prove `False`).  The same at
  `L0` with `θ = 0`, `f = 0` and all three axioms of `Literature/WaldspurgerLie.lean`
  instantiated (`automation_probe_locallyIntegrable_L0`).
* **A case where a naive count fails** (informal, not a Lean theorem).  `W` an anisotropic plane,
  `r = 0`, `d = 3`: `𝔱 = so(W)` is a line, `D^H ≡ 1`, `Δ^0 = 1`.  Near `Y = 0`, homogeneity of the
  regular orbit's `ĵ` alone would suggest `c_f(Y) ∼ |Y|⁻¹`, not locally integrable on a line.
  Waldspurger 2010 §7.6 (p. 1217) excludes this: for `d` odd the regular orbit `Õ` of the split
  group is induced from `0` of a split Cartan subalgebra, and "`ĵ(Õ, ·)` est à support dans
  l'ensemble des éléments qui appartiennent à une sous-algèbre de Borel", and "`ĵ(Õ, ·)`
  s'annule au voisinage de presque tout élément de `𝔱''(F)`".  That argument is already on the
  Lie algebra, so it carries over to the analogue asserted in §7.9.

Not covered: a nonzero torus with a nonzero quasi-character `θ` and a nonzero very cuspidal `f`
(the content of the axiom).
-/

noncomputable section
open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.AxiomRedTeam

open GSpinGGP GSpinGGP.Sanity GSpinGGP.LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}
  {ψ : NontrivialAddChar F}

/-- **(V) On a zero torus Lie algebra the conclusion holds for every function**, without the
axiom: `𝔱(F)` is a point, of finite measure.  This covers every `T` when `W = 0` (e.g. `L0`). -/
theorem locallyIntegrable_of_subsingleton_lieTorusW (T : L.W1Torus)
    [Subsingleton ↥(L.lieTorusW T.1)] (μT : Measure ↥(L.lieTorusW T.1)) [μT.IsAddHaarMeasure]
    (g : ↥(L.lieTorusW T.1) → ℂ) : LocallyIntegrable g μT := by
  have huniv : (Set.univ : Set ↥(L.lieTorusW T.1)) = {0} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨trivial, fun y _ => Subsingleton.elim _ _⟩
  have : IsFiniteMeasure μT := ⟨by rw [huniv]; exact isCompact_singleton.measure_lt_top⟩
  have hg : g = fun _ => g 0 := funext fun y => congrArg g (Subsingleton.elim _ _)
  rw [hg]
  exact (integrable_const _).locallyIntegrable

/-- **(V) When `W` is a hyperbolic plane, the conclusion holds for every integrand**, without any
axiom: every `T : L.W1Torus` is `⊥` (`eq_zero_of_isW1Elt`, `torusH_zero`), so `𝔱(F)` is a point
(`subsingleton_lieTorusW`). -/
theorem locallyIntegrable_of_isHypPlane_W (hW : IsHypPlane L.QW) (T : L.W1Torus)
    (μT : Measure ↥(L.lieTorusW T.1)) [μT.IsAddHaarMeasure]
    (g : ↥(L.lieTorusW T.1) → ℂ) : LocallyIntegrable g μT := by
  obtain ⟨Y, hY, hT⟩ := T.2
  have hbot : T.1 = ⊥ := by rw [← hT, eq_zero_of_isW1Elt hW hY, torusH_zero]
  have : Subsingleton ↥(L.lieTorusW T.1) := subsingleton_lieTorusW hbot
  exact locallyIntegrable_of_subsingleton_lieTorusW T μT g

/-- At `L0` (`W = 0`) every `𝔱(F)` is a point. -/
instance subsingleton_lieTorusW_L0 (T : (L0 (F := F)).W1Torus) :
    Subsingleton ↥((L0 (F := F)).lieTorusW T.1) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- **(V) At `L0` the conclusion holds for every `T` and every integrand**, without any axiom
(`subsingleton_lieTorusW_L0`). -/
theorem locallyIntegrable_L0 (T : (L0 (F := F)).W1Torus)
    (μT : Measure ↥((L0 (F := F)).lieTorusW T.1)) [μT.IsAddHaarMeasure]
    (g : ↥((L0 (F := F)).lieTorusW T.1) → ℂ) : LocallyIntegrable g μT :=
  locallyIntegrable_of_subsingleton_lieTorusW T μT g

/-- A function representing the zero orbital pairing (`IsThetaFW1` for `f = 0`) vanishes on
`so(V)_reg(F)`: it is `0` almost everywhere for the self-dual measure, which charges nonempty open
sets (`restrictForm_bV_nondegenerate`), and it is continuous on the open set `so(V)_reg(F)`. -/
theorem eq_zero_of_isThetaFW1_zero {μG : Measure ↥L.SOV} {τ : ↥L.soV → ℂ}
    (hτ : L.IsThetaFW1 ψ μG 0 τ) (X : ↥L.soV) (hX : IsRegularSS L.soV (X : L.EndV)) :
    τ X = 0 := by
  have := t2Space_of_moduleTopology F L.EndV
  have := isModuleTopology_lieSubalgebra (F := F) L.soV
  have := isTopologicalAddGroup_lieSubalgebra L.soV
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology L.soV
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate L.soV L.restrictForm_bV_nondegenerate ψ
  have := hsd.1
  have h0 : lieCentralizer L.soV (0 : L.EndV) = L.soV := by
    ext Y
    rw [mem_lieCentralizer, zero_mul, mul_zero]; exact and_iff_left rfl
  have hopen : IsOpen {X : ↥L.soV | IsRegularSS L.soV (X : L.EndV)} :=
    h0 ▸ L.isOpen_setOf_isRegularSS_soV (X := (0 : L.EndV)) rfl
  exact eqOn_of_integral_mul_eq (θ' := 0) hτ.2.1 locallyIntegrable_zero
    (fun f' hf hcs => by rw [hτ.2.2.2 f' ⟨hf, hcs⟩]; simp [extV_zero]) hopen hτ.2.2.1
    continuousOn_const hX

/-- A function vanishing on `so(V)_reg(F)` has the zero local expansion at every semisimple
`X`: the expansion is evaluated only at `X + Y` with `Y` small and regular in `so(V)_X`, which is
regular in `so(V)` (`exists_nhds_isRegularSS_add`). -/
theorem hasGermExpansionLie_soV_zero {τ : ↥L.soV → ℂ}
    (he : ∀ X : ↥L.soV, IsRegularSS L.soV (X : L.EndV) → τ X = 0) {X : L.EndV} (hX : IsSS F X) :
    HasGermExpansionLie L.SOV L.soV L.bV ψ τ X 0 := by
  obtain ⟨ω, hω, hreg⟩ := exists_nhds_isRegularSS_add F L.soV hX
  refine ⟨by simp, ω, hω, fun Y hY hYc hYr Z hZ => ?_⟩
  rw [he Z (by rw [hZ]; exact hreg Y hY hYc hYr)]
  simp

/-- `c_f(Y) = 0` at semisimple `Y ∈ so(W)` for `τ` vanishing on `so(V)_reg(F)`, neither `W` nor
`V` a hyperbolic plane (uniqueness of regular germs, `germLie_unique_SOV_of_not_isHypPlane`). -/
theorem cFW_eq_zero (hW : ¬ IsHypPlane L.QW) (hV2 : ¬ IsHypPlane L.QV) {τ : ↥L.soV → ℂ}
    (he : ∀ X : ↥L.soV, IsRegularSS L.soV (X : L.EndV) → τ X = 0) {Y : L.EndW}
    (hY : Y ∈ L.soW) (hss : IsSS F Y) : L.cFW ψ τ Y = 0 := by
  classical
  have hX := L.extLie_mem_soV hY
  have hssX := L.isSS_extLie hss
  have hz := hasGermExpansionLie_soV_zero (ψ := ψ) he hssX
  unfold cFW germLie
  split_ifs with hO h
  · exact L.germLie_unique_SOV_of_not_isHypPlane ψ hW hV2 τ hX hssX _ _ h.choose_spec hz _ hO
  all_goals rfl

/-- `c_θ(Y) = 0` for `θ = 0` at semisimple `Y ∈ so(W)`, neither `W` nor `V` a hyperbolic plane
(`germLie_unique_SOW_of_not_isHypPlane`). -/
theorem cThetaW_zero (hW : ¬ IsHypPlane L.QW) (hV2 : ¬ IsHypPlane L.QV) {Y : L.EndW}
    (hY : Y ∈ L.soW) (hss : IsSS F Y) : L.cThetaW ψ 0 Y = 0 := by
  classical
  have hz : HasGermExpansionLie L.SOW L.soW L.bW ψ 0 Y 0 :=
    ⟨by simp, Set.univ, Filter.univ_mem, fun _ _ _ _ _ _ => by simp⟩
  unfold cThetaW germLie
  split_ifs with hO h
  · exact L.germLie_unique_SOW_of_not_isHypPlane ψ hW hV2 0 hY hss _ _ h.choose_spec hz _ hO
  all_goals rfl

/-- A function vanishing on `so(W)_reg(F)` has the zero local expansion at every semisimple
`X` (`exists_nhds_isRegularSS_add`, as in `hasGermExpansionLie_soV_zero`). -/
theorem hasGermExpansionLie_soW_zero {θ : ↥L.soW → ℂ}
    (he : ∀ X : ↥L.soW, IsRegularSS L.soW (X : L.EndW) → θ X = 0) {X : L.EndW} (hX : IsSS F X) :
    HasGermExpansionLie L.SOW L.soW L.bW ψ θ X 0 := by
  obtain ⟨ω, hω, hreg⟩ := exists_nhds_isRegularSS_add F L.soW hX
  refine ⟨by simp, ω, hω, fun Y hY hYc hYr Z hZ => ?_⟩
  rw [he Z (by rw [hZ]; exact hreg Y hY hYc hYr)]
  simp

/-- `c_θ(Y) = 0` at semisimple `Y ∈ so(W)` for `θ` vanishing on `so(W)_reg(F)`, neither `W` nor
`V` a hyperbolic plane (`germLie_unique_SOW_of_not_isHypPlane`). -/
theorem cThetaW_eq_zero (hW : ¬ IsHypPlane L.QW) (hV2 : ¬ IsHypPlane L.QV) {θ : ↥L.soW → ℂ}
    (he : ∀ X : ↥L.soW, IsRegularSS L.soW (X : L.EndW) → θ X = 0) {Y : L.EndW}
    (hY : Y ∈ L.soW) (hss : IsSS F Y) : L.cThetaW ψ θ Y = 0 := by
  classical
  have hz := hasGermExpansionLie_soW_zero (ψ := ψ) he hss
  unfold cThetaW germLie
  split_ifs with hO h
  · exact L.germLie_unique_SOW_of_not_isHypPlane ψ hW hV2 θ hY hss _ _ h.choose_spec hz _ hO
  all_goals rfl

theorem isLieQuasiCharacter_zero_soW : IsLieQuasiCharacter L.SOW L.soW L.bW ψ 0 :=
  ⟨fun _ _ _ _ _ _ => rfl,
    fun _ _ => ⟨0, by simp, _, Filter.univ_mem, fun _ _ _ _ _ _ => by simp⟩⟩

/-- **(V) `f = 0`: the conclusion holds without the axiom**, for every `θ` and every `τ`
representing the zero pairing (neither `W` nor `V` a hyperbolic plane): the integrand is `0`.
The hypotheses are satisfiable (`isVeryCuspidal_zero`, `isThetaFW1_zero`). -/
theorem locallyIntegrable_geomIntegrand_f_zero (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV) (θ : ↥L.soW → ℂ) {μG : Measure ↥L.SOV} {τ : ↥L.soV → ℂ}
    (hτ : L.IsThetaFW1 ψ μG 0 τ) (T : L.W1Torus) (μT : Measure ↥(L.lieTorusW T.1)) :
    LocallyIntegrable (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ θ τ T.1 (Y : L.EndW))
      μT := by
  have h0 : (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ θ τ T.1 (Y : L.EndW)) = 0 := by
    funext Y
    unfold geomIntegrand
    split_ifs
    · rw [cFW_eq_zero hW hV2 (eq_zero_of_isThetaFW1_zero hτ) Y.2.1
        (L.isSS_of_mem_lieTorusW T Y.2)]
      simp
    · rfl
  rw [h0]
  exact locallyIntegrable_zero

/-- **(V) `θ = 0`: the conclusion holds without the axiom**, for every `τ` (neither `W` nor `V`
a hyperbolic plane): the integrand is `0`.  `θ = 0` is a quasi-character
(`isLieQuasiCharacter_zero_soW`). -/
theorem locallyIntegrable_geomIntegrand_theta_zero (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV) (τ : ↥L.soV → ℂ) (T : L.W1Torus)
    (μT : Measure ↥(L.lieTorusW T.1)) :
    LocallyIntegrable (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ 0 τ T.1 (Y : L.EndW))
      μT := by
  have h0 : (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ 0 τ T.1 (Y : L.EndW)) = 0 := by
    funext Y
    unfold geomIntegrand
    split_ifs
    · rw [cThetaW_zero hW hV2 Y.2.1 (L.isSS_of_mem_lieTorusW T Y.2)]
      simp
    · rfl
  rw [h0]
  exact locallyIntegrable_zero

/-- **(V) Junk `θ`: the conclusion holds without the axiom** for every `θ` vanishing on
`so(W)_reg(F)`, whatever its values elsewhere (possibly not measurable), and every `τ` (neither `W`
nor `V` a hyperbolic plane): `c_θ` reads `θ` only at regular elements, so the integrand is `0`. -/
theorem locallyIntegrable_geomIntegrand_theta_junk (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV) {θ : ↥L.soW → ℂ}
    (he : ∀ X : ↥L.soW, IsRegularSS L.soW (X : L.EndW) → θ X = 0) (τ : ↥L.soV → ℂ)
    (T : L.W1Torus) (μT : Measure ↥(L.lieTorusW T.1)) :
    LocallyIntegrable (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ θ τ T.1 (Y : L.EndW))
      μT := by
  have h0 : (fun Y : ↥(L.lieTorusW T.1) => L.geomIntegrand ψ θ τ T.1 (Y : L.EndW)) = 0 := by
    funext Y
    unfold geomIntegrand
    split_ifs
    · rw [cThetaW_eq_zero hW hV2 he Y.2.1 (L.isSS_of_mem_lieTorusW T Y.2)]
      simp
    · rfl
  rw [h0]
  exact locallyIntegrable_zero

/-- **(C) With `waldspurger2010_lemme_6_1_exists_thetaF` and `waldspurger2010_thm_7_9` at `L0`**:
the `τ` the first axiom gives, fed to Thm 7.9 and to the new axiom, gives the limit
`θ(0) μ_G(G) f(0)` computed without the axioms (`w1_Igeom`, `w1_tau`) together with the local
integrability on every `𝔱(F)`, which also holds without the axioms
(`locallyIntegrable_of_subsingleton_lieTorusW`). -/
theorem locallyIntegrable_with_thm_7_9_L0 (J : (L0 (F := F)).W1Input ψ)
    (θ : ↥(L0 (F := F)).soW → ℂ) (hθ : IsLieQuasiCharacter (L0 (F := F)).SOW (L0 (F := F)).soW
      (L0 (F := F)).bW ψ θ)
    (f : ↥(L0 (F := F)).soV → ℂ) (hf : IsTestFn f) :
    ∃ τ, Tendsto (J.IN θ f) atTop (𝓝 (J.Igeom θ τ)) ∧
      J.Igeom θ τ = θ 0 * ((J.μG.real Set.univ : ℂ) * f 0) ∧
      ∀ T : (L0 (F := F)).W1Torus, ∀ (μT : Measure ↥((L0 (F := F)).lieTorusW T.1))
        [μT.IsAddHaarMeasure], LocallyIntegrable
          (fun Y : ↥((L0 (F := F)).lieTorusW T.1) =>
            (L0 (F := F)).geomIntegrand ψ θ τ T.1 (Y : (L0 (F := F)).EndW)) μT := by
  obtain ⟨τ, hτ⟩ := waldspurger2010_lemme_6_1_exists_thetaF (L0 (F := F)) L0_nondeg_QV
    L0_not_isHypPlane_QV ψ J.μG J.μG_haar f (w1_isVeryCuspidal f hf)
  exact ⟨τ, waldspurger2010_thm_7_9 (L0 (F := F)) L0_nondeg_QV L0_not_isHypPlane_QV ψ J θ hθ f
    (w1_isVeryCuspidal f hf) τ hτ, by rw [w1_Igeom, w1_tau J.μG f τ hτ],
    fun T μT _ => waldspurger2010_7_9_locallyIntegrable (L0 (F := F)) L0_nondeg_QV
      L0_not_isHypPlane_QV ψ θ hθ f (w1_isVeryCuspidal f hf) J.μG J.μG_haar τ hτ T μT⟩

/-- **Automation probe** on `waldspurger2010_7_9_locallyIntegrable`, applied on an arbitrary Luo
datum with all hypotheses in context and `τ` supplied by `waldspurger2010_lemme_6_1_exists_thetaF`:
`simp_all` does not prove `False`.  The probe is live: the same context plus the planted false
fact `¬ LocallyIntegrable (…) μT` (the negation of the instantiated conclusion) lets `simp_all`
prove `False` (checked outside the library). -/
theorem automation_probe_locallyIntegrable (L : LuoDatum F) (hV : IsNondeg L.QV)
    (hV2 : ¬ IsHypPlane L.QV) (θ : ↥L.soW → ℂ) (hθ : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θ)
    (f : ↥L.soV → ℂ) (hf : L.IsVeryCuspidal f) (μG : Measure ↥L.SOV) (hμG : μG.IsHaarMeasure)
    (T : L.W1Torus) (μT : Measure ↥(L.lieTorusW T.1)) [μT.IsAddHaarMeasure] : True := by
  obtain ⟨τ, hτ⟩ := waldspurger2010_lemme_6_1_exists_thetaF L hV hV2 ψ μG hμG f hf
  have h := waldspurger2010_7_9_locallyIntegrable L hV hV2 ψ θ hθ f hf μG hμG τ hτ T μT
  fail_if_success (exfalso; simp_all; done)
  trivial

/-- **Automation probe at the degenerate datum `L0`** with all three `WaldspurgerLie` axioms
instantiated (`θ = 0`, `f = 0`, `τ` from `waldspurger2010_lemme_6_1_exists_thetaF`): `simp_all`
does not prove `False`.  Live: adding `¬ LocallyIntegrable (…) μT` lets `simp_all` prove `False`
(checked outside the library). -/
theorem automation_probe_locallyIntegrable_L0 (J : (L0 (F := F)).W1Input ψ)
    (T : (L0 (F := F)).W1Torus) (μT : Measure ↥((L0 (F := F)).lieTorusW T.1))
    [μT.IsAddHaarMeasure] : True := by
  obtain ⟨τ, hτ⟩ := waldspurger2010_lemme_6_1_exists_thetaF (L0 (F := F)) L0_nondeg_QV
    L0_not_isHypPlane_QV ψ J.μG J.μG_haar 0 isVeryCuspidal_zero
  have h1 := waldspurger2010_thm_7_9 (L0 (F := F)) L0_nondeg_QV L0_not_isHypPlane_QV ψ J 0
    isLieQuasiCharacter_zero_soW 0 isVeryCuspidal_zero τ hτ
  have h2 := waldspurger2010_7_9_locallyIntegrable (L0 (F := F)) L0_nondeg_QV
    L0_not_isHypPlane_QV ψ 0 isLieQuasiCharacter_zero_soW 0 isVeryCuspidal_zero J.μG J.μG_haar
    τ hτ T μT
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam
