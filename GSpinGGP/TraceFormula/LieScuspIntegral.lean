/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.UnipotentExp
import GSpinGGP.Foundations.FiltrationLinearPart

/-!
# `∫_{𝔲(F)} f_ω(X + N) dN = 0` for strongly cuspidal `f` (Waldspurger 2010 §8.2)

Let `ω` be a descent neighbourhood, `P = MU` a proper parabolic, `X ∈ ω ∩ 𝔭⁰(F)` and `f` strongly
cuspidal on `G(F)`.  Then `X + 𝔲(F) ⊆ ω` (`IsLieDescentNbhd.add_lieUnip_mem_iff`), so for every
`N ∈ 𝔲(F)` there are `g = e^X ∈ P(F)` and `e^{X+N} ∈ G(F)`, with `u(N) = e^{−X} e^{X+N} ∈ U(F)`
(`mem_parabolicP_of_expA`, `inv_mul_mem_parabolicU_of_expA`).  Put `Ψ(N) = log u(N) ∈ 𝔲(F)`, so
`f_ω(X + N) = f(g e^{Ψ(N)})`.

* `Ψ` is continuous and injective (`exp` is injective on `ω`).
* For the weight filtration `𝔲 ∩ C_{≥w}` (`w ≥ 1`), `Ψ` maps `𝔲 ∩ C_{≥w}` into itself and is
  additive and homogeneous modulo `C_{≥w+1}` (`log_inv_mul_expA_mem`, `log_inv_mul_expA_add_mem`,
  `log_inv_mul_expA_smul_mem`; from the increment lemmas of `TraceFormula/LieScuspSteps.lean` and
  the triangularity of `log`).
* Hence `Ψ` carries additive Haar measure of `𝔲(F)` to a multiple of itself
  (`isAddHaarMeasure_map_of_filtration`; its linear part is `(1 − e^{−ad X})/ad X` on `𝔲`, whose
  invertibility follows here from the injectivity of `Ψ`).

Then `∫_{𝔲} f_ω(X + N) dN = ∫_{𝔲} f(g e^{Ψ(N)}) dN = c ∫_{𝔲} f(g e^{M}) dM`
`= c c' ∫_{U(F)} f(g u) du = 0`
(`exists_map_expHomeomorph_eq_smul`; `integral_liftLie_eq_zero`).  No smallness of `X` beyond
`X ∈ ω` is used, and `Φ : N ↦ u(N)` need not be onto `U(F)`.
-/

noncomputable section

open MeasureTheory Topology Filter IsNilpotent

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-! ## 1. The graded properties of `N ↦ log(e^{−X} e^{X+N})` -/

section LogIncrement

variable {d} {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} {X : d.ambient}
  {g : ↥d.G} {γ : ↥(d.lieUnip FW FV) → ↥d.G}

/-- `e^{−X} e^{X+N} − 1` is nilpotent (it lies in `U(F)`). -/
theorem isNilpotent_inv_mul_expA_sub_one (hX : X ∈ d.liePar FW FV)
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hγ : ∀ N : ↥(d.lieUnip FW FV), (((γ N : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (X + (N : d.ambient)))
    (N : ↥(d.lieUnip FW FV)) :
    IsNilpotent ((((g⁻¹ * γ N : ↥d.G) : d.ambientˣ) : d.ambient) - 1) :=
  d.isNilpotent_unipIncl_sub_one ⟨g⁻¹ * γ N, d.inv_mul_mem_parabolicU_of_expA hX N.2 hg (hγ N)⟩

/-- `log u(M) − (u(M) − 1)` has weight `≥ w + 1` for `M ∈ 𝔲` of weight `≥ w`. -/
theorem log_inv_mul_expA_sub_mem (hX : X ∈ d.liePar FW FV)
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hγ : ∀ N : ↥(d.lieUnip FW FV), (((γ N : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (X + (N : d.ambient)))
    {w : ℤ} (hw : 1 ≤ w) {M : ↥(d.lieUnip FW FV)} (hM : (M : d.ambient) ∈ d.wtFilAmb FW FV w) :
    log ((((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient)) -
        ((((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient) - 1) ∈ d.wtFilAmb FW FV (w + 1) := by
  have h := log_sub_log_sub_mem_of_filtration (d.wtFilAmb FW FV) (d.wtFilAmb_anti FW FV)
    (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV) hw (a := 1)
    (b := (((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient)) (by rw [sub_self]; exact zero_mem _)
    (by simpa using d.inv_mul_expA_sub_one_mem hX (by omega) hM hg (hγ M))
    (by rw [sub_self]; exact IsNilpotent.zero)
    (isNilpotent_inv_mul_expA_sub_one hX hg hγ M)
  simpa using h

/-- `log u(M)` has weight `≥ w` for `M ∈ 𝔲` of weight `≥ w` (`w ≥ 1`). -/
theorem log_inv_mul_expA_mem (hX : X ∈ d.liePar FW FV)
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hγ : ∀ N : ↥(d.lieUnip FW FV), (((γ N : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (X + (N : d.ambient)))
    {w : ℤ} (hw : 1 ≤ w) {M : ↥(d.lieUnip FW FV)} (hM : (M : d.ambient) ∈ d.wtFilAmb FW FV w) :
    log ((((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient)) ∈ d.wtFilAmb FW FV w := by
  have h1 := log_inv_mul_expA_sub_mem hX hg hγ hw hM
  have h2 := d.inv_mul_expA_sub_one_mem hX (by omega) hM hg (hγ M)
  have := add_mem (d.wtFilAmb_anti FW FV (by omega : w ≤ w + 1) h1) h2
  simpa using this

/-- **Additivity of `Ψ = log u` modulo higher weight**: for `N ∈ 𝔲` and `M ∈ 𝔲` of weight `≥ w`
(`w ≥ 1`), `Ψ(N + M) − Ψ(N) − Ψ(M)` has weight `≥ w + 1`. -/
theorem log_inv_mul_expA_add_mem (hX : X ∈ d.liePar FW FV)
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hγ : ∀ N : ↥(d.lieUnip FW FV), (((γ N : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (X + (N : d.ambient)))
    {w : ℤ} (hw : 1 ≤ w) (N : ↥(d.lieUnip FW FV)) {M : ↥(d.lieUnip FW FV)}
    (hM : (M : d.ambient) ∈ d.wtFilAmb FW FV w) :
    log ((((g⁻¹ * γ (N + M) : ↥d.G) : d.ambientˣ) : d.ambient)) -
        log ((((g⁻¹ * γ N : ↥d.G) : d.ambientˣ) : d.ambient)) -
        log ((((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient)) ∈ d.wtFilAmb FW FV (w + 1) := by
  set a := (((g⁻¹ * γ N : ↥d.G) : d.ambientˣ) : d.ambient)
  set b := (((g⁻¹ * γ (N + M) : ↥d.G) : d.ambientˣ) : d.ambient)
  set v := (((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient)
  have hNM : (((γ (N + M) : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (X + (N : d.ambient) + (M : d.ambient)) := by
    rw [hγ, Submodule.coe_add, add_assoc]
  have hinc : b - a - (v - 1) ∈ d.wtFilAmb FW FV (w + 1) :=
    d.inv_mul_expA_increment_mem hX N.2 (by omega) hM hg (hγ N) (hγ M) hNM
  have hv : v - 1 ∈ d.wtFilAmb FW FV w := d.inv_mul_expA_sub_one_mem hX (by omega) hM hg (hγ M)
  have hba : b - a ∈ d.wtFilAmb FW FV w := by
    have := add_mem (d.wtFilAmb_anti FW FV (by omega : w ≤ w + 1) hinc) hv
    simpa using this
  have ha : a - 1 ∈ d.wtFilAmb FW FV 1 :=
    d.inv_mul_expA_sub_one_mem hX (by norm_num) (d.fst_mem_wtFil_one_of_mem_lieUnip N.2) hg (hγ N)
  have hlog := log_sub_log_sub_mem_of_filtration (d.wtFilAmb FW FV) (d.wtFilAmb_anti FW FV)
    (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV) hw ha hba
    (isNilpotent_inv_mul_expA_sub_one hX hg hγ N)
    (isNilpotent_inv_mul_expA_sub_one hX hg hγ (N + M))
  have hM' := log_inv_mul_expA_sub_mem hX hg hγ hw hM
  have e : log b - log a - log v =
      (log b - log a - (b - a)) - (log v - (v - 1)) + (b - a - (v - 1)) := by abel
  rw [e]
  exact add_mem (sub_mem hlog hM') hinc

/-- **Homogeneity of `Ψ = log u` modulo higher weight**: for `M ∈ 𝔲` of weight `≥ w` (`w ≥ 1`) and
`c ∈ F`, `Ψ(c M) − c Ψ(M)` has weight `≥ w + 1`. -/
theorem log_inv_mul_expA_smul_mem (hX : X ∈ d.liePar FW FV)
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hγ : ∀ N : ↥(d.lieUnip FW FV), (((γ N : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (X + (N : d.ambient)))
    {w : ℤ} (hw : 1 ≤ w) (c : F) {M : ↥(d.lieUnip FW FV)}
    (hM : (M : d.ambient) ∈ d.wtFilAmb FW FV w) :
    log ((((g⁻¹ * γ (c • M) : ↥d.G) : d.ambientˣ) : d.ambient)) -
        c • log ((((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient)) ∈
      d.wtFilAmb FW FV (w + 1) := by
  set v := (((g⁻¹ * γ M : ↥d.G) : d.ambientˣ) : d.ambient)
  set b := (((g⁻¹ * γ (c • M) : ↥d.G) : d.ambientˣ) : d.ambient)
  have hcM : (((γ (c • M) : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F (X + c • (M : d.ambient)) := by
    rw [hγ, Submodule.coe_smul]
  have hsm : b - 1 - c • (v - 1) ∈ d.wtFilAmb FW FV (w + w) :=
    d.inv_mul_expA_smul_mem hX (by omega) hM c hg (hγ M) hcM
  have hcM' : ((c • M : ↥(d.lieUnip FW FV)) : d.ambient) ∈ d.wtFilAmb FW FV w := by
    rw [Submodule.coe_smul]; exact Submodule.smul_mem _ c hM
  have h1 := log_inv_mul_expA_sub_mem hX hg hγ hw hcM'
  have h2 := log_inv_mul_expA_sub_mem hX hg hγ hw hM
  have e : log b - c • log v =
      (log b - (b - 1)) - c • (log v - (v - 1)) + (b - 1 - c • (v - 1)) := by
    simp only [smul_sub]; abel
  rw [e]
  exact add_mem (sub_mem h1 (Submodule.smul_mem _ c h2))
    (d.wtFilAmb_anti FW FV (by omega : w + 1 ≤ w + w) hsm)

end LogIncrement

/-! ## 2. The vanishing of `∫_{𝔲(F)} f_ω(X + N) dN` -/

/-- **`∫_{𝔲(F)} f_ω(X + N) dN = 0`** (Waldspurger 2010 §8.2), for any `ω ⊆ 𝔤⁰(F)` on which `exp` is
a homeomorphism onto some `Ω₀ ⊆ G(F)` and which contains `X + 𝔲(F)` (the general form of
`integral_liftLie_eq_zero`, for neighbourhoods that are not open in `𝔤⁰(F)`), a
continuous strongly cuspidal `f`, a proper parabolic `P = MU`, `X ∈ ω ∩ 𝔭⁰(F)` and any additive
Haar measure on `𝔲(F)`.  With `g = e^X ∈ P(F)` and `Ψ(N) = log(e^{−X} e^{X+N})`:
`f_ω(X + N) = f(g e^{Ψ(N)})`; `Ψ` is continuous, injective and graded-linear for the weight
filtration of `𝔲`, so `Ψ_* dN = c dN` (`isAddHaarMeasure_map_of_filtration`); `exp_* dN = c' du`
(`exists_map_expHomeomorph_eq_smul`); and `∫_{U(F)} f(g u) du = 0`. -/
theorem integral_liftLie_eq_zero_of_expHomeo {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (e : ↥ω ≃ₜ ↥Ω₀) (he : ∀ X : ↥ω,
      ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient))
    {f : ↥d.G → ℂ} (hfc : Continuous f)
    (hcusp : IsStronglyCuspidal d f) {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hP : d.IsProperFlagPair FW FV) {X : ↥d.lieZero} (hXω : X ∈ ω)
    (hX : (X : d.ambient) ∈ d.liePar FW FV)
    (hXNω : ∀ N : ↥(d.lieUnip FW FV), (⟨(X : d.ambient) + N, d.lie0.add_mem X.2
      (d.lieUnip_le_lie0 FW FV N.2)⟩ : ↥d.lieZero) ∈ ω) (μ : Measure ↥(d.lieUnip FW FV))
    [μ.IsAddHaarMeasure] :
    ∫ N : ↥(d.lieUnip FW FV), d.liftLie ω f
      ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩ ∂μ = 0 := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have := t2Space_of_moduleTopology F d.ambient
  have : ContinuousSMul F d.ambient := IsModuleTopology.toContinuousSMul F d.ambient
  have := submodule_isTopologicalAddGroup (d.lieUnip FW FV)
  obtain ⟨hlc, -, -, hsc, -⟩ := submodule_topology (d.lieUnip FW FV)
  -- the points `X + N ∈ ω` and the elements `e^{X+N}`
  set XN : ↥(d.lieUnip FW FV) → ↥ω := fun N =>
    ⟨⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩, hXNω N⟩
    with hXNdef
  have hXNc : Continuous XN :=
    ((continuous_const.add continuous_subtypeVal).subtype_mk _).subtype_mk _
  set γ : ↥(d.lieUnip FW FV) → ↥d.G := fun N => (e (XN N) : ↥d.G) with hγdef
  have hγ : ∀ N : ↥(d.lieUnip FW FV), (((γ N : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F ((X : d.ambient) + (N : d.ambient)) := fun N => he (XN N)
  have hγc : Continuous γ := continuous_subtypeVal.comp (e.continuous.comp hXNc)
  set g : ↥d.G := (e ⟨X, hXω⟩ : ↥d.G) with hgdef
  have hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := he ⟨X, hXω⟩
  have hgP : g ∈ d.parabolicP FW FV := d.mem_parabolicP_of_expA hX hg
  -- `u(N) = g⁻¹ e^{X+N} ∈ U(F)` and `Ψ(N) = log u(N)`
  set uN : ↥(d.lieUnip FW FV) → ↥(d.parabolicU FW FV) := fun N =>
    ⟨g⁻¹ * γ N, d.inv_mul_mem_parabolicU_of_expA hX N.2 hg (hγ N)⟩ with huNdef
  have huNc : Continuous uN := (continuous_const.mul hγc).subtype_mk _
  obtain ⟨eU, heU, heU'⟩ := d.exists_homeomorph_lieUnip_parabolicU FW FV
  set Ψ : ↥(d.lieUnip FW FV) → ↥(d.lieUnip FW FV) := fun N => eU.symm (uN N) with hΨdef
  have hΨ : ∀ N, ((Ψ N : ↥(d.lieUnip FW FV)) : d.ambient) =
      log ((((g⁻¹ * γ N : ↥d.G) : d.ambientˣ) : d.ambient)) := fun N => heU' (uN N)
  have hΨc : Continuous Ψ := eU.symm.continuous.comp huNc
  have hΨinj : Function.Injective Ψ := by
    intro N N' h
    have h1 : uN N = uN N' := eU.symm.injective h
    have h2 : γ N = γ N' := mul_left_cancel (congrArg Subtype.val h1)
    have h3 : XN N = XN N' := e.injective (Subtype.ext h2)
    have h4 := congrArg (fun Z : ↥ω => ((Z : ↥d.lieZero) : d.ambient)) h3
    simp only [hXNdef, add_right_inj] at h4
    exact Subtype.ext h4
  -- the weight filtration of `𝔲`
  set Fil : ℕ → Submodule F ↥(d.lieUnip FW FV) := fun k =>
    (d.wtFilAmb FW FV ((k : ℤ) + 1)).comap (d.lieUnip FW FV).subtype with hFildef
  have hmemFil : ∀ k (N : ↥(d.lieUnip FW FV)),
      N ∈ Fil k ↔ (N : d.ambient) ∈ d.wtFilAmb FW FV ((k : ℤ) + 1) := fun _ _ => Iff.rfl
  have hanti : Antitone Fil := fun a b hab =>
    Submodule.comap_mono (d.wtFilAmb_anti FW FV (by omega))
  have h0 : Fil 0 = ⊤ := by
    rw [eq_top_iff]
    intro N _
    rw [hmemFil, Nat.cast_zero, zero_add]
    exact d.fst_mem_wtFil_one_of_mem_lieUnip N.2
  obtain ⟨m, hm⟩ := d.exists_wtFilAmb_eq_bot FW FV
  have hn : Fil m = ⊥ := by
    rw [eq_bot_iff]
    intro N hN
    rw [hmemFil] at hN
    have := d.wtFilAmb_anti FW FV (by omega : (m : ℤ) ≤ m + 1) hN
    rw [hm, Submodule.mem_bot] at this
    exact (Submodule.mem_bot F).2 (Subtype.ext this)
  have hpres : ∀ k, ∀ y ∈ Fil k, Ψ y ∈ Fil k := fun k y hy => by
    rw [hmemFil, hΨ]
    exact log_inv_mul_expA_mem hX hg hγ (by omega) hy
  have hadd : ∀ k x, ∀ y ∈ Fil k, Ψ (x + y) - Ψ x - Ψ y ∈ Fil (k + 1) := fun k x y hy => by
    rw [hmemFil]
    simp only [Submodule.coe_sub, hΨ]
    have := log_inv_mul_expA_add_mem hX hg hγ (by omega) x hy
    push_cast
    rwa [add_assoc] at this
  have hsmul : ∀ k (c : F), ∀ y ∈ Fil k, Ψ (c • y) - c • Ψ y ∈ Fil (k + 1) :=
    fun k c y hy => by
      rw [hmemFil]
      simp only [Submodule.coe_sub, Submodule.coe_smul, hΨ]
      have := log_inv_mul_expA_smul_mem hX hg hγ (by omega) c hy
      push_cast
      rwa [add_assoc] at this
  -- `Ψ_* μ = c μ`
  have hH := isAddHaarMeasure_map_of_filtration m Fil hanti h0 hn hΨc hΨinj hpres hadd hsmul μ
  have hc : μ.map Ψ = Measure.addHaarScalarFactor (μ.map Ψ) μ • μ :=
    Measure.isAddLeftInvariant_eq_smul _ _
  -- `exp_* μ = c' du`
  have : LocallyCompactSpace ↥(d.parabolicU FW FV) :=
    eU.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨c', -, hc'⟩ := d.exists_map_expHomeomorph_eq_smul eU heU heU' μ Measure.haar
  -- the integrands
  set Gf : ↥(d.lieUnip FW FV) → ℂ := fun M => f (g * (eU M : ↥d.G)) with hGfdef
  have hGfc : Continuous Gf :=
    hfc.comp (continuous_const.mul (continuous_subtypeVal.comp eU.continuous))
  have hint : ∀ N : ↥(d.lieUnip FW FV), d.liftLie ω f
      ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩ = Gf (Ψ N) := by
    intro N
    rw [d.liftLie_eq f (XN N).2 (hγ N)]
    simp only [hGfdef, hΨdef, Homeomorph.apply_symm_apply, huNdef, mul_inv_cancel_left]
  have hG0 : ∫ M, Gf M ∂μ = 0 := by
    have h1 : ∫ M, Gf M ∂μ = ∫ u, f (g * (u : ↥d.G)) ∂(μ.map eU) := by
      have hcont : Continuous fun u : ↥(d.parabolicU FW FV) => f (g * (u : ↥d.G)) :=
        hfc.comp (continuous_const.mul continuous_subtypeVal)
      rw [integral_map eU.continuous.aemeasurable hcont.aestronglyMeasurable]
    rw [h1, hc', integral_smul_nnreal_measure, (hcusp FW FV hP g hgP).2, smul_zero]
  calc ∫ N : ↥(d.lieUnip FW FV), d.liftLie ω f
        ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩ ∂μ
      = ∫ N, Gf (Ψ N) ∂μ := integral_congr_ae (Eventually.of_forall hint)
    _ = ∫ M, Gf M ∂(μ.map Ψ) :=
        (integral_map hΨc.aemeasurable hGfc.aestronglyMeasurable).symm
    _ = 0 := by rw [hc, integral_smul_nnreal_measure, hG0, smul_zero]

/-- **`∫_{𝔲(F)} f_ω(X + N) dN = 0`** (Waldspurger 2010 §8.2) for a descent neighbourhood `ω`, a
continuous strongly cuspidal `f`, a proper parabolic `P = MU`, `X ∈ ω ∩ 𝔭⁰(F)` and any additive
Haar measure on `𝔲(F)`: `integral_liftLie_eq_zero_of_expHomeo`, with `X + 𝔲(F) ⊆ ω`
(`IsLieDescentNbhd.add_lieUnip_mem_iff`). -/
theorem integral_liftLie_eq_zero {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) {f : ↥d.G → ℂ} (hfc : Continuous f)
    (hcusp : IsStronglyCuspidal d f) {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hP : d.IsProperFlagPair FW FV) {X : ↥d.lieZero} (hXω : X ∈ ω)
    (hX : (X : d.ambient) ∈ d.liePar FW FV) (μ : Measure ↥(d.lieUnip FW FV))
    [μ.IsAddHaarMeasure] :
    ∫ N : ↥(d.lieUnip FW FV), d.liftLie ω f
      ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩ ∂μ = 0 := by
  obtain ⟨e, he⟩ := hω.exp_homeo
  exact d.integral_liftLie_eq_zero_of_expHomeo e he hfc hcusp hP hXω hX
    (fun N => (IsLieDescentNbhd.add_lieUnip_mem_iff d hω FW FV hX N).2 hXω) μ

end GGPData

end GSpinGGP
