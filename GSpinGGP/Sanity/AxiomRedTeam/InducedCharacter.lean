/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.InducedCharacter
import GSpinGGP.TraceFormula.QCContinuous
import GSpinGGP.TraceFormula.LeviProductGerm
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.TraceFormula.CentralCharKer
import GSpinGGP.TraceFormula.TorusConjugation
import GSpinGGP.Foundations.GSpinNearSemisimple
import GSpinGGP.Foundations.GermRegularCongr
import GSpinGGP.Foundations.RepresentationTwist
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandraLevi
import GSpinGGP.Sanity.AxiomRedTeam.InducedOrbit
import GSpinGGP.Sanity.AxiomRedTeam.SmoothRepresentationsLevi
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandraXi
import GSpinGGP.Sanity.GL2GoodK
import GSpinGGP.Sanity.GL2IsMx
import GSpinGGP.Sanity.GL2TorusLevi

/-!
# Red-team checks: induced characters and their germs

Checks of `bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3`
(`Literature/InducedCharacter.lean`).

## `bp_eq_3_4_3_parInd`

* **(V) `M = G` on the function side** (`check_indFun_empty`): for empty flags `L` and any
  quasi-character `θM`, `d.indFun L θM x = θM x` on `G_reg(F)` (`indFun_of_len_eq_zero`), without
  any new axiom.
* **(V) `M = G` on the representation side** (`check_parInd_empty`): for any `ParIndData` with
  empty flags and any unitary representation `D.σ`, `d.parInd D` is unitarily equivalent to
  `D.σ.comapCME E` (`E : G(F) ≃ₜ* P(F)/U(F)`), proved completely axiom-free (the modular character
  is `1` by unimodularity of `G`, and `f ↦ (vol K)^{1/2} f(1)` extends to a surjective intertwining
  isometry).
* **Junk-value checks** (`check_characterOn_nonjunk_parInd`, `check_weylDisc_and_regularSet`): for any
  tempered `D.σ`, `hc_character_exists_admissible_levi` applies to `D.σ.comapCME …`, so
  `characterOn` is never the junk `0`; `weylDisc` is strictly positive on both `G` and `M`;
  `indFun` on `G_reg` sees only `θM` on `M_reg`.
* **(C) Pointwise `charG = indFun` on `G_reg(F)`** (`eqOn_charG_parInd_check`): combining
  `bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3` with
  `continuousOn_regularSet_of_isQuasiCharacter` and `eqOn_charG_of_isCharacterOf_continuousOn`
  identifies `charG d (d.parInd D)` with `d.indFun L θ_σ` pointwise on `G_reg(F)`.
* **(C) Van Dijk vanishing on `G_{ell,reg}(F)`** (`check_vanDijk_ell`): proved from
  `bp_eq_3_4_3_parInd` alone (without `waldspurger2010_lemme_2_3`), using that `d.indFun L θM`
  vanishes on an open regular neighbourhood of any `x ∈ d.ellRegSet` (`indFun_eventually_zero`).
* **(C) Torus Levi on `gl2Data` / `gl2Levi`** (`check_bp_gl2_torus`): for any continuous unitary
  character `χ` of the abelian Levi quotient `P/U` (proved tempered via Følner sets and character
  twisting in `L²`), `charG gl2Data (parInd D) t = D^G(t)^{-1/2} (χ(t) + χ(w t w⁻¹))` at every
  split regular `t = inr (gl2Torus c)` (`c ≠ 1`), with `D^G(t) = |(1 - c⁻¹)(1 - c)|_F` computed
  explicitly (`gl2_weylDisc_G_torus`).

## `waldspurger2010_lemme_2_3`

* **(V) Zero function** (`check_waldspurger_zero`): `d.indFun L 0 = 0` has the zero expansion,
  and every germ of `0` on `M` vanishes (`germ_levi_zero`).
* **(V) `M = G` (empty flags)** (`check_waldspurger_empty_flags`): for arbitrary representatives
  `(r, g)`, `relConjClasses = {[x]}`, `𝔲 = 0`, `IsInducedFrom ↔ Eq`, and the right-hand side of
  `waldspurger2010_lemme_2_3` equals `germ d.G d.lie d.bilin ψ (d.indFun L θM) x O`, proved
  without `waldspurger2010_lemme_2_3` via `germ_eq_germ_of_centralizerIso`.
* **(V) Empty class set at elliptic regular `x`** (`check_waldspurger_elliptic`): for any proper
  Levi `L` and `x ∈ d.ellRegSet`, `d.indFun L θM` vanishes on a regular neighbourhood of `x` (by
  `exists_nhds_centralizer_le_of_isSS` and `indFun_eq_zero_of_mem_ellRegSet`), giving
  `HasGermExpansion … (d.indFun L θM) x 0` and `RHS = 0` without `waldspurger2010_lemme_2_3`.
* **(V) Torus Levi at split regular `x = inr (gl2Torus c)` (`c ≠ 1`)**
  (`check_waldspurger_gl2_torus`): on `gl2Data` / `gl2Levi`, `X^M(x)` has two distinct classes
  `{[t₁], [t₂]}` (`gl2_relConjClasses_torus`), `D^M = 1`, `𝔲_{t_i} = 0`, and for every
  quasi-character `θM` of `M`, `indFun L θM` has an explicit constant expansion near `x` whose
  sole germ equals both `indFun L θM x` and the right-hand side of `waldspurger2010_lemme_2_3`,
  proved without `waldspurger2010_lemme_2_3`.
* **(C) Independence of `(r, g)`** (`check_waldspurger_indep_rg`): two valid choices `(r₁, g₁)`
  and `(r₂, g₂)` produce the same right-hand side by `germ_unique`.
* **Live automation probes** (`automation_probe_bp`, `automation_probe_waldspurger`): both axioms
  instantiated on concrete data; `grind` and `simp_all` do not derive `False`.

Not covered in Lean: the value test at `gl2Data` / `gl2Levi`, `x = 1`, `θM = 1` (checked by hand:
for split regular `X` near `0`, `X^M(e^X)` has two elements and `D^G(e^X)^{1/2} = |α(X)|_F`, so
`indFun(e^X) = 2 / |α(X)|_F = ĵ(O_reg, X)` by `Sanity.NilpotentOrbit.jHat_regOrbit_split`, while
on elliptic `X` both vanish by `jHat_regOrbit_elliptic`, giving germ `1`, matching the right-hand
side `1 · 1 · 1 = 1`; `Sanity/NilpotentOrbit.lean` works on `M₂(F)` rather than `CliffordAlgebra`).
-/

noncomputable section

open MeasureTheory Topology Filter Module CliffordAlgebra GSpinGGP GSpinGGP.Sanity
open GSpinGGP.AxiomRedTeam

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace GSpinGGP.AxiomRedTeam.InducedCharacterCheck

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. `bp_eq_3_4_3_parInd`: (V) `M = G` (empty flags) on function and representation sides -/

section EmptyFlags

/-- For any isotropic flag of length `0`, `Fl.top = ⊥`. -/
private theorem flag_top_eq_bot_of_len_eq_zero {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (Fl : IsotropicFlag Q) (h0 : Fl.len = 0) : Fl.top = ⊥ := by
  have hlast : Fin.last Fl.len = 0 := Fin.ext (by simp [h0])
  change Fl.sub (Fin.last Fl.len) = ⊥
  rw [hlast, Fl.sub_zero]

/-- For empty flags (arbitrary `FW`, `FV` with `len = 0`), `P = G`. -/
theorem whittB_of_len_eq_zero (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (hW : FW.len = 0) (hV : FV.len = 0) : d.whittB FW FV = ⊤ := by
  rw [GGPData.whittB, flagStab_eq_top_of_len_eq_zero FW hW,
    flagStab_eq_top_of_len_eq_zero FV hV, Subgroup.comap_top, Subgroup.comap_top, inf_top_eq]

/-- For any isotropic flag of length `0`, its unipotent radical is trivial (`⊥`). -/
private theorem flagUnip_of_len_eq_zero {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q)
    (Fl : IsotropicFlag Q) (h0 : Fl.len = 0) : flagUnip Fl = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨-, -, h2, h3⟩
  have htop : Fl.top = ⊥ := flag_top_eq_bot_of_len_eq_zero Fl h0
  have hP : specP Q g = 1 := by
    refine LinearEquiv.ext fun v => ?_
    have hv : v ∈ (bform Q).orthogonal Fl.top := fun n hn => by
      rw [htop] at hn
      rw [show n = 0 from (Submodule.mem_bot F).1 hn]
      exact LinearMap.BilinForm.zero_left _
    have := h2 v hv
    rw [htop, Submodule.mem_bot, sub_eq_zero] at this
    simpa using this
  obtain ⟨c, hc⟩ : g ∈ (scalarGSpin Q).range := by rw [← ker_specP hQ]; exact hP
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Units.ext
  have := eq_one_of_scalar_of_isNilpotent (Q := Q)
    (x := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ⟨c, by rw [← hc]; rfl⟩ h3
  simpa using this

/-- For empty flags (arbitrary `FW`, `FV` with `len = 0`), `U = ⊥`. -/
theorem whittU_of_len_eq_zero (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (hW : FW.len = 0) (hV : FV.len = 0) : d.whittU FW FV = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨hWu, hVu⟩
  have h1 : d.fst u = 1 := by
    have : d.fst u ∈ flagUnip FW := hWu
    rwa [flagUnip_of_len_eq_zero d.nondeg FW hW, Subgroup.mem_bot] at this
  have h2 : d.snd u = 1 := by
    have : d.snd u ∈ flagUnip FV := hVu
    rwa [flagUnip_of_len_eq_zero d.nondeg_QV FV hV, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot, ← d.pair_fst_snd u, h1, h2]
  exact map_one d.pair

/-- For empty flags (`len = 0`), `G` itself is a Levi subgroup of `P = G`. -/
theorem isLevi_top_of_len_eq_zero (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) (hW : FW.len = 0) (hV : FV.len = 0) : d.IsLevi FW FV ⊤ where
  isClosed := isClosed_univ
  le := (whittB_of_len_eq_zero d FW FV hW hV).ge
  isComplement' := by
    rw [Subgroup.top_subgroupOf, whittU_of_len_eq_zero d FW FV hW hV, Subgroup.bot_subgroupOf]
    exact Subgroup.isComplement'_top_bot

/-- `G(F) ≃ₜ* P/U` for any pair of empty flags (`len = 0`). -/
def emptyFlagEquivOfLenZero (d : GGPData F) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (hW : FW.len = 0) (hV : FV.len = 0) : ↥d.G ≃ₜ* d.LeviQuot FW FV :=
  topContinuousMulEquiv.symm.trans (isLevi_top_of_len_eq_zero d FW FV hW hV).leviQuotContinuousMulEquiv

theorem emptyFlagEquivOfLenZero_apply (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) (hW : FW.len = 0) (hV : FV.len = 0) (g : ↥d.G) :
    emptyFlagEquivOfLenZero d FW FV hW hV g =
      QuotientGroup.mk ⟨g, (whittB_of_len_eq_zero d FW FV hW hV).ge (Subgroup.mem_top g)⟩ := rfl

/-- **(V) `bp_eq_3_4_3_parInd` at `M = G` (function side, axiom-free)**: for empty flags and any
quasi-character `θM`, `d.indFun L θM x = θM x` on `G_reg(F)` (`indFun_of_len_eq_zero`). -/
theorem check_indFun_empty (d : GGPData F) (L : d.FlagLeviDatum)
    (hW : L.FW.len = 0) (hV : L.FV.len = 0) (ψ : NontrivialAddChar F)
    (θM : ↥L.Mamb → ℂ) (hθ : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θM) :
    ∀ x ∈ regularSet d.G d.lie, ∀ hxM : (x : d.ambientˣ) ∈ L.Mamb,
      d.indFun L θM x = θM ⟨(x : d.ambientˣ), hxM⟩ := by
  intro x hx hxM
  refine d.indFun_of_len_eq_zero L hW hV θM x hxM fun m => ?_
  have hM : L.Mamb = d.G := FlagLeviDatumCheck.Mamb_eq_of_len_eq_zero L hW hV
  have hL : L.lie = d.lie := FlagLeviDatumCheck.lie_eq_of_len_eq_zero L hW hV
  have hxreg : (⟨(x : d.ambientˣ), hxM⟩ : ↥L.Mamb) ∈ regularSet L.Mamb L.lie := by
    change IsRegularSS L.lie ((x : d.ambientˣ) : d.ambient)
    rw [hL]
    exact hx
  exact hθ.1 m ⟨(x : d.ambientˣ), hxM⟩ hxreg

/-- **(V) `bp_eq_3_4_3_parInd` at `M = G` (representation side, axiom-free)**: for any `ParIndData`
with empty flags (`P = G`, `U = 1`) and any unitary representation `D.σ`, `d.parInd D` is unitarily
equivalent to `D.σ.comapCME E` (`E : G(F) ≃ₜ* P/U`).  Hence both sides of `bp_eq_3_4_3_parInd`
compute the character of `D.σ.comapCME E`. -/
theorem check_parInd_empty (d : GGPData F) (D : d.ParIndData)
    (hW : D.FW.len = 0) (hV : D.FV.len = 0) :
    UnitaryRep.IsEquivalent (d.parInd D)
      (D.σ.comapCME (emptyFlagEquivOfLenZero d D.FW D.FV hW hV)) := by
  let E : ↥d.G ≃ₜ* d.LeviQuot D.FW D.FV := emptyFlagEquivOfLenZero d D.FW D.FV hW hV
  have hPtop : D.P = ⊤ := whittB_of_len_eq_zero d D.FW D.FV hW hV
  -- Step 1: `δ_P = 1` because `P = G` and `G` is unimodular.
  have hdelta : ∀ p : ↥D.P, D.toIwasawaDecomp.delta p = 1 := fun p => by
    haveI := d.isMulRightInvariant_haar_G
    let eP : ↥D.P ≃ₜ* ↥d.G :=
      { toFun := fun q => q.1
        invFun := fun g => ⟨g, hPtop ▸ Subgroup.mem_top g⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        continuous_toFun := continuous_subtypeVal
        continuous_invFun := continuous_id.subtype_mk _ }
    change (Measure.modularCharacter p : ℝ) = 1
    rw [modularCharacter_map_continuousMulEquiv eP p,
      Measure.modularCharacter_eq_one_of_isMulRightInvariant Measure.haar (eP p), NNReal.coe_one]
  -- Step 2: Every `f ∈ D.smoothSpace` satisfies `f(g) = σ(E g) (f 1)`.
  have hfeval : ∀ (f : D.Pre) (g : ↥d.G), D.toFun f g = D.σ.ρ (E g) (D.toFun f 1) := fun f g => by
    let p : ↥D.P := ⟨g, hPtop ▸ Subgroup.mem_top g⟩
    have h := D.apply_mul_of_mem (D.toFun_mem f) p 1
    rw [hdelta p, Real.sqrt_one] at h
    simpa [p, E, emptyFlagEquivOfLenZero_apply] using h
  -- Step 3: `vol(K) > 0` is finite, and `T₀ : f ↦ √(vol K) · f(1)` is a linear isometry `Pre → H_σ`.
  let μK : Measure ↥D.K := Measure.haar
  have hμK_ne_top : μK Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hμK_pos : 0 < (μK Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μK ⟨1, trivial⟩) hμK_ne_top
  set c : ℝ := Real.sqrt (μK Set.univ).toReal
  have hc_pos : 0 < c := Real.sqrt_pos.2 hμK_pos
  have hc_sq : c * c = (μK Set.univ).toReal := Real.mul_self_sqrt hμK_pos.le
  let T₀Lin : D.Pre →ₗ[ℂ] D.σ.H :=
    { toFun := fun f => (c : ℂ) • D.toFun f 1
      map_add' := fun f₁ f₂ => smul_add (c : ℂ) (D.toFun f₁ 1) (D.toFun f₂ 1)
      map_smul' := fun a f => smul_comm (c : ℂ) a (D.toFun f 1) }
  have hT₀_inner : ∀ f₁ f₂ : D.Pre, inner ℂ (T₀Lin f₁) (T₀Lin f₂) = inner ℂ f₁ f₂ := fun f₁ f₂ => by
    rw [D.inner_def, GGPData.ParIndData.preInner]
    have hconst : (fun k : ↥D.K => inner ℂ (D.toFun f₁ k) (D.toFun f₂ k)) =
        fun _ => inner ℂ (D.toFun f₁ 1) (D.toFun f₂ 1) := by
      funext k
      rw [hfeval f₁ k, hfeval f₂ k]
      exact D.σ.isUnitary (E k) _ _
    rw [hconst, integral_const]
    change inner ℂ ((c : ℂ) • D.toFun f₁ 1) ((c : ℂ) • D.toFun f₂ 1) =
      (Measure.haar : Measure ↥D.K).real Set.univ • inner ℂ (D.toFun f₁ 1) (D.toFun f₂ 1)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      hc_sq, measureReal_def, Complex.real_smul]
  have hT₀_norm : ∀ f : D.Pre, ‖T₀Lin f‖ = ‖f‖ := fun f => by
    rw [@norm_eq_sqrt_re_inner ℂ, D.norm_def, ← D.inner_def, hT₀_inner]
  let T₀CLM : D.Pre →L[ℂ] D.σ.H :=
    T₀Lin.mkContinuous 1 fun f => by rw [one_mul, hT₀_norm]
  -- Step 4: Extend `T₀CLM` to a linear isometry `T : D.Hil →ₗᵢ[ℂ] D.σ.H`.
  let TMap : D.Hil →L[ℂ] D.σ.H :=
    T₀CLM.extend (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil)
  have hTMap_coe : ∀ f : D.Pre, TMap (f : D.Hil) = T₀Lin f := fun f => by
    change (T₀CLM.extend (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil))
      ((UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil) f) = T₀CLM f
    exact T₀CLM.extend_eq UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe D.Pre) f
  have hT_norm : ∀ x : D.Hil, ‖TMap x‖ = ‖x‖ := fun x => by
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp TMap.continuous) continuous_norm
    | ih f =>
      rw [hTMap_coe f, hT₀_norm f, UniformSpace.Completion.norm_coe]
  let T : D.Hil →ₗᵢ[ℂ] D.σ.H :=
    { toLinearMap := TMap.toLinearMap
      norm_map' := hT_norm }
  -- Step 5: `T` intertwines `(d.parInd D).ρ g` with `(D.σ.comapCME E).ρ g`.
  have hT_inter : ∀ (g : ↥d.G) (x : D.Hil),
      T ((d.parInd D).ρ g x) = (D.σ.comapCME E).ρ g (T x) := fun g x => by
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (T.continuous.comp ((d.parInd D).ρ g).continuous)
        (((D.σ.comapCME E).ρ g).continuous.comp T.continuous)
    | ih f =>
      change TMap (D.rho g (f : D.Hil)) = D.σ.ρ (E g) (TMap (f : D.Hil))
      rw [D.rho_coe, hTMap_coe, hTMap_coe]
      change (c : ℂ) • D.toFun (D.rightTransLin g f) 1 = D.σ.ρ (E g) ((c : ℂ) • D.toFun f 1)
      rw [GGPData.ParIndData.toFun_rightTransLin, one_mul, hfeval f g, map_smul]
  -- Step 6: `T` is surjective because its range is closed and contains the dense `smoothVectors D.σ`.
  have hT_surj : Function.Surjective T := by
    have hclosed : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
    have hsub : (smoothVectors D.σ : Set D.σ.H) ⊆ Set.range T := by
      intro v hv
      obtain ⟨U, hUo, hUv⟩ := (mem_smoothVectors_iff D.σ).1 hv
      let fv : ↥d.G → D.σ.H := fun g => D.σ.ρ (E g) ((c⁻¹ : ℂ) • v)
      have hfv_mem : fv ∈ D.smoothSpace := by
        refine ⟨fun p g => ?_, U.comap E.toMonoidHom, hUo.preimage E.continuous, fun g k hk => ?_⟩
        · rw [hdelta p, Real.sqrt_one]
          simp only [fv, Complex.ofReal_one, one_smul, map_mul]
          rfl
        · simp only [fv, map_mul, map_smul]
          have hk' : D.σ.ρ (E k) v = v := hUv (E k) hk
          change (c⁻¹ : ℂ) • D.σ.ρ (E g) (D.σ.ρ (E k) v) = (c⁻¹ : ℂ) • D.σ.ρ (E g) v
          rw [hk']
      let fPre : D.Pre := (⟨fv, D.smoothSpace_le_contSpace hfv_mem⟩ : ↥D.contSpace)
      refine ⟨(fPre : D.Hil), ?_⟩
      change TMap (fPre : D.Hil) = v
      rw [hTMap_coe]
      change (c : ℂ) • D.σ.ρ (E 1) ((c⁻¹ : ℂ) • v) = v
      rw [map_one, map_one]
      change (c : ℂ) • ((c⁻¹ : ℂ) • v) = v
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_pos.ne'
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    have hdense : Dense (smoothVectors D.σ : Set D.σ.H) := D.σ.dense_smoothVectors fun N hN => by
      obtain ⟨K, hKo, -, hKN⟩ := d.exists_compactOpenSubgroup_subset_leviQuot D.FW D.FV N hN
      exact ⟨K, hKo, hKN⟩
    have htop : Set.range T = Set.univ := by
      rw [← hclosed.closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hsub) hdense.closure_eq
    intro y
    exact Set.mem_range.1 (htop.symm ▸ Set.mem_univ y)
  exact ⟨LinearIsometryEquiv.ofSurjective T hT_surj, hT_inter⟩

end EmptyFlags

/-! ## 2. `bp_eq_3_4_3_parInd`: junk-value checks and pointwise `charG = indFun` -/

section Axiom1Consequences

/-- **Junk-value check**: `characterOn` in `bp_eq_3_4_3_parInd` is never the junk `0` (for every
tempered `D.σ`, `hc_character_exists_admissible_levi` applies to `D.σ.comapCME …`, yielding a
genuine character continuous on `M_reg(F)`). -/
theorem check_characterOn_nonjunk_parInd (d : GGPData F) (D : d.ParIndData)
    (L : d.FlagLeviDatum) (hLW : L.FW = D.FW) (hLV : L.FV = D.FV) (hσ : IsTempered D.σ) :
    let σM := D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)
    IsCharacterOf σM (characterOn σM (regularSet L.Mamb L.lie)) ∧
      ContinuousOn (characterOn σM (regularSet L.Mamb L.lie)) (regularSet L.Mamb L.lie) := by
  intro σM
  have hσM : σM.IsIrreducible := (UnitaryRep.isIrreducible_comapCME _ D.σ).2 hσ.1
  obtain ⟨hirr, hadm⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσM
  obtain ⟨θ, hθ, hcont⟩ := hc_character_exists_admissible_levi d L (smoothRep σM) hirr hadm
  have hθ' : IsCharacterOf σM θ := (congrFun (isCharacterOf_smoothRep σM) θ).mp hθ
  exact characterOn_spec σM (regularSet L.Mamb L.lie) ⟨θ, hθ', hcont⟩

/-- **Junk-value check**: `weylDisc` is strictly positive on `G` and `M`, and `indFun` on `G_reg`
depends only on `θM` on `M_reg`. -/
theorem check_weylDisc_and_regularSet (d : GGPData F) (L : d.FlagLeviDatum)
    (x : ↥d.G) (m : ↥L.Mamb) {θ₁ θ₂ : ↥L.Mamb → ℂ}
    (heq : Set.EqOn θ₁ θ₂ (regularSet L.Mamb L.lie)) (hx : x ∈ regularSet d.G d.lie) :
    0 < weylDisc d.lie (x : d.ambientˣ) ∧ 0 < weylDisc L.lie (m : d.ambientˣ) ∧
      d.indFun L θ₁ x = d.indFun L θ₂ x :=
  ⟨weylDisc_pos d x, L.weylDisc_lie_pos m, d.indFun_congr_regularSet L heq hx⟩

/-- **(C) Pointwise identification of `charG (parInd D)` with `indFun`** (combining
`bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3` via `continuousOn_regularSet_of_isQuasiCharacter`
and `eqOn_charG_of_isCharacterOf_continuousOn`). -/
theorem eqOn_charG_parInd_check (d : GGPData F) (ψ : NontrivialAddChar F)
    (D : d.ParIndData) (L : d.FlagLeviDatum)
    (hLW : L.FW = D.FW) (hLV : L.FV = D.FV) (hσ : IsTempered D.σ) :
    let θσ := characterOn (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)) (regularSet L.Mamb L.lie)
    IsQuasiCharacter d.G d.lie d.bilin ψ (d.indFun L θσ) ∧
      Set.EqOn (charG d (d.parInd D)) (d.indFun L θσ) (regularSet d.G d.lie) := by
  classical
  intro θσ
  set σM := D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)
  have hσM : σM.IsIrreducible := (UnitaryRep.isIrreducible_comapCME _ D.σ).2 hσ.1
  obtain ⟨hirr, hadm⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσM
  have hθσ_qc : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θσ := by
    change IsQuasiCharacter L.Mamb L.lie d.bilin ψ (characterOn σM (regularSet L.Mamb L.lie))
    rw [← characterOn_smoothRep]
    exact hc_character_isQuasiCharacter_admissible_levi d L ψ (smoothRep σM) hirr hadm
      L.restrictForm_lieCentralizer_nondegenerate
  have hind_qc : IsQuasiCharacter d.G d.lie d.bilin ψ (d.indFun L θσ) := by
    refine ⟨fun g y _ => d.indFun_conj L θσ g y, fun x hx => ?_⟩
    let r : ConjClasses ↥L.Mamb → ↥L.Mamb := Quotient.out
    have hr : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ), ConjClasses.mk (r c) = c :=
      fun c _ => Quotient.out_eq c
    let g : ConjClasses ↥L.Mamb → d.ambientˣ := fun c =>
      if hc : c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ) then
        ((mem_relConjClasses_mk L.Mamb_le (r c)).1 ((hr c hc).symm ▸ hc)).choose
      else 1
    have hg : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        g c ∈ d.G ∧ g c * (x : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ) := fun c hc => by
      simp only [g, dite_eq_left hc]
      exact ((mem_relConjClasses_mk L.Mamb_le (r c)).1 ((hr c hc).symm ▸ hc)).choose_spec
    obtain ⟨cx, hcx, -⟩ := waldspurger2010_lemme_2_3 d ψ L θσ hθσ_qc x hx r g hr hg
    exact ⟨cx, hcx⟩
  have hcont : ContinuousOn (d.indFun L θσ) (regularSet d.G d.lie) :=
    d.continuousOn_regularSet_of_isQuasiCharacter ψ hind_qc
  exact ⟨hind_qc, d.eqOn_charG_of_isCharacterOf_continuousOn (d.parInd D)
    (bp_eq_3_4_3_parInd d D L hLW hLV hσ) hcont⟩

end Axiom1Consequences

/-! ## 3. `waldspurger2010_lemme_2_3`: (V) zero function, `M = G` (empty flags), elliptic vanishing,
and van Dijk vanishing -/

section Axiom2General

/-- **(V) `waldspurger2010_lemme_2_3` for the zero function** (without `waldspurger2010_lemme_2_3`):
`indFun L 0 = 0` has the zero expansion, and every germ of `0` on `M` vanishes (`germ_levi_zero`). -/
theorem check_waldspurger_zero (d : GGPData F) (ψ : NontrivialAddChar F) (L : d.FlagLeviDatum)
    (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (r : ConjClasses ↥L.Mamb → ↥L.Mamb) (g : ConjClasses ↥L.Mamb → d.ambientˣ)
    (hg : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      g c ∈ d.G ∧ g c * (x : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ)) :
    HasGermExpansion d.G d.lie d.bilin ψ (d.indFun L 0) x 0 ∧
      ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        ∀ O' : NilOrbit (grpCentralizer L.Mamb (r c : d.ambientˣ))
            (lieCentralizer L.lie ((r c : d.ambientˣ) : d.ambient)),
          germ L.Mamb L.lie d.bilin ψ 0 (r c) O' = 0 := by
  refine ⟨?_, fun c hc O' => ?_⟩
  · refine ⟨by simp, Set.univ, Filter.univ_mem, fun X _ _ _ y _ => ?_⟩
    rw [d.indFun_zero L y]
    simp
  · obtain ⟨-, hgx⟩ := hg c hc
    have hss_rc : IsSS F ((r c : d.ambientˣ) : d.ambient) := by
      rw [← hgx]
      exact (isSS_units_conj (g c) _).2 hx
    exact germ_levi_zero L ψ (r c) hss_rc (L.restrictForm_lieCentralizer_nondegenerate (r c) hss_rc) O'

/-- Transport of `IsQuasiCharacter` along equal subgroups and Lie subalgebras. -/
private theorem isQuasiCharacter_congr_eq {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]
    [Module.Finite F A] [IsModuleTopology F A] {b : LinearMap.BilinForm F A}
    {ψ : NontrivialAddChar F} {G₁ G₂ : Subgroup Aˣ} {𝔤₁ 𝔤₂ : LieSubalgebra F A}
    (hG : G₁ = G₂) (h𝔤 : 𝔤₁ = 𝔤₂) {θ : ↥G₁ → ℂ} (hθ : IsQuasiCharacter G₁ 𝔤₁ b ψ θ) :
    IsQuasiCharacter G₂ 𝔤₂ b ψ (fun y => θ ⟨y.1, hG.symm ▸ y.2⟩) := by
  subst hG h𝔤; exact hθ

/-- Transport of `NilOrbit` and `germ` along equal subgroups, Lie subalgebras, and points. -/
private theorem nilOrbit_germ_congr_eq {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A]
    [Module.Finite F A] [IsModuleTopology F A] {b : LinearMap.BilinForm F A}
    {ψ : NontrivialAddChar F} {G₁ G₂ : Subgroup Aˣ} {𝔤₁ 𝔤₂ : LieSubalgebra F A}
    (hG : G₁ = G₂) (h𝔤 : 𝔤₁ = 𝔤₂) {θ : ↥G₁ → ℂ} {x₁ : ↥G₁} {x₂ : ↥G₂} (hx : (x₁ : Aˣ) = x₂)
    (O₂ : NilOrbit (grpCentralizer G₂ x₂) (lieCentralizer 𝔤₂ ((x₂ : Aˣ) : A))) :
    ∃ O₁ : NilOrbit (grpCentralizer G₁ x₁) (lieCentralizer 𝔤₁ ((x₁ : Aˣ) : A)),
      (O₁ ∈ NilReg _ _ ↔ O₂ ∈ NilReg _ _) ∧
      (Subtype.val '' nilOrbitSet O₁ : Set A) = Subtype.val '' nilOrbitSet O₂ ∧
      germ G₁ 𝔤₁ b ψ θ x₁ O₁ =
        germ G₂ 𝔤₂ b ψ (fun y => θ ⟨y.1, hG.symm ▸ y.2⟩) x₂ O₂ := by
  subst hG h𝔤
  obtain rfl : x₁ = x₂ := Subtype.ext hx
  exact ⟨O₂, Iff.rfl, rfl, rfl⟩

/-- `relConjClasses` along equal subgroups `H = G` is the singleton `{[x]}`. -/
private theorem relConjClasses_of_eq {A : Type*} [Ring A] {H G : Subgroup Aˣ} (hHG : H = G)
    (x : ↥G) :
    relConjClasses H G (x : Aˣ) = {ConjClasses.mk (⟨x.1, hHG.symm ▸ x.2⟩ : ↥H)} := by
  subst hHG
  exact relConjClasses_self x.2

open Classical in
/-- **(V) `waldspurger2010_lemme_2_3` at `M = G` (empty flags), without
`waldspurger2010_lemme_2_3`**: for any quasi-character `θM`, semisimple `x`, and arbitrary
representatives `(r, g)`, `d.indFun L θM` has a local expansion at `x`, and the right-hand side of
`waldspurger2010_lemme_2_3` at every regular `O` equals `germ d.G d.lie d.bilin ψ (d.indFun L θM) x O`. -/
theorem check_waldspurger_empty_flags (d : GGPData F) (ψ : NontrivialAddChar F)
    (L : d.FlagLeviDatum) (hW : L.FW.len = 0) (hV : L.FV.len = 0)
    (θM : ↥L.Mamb → ℂ) (hθ : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θM)
    (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (r : ConjClasses ↥L.Mamb → ↥L.Mamb) (g : ConjClasses ↥L.Mamb → d.ambientˣ)
    (hr : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ), ConjClasses.mk (r c) = c)
    (hg : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      g c ∈ d.G ∧ g c * (x : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ)) :
    (∃ cx, HasGermExpansion d.G d.lie d.bilin ψ (d.indFun L θM) x cx) ∧
    ∀ O ∈ NilReg (grpCentralizer d.G (x : d.ambientˣ))
        (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)),
      ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
        ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
          (Real.sqrt (weylDisc L.lie (r c : d.ambientˣ)) : ℂ) *
          ∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r c : d.ambientˣ))
              (lieCentralizer L.lie ((r c : d.ambientˣ) : d.ambient)),
            (if IsInducedFrom
                (lieCentralizer (d.unipLie L.FW L.FV) ((r c : d.ambientˣ) : d.ambient) :
                  Set d.ambient)
                (conjAd F (g c) '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O')
            then germ L.Mamb L.lie d.bilin ψ θM (r c) O' else 0) =
      germ d.G d.lie d.bilin ψ (d.indFun L θM) x O := by
  have hM : L.Mamb = d.G := FlagLeviDatumCheck.Mamb_eq_of_len_eq_zero L hW hV
  have hL : L.lie = d.lie := FlagLeviDatumCheck.lie_eq_of_len_eq_zero L hW hV
  have hU : d.unipLie L.FW L.FV = ⊥ := d.unipLie_of_len_eq_zero hW hV
  let θG : ↥d.G → ℂ := fun y => θM ⟨y.1, hM.symm ▸ y.2⟩
  have hθG_qc : IsQuasiCharacter d.G d.lie d.bilin ψ θG :=
    isQuasiCharacter_congr_eq hM hL hθ
  have hind_eq : Set.EqOn (d.indFun L θM) θG (regularSet d.G d.lie) := fun y hy =>
    check_indFun_empty d L hW hV ψ θM hθ y hy (hM.symm ▸ y.2)
  -- Step 1: Existence of expansion for `indFun L θM` at `x` follows from `θG`.
  have hexp : ∃ cx, HasGermExpansion d.G d.lie d.bilin ψ (d.indFun L θM) x cx := by
    obtain ⟨cx, hcx⟩ := hθG_qc.2 x hx
    exact ⟨cx, (hasGermExpansion_congr_nhds_regularSet hx
      (Filter.Eventually.of_forall fun y hy => (hind_eq hy).symm)).1 hcx⟩
  refine ⟨hexp, fun O hO => ?_⟩
  -- Step 2: `relConjClasses` is the singleton `{c₀}`.
  let c₀ : ConjClasses ↥L.Mamb := ConjClasses.mk ⟨x.1, hM.symm ▸ x.2⟩
  have hrel : relConjClasses L.Mamb d.G (x : d.ambientˣ) = {c₀} := relConjClasses_of_eq hM x
  have hc₀ : c₀ ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ) := by rw [hrel]; exact Set.mem_singleton _
  obtain ⟨hgG, hgx⟩ := hg c₀ hc₀
  let u : ↥d.G := ⟨g c₀, hgG⟩
  -- Step 3: Collapse outer sum and cancel `√D^G(x)⁻¹ * √D^L(r c₀)`.
  rw [hrel, finsum_mem_singleton]
  have hD : weylDisc L.lie (r c₀ : d.ambientˣ) = weylDisc d.lie (x : d.ambientˣ) := by
    rw [hL, ← hgx]
    simpa [u] using GGPData.weylDisc_conj (d := d) (x := x) u
  rw [hD, ← mul_assoc, inv_mul_cancel₀
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weylDisc_pos d x)).ne'), one_mul]
  -- Step 4: `𝔲_{r c₀} = {0}` and `IsInducedFrom {0} (conjAd u '' O) O' ↔ O' = u·O`.
  have hUcSet : (lieCentralizer (d.unipLie L.FW L.FV) ((r c₀ : d.ambientˣ) : d.ambient) :
      Set d.ambient) = {0} := by
    rw [hU]
    ext X
    simp only [SetLike.mem_coe, mem_lieCentralizer, LieSubalgebra.mem_bot, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, mul_zero, zero_mul]⟩⟩
  rw [hUcSet]
  let yG : ↥d.G := u * x * u⁻¹
  have hyG_eq : (yG : d.ambientˣ) = (r c₀ : d.ambientˣ) := by
    simp [yG, u, hgx]
  let ι := d.unitConjCentralizerIso u x
  let O_y : NilOrbit (grpCentralizer d.G (yG : d.ambientˣ))
      (lieCentralizer d.lie ((yG : d.ambientˣ) : d.ambient)) :=
    ι.nilOrbitEquiv d.conj_mem_lie_of_mem O
  have hO_y_reg : O_y ∈ NilReg _ _ :=
    (ι.nilOrbitEquiv_mem_nilReg_iff d.conj_mem_lie_of_mem d.conj_mem_lie_of_mem O).2 hO
  have hO_y_set : Subtype.val '' nilOrbitSet O_y =
      conjAd F (g c₀) '' (Subtype.val '' nilOrbitSet O) := by
    ext Z
    simp only [Set.mem_image]
    have hiff := ι.exists_mem_nilOrbitSet_nilOrbitEquiv_iff d.conj_mem_lie_of_mem O (· = Z)
    rw [hiff]
    constructor
    · rintro ⟨X, hXO, hXZ⟩
      exact ⟨X.1, ⟨X, hXO, rfl⟩, hXZ⟩
    · rintro ⟨_, ⟨X, hXO, rfl⟩, hXZ⟩
      exact ⟨X, hXO, hXZ⟩
  obtain ⟨O_M, hOM_reg_iff, hOM_set, hgerm_trans⟩ :=
    nilOrbit_germ_congr_eq hM hL (θ := θM) (x₁ := r c₀) (x₂ := yG) hyG_eq.symm O_y
  have hOM_reg : O_M ∈ NilReg _ _ := hOM_reg_iff.2 hO_y_reg
  rw [← hO_y_set, ← hOM_set]
  have hsingle : ∀ O' : NilOrbit (grpCentralizer L.Mamb (r c₀ : d.ambientˣ))
      (lieCentralizer L.lie ((r c₀ : d.ambientˣ) : d.ambient)),
      IsInducedFrom ({0} : Set d.ambient) (Subtype.val '' nilOrbitSet O_M)
        (Subtype.val '' nilOrbitSet O') ↔ O_M = O' :=
    fun O' => isInducedFrom_nilOrbit_zero_iff O_M O'
  simp_rw [hsingle]
  have hsum : (∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r c₀ : d.ambientˣ))
      (lieCentralizer L.lie ((r c₀ : d.ambientˣ) : d.ambient)),
      if O_M = O' then germ L.Mamb L.lie d.bilin ψ θM (r c₀) O' else 0) =
      germ L.Mamb L.lie d.bilin ψ θM (r c₀) O_M := by
    rw [finsum_eq_single
        (f := fun O' => ∑ᶠ (_ : O' ∈ NilReg (grpCentralizer L.Mamb (r c₀ : d.ambientˣ))
          (lieCentralizer L.lie ((r c₀ : d.ambientˣ) : d.ambient))),
          if O_M = O' then germ L.Mamb L.lie d.bilin ψ θM (r c₀) O' else 0)
        O_M (fun O' hne => by simp only [if_neg (Ne.symm hne), finsum_zero])]
    simp only [hOM_reg, finsum_true, ↓reduceIte]
  rw [hsum]
  -- Step 5: `germ L.Mamb ... θM (r c₀) O_M = germ d.G ... θG yG O_y = germ d.G ... θG x O`.
  rw [hgerm_trans]
  have hyss : IsSS F ((yG : d.ambientˣ) : d.ambient) := by
    change IsSS F (((u * x * u⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)
    rw [show ((u * x * u⁻¹ : ↥d.G) : d.ambientˣ) = (u : d.ambientˣ) * (x : d.ambientˣ) * (u : d.ambientˣ)⁻¹
      by simp]
    exact (isSS_units_conj (u : d.ambientˣ) _).2 hx
  have hconj_germ : germ d.G d.lie d.bilin ψ θG yG O_y = germ d.G d.lie d.bilin ψ θG x O := by
    refine germ_eq_germ_of_centralizerIso d d ψ θG θG hθG_qc x yG hx hyss ι ?_ O
    obtain ⟨ω, hω, hreg⟩ := exists_nhds_mul_expA_mem_regularSet d x hx
    refine ⟨ω, hω, fun X hXω hXc hXr y' hy' => ?_⟩
    have hexp_conj : expA F (ι.lin X) =
        ((u : d.ambientˣ) : d.ambient) * expA F X *
          (((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) := by
      change expA F (conjAd F (u : d.ambientˣ) X) = conjAd F (u : d.ambientˣ) (expA F X)
      exact (map_expA_of_algHom_injective (conjAd F (u : d.ambientˣ)).toAlgHom
        (conjAd F (u : d.ambientˣ)).injective X).symm
    have hconj_y' : (((u⁻¹ * y' * u : ↥d.G) : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F X := by
      have h1 : (((u⁻¹ * y' * u : ↥d.G) : d.ambientˣ) : d.ambient) =
          (((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * ((y' : d.ambientˣ) : d.ambient) *
            ((u : d.ambientˣ) : d.ambient) := by simp
      rw [h1, hy', hexp_conj]
      change (((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
          ((((u : d.ambientˣ) : d.ambient) * ((x : d.ambientˣ) : d.ambient) *
            (((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) *
            (((u : d.ambientˣ) : d.ambient) * expA F X *
              (((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient))) *
          ((u : d.ambientˣ) : d.ambient) = _
      simp [mul_assoc]
    refine ⟨u⁻¹ * y' * u, hconj_y', ?_⟩
    have hzreg : u⁻¹ * y' * u ∈ regularSet d.G d.lie :=
      hreg X hXω hXc hXr (u⁻¹ * y' * u) hconj_y'
    have h2 := hθG_qc.1 u (u⁻¹ * y' * u) hzreg
    rwa [show u * (u⁻¹ * y' * u) * u⁻¹ = y' by group] at h2
  rw [hconj_germ]
  exact germ_congr_nhds_regularSet hx
    (Filter.Eventually.of_forall fun y hy => (hind_eq hy).symm) O

open Classical in
/-- **(V) `waldspurger2010_lemme_2_3` for an empty class set at elliptic regular `x`** (without
`waldspurger2010_lemme_2_3`): for any proper Levi `L`, any `θM`, and `x ∈ d.ellRegSet`,
`X^M(x) = ∅` so the right-hand side is `0`, and `d.indFun L θM` vanishes on a regular
neighbourhood of `x` (so `HasGermExpansion … (d.indFun L θM) x 0`). -/
theorem check_waldspurger_elliptic (d : GGPData F) (ψ : NontrivialAddChar F)
    (L : d.FlagLeviDatum) (hprop : d.IsProperFlagPair L.FW L.FV)
    (θM : ↥L.Mamb → ℂ) {x : ↥d.G} (hx : x ∈ d.ellRegSet)
    (r : ConjClasses ↥L.Mamb → ↥L.Mamb) (g : ConjClasses ↥L.Mamb → d.ambientˣ) :
    HasGermExpansion d.G d.lie d.bilin ψ (d.indFun L θM) x 0 ∧
      ∀ O : NilOrbit (grpCentralizer d.G (x : d.ambientˣ))
          (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)),
        ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
          ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
            (Real.sqrt (weylDisc L.lie (r c : d.ambientˣ)) : ℂ) *
            ∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r c : d.ambientˣ))
                (lieCentralizer L.lie ((r c : d.ambientˣ) : d.ambient)),
              (if IsInducedFrom
                  (lieCentralizer (d.unipLie L.FW L.FV) ((r c : d.ambientˣ) : d.ambient) :
                    Set d.ambient)
                  (conjAd F (g c) '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O')
              then germ L.Mamb L.lie d.bilin ψ θM (r c) O' else 0) = 0 := by
  -- Step 1: The class set `X^M(x)` is empty, giving `RHS = 0` immediately.
  have hempty := L.relConjClasses_eq_empty_of_mem_ellRegSet hprop hx
  refine ⟨?_, fun O => by rw [hempty, finsum_mem_empty, mul_zero]⟩
  -- Step 2: Build a neighbourhood of `0 ∈ 𝔤_x` where `y = x e^X` is regular and lies in the
  -- centralizer-shrinking neighbourhoods `UW`, `UV` on both `W` and `V`.
  have hxss : IsSS F ((x : d.ambientˣ) : d.ambient) := hx.1.1
  have hxW_ss : IsSS F (((d.fst x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :=
    isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hxss
  have hxV_ss : IsSS F (((d.snd x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) :=
    isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hxss
  obtain ⟨UW, hUW, hcentW⟩ := exists_nhds_centralizer_le_of_isSS (d.fst x) hxW_ss
  obtain ⟨UV, hUV, hcentV⟩ := exists_nhds_centralizer_le_of_isSS (d.snd x) hxV_ss
  obtain ⟨ω₁, hω₁, hreg⟩ := exists_nhds_mul_expA_mem_regularSet d x hxss
  have hnbhd : {y : ↥d.G | d.fst y ∈ UW ∧ d.snd y ∈ UV} ∈ 𝓝 x :=
    Filter.inter_mem (d.continuous_fst.continuousAt.preimage_mem_nhds hUW)
      (d.continuous_snd.continuousAt.preimage_mem_nhds hUV)
  have hω₂ := eventually_mul_expA_mem F (G := d.G) (x := x) hnbhd
  refine ⟨by simp, ω₁ ∩ _, Filter.inter_mem hω₁ hω₂, fun X hX hXc hXr y hy => ?_⟩
  have hy_reg : y ∈ regularSet d.G d.lie := hreg X hX.1 hXc hXr y hy
  have ⟨hyW, hyV⟩ : d.fst y ∈ UW ∧ d.snd y ∈ UV := hX.2 y hy
  -- Step 3: `y = x e^X` commutes with `x`, so `Z_G(y) ≤ Z_G(x)` on both factors.
  have hcomm_yx : y * x = x * y := by
    have hXcomm : Commute ((x : d.ambientˣ) : d.ambient) X := (mem_lieCentralizer.1 hXc).2
    have hecomm : Commute ((x : d.ambientˣ) : d.ambient) (expA F X) :=
      commute_expA_of_commute hXcomm
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, hy]
    rw [mul_assoc, ← hecomm.eq, ← mul_assoc]
  have hle : (Subgroup.centralizer ({y} : Set ↥d.G) : Set ↥d.G) ⊆
      (Subgroup.centralizer ({x} : Set ↥d.G) : Set ↥d.G) := by
    intro k hk
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hk ⊢
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    have hky : k * y = y * k := (hk y (Set.mem_singleton y)).symm
    have hkW : d.fst k * d.fst x = d.fst x * d.fst k :=
      hcentW (d.fst y) hyW (by simpa [map_mul] using congrArg d.fst hcomm_yx)
        (d.fst k) (by simpa [map_mul] using congrArg d.fst hky)
    have hkV : d.snd k * d.snd x = d.snd x * d.snd k :=
      hcentV (d.snd y) hyV (by simpa [map_mul] using congrArg d.snd hcomm_yx)
        (d.snd k) (by simpa [map_mul] using congrArg d.snd hky)
    have hkx : k * x = x * k := by
      rw [← d.pair_fst_snd k, ← d.pair_fst_snd x, ← map_mul, ← map_mul,
        Prod.mk_mul_mk, Prod.mk_mul_mk, hkW, hkV]
    exact hkx.symm
  -- Step 4: `mk '' Z_G(y)` is closed in `G/A_G`, hence compact as a closed subset of `mk '' Z_G(x)`,
  -- so `y ∈ d.ellRegSet` and `indFun L θM y = 0`.
  have hclosed_img : IsClosed ((QuotientGroup.mk ''
      (Subgroup.centralizer ({y} : Set ↥d.G) : Set ↥d.G)) : Set (↥d.G ⧸ d.AG)) := by
    rw [← (QuotientGroup.isQuotientMap_mk (N := d.AG)).isClosed_preimage]
    have hpre : (QuotientGroup.mk : ↥d.G → ↥d.G ⧸ d.AG) ⁻¹'
        (QuotientGroup.mk '' (Subgroup.centralizer ({y} : Set ↥d.G) : Set ↥d.G)) =
        (Subgroup.centralizer ({y} : Set ↥d.G) : Set ↥d.G) := by
      ext k
      refine ⟨fun ⟨z, hz, hzk⟩ => ?_, fun hk => ⟨k, hk, rfl⟩⟩
      have ha : z⁻¹ * k ∈ d.AG := QuotientGroup.eq.1 hzk
      have hk_eq : k = z * (z⁻¹ * k) := by group
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hz ⊢
      intro w hw
      rw [Set.mem_singleton_iff.1 hw, hk_eq]
      have hz' := hz y (Set.mem_singleton y)
      have ha' := Subgroup.mem_center_iff.mp (d.AG_le_center ha) y
      rw [← mul_assoc, hz', mul_assoc, ha', ← mul_assoc]
    rw [hpre]
    haveI := subgroup_t2Space F d.ambient d.G
    have hset : (Subgroup.centralizer ({y} : Set ↥d.G) : Set ↥d.G) = {k : ↥d.G | y * k = k * y} := by
      ext k; simp [Subgroup.mem_centralizer_iff]
    rw [hset]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hy_ell : y ∈ d.ellRegSet :=
    ⟨hy_reg, hx.2.of_isClosed_subset hclosed_img (Set.image_mono hle)⟩
  rw [d.indFun_eq_zero_of_mem_ellRegSet L hprop θM hy_ell]
  simp

/-- `indFun` vanishes near an elliptic regular point (from the axiom-free expansion `0`). -/
theorem indFun_eventually_zero (d : GGPData F) (L : d.FlagLeviDatum)
    (hprop : d.IsProperFlagPair L.FW L.FV) (θM : ↥L.Mamb → ℂ) {x : ↥d.G} (hx : x ∈ d.ellRegSet) :
    ∀ᶠ y in 𝓝[regularSet d.G d.lie] x, d.indFun L θM y = 0 := by
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  have hxr : x ∈ regularSet d.G d.lie := d.ellRegSet_subset_regularSet hx
  obtain ⟨-, ω, hω, hexp⟩ := (check_waldspurger_elliptic d ψ L
    hprop θM hx (fun _ => 1) (fun _ => 1)).1
  obtain ⟨Ω, hΩo, hgΩ, hΩ⟩ := d.exists_isOpen_forall_eq_conj_mul_expA x hxr.1 hω
  filter_upwards [inter_mem_nhdsWithin _ (hΩo.mem_nhds hgΩ)] with r ⟨hrreg, hrΩ⟩
  obtain ⟨k, z, -, rfl, Y, hYω, hYl, hzY⟩ := hΩ r hrΩ
  have hv : (((x * z : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F Y := by rw [← hzY]; rfl
  rw [d.indFun_conj, hexp Y hYω hYl (GGPData.isRegularSS_lieCentralizer_of_mem_regularSet d hxr hYl) _ hv]
  simp

/-- **(C) Van Dijk vanishing on the elliptic regular set** (from `bp_eq_3_4_3_parInd` alone,
without `waldspurger2010_lemme_2_3`, matching the statement of `vanDijk_charG_parInd_ell`). -/
theorem check_vanDijk_ell (d : GGPData F) (η : CentralCharOn d) (D : d.ParIndData)
    (hD : d.IsTempIndData η D) :
    ∀ x ∈ d.ellRegSet, charG d (d.parInd D) x = 0 := by
  obtain ⟨L, hLW, hLV⟩ := d.exists_flagLeviDatum D.FW D.FV
  have hprop : d.IsProperFlagPair L.FW L.FV := by rw [hLW, hLV]; exact hD.proper
  intro x hx
  have hxr : x ∈ regularSet d.G d.lie := d.ellRegSet_subset_regularSet hx
  set θ := d.indFun L (characterOn (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot))
    (regularSet L.Mamb L.lie)) with hθdef
  have hbp : IsCharacterOf (d.parInd D) θ :=
    (congrFun (isCharacterOf_smoothRep (d.parInd D)) θ).mp
      (bp_eq_3_4_3_parInd d D L hLW hLV hD.tempered)
  rw [charG_eq_characterOn]
  by_cases h : ∃ θ', IsCharacterOf (d.parInd D) θ' ∧ ContinuousOn θ' (regularSet d.G d.lie)
  · obtain ⟨hch, hcont⟩ := characterOn_spec (d.parInd D) (regularSet d.G d.lie) h
    have hro : IsOpen (regularSet d.G d.lie) := (hc_regularSet_open_conull d).1
    have hev : ∀ᶠ y in 𝓝 x, y ∈ regularSet d.G d.lie ∧ θ y = 0 := by
      have h0 := indFun_eventually_zero d L hprop (characterOn
        (D.σ.comapCME (hLW ▸ hLV ▸ L.equivLeviQuot)) (regularSet L.Mamb L.lie)) hx
      rw [hro.nhdsWithin_eq hxr] at h0
      filter_upwards [hro.mem_nhds hxr, h0] with y h1 h2 using ⟨h1, h2⟩
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hev
    have hae : ∀ᵐ y ∂(Measure.haar : Measure ↥d.G).restrict V,
        characterOn (d.parInd D) (regularSet d.G d.lie) y = (fun _ => (0 : ℂ)) y := by
      filter_upwards [ae_restrict_of_ae (hch.ae_eq hbp), ae_restrict_mem hVo.measurableSet]
        with y hy hyV
      rw [hy, (hV y hyV).2]
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae hVo
      (hcont.mono fun y hy => (hV y hy).1) continuousOn_const hxV
  · unfold characterOn
    rw [dite_eq_right h]; rfl

end Axiom2General

/-! ## 4. Torus Levi on `gl2Data` / `gl2Levi`: (V) `waldspurger2010_lemme_2_3` and (C) `bp_eq_3_4_3_parInd` -/

section GL2TorusLevi

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝐟" => (GGPData.gl2Basis (F := F))
local notation "𝕃" => (GGPData.gl2Levi (F := F))
local notation "𝕄" => (gl2Flag (F := F))

/-- **`X^M(inr (gl2Torus c))` has exactly two distinct classes `{[t], [w t w⁻¹]}`** for every
`c ≠ 1` (including `c = -1`). -/
theorem gl2_relConjClasses_torus {c : Fˣ} (hc : (c : F) ≠ 1) :
    relConjClasses (𝕄).Mamb (𝔾).G (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) : (𝔾).ambientˣ) =
      {ConjClasses.mk (gl2TorusM c), ConjClasses.mk (gl2TorusConjM c)} ∧
    ConjClasses.mk (gl2TorusM c) ≠ ConjClasses.mk (gl2TorusConjM c) := by
  refine ⟨?_, fun h => gl2TorusM_ne_conjM hc (gl2_mk_inj h)⟩
  ext q
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, rfl, g, hg, hgm⟩
    -- Step 1: Decompose `m = (a, s * gl2Torus e)`; since `W = 0` is commutative, `a = 1`.
    obtain ⟨mG, hmM, hm_eq⟩ := m.2
    obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
    have hgm' : g * (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) : (𝔾).ambientˣ) * g⁻¹ =
        (mG : (𝔾).ambientˣ) := hgm.trans hm_eq.symm
    have hW1 : (𝔾).fst mG = 1 := by
      have h1 := congrArg (fun u : (𝔾).ambientˣ => (u : (𝔾).ambient).1) hgm'
      have h1' : (g : (𝔾).ambient).1 * 1 * ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).1 =
          ((mG : (𝔾).ambientˣ) : (𝔾).ambient).1 := by
        simpa [GGPData.gl2_inr_val] using h1
      have hinv : (g : (𝔾).ambient).1 * ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).1 = 1 :=
        congrArg Prod.fst (Units.mul_inv g)
      rw [mul_one, hinv] at h1'
      exact Subtype.ext (Units.ext h1'.symm)
    -- Step 2: `m_V = s(1 - gl2E) + se·gl2E` is conjugate to `gl2Torus c`, hence satisfies
    -- `(T - 1)(T - c) = 0`, forcing `s, s e ∈ {1, c}`.
    have hV_conj : (g : (𝔾).ambient).2 *
        ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
        ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 =
        ((mG : (𝔾).ambientˣ) : (𝔾).ambient).2 := by
      simpa [GGPData.gl2_inr_val] using
        congrArg (fun u : (𝔾).ambientˣ => (u : (𝔾).ambient).2) hgm'
    have hmV_val : ((mG : (𝔾).ambientˣ) : (𝔾).ambient).2 =
        (s : F) • (1 - GGPData.gl2E) + ((s : F) * (e : F)) • GGPData.gl2E := by
      change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) = _
      rw [hV, Subgroup.coe_mul, Units.val_mul, GGPData.gl2Torus_val]
      change algebraMap F _ (s : F) * (1 + ((e : F) - 1) • GGPData.gl2E) = _
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, smul_smul,
        smul_sub]
      module
    have haeval : (((mG : (𝔾).ambientˣ) : (𝔾).ambient).2 - 1) *
        (((mG : (𝔾).ambientˣ) : (𝔾).ambient).2 - algebraMap F _ (c : F)) = 0 := by
      have hgi : ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 * (g : (𝔾).ambient).2 = 1 :=
        congrArg Prod.snd (Units.inv_mul g)
      have hgi' : (g : (𝔾).ambient).2 * ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 = 1 :=
        congrArg Prod.snd (Units.mul_inv g)
      set gv : CliffordAlgebra (𝔾).QV := (g : (𝔾).ambient).2
      set gvi : CliffordAlgebra (𝔾).QV := ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2
      set tv : CliffordAlgebra (𝔾).QV :=
        ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
      have hccomm : gv * algebraMap F (CliffordAlgebra (𝔾).QV) (c : F) * gvi =
          algebraMap F (CliffordAlgebra (𝔾).QV) (c : F) := by
        rw [← Algebra.commutes (c : F) gv, mul_assoc, hgi']; exact mul_one _
      have hfac1 : gv * tv * gvi - 1 = gv * (tv - 1) * gvi := by
        simp only [mul_sub, sub_mul, mul_one, hgi']
      have hfac2 : gv * tv * gvi - algebraMap F _ (c : F) =
          gv * (tv - algebraMap F _ (c : F)) * gvi := by
        rw [mul_sub, sub_mul, hccomm]
      have hfac : (gv * tv * gvi - 1) * (gv * tv * gvi - algebraMap F _ (c : F)) =
          gv * ((tv - 1) * (tv - algebraMap F _ (c : F))) * gvi := by
        rw [hfac1, hfac2]
        calc (gv * (tv - 1) * gvi) * (gv * (tv - algebraMap F _ (c : F)) * gvi)
            = gv * (tv - 1) * (gvi * gv) * (tv - algebraMap F _ (c : F)) * gvi := by
              simp only [mul_assoc]
          _ = gv * ((tv - 1) * (tv - algebraMap F _ (c : F))) * gvi := by
              rw [hgi]; simp only [mul_one, mul_assoc]
      rw [← hV_conj]
      change (gv * tv * gvi - 1) * (gv * tv * gvi - algebraMap F _ (c : F)) = 0
      rw [hfac, GGPData.gl2Torus_aeval, mul_zero, zero_mul]
    rw [hmV_val, Algebra.algebraMap_eq_smul_one] at haeval
    have he := GGPData.gl2E_mul_self (F := F)
    have hrel_idem : (((s : F) - 1) * ((s : F) - (c : F))) • (1 - GGPData.gl2E (F := F)) +
        (((s : F) * (e : F) - 1) * ((s : F) * (e : F) - (c : F))) • GGPData.gl2E = 0 := by
      have hcalc : ((s : F) • (1 - GGPData.gl2E (F := F)) + ((s : F) * (e : F)) • GGPData.gl2E - 1) *
          ((s : F) • (1 - GGPData.gl2E) + ((s : F) * (e : F)) • GGPData.gl2E - (c : F) • 1) =
          (((s : F) - 1) * ((s : F) - (c : F))) • (1 - GGPData.gl2E) +
          (((s : F) * (e : F) - 1) * ((s : F) * (e : F) - (c : F))) • GGPData.gl2E := by
        simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one, he]
        module
      rw [← hcalc]
      exact haeval
    obtain ⟨hs_root, hse_root⟩ := gl2_idempotent_eq_zero hrel_idem
    -- Step 3: `m_V` is not scalar (since `gl2Torus c` is not scalar), so `e ≠ 1` and `s ≠ s e`.
    have he_ne_one : (e : F) ≠ 1 := by
      intro he1
      have hscal : ((mG : (𝔾).ambientˣ) : (𝔾).ambient).2 =
          algebraMap F (CliffordAlgebra (𝔾).QV) (s : F) := by
        rw [hmV_val, he1, show (s : F) * 1 = s from mul_one _, Algebra.algebraMap_eq_smul_one]
        module
      have hgi : ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 * (g : (𝔾).ambient).2 = 1 :=
        congrArg Prod.snd (Units.inv_mul g)
      have ht_scal : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) :
          CliffordAlgebra (𝔾).QV) = algebraMap F (CliffordAlgebra (𝔾).QV) (s : F) := by
        calc _ = ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 *
              ((mG : (𝔾).ambientˣ) : (𝔾).ambient).2 * (g : (𝔾).ambient).2 := by
              rw [← hV_conj]; simp only [mul_assoc, hgi, mul_one]
              rw [← mul_assoc, hgi, one_mul]
          _ = algebraMap F (CliffordAlgebra (𝔾).QV) (s : F) := by
              rw [hscal, ← Algebra.commutes (s : F), mul_assoc, hgi]; exact mul_one _
      rw [GGPData.gl2Torus_val, Algebra.algebraMap_eq_smul_one] at ht_scal
      have h0 : (1 - (s : F)) • (1 - GGPData.gl2E (F := F)) +
          ((c : F) - (s : F)) • GGPData.gl2E = 0 := by
        have hdiff : ((1 : CliffordAlgebra (𝔾).QV) + ((c : F) - 1) • GGPData.gl2E) -
            (s : F) • (1 : CliffordAlgebra (𝔾).QV) = 0 := sub_eq_zero.2 ht_scal
        rw [← hdiff]; module
      have ⟨h1s, hcs⟩ := gl2_idempotent_eq_zero h0
      exact hc (by linear_combination hcs - h1s)
    have hs_ne_se : (s : F) ≠ (s : F) * (e : F) := fun h =>
      he_ne_one (mul_left_cancel₀ s.ne_zero (by simpa using h.symm))
    -- Step 4: The two ordered pairs `(s, e) ∈ {(1, c), (c, c⁻¹)}` give `gl2TorusM c` and `gl2TorusConjM c`.
    rcases mul_eq_zero.1 hs_root with hs1 | hsc
    · have hs' : s = 1 := Units.ext (sub_eq_zero.1 hs1)
      have hse_c : (s : F) * (e : F) = (c : F) := by
        rcases mul_eq_zero.1 hse_root with h1 | h2
        · rw [hs', Units.val_one, one_mul, sub_eq_zero] at h1
          exact absurd h1 he_ne_one
        · exact sub_eq_zero.1 h2
      have he' : e = c := Units.ext (by simpa [hs'] using hse_c)
      left
      congr 1
      refine Subtype.ext ?_
      rw [← hm_eq]
      have hmG_eq : mG = (𝔾).inr (GGPData.gl2Torus c) := by
        rw [← (𝔾).pair_fst_snd mG, hW1, hV, hs', he', map_one, one_mul]; rfl
      rw [hmG_eq]; rfl
    · have hs' : s = c := Units.ext (sub_eq_zero.1 hsc)
      have hse_1 : (s : F) * (e : F) = 1 := by
        rcases mul_eq_zero.1 hse_root with h1 | h2
        · exact sub_eq_zero.1 h1
        · rw [sub_eq_zero] at h2
          exact absurd (by rw [h2, hs']) hs_ne_se
      have he' : e = c⁻¹ := Units.ext (by
        rw [Units.val_inv_eq_inv_val]
        exact eq_inv_of_mul_eq_one_right (by simpa [hs'] using hse_1))
      right
      congr 1
      refine Subtype.ext ?_
      rw [← hm_eq]
      have hmG_eq : mG = (𝔾).inr (scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹) := by
        rw [← (𝔾).pair_fst_snd mG, hW1, hV, hs', he']; rfl
      rw [hmG_eq]; rfl
  · rintro (rfl | rfl)
    · exact ⟨gl2TorusM c, rfl, 1, (𝔾).G.one_mem, by simp [gl2TorusM]⟩
    · exact ⟨gl2TorusConjM c, rfl, ((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ), gl2Weyl.2,
        gl2Weyl_conj_torusM c⟩

/-- The lower root vector `F₀ = ι(𝐟 0) ι(𝐟 1) ∈ gspin(V)`. -/
private def gl2F0 : CliffordAlgebra (𝔾).QV :=
  ι (𝔾).QV (𝐟 0) * ι (𝔾).QV (𝐟 1)

private theorem gl2F0_mem_gspin : gl2F0 (F := F) ∈ gspin (𝔾).QV :=
  ι_mul_ι_mem_gspin _ _ _

private theorem gl2F0_adV (j : Fin 3) :
    adV (𝔾).QV (gl2F0 (F := F)) (𝐟 j) = ![0, (2 : F) • 𝐟 0, -(𝐟 1)] j := by
  rw [gl2F0, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]
  fin_cases j <;> simp

private theorem gl2Torus_conj_gl2F0 (c : Fˣ) :
    ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
      gl2F0 (F := F) *
      (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
        CliffordAlgebra (𝔾).QV) = (c : F) • gl2F0 (F := F) := by
  have h0 := ι_specP (Q := (𝔾).QV) (GGPData.gl2Torus c) (𝐟 0)
  have h1 := ι_specP (Q := (𝔾).QV) (GGPData.gl2Torus c) (𝐟 1)
  rw [GGPData.gl2_torus_apply c 0] at h0
  simp only [Matrix.cons_val_zero, map_smul] at h0
  rw [GGPData.gl2_torus_apply c 1] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_smul] at h1
  calc ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * gl2F0 *
        (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
          CliffordAlgebra (𝔾).QV)
      = (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
          ι (𝔾).QV (𝐟 0) * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
            (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) *
        (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
          ι (𝔾).QV (𝐟 1) * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
            (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) := by
        simp only [gl2F0, mul_assoc, Units.inv_mul_cancel_left]
    _ = ((c : F) • ι (𝔾).QV (𝐟 0)) * ι (𝔾).QV (𝐟 1) := by rw [← h0, ← h1]
    _ = (c : F) • gl2F0 := smul_mul_assoc _ _ _

/-- The 5-element root-space basis `(1, 0), (0, 1), (0, gl2E), (0, gl2E0), (0, gl2F0)` of
`gl2Data.lie`. -/
private def gl2LieVec : Fin 5 → ↥(𝔾).lie.toSubmodule :=
  ![⟨(1, 0), ⟨one_mem_gspin _, zero_mem _⟩⟩,
    ⟨(0, 1), ⟨zero_mem _, one_mem_gspin _⟩⟩,
    ⟨(0, GGPData.gl2E), ⟨zero_mem _, ι_mul_ι_mem_gspin _ _ _⟩⟩,
    ⟨(0, InducedOrbitCheck.gl2E0), ⟨zero_mem _, InducedOrbitCheck.gl2E0_mem_gspin⟩⟩,
    ⟨(0, gl2F0), ⟨zero_mem _, gl2F0_mem_gspin⟩⟩]

private theorem gl2LieVec_linearIndependent : LinearIndependent F (gl2LieVec (F := F)) := by
  rw [Fintype.linearIndependent_iff]
  intro k hk
  have h1 := congrArg (fun X : ↥(𝔾).lie.toSubmodule => X.1.1) hk
  have h2 := congrArg (fun X : ↥(𝔾).lie.toSubmodule => X.1.2) hk
  simp only [Fin.sum_univ_five, gl2LieVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Submodule.coe_add, Submodule.coe_smul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, zero_add,
    ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hk0 : k 0 = 0 := (smul_eq_zero.1 h1).resolve_right one_ne_zero
  have had := congrArg (adV (𝔾).QV) h2
  simp only [map_add, map_smul, show (1 : CliffordAlgebra (𝔾).QV) = algebraMap F _ 1 from rfl,
    adV_algebraMap, smul_zero, zero_add, map_zero] at had
  have hf0 := LinearMap.congr_fun had (𝐟 0)
  have hf2 := LinearMap.congr_fun had (𝐟 2)
  have hE0 := gl2E_adV (F := F) 0; have hE2 := gl2E_adV (F := F) 2
  have hF0 := gl2F0_adV (F := F) 0; have hF2 := gl2F0_adV (F := F) 2
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    hE0, hE2, hF0, hF2, InducedOrbitCheck.gl2E0_adV_f0, InducedOrbitCheck.gl2E0_adV_f2,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    smul_zero, add_zero, smul_neg] at hf0 hf2
  have r00 := congrArg (fun v => 𝐟.repr v 0) hf0
  have r01 := congrArg (fun v => 𝐟.repr v 1) hf0
  have r21 := congrArg (fun v => 𝐟.repr v 1) hf2
  simp only [map_add, map_neg, map_smul, map_zero, Basis.repr_self, add_apply,
    neg_apply, smul_apply, zero_apply, Finsupp.single_apply,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add, neg_zero] at r00 r01 r21
  have hk2 : k 2 = 0 := r00
  have hk3 : k 3 = 0 := neg_eq_zero.1 r01
  have hk4 : k 4 = 0 := neg_eq_zero.1 r21
  rw [hk2, hk3, hk4, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at h2
  have hk1 : k 1 = 0 := (smul_eq_zero.1 h2).resolve_right one_ne_zero
  intro i; fin_cases i <;> assumption

private theorem gl2LieVec_span : ⊤ ≤ Submodule.span F (Set.range (gl2LieVec (F := F))) := by
  intro X _
  -- Step 1: Identify `X.1.1` as a scalar and read off the 3 coordinates `a2, a3, a4` of `adV X.1.2`.
  obtain ⟨r0, hr0⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg X.2.1
    (LinearMap.ext fun v => Subsingleton.elim _ _)
  set a2 := 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 0)) 0
  set a3 := -(𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 0)) 1)
  set a4 := -(𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 2)) 1)
  -- Step 2: Skew-symmetry of `adV X.1.2` fixes the remaining matrix entries.
  have hpol : ∀ u w, QuadraticMap.polar (𝔾).QV (adV (𝔾).QV X.1.2 u) w =
      -QuadraticMap.polar (𝔾).QV u (adV (𝔾).QV X.1.2 w) := fun u w => by
    have h := bform_adV X.2.2 u w
    rw [polar_eq_two_mul_bform, polar_eq_two_mul_bform]; linear_combination 2 * h
  have h02 : 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 0)) 2 = 0 := by
    have h := hpol (𝐟 0) (𝐟 0)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
    exact CharZero.eq_neg_self_iff.1 h
  have h20 : 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 2)) 0 = 0 := by
    have h := hpol (𝐟 2) (𝐟 2)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact CharZero.eq_neg_self_iff.1 h
  have h11 : 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 1)) 1 = 0 := by
    have h := hpol (𝐟 1) (𝐟 1)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    exact (mul_eq_zero.1 (CharZero.eq_neg_self_iff.1 h)).resolve_left two_ne_zero
  have h22 : 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 2)) 2 = -a2 := by
    have h := hpol (𝐟 0) (𝐟 2)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, mul_one, one_mul] at h
    dsimp [a2]; linear_combination h
  have h12 : 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 1)) 2 = 2 * a3 := by
    have h := hpol (𝐟 0) (𝐟 1)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    dsimp [a3]; linear_combination h
  have h10 : 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 1)) 0 = 2 * a4 := by
    have h := hpol (𝐟 2) (𝐟 1)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    dsimp [a4]; linear_combination h
  -- Step 3: Subtract `a2 • gl2E + a3 • gl2E0 + a4 • gl2F0`; the remainder has `adV = 0`, hence scalar.
  let rem := X.1.2 - (a2 • GGPData.gl2E + a3 • InducedOrbitCheck.gl2E0 + a4 • gl2F0)
  have hrem_mem : rem ∈ gspin (𝔾).QV :=
    sub_mem X.2.2 (add_mem (add_mem ((gspin _).smul_mem _ (ι_mul_ι_mem_gspin _ _ _))
      ((gspin _).smul_mem _ InducedOrbitCheck.gl2E0_mem_gspin))
      ((gspin _).smul_mem _ gl2F0_mem_gspin))
  have hrem_ad : adV (𝔾).QV rem = 0 := by
    have hE0 := gl2E_adV (F := F) 0; have hE1 := gl2E_adV (F := F) 1; have hE2 := gl2E_adV (F := F) 2
    have hF0 := gl2F0_adV (F := F) 0; have hF1 := gl2F0_adV (F := F) 1; have hF2 := gl2F0_adV (F := F) 2
    refine 𝐟.ext fun j => 𝐟.ext_elem fun i => ?_
    simp only [rem, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, sub_apply, add_apply, smul_apply]
    fin_cases j <;> fin_cases i <;>
      simp [hE0, hE1, hE2, hF0, hF1, hF2,
        InducedOrbitCheck.gl2E0_adV_f0, InducedOrbitCheck.gl2E0_adV_f1,
        InducedOrbitCheck.gl2E0_adV_f2, h02, h20, h11, h22, h12, h10, a2, a3, a4, mul_comm]
  obtain ⟨r1, hr1⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV hrem_mem hrem_ad
  have hXeq : X = r0 • gl2LieVec 0 + r1 • gl2LieVec 1 + a2 • gl2LieVec 2 +
      a3 • gl2LieVec 3 + a4 • gl2LieVec 4 := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · simp [gl2LieVec, hr0, Algebra.algebraMap_eq_smul_one]
    · have h2 : X.1.2 = algebraMap F _ r1 + (a2 • GGPData.gl2E + a3 • InducedOrbitCheck.gl2E0 +
          a4 • gl2F0) := eq_add_of_sub_eq hr1
      simp [gl2LieVec, h2, Algebra.algebraMap_eq_smul_one, add_assoc]
  rw [hXeq]
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private def gl2LieBasis : Basis (Fin 5) F ↥(𝔾).lie.toSubmodule :=
  Basis.mk (gl2LieVec_linearIndependent (F := F)) (gl2LieVec_span (F := F))

private theorem gl2LieBasis_apply (i : Fin 5) : gl2LieBasis (F := F) i = gl2LieVec i :=
  Basis.mk_apply _ _ i

/-- **Explicit Weyl discriminant on `gl2Data`** at any split regular torus element
`m = (a, s * gl2Torus c)` (`c ≠ 1`): `D^G(m) = |(1 - c⁻¹)(1 - c)|_F`. -/
theorem gl2_weylDisc_G_torus {m : ↥(𝕄).Mamb} {a s c : Fˣ} (hc : (c : F) ≠ 1)
    (hm : (m : (𝔾).ambientˣ) =
      ((𝔾).pair (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s * GGPData.gl2Torus c) :
        (𝔾).ambientˣ)) :
    weylDisc (𝔾).lie (m : (𝔾).ambientˣ) = absF ((1 - (c : F)⁻¹) * (1 - (c : F))) := by
  -- Step 1: Strip the central scalar factor `(a, s)` using `weylDisc_units_central_mul`.
  let z : (𝔾).ambientˣ := ((𝔾).pair (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s) : (𝔾).ambientˣ)
  let t : (𝔾).ambientˣ := ((𝔾).inr (GGPData.gl2Torus c) : (𝔾).ambientˣ)
  have hmt : (m : (𝔾).ambientˣ) = z * t := by
    rw [hm]
    have hp : (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s * GGPData.gl2Torus c) =
        (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s) * (1, GGPData.gl2Torus c) := by
      simp [Prod.mk_mul_mk]
    exact Units.ext (by change ((𝔾).pair _ : (𝔾).ambient) = _; rw [hp, map_mul]; rfl)
  rw [hmt, weylDisc_units_central_mul (𝔾).lie z t fun X =>
    Prod.ext (Algebra.commutes (a : F) X.1) (Algebra.commutes (s : F) X.2)]
  -- Step 2: Compute `(1 - Ad t)` on `gl2LieBasis`: diagonal with entries `(0, 0, 0, 1 - c⁻¹, 1 - c)`.
  have hstab : ∀ X ∈ (𝔾).lie.toSubmodule, conjAd F t X ∈ (𝔾).lie.toSubmodule :=
    fun _ hX => (𝔾).conj_mem_lie_of_mem t ((𝔾).inr (GGPData.gl2Torus c)).2 _ hX
  let T : Module.End F ↥(𝔾).lie.toSubmodule :=
    1 - (conjAd F t).toLinearEquiv.toLinearMap.restrict hstab
  have hdiag : LinearMap.toMatrix (gl2LieBasis (F := F)) (gl2LieBasis (F := F)) T =
      Matrix.diagonal ![(0 : F), 0, 0, 1 - (c : F)⁻¹, 1 - (c : F)] := by
    have hT : ∀ i : Fin 5, T (gl2LieBasis i) =
        (![(0 : F), 0, 0, 1 - (c : F)⁻¹, 1 - (c : F)] i) • gl2LieBasis i := by
      intro i
      rw [gl2LieBasis_apply]
      apply Subtype.ext
      fin_cases i
      · change ((1 : CliffordAlgebra (𝔾).QW), (0 : CliffordAlgebra (𝔾).QV)) -
          conjAd F t (1, 0) = (0 : F) • (1, 0)
        rw [zero_smul, sub_eq_zero]
        refine Prod.ext ?_ (by simp [conjAd])
        change (1 : CliffordAlgebra (𝔾).QW) = (t : (𝔾).ambient).1 * 1 * ((t⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).1
        rw [mul_one]; exact (congrArg Prod.fst (Units.mul_inv t)).symm
      · change ((0 : CliffordAlgebra (𝔾).QW), (1 : CliffordAlgebra (𝔾).QV)) -
          conjAd F t (0, 1) = (0 : F) • (0, 1)
        rw [zero_smul, sub_eq_zero]
        refine Prod.ext (by simp [conjAd]) ?_
        change (1 : CliffordAlgebra (𝔾).QV) = (t : (𝔾).ambient).2 * 1 * ((t⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2
        rw [mul_one ((t : (𝔾).ambient).2)]; exact (congrArg Prod.snd (Units.mul_inv t)).symm
      · change ((0 : CliffordAlgebra (𝔾).QW), GGPData.gl2E) -
          conjAd F t (0, GGPData.gl2E) = (0 : F) • (0, GGPData.gl2E)
        rw [zero_smul, sub_eq_zero]
        refine Prod.ext (by simp [conjAd]) ?_
        have hcomm : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
            GGPData.gl2E = GGPData.gl2E * ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) :
              CliffordAlgebra (𝔾).QV) := by
          rw [GGPData.gl2Torus_val]; simp [mul_add, add_mul]
        change GGPData.gl2E = ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
          GGPData.gl2E * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
            (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
        simp only [hcomm, mul_assoc, Units.mul_inv, mul_one]
      · change ((0 : CliffordAlgebra (𝔾).QW), InducedOrbitCheck.gl2E0) -
          conjAd F t (0, InducedOrbitCheck.gl2E0) = (1 - (c : F)⁻¹) • (0, InducedOrbitCheck.gl2E0)
        refine Prod.ext (by simp [conjAd]) ?_
        change InducedOrbitCheck.gl2E0 -
          ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
          InducedOrbitCheck.gl2E0 * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
            (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) = _
        rw [InducedOrbitCheck.gl2Torus_conj_gl2E0, Prod.smul_snd, sub_smul, one_smul]
      · change ((0 : CliffordAlgebra (𝔾).QW), gl2F0) -
          conjAd F t (0, gl2F0) = (1 - (c : F)) • (0, gl2F0)
        refine Prod.ext (by simp [conjAd]) ?_
        change gl2F0 -
          ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
          gl2F0 * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
            (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) = _
        rw [gl2Torus_conj_gl2F0, Prod.smul_snd, sub_smul, one_smul]
    ext i j
    rw [LinearMap.toMatrix_apply, hT j, map_smul, Basis.repr_self, smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [Ne.symm h]
  -- Step 3: Read off the trailing coefficient of the diagonal characteristic polynomial.
  rw [weylDisc, dite_eq_left_of_eq_true (eq_true hstab)]
  change absF T.charpoly.trailingCoeff = _
  have hXtc : (Polynomial.X : Polynomial F).trailingCoeff = 1 := by
    simpa using Polynomial.trailingCoeff_X_pow (R := F) (n := 1)
  have htc1 : (Polynomial.X - Polynomial.C (1 - (c : F)⁻¹)).trailingCoeff = -(1 - (c : F)⁻¹) :=
    Polynomial.trailingCoeff_X_sub_C (sub_ne_zero.2 (Ne.symm (by rwa [ne_eq, inv_eq_one])))
  have htc2 : (Polynomial.X - Polynomial.C (1 - (c : F))).trailingCoeff = -(1 - (c : F)) :=
    Polynomial.trailingCoeff_X_sub_C (sub_ne_zero.2 hc.symm)
  rw [← LinearMap.charpoly_toMatrix T gl2LieBasis, hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, sub_zero,
    Polynomial.trailingCoeff_mul, hXtc, htc1, htc2]
  congr 1; ring

/-- On `gl2Data` / `gl2Levi` at `x = inr (gl2Torus c)` (`c ≠ 1`), `indFun` is the exact 2-term
sum `D^G(x)^{-1/2} (θM t₁ + θM t₂)`. -/
theorem gl2_indFun_torus (θM : ↥(𝕄).Mamb → ℂ) {c : Fˣ} (hc : (c : F) ≠ 1) :
    (𝔾).indFun 𝕄 θM ((𝔾).inr (GGPData.gl2Torus c)) =
      ((Real.sqrt (weylDisc (𝔾).lie (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) :
        (𝔾).ambientˣ)) : ℂ))⁻¹ * (θM (gl2TorusM c) + θM (gl2TorusConjM c)) := by
  have ⟨hrel, hne⟩ := gl2_relConjClasses_torus hc
  unfold GGPData.indFun
  rw [hrel, finsum_mem_insert _ (by simpa using hne) (Set.finite_singleton _), finsum_mem_singleton,
    gl2_mk_inj (Quotient.out_eq (ConjClasses.mk (gl2TorusM c))),
    gl2_mk_inj (Quotient.out_eq (ConjClasses.mk (gl2TorusConjM c))),
    gl2_weylDisc_levi_eq_one, gl2_weylDisc_levi_eq_one, Real.sqrt_one, Complex.ofReal_one,
    one_mul, one_mul]

/-- Every quasi-character on the abelian Levi `gl2Levi.Mamb` is locally constant and has
`germ = value` at every point (proved axiom-free). -/
private theorem gl2_levi_qc_locallyConstant (ψ : NontrivialAddChar F)
    {θM : ↥(𝕄).Mamb → ℂ} (hθ : IsQuasiCharacter (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM)
    (m : ↥(𝕄).Mamb) :
    (∀ O, germ (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM m O = θM m) ∧
      ∀ᶠ m' in 𝓝 m, θM m' = θM m := by
  have hm_ss := gl2_isSS_Mamb m
  have hnd := (𝕄).restrictForm_lieCentralizer_nondegenerate m hm_ss
  refine ⟨IsQuasiCharacter.germ_eq (fun _ hg _ hY => (𝕄).conj_mem_lie hg hY)
    (gl2_isRegularSS_levi m) hnd hm_ss hθ, ?_⟩
  obtain ⟨c, hc⟩ := hθ.2 m hm_ss
  have hω := HasGermExpansion.eventually_eq (gl2_isRegularSS_levi m) hnd hc
  obtain ⟨log, hlc, hl1, hle⟩ := exists_logA F (A := (𝔾).ambient)
  let u : ↥(𝕄).Mamb → (𝔾).ambient := fun y =>
    (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) * ((y : (𝔾).ambientˣ) : (𝔾).ambient)
  have hucont : Continuous u := continuous_const.mul (Units.continuous_val.comp continuous_subtypeVal)
  have hu1 : Tendsto u (𝓝 m) (𝓝 1) := by
    have : u m = 1 := by simp [u]
    simpa [this] using hucont.tendsto m
  have hlog0 : Tendsto (fun y => log (u y)) (𝓝 m) (𝓝 0) := by
    have := hlc.tendsto.comp hu1; rwa [hl1] at this
  filter_upwards [hu1.eventually hle, hlog0.eventually hω,
    hlog0.eventually (𝕄).eventually_mem_lie_of_expA_mem_Mamb] with y hy1 hy2 hy3
  have hYlie : log (u y) ∈ (𝕄).lie :=
    hy3 (m⁻¹ * y : ↥(𝕄).Mamb) (m⁻¹ * y).2 (by rw [hy1]; simp [u])
  have hYc := mem_lieCentralizer.2 ⟨hYlie, gl2_Mamb_commute_lie m hYlie⟩
  have hyx : ((y : (𝔾).ambientˣ) : (𝔾).ambient) =
      ((m : (𝔾).ambientˣ) : (𝔾).ambient) * expA F (log (u y)) := by
    rw [hy1]; simp [u]
  exact hy2 hYc y hyx

/-- Helper: conjugacy classes in `M` of a central scalar times a split regular torus element. -/
private theorem gl2_relConjClasses_scalar_mul_torus {zM yM : ↥(𝕄).Mamb} {e : Fˣ}
    (he_ne1 : (e : F) ≠ 1)
    (hz_cent : ∀ g' : (𝔾).ambientˣ, g' ∈ (𝔾).G →
      g' * (zM : (𝔾).ambientˣ) = (zM : (𝔾).ambientˣ) * g')
    (hyM_split : yM = zM * gl2TorusM e)
    (conjW : ↥(𝕄).Mamb → ↥(𝕄).Mamb)
    (hconjW : ∀ m : ↥(𝕄).Mamb, (conjW m : (𝔾).ambientˣ) =
      ((gl2Weyl : ↥(𝔾).G) : (𝔾).ambientˣ) * (m : (𝔾).ambientˣ) *
        ((gl2Weyl : ↥(𝔾).G) : (𝔾).ambientˣ)⁻¹) :
    relConjClasses (𝕄).Mamb (𝔾).G (yM : (𝔾).ambientˣ) =
      {ConjClasses.mk yM, ConjClasses.mk (conjW yM)} ∧
      ConjClasses.mk yM ≠ ConjClasses.mk (conjW yM) := by
  have hxe := gl2_relConjClasses_torus he_ne1
  have hconj_z : conjW yM = zM * gl2TorusConjM e := Subtype.ext (by
    let w : (𝔾).ambientˣ := ((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ)
    rw [hconjW yM]
    change w * (yM : (𝔾).ambientˣ) * w⁻¹ =
      (zM : (𝔾).ambientˣ) * (gl2TorusConjM e : (𝔾).ambientˣ)
    rw [hyM_split, Subgroup.coe_mul, ← mul_assoc, hz_cent w gl2Weyl.2,
      mul_assoc (zM : (𝔾).ambientˣ), mul_assoc (zM : (𝔾).ambientˣ), gl2Weyl_conj_torusM e])
  refine ⟨?_, fun heq => ?_⟩
  · ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m', rfl, k, hk, hkm⟩
      have hrel_m : ConjClasses.mk (zM⁻¹ * m') ∈ relConjClasses (𝕄).Mamb (𝔾).G
          (((𝔾).inr (GGPData.gl2Torus e) : ↥(𝔾).G) : (𝔾).ambientˣ) := by
        refine ⟨zM⁻¹ * m', rfl, k, hk, ?_⟩
        have h2 : (zM : (𝔾).ambientˣ) * (k * (gl2TorusM e : (𝔾).ambientˣ) * k⁻¹) =
            (m' : (𝔾).ambientˣ) := by
          rw [← hkm, hyM_split, Subgroup.coe_mul, ← mul_assoc k, hz_cent k hk,
            mul_assoc (zM : (𝔾).ambientˣ), mul_assoc (zM : (𝔾).ambientˣ)]
        change k * (gl2TorusM e : (𝔾).ambientˣ) * k⁻¹ =
          (zM : (𝔾).ambientˣ)⁻¹ * (m' : (𝔾).ambientˣ)
        rw [← h2, inv_mul_cancel_left]
      rw [hxe.1] at hrel_m
      rcases hrel_m with h1 | h2
      · left; exact congrArg ConjClasses.mk (by
          have := gl2_mk_inj h1; rw [hyM_split, ← this, mul_inv_cancel_left])
      · right; exact congrArg ConjClasses.mk (by
          have := gl2_mk_inj h2; rw [hconj_z, ← this, mul_inv_cancel_left])
    · rintro (rfl | rfl)
      · exact ⟨yM, rfl, 1, (𝔾).G.one_mem, by simp⟩
      · exact ⟨conjW yM, rfl, ((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ), gl2Weyl.2,
          (hconjW yM).symm⟩
  · have h := gl2_mk_inj heq
    rw [hconj_z, hyM_split] at h
    exact gl2TorusM_ne_conjM he_ne1 (mul_left_cancel h)

/-- Helper: `d.indFun 𝕄 θM` has the constant germ expansion at split regular `x = inr (gl2Torus c)`. -/
private theorem gl2_hasGermExpansion_indFun_torus (ψ : NontrivialAddChar F)
    (θM : ↥(𝕄).Mamb → ℂ) (hθ : IsQuasiCharacter (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM)
    {c : Fˣ} (hc : (c : F) ≠ 1) :
    let x : ↥(𝔾).G := (𝔾).inr (GGPData.gl2Torus c)
    HasGermExpansion (𝔾).G (𝔾).lie (𝔾).bilin ψ ((𝔾).indFun 𝕄 θM) x
      (fun _ => (𝔾).indFun 𝕄 θM x) := by
  intro x
  have hxreg : x ∈ regularSet (𝔾).G (𝔾).lie := GGPData.gl2_torus_mem_regularSet hc
  have hxss : IsSS F ((x : (𝔾).ambientˣ) : (𝔾).ambient) := hxreg.1
  -- Step 1: On `gl2Data` at `x`, `𝔤_x ≤ 𝔪` and every element of `𝔤_x` is regular semisimple.
  have hlie_le : lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient) ≤ (𝕄).lie := by
    intro Z hZ
    have hZ1 := (mem_lieCentralizer.1 hZ).1
    have hZc := (mem_lieCentralizer.1 hZ).2
    refine ⟨⟨hZ1.1, fun _ => LinearMap.ext fun v => Subsingleton.elim _ _⟩, ⟨hZ1.2, fun w => ?_⟩⟩
    have hso : adV (𝔾).QV Z.2 ∈ soCent (𝔾).QV
        (specP (𝔾).QV (GGPData.gl2Torus c) : Module.End F (𝔾).V) :=
      mem_soCent.2 ⟨bform_adV hZ1.2,
        ((commute_iff_adV (𝔾).nondeg_QV _ hZ1.2).mp (congrArg Prod.snd hZc)).symm⟩
    change adV (𝔾).QV Z.2 ∘ₗ wtProj (𝔾).stdBasis (𝔾).stdWt w =
      wtProj (𝔾).stdBasis (𝔾).stdWt w ∘ₗ adV (𝔾).QV Z.2
    refine (𝔾).stdBasis.ext fun j => ?_
    rcases j with j | j
    · exact j.elim0
    · set lam := 𝐟.repr (adV (𝔾).QV Z.2 (𝐟 j)) j
      have hd : adV (𝔾).QV Z.2 (𝐟 j) = lam • 𝐟 j := GGPData.gl2_soCent_diag hc hso j
      have hscale : ∃ u : F, u ≠ 0 ∧ 𝐟 j = u • (𝔾).stdBasis (Sum.inr j) := by
        rw [GGPData.gl2Basis_eq]; fin_cases j
        · exact ⟨1, one_ne_zero, rfl⟩
        · exact ⟨1, one_ne_zero, rfl⟩
        · exact ⟨(2 : F)⁻¹, inv_ne_zero two_ne_zero, rfl⟩
      obtain ⟨u, hu, hfu⟩ := hscale
      have hdj : adV (𝔾).QV Z.2 ((𝔾).stdBasis (Sum.inr j)) = lam • (𝔾).stdBasis (Sum.inr j) := by
        rw [hfu, map_smul, smul_comm] at hd; exact smul_right_injective _ hu hd
      simp only [LinearMap.comp_apply, wtProj_basis, hdj, map_smul]
      split_ifs <;> simp [hdj]
  have hreg_x : ∀ X : ↥(lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)),
      IsRegularSS (lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)) (X : (𝔾).ambient) :=
    fun X => (𝔾).isRegularSS_lieCentralizer_of_mem_regularSet hxreg X.2
  -- Step 2: Local constancy of `θM`, `eig0 ≠ 0, 1`, and `|(1 - eig0⁻¹)(1 - eig0)|_F` near `gl2TorusM c`.
  have hθ1_lc := (gl2_levi_qc_locallyConstant ψ hθ (gl2TorusM c)).2
  have hθ2_lc := (gl2_levi_qc_locallyConstant ψ hθ (gl2TorusConjM c)).2
  let eig0 : ↥(𝕄).Mamb → F := fun m =>
    𝐟.repr (specP (𝔾).QV ((𝔾).snd ⟨m.1, (𝕄).Mamb_le m.2⟩) (𝐟 0)) 0
  have heig0_cont : Continuous eig0 :=
    ((𝐟.coord 0).continuous_of_finiteDimensional).comp
      (continuous_specP_apply ((𝔾).continuous_snd.comp (continuous_inclusion (𝕄).Mamb_le)) (𝐟 0))
  have heig0_at : eig0 (gl2TorusM c) = (c : F) := by
    change 𝐟.repr (specP (𝔾).QV (GGPData.gl2Torus c) (𝐟 0)) 0 = (c : F)
    rw [GGPData.gl2_torus_apply c 0]; simp
  have heig0_ne : ∀ᶠ m in 𝓝 (gl2TorusM c), eig0 m ≠ 0 ∧ eig0 m ≠ 1 := by
    have h1 : {a : F | a ≠ 0 ∧ a ≠ 1} ∈ 𝓝 (c : F) :=
      Filter.inter_mem (isOpen_ne.mem_nhds c.ne_zero) (isOpen_ne.mem_nhds hc)
    exact (heig0_cont.continuousAt.preimage_mem_nhds (heig0_at.symm ▸ h1))
  have hdisc_lc : ∀ᶠ m in 𝓝 (gl2TorusM c),
      absF ((1 - (eig0 m)⁻¹) * (1 - eig0 m)) = absF ((1 - (c : F)⁻¹) * (1 - (c : F))) := by
    have hcont_d : ContinuousAt (fun m => (1 - (eig0 m)⁻¹) * (1 - eig0 m)) (gl2TorusM c) :=
      ((continuousAt_const.sub (heig0_cont.continuousAt.inv₀ (heig0_at.symm ▸ c.ne_zero))).mul
        (continuousAt_const.sub heig0_cont.continuousAt))
    have hd_ne : (1 - (eig0 (gl2TorusM c))⁻¹) * (1 - eig0 (gl2TorusM c)) ≠ 0 := by
      rw [heig0_at]
      exact mul_ne_zero (sub_ne_zero.2 (Ne.symm (by rwa [ne_eq, inv_eq_one])))
        (sub_ne_zero.2 hc.symm)
    have hev := hcont_d.eventually (eventually_absF_eq hd_ne)
    simpa [heig0_at] using hev
  -- Step 3: Conjugation `conjW` by `gl2Weyl` maps `M → M` continuously and sends `t₁ ↦ t₂`.
  have hwM : ∀ m : ↥(𝕄).Mamb, (((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ) * (m : (𝔾).ambientˣ) *
      ((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ)⁻¹) ∈ (𝕄).Mamb := fun m => by
    obtain ⟨mG, hmM, hm_eq⟩ := m.2
    obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
    obtain ⟨a, ha⟩ := toy_gspinW_mem_range (K := F) ((𝔾).fst mG)
    have hw_eq : gl2Weyl * mG * gl2Weyl⁻¹ =
        (𝔾).pair (scalarGSpin (𝔾).QW a,
          scalarGSpin (𝔾).QV (s * e) * GGPData.gl2Torus e⁻¹) := by
      rw [← (𝔾).pair_fst_snd mG, ← ha, hV]
      have h1 : gl2Weyl * (𝔾).pair (scalarGSpin (𝔾).QW a,
          scalarGSpin (𝔾).QV s * GGPData.gl2Torus e) * gl2Weyl⁻¹ =
          (𝔾).pair (scalarGSpin (𝔾).QW a,
            gl2WeylV * (scalarGSpin (𝔾).QV s * GGPData.gl2Torus e) * gl2WeylV⁻¹) := by
        simp [gl2Weyl, GGPData.inr, ← map_inv, ← map_mul]
      rw [h1]
      congr 1; refine Prod.ext rfl ?_
      have hs := (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center (𝔾).QV s) gl2WeylV).symm
      calc gl2WeylV * (scalarGSpin (𝔾).QV s * GGPData.gl2Torus e) * gl2WeylV⁻¹
          = (gl2WeylV * scalarGSpin (𝔾).QV s) * GGPData.gl2Torus e * gl2WeylV⁻¹ := by
            simp only [mul_assoc]
        _ = scalarGSpin (𝔾).QV s * (gl2WeylV * GGPData.gl2Torus e * gl2WeylV⁻¹) := by
            rw [← hs]; simp only [mul_assoc]
        _ = scalarGSpin (𝔾).QV (s * e) * GGPData.gl2Torus e⁻¹ := by
            rw [gl2WeylV_conj_torus, ← mul_assoc, ← map_mul]
    have hmem : gl2Weyl * mG * gl2Weyl⁻¹ ∈ (𝕃).M := by
      rw [hw_eq]
      refine ⟨?_, ?_⟩
      · intro j; exact LinearMap.ext fun v => Subsingleton.elim _ _
      · change (𝔾).snd ((𝔾).pair (scalarGSpin (𝔾).QW a,
          scalarGSpin (𝔾).QV (s * e) * GGPData.gl2Torus e⁻¹)) ∈
          flagLevi (Q := (𝔾).QV) (𝕃).bV (𝕃).wtV
        rw [GGPData.snd_pair]
        refine Subgroup.mul_mem _ ?_ (GGPData.gl2_torus_mem_M e⁻¹).2
        rw [mem_flagLevi_iff]; intro j i hi
        simp [specP_scalarGSpin_eq_one,
          (show j ≠ i from fun h => by subst h; exact hi rfl)]
    exact ⟨gl2Weyl * mG * gl2Weyl⁻¹, hmem, by
      change ((gl2Weyl * mG * gl2Weyl⁻¹ : ↥(𝔾).G) : (𝔾).ambientˣ) = _
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact congrArg (fun z => ((gl2Weyl : ↥(𝔾).G) : (𝔾).ambientˣ) * z *
        ((gl2Weyl : ↥(𝔾).G) : (𝔾).ambientˣ)⁻¹) hm_eq⟩
  let conjW : ↥(𝕄).Mamb → ↥(𝕄).Mamb := fun m =>
    ⟨((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ) * (m : (𝔾).ambientˣ) *
      ((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ)⁻¹, hwM m⟩
  have hconjW_cont : Continuous conjW :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  have hconjW_at : conjW (gl2TorusM c) = gl2TorusConjM c := Subtype.ext (gl2Weyl_conj_torusM c)
  have hθ2_pull : ∀ᶠ m in 𝓝 (gl2TorusM c), θM (conjW m) = θM (gl2TorusConjM c) :=
    (show Tendsto conjW (𝓝 (gl2TorusM c)) (𝓝 (gl2TorusConjM c)) from
      hconjW_at ▸ hconjW_cont.continuousAt).eventually hθ2_lc
  -- Step 4: Pull back the neighbourhood of `gl2TorusM c` via `expA` and evaluate `indFun` at `y = x e^X`.
  have hM_nbhd : {m : ↥(𝕄).Mamb | θM m = θM (gl2TorusM c) ∧
      θM (conjW m) = θM (gl2TorusConjM c) ∧ eig0 m ≠ 0 ∧ eig0 m ≠ 1 ∧
      absF ((1 - (eig0 m)⁻¹) * (1 - eig0 m)) = absF ((1 - (c : F)⁻¹) * (1 - (c : F)))} ∈
      𝓝 (gl2TorusM c) :=
    Filter.inter_mem hθ1_lc (Filter.inter_mem hθ2_pull (Filter.inter_mem
      (heig0_ne.mono fun _ h => h.1) (Filter.inter_mem (heig0_ne.mono fun _ h => h.2) hdisc_lc)))
  have hω_M := eventually_mul_expA_mem F (G := (𝕄).Mamb) (x := gl2TorusM c) hM_nbhd
  refine hasGermExpansion_const hreg_x (restrictForm_lieCentralizer_nondegenerate 𝔾 x hxss)
    (Filter.mem_of_superset (Filter.inter_mem hω_M (𝕄).eventually_expA_mem_Mamb)
      fun X hX hXc y hy => ?_)
  obtain ⟨mExp, hmExp⟩ := hX.2 (hlie_le hXc)
  let yM : ↥(𝕄).Mamb := gl2TorusM c * mExp
  have hyM_val : (yM : (𝔾).ambientˣ) = (y : (𝔾).ambientˣ) := by
    refine Units.ext ?_
    change ((x : (𝔾).ambientˣ) : (𝔾).ambient) * ((mExp : (𝔾).ambientˣ) : (𝔾).ambient) =
      ((y : (𝔾).ambientˣ) : (𝔾).ambient)
    rw [hmExp, hy]
  have ⟨hθ1, hθ2, he0, he1, hdisc⟩ := hX.1 yM (by rw [hyM_val, hy]; rfl)
  obtain ⟨mG, hmM, hm_eq⟩ := yM.2
  obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
  obtain ⟨a, ha⟩ := toy_gspinW_mem_range (K := F) ((𝔾).fst mG)
  have hm_pair : (yM : (𝔾).ambientˣ) =
      ((𝔾).pair (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s * GGPData.gl2Torus e) :
        (𝔾).ambientˣ) := by
    rw [← hm_eq, ← (𝔾).pair_fst_snd mG, ← ha, hV]; rfl
  have he_eq : (e : F) = eig0 yM := by
    have hG : (⟨yM.1, (𝕄).Mamb_le yM.2⟩ : ↥(𝔾).G) = mG := Subtype.ext hm_eq.symm
    change (e : F) = 𝐟.repr (specP (𝔾).QV ((𝔾).snd ⟨yM.1, (𝕄).Mamb_le yM.2⟩) (𝐟 0)) 0
    rw [hG, hV, map_mul, specP_scalarGSpin_eq_one, one_mul, GGPData.gl2_torus_apply e 0]; simp
  have he_ne1 : (e : F) ≠ 1 := he_eq.symm ▸ he1
  let zM : ↥(𝕄).Mamb :=
    ⟨((𝔾).pair (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s) : (𝔾).ambientˣ), by
      refine ⟨(𝔾).pair (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s), ⟨?_, ?_⟩, rfl⟩
      · intro j; exact LinearMap.ext fun v => Subsingleton.elim _ _
      · change (𝔾).snd ((𝔾).pair (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s)) ∈
          flagLevi (Q := (𝔾).QV) (𝕄).bV (𝕄).wtV
        rw [GGPData.snd_pair, mem_flagLevi_iff]; intro j i hi
        simp [specP_scalarGSpin_eq_one,
          (show j ≠ i from fun h => by subst h; exact hi rfl)]⟩
  have hz_cent : ∀ g' : (𝔾).ambientˣ, g' ∈ (𝔾).G →
      g' * (zM : (𝔾).ambientˣ) = (zM : (𝔾).ambientˣ) * g' := fun g' _ =>
    Units.ext (Prod.ext (Algebra.commutes (a : F) _).symm (Algebra.commutes (s : F) _).symm)
  have hyM_split : yM = zM * gl2TorusM e := Subtype.ext (Units.ext (by
    have hpair_mul : (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s * GGPData.gl2Torus e) =
        (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s) * (1, GGPData.gl2Torus e) := by
      simp [Prod.mk_mul_mk]
    rw [hm_pair, hpair_mul, map_mul]
    rfl))
  have hrel_y : relConjClasses (𝕄).Mamb (𝔾).G (y : (𝔾).ambientˣ) =
      {ConjClasses.mk yM, ConjClasses.mk (conjW yM)} ∧
      ConjClasses.mk yM ≠ ConjClasses.mk (conjW yM) := by
    rw [← hyM_val]
    exact gl2_relConjClasses_scalar_mul_torus he_ne1 hz_cent hyM_split conjW (fun _ => rfl)
  have hDy : weylDisc (𝔾).lie (y : (𝔾).ambientˣ) = weylDisc (𝔾).lie (x : (𝔾).ambientˣ) := by
    rw [← hyM_val, gl2_weylDisc_G_torus he_ne1 hm_pair, he_eq, hdisc]
    have hx_pair : (gl2TorusM c : (𝔾).ambientˣ) =
        ((𝔾).pair (scalarGSpin (𝔾).QW 1, scalarGSpin (𝔾).QV 1 * GGPData.gl2Torus c) :
          (𝔾).ambientˣ) := by simp [gl2TorusM, GGPData.inr]
    exact (gl2_weylDisc_G_torus hc hx_pair).symm
  unfold GGPData.indFun
  rw [hrel_y.1, finsum_mem_insert _ (by simpa using hrel_y.2) (Set.finite_singleton _),
    finsum_mem_singleton, gl2_mk_inj (Quotient.out_eq (ConjClasses.mk yM)),
    gl2_mk_inj (Quotient.out_eq (ConjClasses.mk (conjW yM))), gl2_weylDisc_levi_eq_one,
    gl2_weylDisc_levi_eq_one, Real.sqrt_one, Complex.ofReal_one, one_mul, one_mul, hθ1, hθ2, hDy]
  exact (gl2_indFun_torus θM hc).symm

/-- For `m ∈ {gl2TorusM c, gl2TorusConjM c}` (`c ≠ 1`), the unipotent centralizer `𝔲_m` is `{0}`
(both elements act on the root vector `gl2E0` by `c⁻¹ ≠ 1` or `c ≠ 1`). -/
private theorem gl2_unipLie_centralizer_torus_eq_zero {c : Fˣ} (hc : (c : F) ≠ 1)
    {m : ↥(𝕄).Mamb} (hm : m = gl2TorusM c ∨ m = gl2TorusConjM c) :
    (lieCentralizer ((𝔾).unipLie (𝕄).FW (𝕄).FV) ((m : (𝔾).ambientˣ) : (𝔾).ambient) :
      Set (𝔾).ambient) = {0} := by
  ext N
  simp only [SetLike.mem_coe, mem_lieCentralizer, Set.mem_singleton_iff]
  refine ⟨fun ⟨hNu, hNc⟩ => ?_, fun h => h ▸ ⟨zero_mem _, by simp⟩⟩
  have hN1 : N.1 = 0 := by
    have h0 : flagUnipLie (𝔾).QW (𝕄).FW = ⊥ := flagUnipLie_of_len_eq_zero (𝔾).nondeg rfl
    exact (LieSubalgebra.mem_bot (R := F) N.1).1 (h0 ▸ hNu.1)
  obtain ⟨a, ha⟩ := InducedOrbitCheck.mem_gl2_flagUnipLie_iff.1 hNu.2
  have hconjN : conjAd F (m : (𝔾).ambientˣ) N = N := by
    rw [conjAd_apply, hNc, mul_assoc, Units.mul_inv, mul_one]
  have ha0 : a = 0 := by
    rcases hm with rfl | rfl
    · have h2 := congrArg Prod.snd hconjN
      change ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * N.2 *
        (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
          CliffordAlgebra (𝔾).QV) = N.2 at h2
      rw [ha, mul_smul_comm, smul_mul_assoc, InducedOrbitCheck.gl2Torus_conj_gl2E0, smul_smul] at h2
      have hsub0 : (a * (c : F)⁻¹ - a) • InducedOrbitCheck.gl2E0 (F := F) = 0 := by
        rw [sub_smul, h2, sub_self]
      have hcoef := (smul_eq_zero.1 hsub0).resolve_right InducedOrbitCheck.gl2E0_ne_zero
      by_contra ha0
      exact hc (inv_eq_one.1 (mul_left_cancel₀ ha0 (by linear_combination hcoef)))
    · -- Strip the central scalar `(1, c)` via `conjAd_central_mul`.
      let z : (𝔾).ambientˣ := ((𝔾).inr (scalarGSpin (𝔾).QV c) : (𝔾).ambientˣ)
      let t : (𝔾).ambientˣ := ((𝔾).inr (GGPData.gl2Torus c⁻¹) : (𝔾).ambientˣ)
      have hmt : (gl2TorusConjM c : (𝔾).ambientˣ) = z * t :=
        Units.ext (by change ((𝔾).inr _ : (𝔾).ambient) = _; rw [map_mul]; rfl)
      rw [hmt, conjAd_central_mul z t (fun X =>
        Prod.ext (by change (1 : CliffordAlgebra (𝔾).QW) * X.1 = X.1 * 1; simp)
          (Algebra.commutes (c : F) X.2))] at hconjN
      have h2 := congrArg Prod.snd hconjN
      change ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * N.2 *
        (((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
          CliffordAlgebra (𝔾).QV) = N.2 at h2
      rw [ha, mul_smul_comm, smul_mul_assoc, InducedOrbitCheck.gl2Torus_conj_gl2E0, smul_smul] at h2
      simp only [Units.val_inv_eq_inv_val, inv_inv] at h2
      have hsub0 : (a * (c : F) - a) • InducedOrbitCheck.gl2E0 (F := F) = 0 := by
        rw [sub_smul, h2, sub_self]
      have hcoef := (smul_eq_zero.1 hsub0).resolve_right InducedOrbitCheck.gl2E0_ne_zero
      by_contra ha0
      exact hc (mul_left_cancel₀ ha0 (by linear_combination hcoef))
  exact Prod.ext hN1 (by rw [ha, ha0, zero_smul]; rfl)

open Classical in
/-- **(V) `waldspurger2010_lemme_2_3` on the proper torus Levi `gl2Data` / `gl2Levi` at split
regular `x = inr (gl2Torus c)` (`c ≠ 1`)**, proved **without `waldspurger2010_lemme_2_3`**:
`X^M(x)` has two distinct classes `{[t₁], [t₂]}`, `indFun L θM` has an explicit local expansion
at `x`, and its regular germ equals both `indFun L θM x` and the right-hand side of
`waldspurger2010_lemme_2_3`. -/
theorem check_waldspurger_gl2_torus (ψ : NontrivialAddChar F)
    (θM : ↥(𝕄).Mamb → ℂ) (hθ : IsQuasiCharacter (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM)
    {c : Fˣ} (hc : (c : F) ≠ 1)
    (r : ConjClasses ↥(𝕄).Mamb → ↥(𝕄).Mamb) (g : ConjClasses ↥(𝕄).Mamb → (𝔾).ambientˣ)
    (hr : ∀ q ∈ relConjClasses (𝕄).Mamb (𝔾).G
      (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) : (𝔾).ambientˣ), ConjClasses.mk (r q) = q)
    (hg : ∀ q ∈ relConjClasses (𝕄).Mamb (𝔾).G
      (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) : (𝔾).ambientˣ),
      g q ∈ (𝔾).G ∧ g q * (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) : (𝔾).ambientˣ) * (g q)⁻¹ =
        (r q : (𝔾).ambientˣ)) :
    let x : ↥(𝔾).G := (𝔾).inr (GGPData.gl2Torus c)
    ∃ cx, HasGermExpansion (𝔾).G (𝔾).lie (𝔾).bilin ψ ((𝔾).indFun 𝕄 θM) x cx ∧
      ∀ O ∈ NilReg (grpCentralizer (𝔾).G (x : (𝔾).ambientˣ))
          (lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)),
        cx O = (𝔾).indFun 𝕄 θM x ∧
        cx O = ((Real.sqrt (weylDisc (𝔾).lie (x : (𝔾).ambientˣ)) : ℂ))⁻¹ *
          ∑ᶠ q ∈ relConjClasses (𝕄).Mamb (𝔾).G (x : (𝔾).ambientˣ),
            (Real.sqrt (weylDisc (𝕄).lie (r q : (𝔾).ambientˣ)) : ℂ) *
            ∑ᶠ O' ∈ NilReg (grpCentralizer (𝕄).Mamb (r q : (𝔾).ambientˣ))
                (lieCentralizer (𝕄).lie ((r q : (𝔾).ambientˣ) : (𝔾).ambient)),
              if IsInducedFrom
                  (lieCentralizer ((𝔾).unipLie (𝕄).FW (𝕄).FV) ((r q : (𝔾).ambientˣ) :
                    (𝔾).ambient) : Set (𝔾).ambient)
                  (conjAd F (g q) '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O')
              then germ (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM (r q) O' else 0 := by
  intro x
  -- Step 1: Constant expansion of `indFun 𝕄 θM` at `x`, and `Nil(𝔤_x) = {0}`.
  have hxreg : x ∈ regularSet (𝔾).G (𝔾).lie := GGPData.gl2_torus_mem_regularSet hc
  have hreg_x : ∀ X : ↥(lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)),
      IsRegularSS (lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)) (X : (𝔾).ambient) :=
    fun X => (𝔾).isRegularSS_lieCentralizer_of_mem_regularSet hxreg X.2
  have hsub_x := subsingleton_nilOrbit_of_forall_isRegularSS (H := grpCentralizer (𝔾).G x) hreg_x
  refine ⟨fun _ => (𝔾).indFun 𝕄 θM x, gl2_hasGermExpansion_indFun_torus ψ θM hθ hc,
    fun O hO => ⟨rfl, ?_⟩⟩
  -- Step 2: Expand both sides over the 2-element class set `{[t₁], [t₂]}`.
  have ⟨hrel, hne⟩ := gl2_relConjClasses_torus hc
  rw [gl2_indFun_torus θM hc, hrel,
    finsum_mem_insert _ (by simpa using hne) (Set.finite_singleton _), finsum_mem_singleton]
  -- Step 3: Evaluate each summand at `m ∈ {t₁, t₂}` using `D^M = 1`, `𝔲_m = {0}`, `Nil(𝔪_m) = {0}`,
  -- and `germ_M θM m 0 = θM m`.
  have hterm : ∀ (m : ↥(𝕄).Mamb) (hm : ConjClasses.mk m ∈
      relConjClasses (𝕄).Mamb (𝔾).G (x : (𝔾).ambientˣ)),
      (Real.sqrt (weylDisc (𝕄).lie (r (ConjClasses.mk m) : (𝔾).ambientˣ)) : ℂ) *
        ∑ᶠ O' ∈ NilReg (grpCentralizer (𝕄).Mamb (r (ConjClasses.mk m) : (𝔾).ambientˣ))
            (lieCentralizer (𝕄).lie ((r (ConjClasses.mk m) : (𝔾).ambientˣ) : (𝔾).ambient)),
          (if IsInducedFrom
              (lieCentralizer ((𝔾).unipLie (𝕄).FW (𝕄).FV)
                ((r (ConjClasses.mk m) : (𝔾).ambientˣ) : (𝔾).ambient) : Set (𝔾).ambient)
              (conjAd F (g (ConjClasses.mk m)) '' (Subtype.val '' nilOrbitSet O))
              (Subtype.val '' nilOrbitSet O')
          then germ (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM (r (ConjClasses.mk m)) O' else 0) =
      θM m := by
    intro m hm
    have hrm : r (ConjClasses.mk m) = m := gl2_mk_inj (hr _ hm)
    rw [hrm, gl2_weylDisc_levi_eq_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
    have hO_set : Subtype.val '' nilOrbitSet O = {0} := by
      rw [Subsingleton.elim O (zeroOrbit _ _)]; exact (𝔾).image_val_nilOrbitSet_zero
    have hconj_O : conjAd F (g (ConjClasses.mk m)) '' (Subtype.val '' nilOrbitSet O) = {0} := by
      rw [hO_set, Set.image_singleton, map_zero]
    let O₀ := zeroOrbit (F := F) (grpCentralizer (𝕄).Mamb (m : (𝔾).ambientˣ))
      (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))
    have hsub_m := subsingleton_nilOrbit_of_forall_isRegularSS
      (H := grpCentralizer (𝕄).Mamb m) (gl2_isRegularSS_levi m)
    have hO₀_reg : O₀ ∈ NilReg _ _ := mem_nilReg_of_forall_isRegularSS (fun _ hk _ hX =>
      conj_mem_lieCentralizer (fun _ hj _ hY => (𝕄).conj_mem_lie hj hY) hk hX)
      (gl2_isRegularSS_levi m) O₀
    have hUm0 := gl2_unipLie_centralizer_torus_eq_zero hc (by
      rw [hrel] at hm; exact hm.imp gl2_mk_inj gl2_mk_inj)
    rw [finsum_eq_single
        (f := fun O' => ∑ᶠ (_ : O' ∈ NilReg (grpCentralizer (𝕄).Mamb (m : (𝔾).ambientˣ))
          (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))),
          if IsInducedFrom
              (lieCentralizer ((𝔾).unipLie (𝕄).FW (𝕄).FV) ((m : (𝔾).ambientˣ) : (𝔾).ambient) :
                Set (𝔾).ambient)
              (conjAd F (g (ConjClasses.mk m)) '' (Subtype.val '' nilOrbitSet O))
              (Subtype.val '' nilOrbitSet O')
          then germ (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM m O' else 0)
        O₀ (fun O' hne => (hne (Subsingleton.elim O' O₀)).elim)]
    simp only [hO₀_reg, finsum_true]
    have hO₀_set : Subtype.val '' nilOrbitSet O₀ = {0} := (𝔾).image_val_nilOrbitSet_zero
    rw [hUm0, hconj_O, hO₀_set,
      ite_eq_left_of_eq_true _ _ (eq_true (isInducedFrom_zero_self (Set.singleton_nonempty 0))),
      (gl2_levi_qc_locallyConstant ψ hθ m).1 O₀]
  rw [hterm (gl2TorusM c) (by rw [hrel]; exact Set.mem_insert _ _),
    hterm (gl2TorusConjM c) (by rw [hrel]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))]

/-- Every continuous unitary character of a closed commutative subgroup `Gs ≤ Aˣ` is tempered
(twist the Følner approximation of the trivial representation in `L²(Gs)` by `χ⁻¹`). -/
theorem isTempered_charRep_of_isClosed_comm {A : Type} [Ring A] [Algebra F A]
    [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]
    (Gs : Subgroup Aˣ) (hG : IsClosed (Gs : Set Aˣ)) (hcomm : ∀ a b : Gs, a * b = b * a)
    [IsTopologicalGroup Gs] [LocallyCompactSpace Gs] [T2Space Gs]
    (χ : Gs →ₜ* Circle) :
    IsTempered (charRep χ) :=
  ⟨charRep_isIrreducible χ, WeaklyContainedIn.twist_leftRegular
    (weaklyContainedIn_leftRegular_of_isClosed_comm F Gs hG hcomm (trivialRep Gs)
      (trivialRep_ρ_apply _)) χ⟩

private local instance gl2_whittU_normal :
    (((𝔾).whittU (𝕄).FW (𝕄).FV).subgroupOf ((𝔾).whittB (𝕄).FW (𝕄).FV)).Normal :=
  (𝔾).whittU_normal (𝕄).FW (𝕄).FV

private local instance gl2_Mamb_t2 : T2Space ↥(𝕄).Mamb :=
  subgroup_t2Space F (𝔾).ambient (𝕄).Mamb

private local instance gl2_Mamb_locallyCompact : LocallyCompactSpace ↥(𝕄).Mamb :=
  subgroup_locallyCompactSpace_of_isClosed F (𝔾).ambient (𝕄).Mamb (𝕄).isClosed_Mamb

private local instance gl2_Mamb_sigmaCompact : SigmaCompactSpace ↥(𝕄).Mamb :=
  subgroup_sigmaCompactSpace_of_isClosed F (𝔾).ambient (𝕄).Mamb (𝕄).isClosed_Mamb

private local instance gl2_Mamb_secondCountable : SecondCountableTopology ↥(𝕄).Mamb :=
  subgroup_secondCountableTopology F (𝔾).ambient (𝕄).Mamb

private local instance gl2_leviQuot_t2 : T2Space ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) :=
  (𝔾).t2Space_leviQuot (𝕄).FW (𝕄).FV

private local instance gl2_leviQuot_measurable : MeasurableSpace ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) :=
  borel _

private local instance gl2_leviQuot_borel : BorelSpace ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) := ⟨rfl⟩

private local instance gl2_leviQuot_locallyCompact :
    LocallyCompactSpace ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) :=
  (𝕄).equivLeviQuot.toHomeomorph.isOpenQuotientMap.locallyCompactSpace

private local instance gl2_leviQuot_secondCountable :
    SecondCountableTopology ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) :=
  (𝕄).equivLeviQuot.symm.toHomeomorph.isEmbedding.secondCountableTopology

/-- Parabolic induction datum on `gl2Data` / `gl2Levi` from any continuous unitary character `χ`
of the Levi subgroup `M(F)`, transported to the Levi quotient `P/U` via `equivLeviQuot.symm`. -/
def gl2ParIndData (χ : ↥(𝕄).Mamb →* Circle) (hχ : Continuous χ) :
    (𝔾).ParIndData where
  FW := (𝕄).FW
  FV := (𝕄).FV
  K := GGPData.gl2K
  isCompact_K := (𝔾).isCompact_latticeK _ _
  mul_eq := GGPData.gl2_iwasawa (𝕄).FW (𝕄).FV
  σ := (charRep ⟨χ, hχ⟩).comapCME (𝕄).equivLeviQuot.symm

private theorem gl2ParIndData_isTempered (χ : ↥(𝕄).Mamb →* Circle) (hχ : Continuous χ) :
    IsTempered ((charRep (⟨χ, hχ⟩ : ↥(𝕄).Mamb →ₜ* Circle)).comapCME (𝕄).equivLeviQuot.symm) := by
  have h := isTempered_charRep_of_isClosed_comm (F := F) (𝕄).Mamb (𝕄).isClosed_Mamb
    gl2_Mamb_comm ⟨χ, hχ⟩
  exact (isTempered_comapCME_iff (𝕄).equivLeviQuot.symm (charRep ⟨χ, hχ⟩)).2 h

/-- **(C) `bp_eq_3_4_3_parInd` on the torus Levi `gl2Data` / `gl2Levi`**: for every continuous
unitary character `χ` of `M(F)` and every split regular `t = inr (gl2Torus c)` (`c ≠ 1`),
`charG gl2Data (parInd D) t = D^G(t)^{-1/2} (χ(t) + χ(w t w⁻¹))` with
`D^G(t) = |(1 - c⁻¹)(1 - c)|_F`. -/
theorem check_bp_gl2_torus (χ : ↥(𝕄).Mamb →* Circle) (hχ : Continuous χ)
    {c : Fˣ} (hc : (c : F) ≠ 1) :
    let D := gl2ParIndData χ hχ
    charG (𝔾) ((𝔾).parInd D) ((𝔾).inr (GGPData.gl2Torus c)) =
      ((Real.sqrt (absF ((1 - (c : F)⁻¹) * (1 - (c : F)))) : ℂ))⁻¹ *
        ((χ (gl2TorusM c) : ℂ) + (χ (gl2TorusConjM c) : ℂ)) := by
  intro D
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  let E := (𝕄).equivLeviQuot
  let χc : ↥(𝕄).Mamb →ₜ* Circle := ⟨χ, hχ⟩
  -- Step 1: Identify `D.σ.comapCME E ≅ charRep χc` and apply `eqOn_charG_parInd_check`.
  have hequiv : UnitaryRep.IsEquivalent (D.σ.comapCME E) (charRep χc) :=
    ⟨LinearIsometryEquiv.refl ℂ _, fun g v => by
      change (charRep χc).ρ (E.symm (E g)) v = (charRep χc).ρ g v
      rw [E.symm_apply_apply]⟩
  have heq := (eqOn_charG_parInd_check (𝔾) ψ D 𝕄 rfl rfl (gl2ParIndData_isTempered χ hχ)).2
  rw [heq (GGPData.gl2_torus_mem_regularSet hc), gl2_indFun_torus _ hc]
  -- Step 3: `characterOn (charRep χc) M_reg = χ` everywhere (`M_reg = M`), and `D^G(t)` is explicit.
  have hMreg_univ : regularSet (𝕄).Mamb (𝕄).lie = Set.univ := Set.eq_univ_of_forall fun m =>
    ⟨gl2_isSS_Mamb m, isLieAbelian_iff_forall_commute.2 fun X hX Y hY =>
      InducedOrbitCheck.gl2_levi_lie_comm (mem_lieCentralizer.1 hX).1 (mem_lieCentralizer.1 hY).1⟩
  have hchar_eq : characterOn (D.σ.comapCME E) (regularSet (𝕄).Mamb (𝕄).lie) =
      fun m => (χ m : ℂ) := by
    rw [characterOn_congr hequiv]
    haveI := totallyDisconnectedSpace_subgroup F (𝔾).ambient (𝕄).Mamb
    have hch := isCharacterOf_charRep χc
    have hcont : ContinuousOn (fun m => (χ m : ℂ)) (regularSet (𝕄).Mamb (𝕄).lie) :=
      (continuous_subtypeVal.comp hχ).continuousOn
    obtain ⟨hch_on, hcont_on⟩ :=
      characterOn_spec (charRep χc) (regularSet (𝕄).Mamb (𝕄).lie) ⟨_, hch, hcont⟩
    have hcont_on' : Continuous (characterOn (charRep χc) (regularSet (𝕄).Mamb (𝕄).lie)) :=
      continuousOn_univ.1 (hMreg_univ ▸ hcont_on)
    exact (Continuous.ae_eq_iff_eq _ hcont_on' (continuous_subtypeVal.comp hχ)).1
      (hch_on.ae_eq hch)
  have hx_pair : (gl2TorusM c : (𝔾).ambientˣ) =
      ((𝔾).pair (scalarGSpin (𝔾).QW 1, scalarGSpin (𝔾).QV 1 * GGPData.gl2Torus c) :
        (𝔾).ambientˣ) := by simp [gl2TorusM, GGPData.inr]
  have hD := gl2_weylDisc_G_torus (m := gl2TorusM c) hc hx_pair
  change ((Real.sqrt (weylDisc (𝔾).lie ((𝔾).inr (GGPData.gl2Torus c) : (𝔾).ambientˣ)) : ℂ))⁻¹ *
      (characterOn (D.σ.comapCME E) (regularSet (𝕄).Mamb (𝕄).lie) (gl2TorusM c) +
        characterOn (D.σ.comapCME E) (regularSet (𝕄).Mamb (𝕄).lie) (gl2TorusConjM c)) = _
  rw [hchar_eq]
  simpa [gl2TorusM] using congrArg (fun r : ℝ => ((Real.sqrt r : ℂ))⁻¹ *
    ((χ (gl2TorusM c) : ℂ) + (χ (gl2TorusConjM c) : ℂ))) hD

end GL2TorusLevi

/-! ## 5. `waldspurger2010_lemme_2_3`: (C) independence of `(r, g)` and live automation probes -/

section Axiom2Consistency

open Classical in
/-- **(C) Independence of `(r, g)` in `waldspurger2010_lemme_2_3`**: two valid choices `(r₁, g₁)`
and `(r₂, g₂)` give the same right-hand side at every regular nilpotent orbit `O` (by `germ_unique`). -/
theorem check_waldspurger_indep_rg (d : GGPData F) (ψ : NontrivialAddChar F)
    (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ)
    (hθ : IsQuasiCharacter L.Mamb L.lie d.bilin ψ θM)
    (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (r₁ r₂ : ConjClasses ↥L.Mamb → ↥L.Mamb) (g₁ g₂ : ConjClasses ↥L.Mamb → d.ambientˣ)
    (hr₁ : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ), ConjClasses.mk (r₁ c) = c)
    (hg₁ : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      g₁ c ∈ d.G ∧ g₁ c * (x : d.ambientˣ) * (g₁ c)⁻¹ = (r₁ c : d.ambientˣ))
    (hr₂ : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ), ConjClasses.mk (r₂ c) = c)
    (hg₂ : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      g₂ c ∈ d.G ∧ g₂ c * (x : d.ambientˣ) * (g₂ c)⁻¹ = (r₂ c : d.ambientˣ))
    (O : NilOrbit (grpCentralizer d.G (x : d.ambientˣ))
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    (hO : O ∈ NilReg _ _) :
    ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
      ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        (Real.sqrt (weylDisc L.lie (r₁ c : d.ambientˣ)) : ℂ) *
        ∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r₁ c : d.ambientˣ))
            (lieCentralizer L.lie ((r₁ c : d.ambientˣ) : d.ambient)),
          (if IsInducedFrom
              (lieCentralizer (d.unipLie L.FW L.FV) ((r₁ c : d.ambientˣ) : d.ambient) :
                Set d.ambient)
              (conjAd F (g₁ c) '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O')
          then germ L.Mamb L.lie d.bilin ψ θM (r₁ c) O' else 0) =
    ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
      ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        (Real.sqrt (weylDisc L.lie (r₂ c : d.ambientˣ)) : ℂ) *
        ∑ᶠ O' ∈ NilReg (grpCentralizer L.Mamb (r₂ c : d.ambientˣ))
            (lieCentralizer L.lie ((r₂ c : d.ambientˣ) : d.ambient)),
          (if IsInducedFrom
              (lieCentralizer (d.unipLie L.FW L.FV) ((r₂ c : d.ambientˣ) : d.ambient) :
                Set d.ambient)
              (conjAd F (g₂ c) '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O')
          then germ L.Mamb L.lie d.bilin ψ θM (r₂ c) O' else 0) := by
  obtain ⟨cx₁, hcx₁, hform₁⟩ := waldspurger2010_lemme_2_3 d ψ L θM hθ x hx r₁ g₁ hr₁ hg₁
  obtain ⟨cx₂, hcx₂, hform₂⟩ := waldspurger2010_lemme_2_3 d ψ L θM hθ x hx r₂ g₂ hr₂ hg₂
  rw [← hform₁ O hO, ← hform₂ O hO]
  exact germ_unique d ψ (d.indFun L θM) x hx cx₁ cx₂ hcx₁ hcx₂ O hO

/-- **Live automation probe on `bp_eq_3_4_3_parInd`** instantiated at `gl2Data` / `gl2Levi` with
the trivial character: `grind` and `simp_all` do not derive `False`. -/
theorem automation_probe_bp (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  let L := gl2Flag (F := F)
  let D := gl2ParIndData (F := F) 1 continuous_const
  have hbp := bp_eq_3_4_3_parInd (GGPData.gl2Data (F := F)) D L rfl rfl
    (gl2ParIndData_isTempered (F := F) 1 continuous_const)
  fail_if_success (exfalso; grind)
  fail_if_success (exfalso; simp_all; done)
  trivial

/-- **Live automation probe on `waldspurger2010_lemme_2_3`** instantiated at `gl2Data` / `gl2Levi`,
`x = 1`, `θM = 0`, and the nonzero regular orbit of `InducedOrbitCheck.check_gl2Data_properLevi`:
`grind` and `simp_all` do not derive `False`. -/
theorem automation_probe_waldspurger (ψ : NontrivialAddChar F) : True := by
  classical
  let d := GGPData.gl2Data (F := F)
  let L := (GGPData.gl2Levi (F := F)).toFlagLeviDatum
  obtain ⟨-, -, h1ss, O, -, hO, -⟩ := InducedOrbitCheck.check_gl2Data_properLevi (F := F)
  have hθ0 : IsQuasiCharacter L.Mamb L.lie d.bilin ψ 0 :=
    ⟨fun _ _ _ => rfl, fun y _ => ⟨0, hasGermExpansion_levi_zero L ψ y⟩⟩
  let r : ConjClasses ↥L.Mamb → ↥L.Mamb := Quotient.out
  let g : ConjClasses ↥L.Mamb → d.ambientˣ := fun _ => 1
  have hr : ∀ c ∈ relConjClasses L.Mamb d.G ((1 : ↥d.G) : d.ambientˣ), ConjClasses.mk (r c) = c :=
    fun c _ => Quotient.out_eq c
  have hg : ∀ c ∈ relConjClasses L.Mamb d.G ((1 : ↥d.G) : d.ambientˣ),
      g c ∈ d.G ∧ g c * ((1 : ↥d.G) : d.ambientˣ) * (g c)⁻¹ = (r c : d.ambientˣ) := by
    intro c hc
    refine ⟨d.G.one_mem, ?_⟩
    obtain ⟨m, rfl, k, -, hkm⟩ := hc
    have hm1 : (m : d.ambientˣ) = 1 := by simpa using hkm.symm
    change 1 * 1 * 1⁻¹ = (r (ConjClasses.mk m) : d.ambientˣ)
    rw [show r (ConjClasses.mk m) = m from gl2_mk_inj (Quotient.out_eq (ConjClasses.mk m)), hm1]
    simp
  obtain ⟨cx, hcx, hform⟩ := waldspurger2010_lemme_2_3 d ψ L 0 hθ0 1 h1ss r g hr hg
  have hO' := hform O hO
  fail_if_success (exfalso; grind)
  fail_if_success (exfalso; simp_all; done)
  trivial

end Axiom2Consistency

end GSpinGGP.AxiomRedTeam.InducedCharacterCheck
