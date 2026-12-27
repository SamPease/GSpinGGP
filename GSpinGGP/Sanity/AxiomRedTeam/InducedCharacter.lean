/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.InducedCharacter
import GSpinGGP.TraceFormula.QCContinuous
import GSpinGGP.TraceFormula.LeviProductGerm
import GSpinGGP.TraceFormula.ThetaF
import GSpinGGP.Foundations.GSpinNearSemisimple
import GSpinGGP.Foundations.GermRegularCongr
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandraLevi
import GSpinGGP.Sanity.AxiomRedTeam.InducedOrbit
import GSpinGGP.Sanity.AxiomRedTeam.SmoothRepresentationsLevi
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandraXi
import GSpinGGP.Sanity.GL2GoodK
import GSpinGGP.Sanity.GL2IsMx

/-!
# Red-team checks: induced characters and their germs

Checks of `bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3`
(`Literature/InducedCharacter.lean`).

## Axiom 1 (`bp_eq_3_4_3_parInd`)

* **(V) `M = G` on the function side** (`check_indFun_empty`): for empty flags `L` and any
  quasi-character `θM`, `d.indFun L θM x = θM x` on `G_reg(F)` (`indFun_of_len_eq_zero`), without
  any new axiom.
* **(V) `M = G` on the representation side** (`check_parInd_empty`): for any `ParIndData` with
  empty flags and any unitary representation `D.σ`, `d.parInd D` is unitarily equivalent to
  `D.σ.comapCME E` (`E : G(F) ≃ₜ* P(F)/U(F)`), proved completely axiom-free (the modular character
  is `1` by unimodularity of `G`, and `f ↦ (vol K)^{1/2} f(1)` extends to a surjective intertwining
  isometry).
* **Junk-value checks** (`check_characterOn_nonjunk_parInd`, `check_weylDisc_pos`): for any
  tempered `D.σ`, `hc_character_exists_admissible_levi` applies to `D.σ.comapCME …`, so
  `characterOn` is never the junk `0`; `weylDisc` is strictly positive on both `G` and `M`;
  `indFun` on `G_reg` sees only `θM` on `M_reg`.
* **(C) Van Dijk vanishing on `G_{ell,reg}(F)`** (`eqOn_charG_parInd_check`, `check_vanDijk_ell`):
  combining `bp_eq_3_4_3_parInd` and `waldspurger2010_lemme_2_3` with
  `continuousOn_regularSet_of_isQuasiCharacter` and `eqOn_charG_of_isCharacterOf_continuousOn`
  identifies `charG d (d.parInd D)` with `d.indFun L θ_σ` pointwise on `G_reg(F)`, hence shows
  `charG d (d.parInd D) x = 0` for every `x ∈ d.ellRegSet` under `IsTempIndData`.
* **(C) Torus Levi on `gl2Data` / `gl2Levi`** (`check_bp_gl2_torus`): for any continuous unitary
  character `χ` of the abelian Levi quotient `P/U` (proved tempered via Følner sets and character
  twisting in `L²`), `charG gl2Data (parInd D) t = D^G(t)^{-1/2} (χ(t) + χ(w t w⁻¹))` at every
  split regular `t = inr (gl2Torus c)` (`c ≠ 1`), with `D^G(t) = |(1 - c⁻¹)(1 - c)|_F` computed
  explicitly (`gl2_weylDisc_G_torus`).

## Axiom 2 (`waldspurger2010_lemme_2_3`)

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
* **(C) Compatibility with `germ_levi_prod`** (`check_compat_germ_levi_prod`): the summand germ
  at `r c = hΦ.grpHom t` and `O' = hΦ.nilOrbitProd t (O₁, O₂)` factors as the product of the
  `glPart` germ at `1` and the `G̃` germ at `t`.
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

/-! ## 1. Axiom 1: (V) `M = G` (empty flags) on function and representation sides -/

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

/-- **(V) Axiom 1 at `M = G` (function side, axiom-free)**: for empty flags and any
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

/-- **(V) Axiom 1 at `M = G` (representation side, axiom-free)**: for any `ParIndData` with empty
flags (`P = G`, `U = 1`) and any unitary representation `D.σ`, `d.parInd D` is unitarily equivalent
to `D.σ.comapCME E` (`E : G(F) ≃ₜ* P/U`).  Hence both sides of `bp_eq_3_4_3_parInd` compute the
character of `D.σ.comapCME E`. -/
theorem check_parInd_empty (d : GGPData F) (D : d.ParIndData)
    (hW : D.FW.len = 0) (hV : D.FV.len = 0) :
    UnitaryRep.IsEquivalent (d.parInd D)
      (D.σ.comapCME (emptyFlagEquivOfLenZero d D.FW D.FV hW hV)) := by
  let E : ↥d.G ≃ₜ* d.LeviQuot D.FW D.FV := emptyFlagEquivOfLenZero d D.FW D.FV hW hV
  have hPtop : D.P = ⊤ := whittB_of_len_eq_zero d D.FW D.FV hW hV
  -- Step 1: `δ_P = 1` because `P = G` and `G` is unimodular.
  have hdelta : ∀ p : ↥D.P, D.toIwasawaPair.delta p = 1 := fun p => by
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
      let fPre : D.Pre := ⟨fv, hfv_mem⟩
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

/-! ## 2. Axiom 1: junk-value checks and (C) consequences (`charG`, van Dijk vanishing) -/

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

/-- **(C) Van Dijk vanishing on the elliptic regular set** (from `bp_eq_3_4_3_parInd` and
`waldspurger2010_lemme_2_3`, matching the statement of `vanDijk_charG_parInd_ell`). -/
theorem check_vanDijk_ell (d : GGPData F) (η : CentralCharOn d) (D : d.ParIndData)
    (hD : d.IsTempIndData η D) :
    ∀ x ∈ d.ellRegSet, charG d (d.parInd D) x = 0 := by
  obtain ⟨L, hLW, hLV⟩ := d.exists_flagLeviDatum D.FW D.FV
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  have heq := (eqOn_charG_parInd_check d ψ D L hLW hLV hD.tempered).2
  have hprop : d.IsProperFlagPair L.FW L.FV := by rw [hLW, hLV]; exact hD.proper
  intro x hx
  rw [heq hx.1]
  exact d.indFun_eq_zero_of_mem_ellRegSet L hprop _ hx

end Axiom1Consequences

/-! ## 3. Axiom 2: (V) zero function, `M = G` (empty flags), and elliptic vanishing -/

section Axiom2General

/-- **(V) Axiom 2 for the zero function** (without `waldspurger2010_lemme_2_3`): `indFun L 0 = 0`
has the zero expansion, and every germ of `0` on `M` vanishes (`germ_levi_zero`). -/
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

/-- Conjugation by `u ∈ d.G` is a `CentralizerIso` from `x` to `u * x * u⁻¹`. -/
private def conjCentralizerIso (d : GGPData F) (u x : ↥d.G) :
    CentralizerIso d.G d.lie d.bilin d.G d.lie d.bilin
      (x : d.ambientˣ) ((u * x * u⁻¹ : ↥d.G) : d.ambientˣ) := by
  let φ : d.ambient ≃ₐ[F] d.ambient := unitConj F (u : d.ambientˣ)
  let φi : d.ambient ≃ₐ[F] d.ambient := unitConj F ((u⁻¹ : ↥d.G) : d.ambientˣ)
  have hux : ((u * x * u⁻¹ : ↥d.G) : d.ambientˣ) =
      (u : d.ambientˣ) * (x : d.ambientˣ) * (u : d.ambientˣ)⁻¹ := by simp
  have huxA : (((u * x * u⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) =
      φ ((x : d.ambientˣ) : d.ambient) := by rw [hux]; rfl
  have hinv1 : ∀ a, φi (φ a) = a := fun a => by simp [φ, φi, unitConj]
  have hinv2 : ∀ a, φ (φi a) = a := fun a => by simp [φ, φi, unitConj]
  have hφ_val : ∀ a, φ a = ((u : d.ambientˣ) : d.ambient) * a * (((u : d.ambientˣ)⁻¹ : d.ambientˣ) :
      d.ambient) := fun _ => rfl
  have hφi_val : ∀ a, φi a = (((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * a *
      ((u : d.ambientˣ) : d.ambient) := fun _ => rfl
  exact CentralizerIso.ofSubalgebra ⊤ ⊤ φ.toLinearMap φi.toLinearMap
    (fun _ _ => trivial) (fun _ _ => trivial) (map_one φ)
    (fun a _ b _ => map_mul φ a b) (fun a _ => hinv1 a) (fun a _ => hinv2 a)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun Y hY => by
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨?_, ?_⟩
      · change φ Y ∈ d.lie; rw [hφ_val]; exact d.conj_mem_lie_of_mem (u : d.ambientˣ) u.property Y hY𝔤
      · rw [huxA]
        change φ _ * φ Y = φ Y * φ _
        rw [← map_mul, ← map_mul, hXY])
    (fun Y hY => by
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨?_, ?_⟩
      · change φi Y ∈ d.lie; rw [hφi_val]
        simpa using d.conj_mem_lie_of_mem (u⁻¹ : d.ambientˣ) u⁻¹.property Y hY𝔤
      · rw [huxA] at hXY
        have h := congrArg φi hXY
        simpa [map_mul, hinv1] using h)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun v hv w hw => by
      have hw' : w = (u : d.ambientˣ) * v * (u : d.ambientˣ)⁻¹ := Units.ext (by rw [hw]; rfl)
      subst hw'
      refine ⟨d.G.mul_mem (d.G.mul_mem u.property hv.1) (inv_mem u.property), ?_⟩
      change _ ∈ Subgroup.centralizer {((u * x * u⁻¹ : ↥d.G) : d.ambientˣ)}
      rw [Subgroup.mem_centralizer_singleton_iff, hux]
      have hc := Subgroup.mem_centralizer_singleton_iff.mp hv.2
      calc ((u : d.ambientˣ) * v * (u : d.ambientˣ)⁻¹) *
            ((u : d.ambientˣ) * (x : d.ambientˣ) * (u : d.ambientˣ)⁻¹)
          = (u : d.ambientˣ) * (v * (x : d.ambientˣ)) * (u : d.ambientˣ)⁻¹ := by group
        _ = (u : d.ambientˣ) * ((x : d.ambientˣ) * v) * (u : d.ambientˣ)⁻¹ := by rw [hc]
        _ = ((u : d.ambientˣ) * (x : d.ambientˣ) * (u : d.ambientˣ)⁻¹) *
            ((u : d.ambientˣ) * v * (u : d.ambientˣ)⁻¹) := by group)
    (fun v hv w hw => by
      have hw' : w = (u : d.ambientˣ)⁻¹ * v * (u : d.ambientˣ) :=
        Units.ext (by rw [hw]; exact hφi_val (v : d.ambient))
      subst hw'
      refine ⟨d.G.mul_mem (d.G.mul_mem (inv_mem u.property) hv.1) u.property, ?_⟩
      change _ ∈ Subgroup.centralizer {(x : d.ambientˣ)}
      rw [Subgroup.mem_centralizer_singleton_iff]
      have hc := Subgroup.mem_centralizer_singleton_iff.mp hv.2
      rw [hux] at hc
      have hc' := congrArg (fun z : d.ambientˣ => (u : d.ambientˣ)⁻¹ * z * (u : d.ambientˣ)) hc
      change Commute _ _
      rw [Commute, SemiconjBy]
      simpa [mul_assoc] using hc')
    (fun Y _ Z _ => by
      change d.bilin (φ Y) (φ Z) = d.bilin Y Z
      rw [hφ_val, hφ_val]
      exact d.bilin_conj u Y Z)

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

open Classical in
/-- **(V) Axiom 2 at `M = G` (empty flags), without `waldspurger2010_lemme_2_3`**: for any
quasi-character `θM`, semisimple `x`, and arbitrary representatives `(r, g)`, `d.indFun L θM` has
a local expansion at `x`, and the right-hand side of `waldspurger2010_lemme_2_3` at every regular
`O` equals `germ d.G d.lie d.bilin ψ (d.indFun L θM) x O`. -/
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
  let xM : ↥L.Mamb := ⟨x.1, hM.symm ▸ x.2⟩
  let c₀ : ConjClasses ↥L.Mamb := ConjClasses.mk xM
  have hrel : relConjClasses L.Mamb d.G (x : d.ambientˣ) = {c₀} := by
    ext c
    refine ⟨fun ⟨h, hh, k, hk, hkm⟩ => ?_,
      fun hc => ⟨xM, hc.symm, 1, d.G.one_mem, by simp [xM]⟩⟩
    rw [Set.mem_singleton_iff, ← hh, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨⟨k, hM.symm ▸ hk⟩⁻¹, Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    rw [← hkm]; change k⁻¹ * (k * (x : d.ambientˣ) * k⁻¹) * k = (x : d.ambientˣ); group
  have hc₀ : c₀ ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ) := by rw [hrel]; exact Set.mem_singleton _
  obtain ⟨hgG, hgx⟩ := hg c₀ hc₀
  let u : ↥d.G := ⟨g c₀, hgG⟩
  -- Step 3: Collapse outer sum and cancel `√D^G(x)⁻¹ * √D^L(r c₀)`.
  rw [hrel, finsum_mem_singleton]
  have hD : weylDisc L.lie (r c₀ : d.ambientˣ) = weylDisc d.lie (x : d.ambientˣ) := by
    rw [hL, ← hgx]
    refine weylDisc_units_conj d.lie _ (le_antisymm ?_ fun X hX => ?_) _
    · rintro _ ⟨X, hX, rfl⟩; exact lie_conj_stable d u X hX
    · refine ⟨_, lie_conj_stable d u⁻¹ X hX, ?_⟩
      change ((u : d.ambientˣ) : d.ambient) *
          ((((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * X * ((u : d.ambientˣ) : d.ambient)) *
          (((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) = X
      simp [mul_assoc]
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
  let ι := conjCentralizerIso d u x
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
      change expA F (unitConj F (u : d.ambientˣ) X) = unitConj F (u : d.ambientˣ) (expA F X)
      exact (map_expA_of_algHom_injective (unitConj F (u : d.ambientˣ)).toAlgHom
        (unitConj F (u : d.ambientˣ)).injective X).symm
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
/-- **(V) Axiom 2 for an empty class set at elliptic regular `x`** (without
`waldspurger2010_lemme_2_3`): for any proper Levi `L`, any `θM`, and `x ∈ d.ellRegSet`, `X^M(x) = ∅`
so the right-hand side is `0`, and `d.indFun L θM` vanishes on a regular neighbourhood of `x` (so
`HasGermExpansion … (d.indFun L θM) x 0`). -/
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
  have hempty := L.relConjClasses_eq_empty_of_mem_ellRegSet hprop hx
  refine ⟨?_, fun O => by rw [hempty, finsum_mem_empty, mul_zero]⟩
  -- For `X ∈ 𝔤_x` small and regular, `y = x e^X` is regular and has `Z_G(y) ≤ Z_G(x)`, hence
  -- `y ∈ d.ellRegSet` and `d.indFun L θM y = 0`.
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
  -- `X ∈ 𝔤_x` commutes with `x`, so `y = x e^X` commutes with `x`.
  have hcomm_yx : y * x = x * y := by
    have hXcomm : Commute ((x : d.ambientˣ) : d.ambient) X := (mem_lieCentralizer.1 hXc).2
    have hecomm : Commute ((x : d.ambientˣ) : d.ambient) (expA F X) :=
      commute_expA_of_commute hXcomm
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, hy]
    rw [mul_assoc, ← hecomm.eq, ← mul_assoc]
  -- Hence `Z_G(y) ≤ Z_G(x)` on both factors.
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
  -- `mk '' Z_G(y)` is closed in `G/A_G` (since `A_G ≤ Z_G(y)` is central and `Z_G(y)` is closed).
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

end Axiom2General

/-! ## 4. Torus Levi on `gl2Data` / `gl2Levi`: (V) Axiom 2 and (C) Axiom 1 -/

section GL2TorusLevi

/-- Flag Levi datum of the torus Levi on `gl2Data`. -/
abbrev gl2Flag : (GGPData.gl2Data (F := F)).FlagLeviDatum :=
  (GGPData.gl2Levi (F := F)).toFlagLeviDatum

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝐟" => (GGPData.gl2Basis (F := F))
local notation "𝕃" => (GGPData.gl2Levi (F := F))
local notation "𝕄" => (gl2Flag (F := F))

/-- `gl2E ≠ 0` and `gl2E ≠ 1`, since `gl2E` acts as `1` on `𝐟 0` and `0` on `𝐟 2` via `adV`. -/
private theorem gl2E_adV_f0 : adV (𝔾).QV (GGPData.gl2E (F := F)) (𝐟 0) = 𝐟 0 := by
  rw [GGPData.gl2E, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]
  simp

private theorem gl2E_adV_f1 : adV (𝔾).QV (GGPData.gl2E (F := F)) (𝐟 1) = 0 := by
  rw [GGPData.gl2E, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]
  simp

private theorem gl2E_adV_f2 : adV (𝔾).QV (GGPData.gl2E (F := F)) (𝐟 2) = -(𝐟 2) := by
  rw [GGPData.gl2E, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]
  simp

private theorem gl2E_ne_zero : (GGPData.gl2E (F := F)) ≠ 0 := fun h => by
  have := gl2E_adV_f0 (F := F)
  rw [h, map_zero, LinearMap.zero_apply] at this
  exact 𝐟.ne_zero 0 this.symm

private theorem gl2E_ne_one : (GGPData.gl2E (F := F)) ≠ 1 := fun h => by
  have := gl2E_adV_f0 (F := F)
  rw [h, show (1 : CliffordAlgebra (𝔾).QV) = algebraMap F _ 1 from rfl,
    adV_algebraMap, LinearMap.zero_apply] at this
  exact 𝐟.ne_zero 0 this.symm

/-- Linear independence of `1 - gl2E` and `gl2E` in `C(V)`. -/
private theorem gl2_idempotent_eq_zero {a b : F}
    (h : a • (1 - GGPData.gl2E (F := F)) + b • GGPData.gl2E = 0) : a = 0 ∧ b = 0 := by
  have he := GGPData.gl2E_mul_self (F := F)
  have h1 := congrArg (· * GGPData.gl2E (F := F)) h
  simp only [add_mul, smul_mul_assoc, sub_mul, one_mul, he, sub_self, smul_zero, zero_add,
    zero_mul] at h1
  have hb : b = 0 := (smul_eq_zero.1 h1).resolve_right gl2E_ne_zero
  rw [hb, zero_smul, add_zero] at h
  have ha : a = 0 := (smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 gl2E_ne_one.symm)
  exact ⟨ha, hb⟩

/-- Every element of `flagLevi (𝔾).stdBasis (𝔾).stdWt` has the form `scalarGSpin s * gl2Torus e`. -/
theorem gl2_flagLevi_eq_scalar_mul_torus {m : GSpin (𝔾).QV}
    (hm : m ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt) :
    ∃ s e : Fˣ, m = scalarGSpin (𝔾).QV s * GGPData.gl2Torus e := by
  have h02 := GGPData.gl2Eig_zero_mul_two hm
  have he0 : GGPData.gl2Eig m 0 ≠ 0 := left_ne_zero_of_mul_eq_one h02
  let e : Fˣ := Units.mk0 (GGPData.gl2Eig m 0) he0
  have he2 : GGPData.gl2Eig m 2 = (e : F)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa [e] using h02)
  have hspec : specP (𝔾).QV m = specP (𝔾).QV (GGPData.gl2Torus e) := by
    refine LinearEquiv.ext fun v => ?_
    refine LinearMap.congr_fun (𝐟.ext fun i => ?_) v
    change specP (𝔾).QV m (𝐟 i) = specP (𝔾).QV (GGPData.gl2Torus e) (𝐟 i)
    rw [GGPData.gl2_levi_apply hm i, GGPData.gl2_torus_apply e i]
    fin_cases i
    · rfl
    · simp [GGPData.gl2Eig_one hm]
    · simp [he2]
  have hker : m * (GGPData.gl2Torus e)⁻¹ ∈ (specP (𝔾).QV).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hspec, mul_inv_cancel]
  rw [ker_specP (𝔾).nondeg_QV] at hker
  obtain ⟨s, hs⟩ := hker
  exact ⟨s, e, by rw [hs, inv_mul_cancel_right]⟩

/-- `gl2Levi.Mamb` is abelian. -/
theorem gl2_Mamb_comm (m₁ m₂ : ↥(𝕄).Mamb) : m₁ * m₂ = m₂ * m₁ := by
  obtain ⟨g₁, hg₁, hm₁⟩ := m₁.2
  obtain ⟨g₂, hg₂, hm₂⟩ := m₂.2
  obtain ⟨s₁, e₁, hV₁⟩ := gl2_flagLevi_eq_scalar_mul_torus hg₁.2
  obtain ⟨s₂, e₂, hV₂⟩ := gl2_flagLevi_eq_scalar_mul_torus hg₂.2
  have hWcomm : (𝔾).fst g₁ * (𝔾).fst g₂ = (𝔾).fst g₂ * (𝔾).fst g₁ :=
    Subtype.ext (Units.ext (toyData_cliffW_comm (K := F) _ _).eq)
  have hVcomm : (𝔾).snd g₁ * (𝔾).snd g₂ = (𝔾).snd g₂ * (𝔾).snd g₁ := by
    rw [hV₁, hV₂]
    have hs₁ : ∀ y, scalarGSpin (𝔾).QV s₁ * y = y * scalarGSpin (𝔾).QV s₁ := fun y =>
      (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center (𝔾).QV s₁) y).symm
    have hs₂ : ∀ y, scalarGSpin (𝔾).QV s₂ * y = y * scalarGSpin (𝔾).QV s₂ := fun y =>
      (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center (𝔾).QV s₂) y).symm
    calc scalarGSpin (𝔾).QV s₁ * GGPData.gl2Torus e₁ * (scalarGSpin (𝔾).QV s₂ * GGPData.gl2Torus e₂)
        = scalarGSpin (𝔾).QV s₁ * scalarGSpin (𝔾).QV s₂ *
            (GGPData.gl2Torus e₁ * GGPData.gl2Torus e₂) := by
          rw [mul_assoc, ← mul_assoc (GGPData.gl2Torus e₁), ← hs₂, mul_assoc, mul_assoc]
      _ = scalarGSpin (𝔾).QV s₂ * scalarGSpin (𝔾).QV s₁ *
            (GGPData.gl2Torus e₂ * GGPData.gl2Torus e₁) := by
          rw [hs₁, (GGPData.gl2Torus_commute e₁ e₂).eq]
      _ = scalarGSpin (𝔾).QV s₂ * GGPData.gl2Torus e₂ *
            (scalarGSpin (𝔾).QV s₁ * GGPData.gl2Torus e₁) := by
          rw [mul_assoc, ← mul_assoc (scalarGSpin (𝔾).QV s₁), hs₁, mul_assoc, mul_assoc]
  have hgcomm : g₁ * g₂ = g₂ * g₁ := by
    rw [← (𝔾).pair_fst_snd g₁, ← (𝔾).pair_fst_snd g₂, ← map_mul, ← map_mul,
      Prod.mk_mul_mk, Prod.mk_mul_mk, hWcomm, hVcomm]
  refine Subtype.ext ?_
  change m₁.1 * m₂.1 = m₂.1 * m₁.1
  rw [← hm₁, ← hm₂]
  exact congrArg Subtype.val hgcomm

/-- The Weyl element `w = ι(𝐟 0 + 𝐟 2) ι(𝐟 1) ∈ GSpin(V)` swapping `𝐟 0 ↔ -𝐟 2`. -/
def gl2WeylV : GSpin (𝔾).QV :=
  gspinPair (𝔾).QV (u := 𝐟 0 + 𝐟 2) (w := 𝐟 1)
    (by rw [GGPData.gl2_QV_eq]; simp) (by rw [GGPData.gl2_QV_eq]; simp)

/-- The Weyl element `inr gl2WeylV ∈ G(F)`. -/
def gl2Weyl : ↥(𝔾).G := (𝔾).inr gl2WeylV

private theorem gl2WeylV_specP_f0 : specP (𝔾).QV (gl2WeylV (F := F)) (𝐟 0) = -(𝐟 2) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) (𝐟 0) = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply, quadReflection_apply,
    GGPData.gl2_QV_eq, GGPData.gl2_QV_eq, GGPData.gl2_polar, GGPData.gl2_polar]
  simp

private theorem gl2WeylV_specP_f2 : specP (𝔾).QV (gl2WeylV (F := F)) (𝐟 2) = -(𝐟 0) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) (𝐟 2) = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply, quadReflection_apply,
    GGPData.gl2_QV_eq, GGPData.gl2_QV_eq, GGPData.gl2_polar, GGPData.gl2_polar]
  simp

/-- Conjugation by `gl2WeylV` sends `gl2Torus c` to `scalarGSpin c * gl2Torus c⁻¹`. -/
theorem gl2WeylV_conj_torus (c : Fˣ) :
    gl2WeylV * GGPData.gl2Torus c * gl2WeylV⁻¹ =
      scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹ := by
  let wv : (CliffordAlgebra (𝔾).QV)ˣ := (gl2WeylV (F := F) : (CliffordAlgebra (𝔾).QV)ˣ)
  have hE : (wv : CliffordAlgebra (𝔾).QV) * GGPData.gl2E * ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
      CliffordAlgebra (𝔾).QV) = 1 - GGPData.gl2E := by
    have h0 : -(ι (𝔾).QV (𝐟 2)) = (wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 0) *
        ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) := by
      have h := ι_specP (Q := (𝔾).QV) (gl2WeylV (F := F)) (𝐟 0)
      rwa [gl2WeylV_specP_f0, map_neg] at h
    have h2 : -(ι (𝔾).QV (𝐟 0)) = (wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 2) *
        ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) := by
      have h := ι_specP (Q := (𝔾).QV) (gl2WeylV (F := F)) (𝐟 2)
      rwa [gl2WeylV_specP_f2, map_neg] at h
    calc (wv : CliffordAlgebra (𝔾).QV) * GGPData.gl2E * ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
          CliffordAlgebra (𝔾).QV)
        = ((wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 0) *
            ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) *
          ((wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 2) *
            ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) := by
          simp only [GGPData.gl2E, mul_assoc, Units.inv_mul_cancel_left]
      _ = (-ι (𝔾).QV (𝐟 2)) * (-ι (𝔾).QV (𝐟 0)) := by rw [← h0, ← h2]
      _ = 1 - GGPData.gl2E := by rw [neg_mul_neg, GGPData.gl2_swap]
  refine Subtype.ext (Units.ext ?_)
  change (wv : CliffordAlgebra (𝔾).QV) *
      ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
      ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) =
    algebraMap F _ (c : F) *
      ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
  rw [GGPData.gl2Torus_val, GGPData.gl2Torus_val]
  simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc, hE,
    Algebra.algebraMap_eq_smul_one, one_mul, Units.val_inv_eq_inv_val]
  rw [smul_sub, smul_smul, sub_mul, inv_mul_cancel₀ c.ne_zero, one_mul]
  module

/-- The second torus element `w · inr(gl2Torus c) · w⁻¹ ∈ M(F)`. -/
def gl2TorusConjM (c : Fˣ) : ↥(𝕄).Mamb :=
  ⟨((𝔾).inr (scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹) : (𝔾).ambientˣ), by
    have hW : (1 : GSpin (𝔾).QW) ∈ flagLevi (Q := (𝔾).QW) (𝕄).bW (𝕄).wtW := Subgroup.one_mem _
    have hV : scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹ ∈
        flagLevi (Q := (𝔾).QV) (𝕄).bV (𝕄).wtV := by
      refine Subgroup.mul_mem _ ?_ (GGPData.gl2_torus_mem_M c⁻¹).2
      rw [mem_flagLevi_iff]
      intro j i hi
      simp [specP_scalarGSpin_eq_one,
        (show j ≠ i from fun h => by subst h; exact hi rfl)]
    exact ⟨(𝔾).inr (scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹), ⟨hW, hV⟩, rfl⟩⟩

/-- The first torus element `inr(gl2Torus c) ∈ M(F)`. -/
def gl2TorusM (c : Fˣ) : ↥(𝕄).Mamb :=
  ⟨((𝔾).inr (GGPData.gl2Torus c) : (𝔾).ambientˣ), ⟨_, GGPData.gl2_torus_mem_M c, rfl⟩⟩

theorem gl2Weyl_conj_torusM (c : Fˣ) :
    ((gl2Weyl (F := F) : (𝔾).ambientˣ)) * (gl2TorusM c : (𝔾).ambientˣ) *
      ((gl2Weyl (F := F) : (𝔾).ambientˣ))⁻¹ = (gl2TorusConjM c : (𝔾).ambientˣ) := by
  have h : gl2Weyl * (𝔾).inr (GGPData.gl2Torus c) * gl2Weyl⁻¹ =
      (𝔾).inr (scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹) := by
    simp only [gl2Weyl, ← map_inv, ← map_mul, gl2WeylV_conj_torus]
  exact congrArg Subtype.val h

/-- For `c ≠ 1`, `gl2TorusM c` and `gl2TorusConjM c` are distinct elements of `M(F)` (hence
distinct `M`-conjugacy classes since `M` is abelian). -/
theorem gl2TorusM_ne_conjM {c : Fˣ} (hc : (c : F) ≠ 1) :
    gl2TorusM c ≠ gl2TorusConjM c := by
  intro h
  have h2 : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) =
      algebraMap F _ (c : F) *
        ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) :=
    congrArg (fun m : ↥(𝕄).Mamb => ((m : (𝔾).ambientˣ) : (𝔾).ambient).2) h
  rw [GGPData.gl2Torus_val, GGPData.gl2Torus_val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_add, smul_smul, Units.val_inv_eq_inv_val, mul_sub, mul_inv_cancel₀ c.ne_zero] at h2
  simp only [mul_one] at h2
  have hsub : (1 - (c : F)) • (1 - GGPData.gl2E (F := F)) + ((c : F) - 1) • GGPData.gl2E = 0 := by
    have hdiff : ((1 : CliffordAlgebra (𝔾).QV) + ((c : F) - 1) • GGPData.gl2E) -
        ((c : F) • (1 : CliffordAlgebra (𝔾).QV) + (1 - (c : F)) • GGPData.gl2E) = 0 :=
      sub_eq_zero.2 h2
    rw [← hdiff]; module
  have h1 := (gl2_idempotent_eq_zero hsub).2
  exact hc (sub_eq_zero.1 h1)

/-- **`X^M(inr (gl2Torus c))` has exactly two distinct classes `{[t], [w t w⁻¹]}`** for every
`c ≠ 1` (including `c = -1`). -/
theorem gl2_relConjClasses_torus {c : Fˣ} (hc : (c : F) ≠ 1) :
    relConjClasses (𝕄).Mamb (𝔾).G (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) : (𝔾).ambientˣ) =
      {ConjClasses.mk (gl2TorusM c), ConjClasses.mk (gl2TorusConjM c)} ∧
    ConjClasses.mk (gl2TorusM c) ≠ ConjClasses.mk (gl2TorusConjM c) := by
  refine ⟨?_, fun h => gl2TorusM_ne_conjM hc ?_⟩
  · ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, rfl, g, hg, hgm⟩
      -- Decompose `m = (a, s * gl2Torus e)`.
      obtain ⟨mG, hmM, hm_eq⟩ := m.2
      obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
      have hgm' : g * (((𝔾).inr (GGPData.gl2Torus c) : ↥(𝔾).G) : (𝔾).ambientˣ) * g⁻¹ =
          (mG : (𝔾).ambientˣ) := hgm.trans hm_eq.symm
      -- On `W = 0`, `C(W)` is commutative, so `m.1 = 1`.
      have hW1 : (𝔾).fst mG = 1 := by
        have h1 := congrArg (fun u : (𝔾).ambientˣ => (u : (𝔾).ambient).1) hgm'
        have h1' : (g : (𝔾).ambient).1 * 1 * ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).1 =
            ((mG : (𝔾).ambientˣ) : (𝔾).ambient).1 := by
          simpa [GGPData.gl2_inr_val] using h1
        have hinv : (g : (𝔾).ambient).1 * ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).1 = 1 :=
          congrArg Prod.fst (Units.mul_inv g)
        rw [mul_one, hinv] at h1'
        exact Subtype.ext (Units.ext h1'.symm)
      -- On `V`, `m_V = s (1 - e₀) + s e e₀` satisfies `(T - 1)(T - c) = 0` and is non-scalar.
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
      -- Also `m_V` is not a scalar (since `gl2Torus c` is not a scalar), so `e ≠ 1`.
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
  · obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
    rw [gl2_Mamb_comm k _, mul_inv_cancel_right] at hk
    exact hk

/-- For every `m ∈ gl2Levi.Mamb`, `m` commutes with `gl2Levi.lie`, so `weylDisc (𝕄).lie m = 1`. -/
theorem gl2_weylDisc_levi_eq_one (m : ↥(𝕄).Mamb) :
    weylDisc (𝕄).lie (m : (𝔾).ambientˣ) = 1 := by
  obtain ⟨mG, hmM, hm_eq⟩ := m.2
  obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
  have hstab : ∀ X ∈ (𝕄).lie.toSubmodule, conjAd F (m : (𝔾).ambientˣ) X ∈ (𝕄).lie.toSubmodule :=
    fun _ hX => (𝕄).conj_mem_lie m.2 hX
  have hconj_id : ∀ X ∈ (𝕄).lie.toSubmodule, conjAd F (m : (𝔾).ambientˣ) X = X := by
    intro X hX
    have hcomm : ((m : (𝔾).ambientˣ) : (𝔾).ambient) * X = X * ((m : (𝔾).ambientˣ) : (𝔾).ambient) := by
      refine Prod.ext (toyData_cliffW_comm (K := F) _ _).eq ?_
      change ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 * X.2 = X.2 * ((m : (𝔾).ambientˣ) : (𝔾).ambient).2
      rw [← hm_eq]
      change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * X.2 =
        X.2 * (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
      rw [commute_iff_adV (𝔾).nondeg_QV _ hX.2.1]
      exact (GGPData.gl2_diag_commute
        (fun i => ⟨_, InducedOrbitCheck.gl2_flagLeviLie_diag hX.2 i⟩)
        (fun i => ⟨_, GGPData.gl2_levi_apply hmM.2 i⟩)).symm
    change ((m : (𝔾).ambientˣ) : (𝔾).ambient) * X * (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) :
      (𝔾).ambient) = X
    rw [hcomm, mul_assoc, Units.mul_inv, mul_one]
  have hzero : (1 - (conjAd F (m : (𝔾).ambientˣ)).toLinearEquiv.toLinearMap.restrict hstab) = 0 := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    change X.1 - conjAd F (m : (𝔾).ambientˣ) X.1 = 0
    rw [hconj_id X.1 X.2, sub_self]
  rw [weylDisc, dite_eq_left_of_eq_true (eq_true hstab), hzero, LinearMap.charpoly_zero,
    Polynomial.trailingCoeff_X_pow, absF_one]

/-- The lower root vector `F₀ = ι(𝐟 0) ι(𝐟 1) ∈ gspin(V)`. -/
private def gl2F0 : CliffordAlgebra (𝔾).QV :=
  ι (𝔾).QV (𝐟 0) * ι (𝔾).QV (𝐟 1)

private theorem gl2F0_mem_gspin : gl2F0 (F := F) ∈ gspin (𝔾).QV :=
  ι_mul_ι_mem_gspin _ _ _

private theorem gl2F0_adV_f0 : adV (𝔾).QV (gl2F0 (F := F)) (𝐟 0) = 0 := by
  rw [gl2F0, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]; simp

private theorem gl2F0_adV_f1 : adV (𝔾).QV (gl2F0 (F := F)) (𝐟 1) = (2 : F) • 𝐟 0 := by
  rw [gl2F0, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]; simp

private theorem gl2F0_adV_f2 : adV (𝔾).QV (gl2F0 (F := F)) (𝐟 2) = -(𝐟 1) := by
  rw [gl2F0, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]; simp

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

/-- **Explicit Weyl discriminant on `gl2Data`** at any split regular torus element
`m = (a, s * gl2Torus c)` (`c ≠ 1`): `D^G(m) = |(1 - c⁻¹)(1 - c)|_F`. -/
theorem gl2_weylDisc_G_torus {m : ↥(𝕄).Mamb} {a s c : Fˣ} (hc : (c : F) ≠ 1)
    (hm : (m : (𝔾).ambientˣ) =
      ((𝔾).pair (scalarGSpin (𝔾).QW a, scalarGSpin (𝔾).QV s * GGPData.gl2Torus c) :
        (𝔾).ambientˣ)) :
    weylDisc (𝔾).lie (m : (𝔾).ambientˣ) = absF ((1 - (c : F)⁻¹) * (1 - (c : F))) := by
  -- Build the explicit 5-element eigenbasis of `𝔾.lie`: `(1,0), (0,1), (0,gl2E), (0,gl2E0), (0,gl2F0)`.
  let v0 : ↥(𝔾).lie.toSubmodule := ⟨(1, 0), ⟨one_mem_gspin _, zero_mem _⟩⟩
  let v1 : ↥(𝔾).lie.toSubmodule := ⟨(0, 1), ⟨zero_mem _, one_mem_gspin _⟩⟩
  let v2 : ↥(𝔾).lie.toSubmodule := ⟨(0, GGPData.gl2E), ⟨zero_mem _, ι_mul_ι_mem_gspin _ _ _⟩⟩
  let v3 : ↥(𝔾).lie.toSubmodule := ⟨(0, InducedOrbitCheck.gl2E0),
    ⟨zero_mem _, InducedOrbitCheck.gl2E0_mem_gspin⟩⟩
  let v4 : ↥(𝔾).lie.toSubmodule := ⟨(0, gl2F0), ⟨zero_mem _, gl2F0_mem_gspin⟩⟩
  let vec : Fin 5 → ↥(𝔾).lie.toSubmodule := ![v0, v1, v2, v3, v4]
  have hli : LinearIndependent F vec := by
    rw [Fintype.linearIndependent_iff]
    intro k hk
    have h1 := congrArg (fun X : ↥(𝔾).lie.toSubmodule => X.1.1) hk
    have h2 := congrArg (fun X : ↥(𝔾).lie.toSubmodule => X.1.2) hk
    simp only [Fin.sum_univ_five, vec, v0, v1, v2, v3, v4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Submodule.coe_add, Submodule.coe_smul,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, zero_add,
      ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hk0 : k 0 = 0 := (smul_eq_zero.1 h1).resolve_right one_ne_zero
    have had := congrArg (adV (𝔾).QV) h2
    simp only [map_add, map_smul, show (1 : CliffordAlgebra (𝔾).QV) = algebraMap F _ 1 from rfl,
      adV_algebraMap, smul_zero, zero_add, map_zero] at had
    have hf0 := LinearMap.congr_fun had (𝐟 0)
    have hf2 := LinearMap.congr_fun had (𝐟 2)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      gl2E_adV_f0, gl2E_adV_f2, InducedOrbitCheck.gl2E0_adV_f0, InducedOrbitCheck.gl2E0_adV_f2,
      gl2F0_adV_f0, gl2F0_adV_f2, smul_zero, add_zero, smul_neg] at hf0 hf2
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
  have hsp : ⊤ ≤ Submodule.span F (Set.range vec) := by
    intro X _
    -- Decompose `X.1.1 = r0 • 1` and `X.1.2 = r1 • 1 + a2 • gl2E + a3 • gl2E0 + a4 • gl2F0`.
    obtain ⟨r0, hr0⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg X.2.1
      (LinearMap.ext fun v => Subsingleton.elim _ _)
    set a2 := 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 0)) 0
    set a3 := -(𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 0)) 1)
    set a4 := -(𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 2)) 1)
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
    let rem := X.1.2 - (a2 • GGPData.gl2E + a3 • InducedOrbitCheck.gl2E0 + a4 • gl2F0)
    have hrem_mem : rem ∈ gspin (𝔾).QV :=
      sub_mem X.2.2 (add_mem (add_mem ((gspin _).smul_mem _ (ι_mul_ι_mem_gspin _ _ _))
        ((gspin _).smul_mem _ InducedOrbitCheck.gl2E0_mem_gspin))
        ((gspin _).smul_mem _ gl2F0_mem_gspin))
    have hrem_ad : adV (𝔾).QV rem = 0 := by
      refine 𝐟.ext fun j => 𝐟.ext_elem fun i => ?_
      simp only [rem, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, sub_apply, add_apply,
        smul_apply]
      fin_cases j <;> fin_cases i <;>
        simp [gl2E_adV_f0, gl2E_adV_f1, gl2E_adV_f2,
          InducedOrbitCheck.gl2E0_adV_f0, InducedOrbitCheck.gl2E0_adV_f1,
          InducedOrbitCheck.gl2E0_adV_f2, gl2F0_adV_f0, gl2F0_adV_f1, gl2F0_adV_f2,
          h02, h20, h11, h22, h12, h10, a2, a3, a4, mul_comm]
    obtain ⟨r1, hr1⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV hrem_mem hrem_ad
    have hXeq : X = r0 • vec 0 + r1 • vec 1 + a2 • vec 2 + a3 • vec 3 + a4 • vec 4 := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · simp [vec, v0, v1, v2, v3, v4, hr0, Algebra.algebraMap_eq_smul_one]
      · have h2 : X.1.2 = algebraMap F _ r1 + (a2 • GGPData.gl2E + a3 • InducedOrbitCheck.gl2E0 +
            a4 • gl2F0) := eq_add_of_sub_eq hr1
        simp [vec, v0, v1, v2, v3, v4, h2, Algebra.algebraMap_eq_smul_one, add_assoc]
    rw [hXeq]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let B : Basis (Fin 5) F ↥(𝔾).lie.toSubmodule := Basis.mk hli hsp
  have hB : ∀ i, B i = vec i := fun i => Basis.mk_apply hli hsp i
  -- Compute `(1 - Ad m)` on `B`: diagonal with entries `![0, 0, 0, 1 - c⁻¹, 1 - c]`.
  have hstab : ∀ X ∈ (𝔾).lie.toSubmodule, conjAd F (m : (𝔾).ambientˣ) X ∈ (𝔾).lie.toSubmodule :=
    fun _ hX => (𝔾).conj_mem_lie_of_mem m.1 ((𝕄).Mamb_le m.2) _ hX
  let T : Module.End F ↥(𝔾).lie.toSubmodule :=
    1 - (conjAd F (m : (𝔾).ambientˣ)).toLinearEquiv.toLinearMap.restrict hstab
  have hconjV : ∀ Y : CliffordAlgebra (𝔾).QV,
      (conjAd F (m : (𝔾).ambientˣ) (0, Y)).2 =
        ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * Y *
          (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
            CliffordAlgebra (𝔾).QV) := fun Y => by
    set tv : CliffordAlgebra (𝔾).QV :=
      ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
    set tvi : CliffordAlgebra (𝔾).QV :=
      (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
        CliffordAlgebra (𝔾).QV)
    have hms : ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 =
        algebraMap F (CliffordAlgebra (𝔾).QV) (s : F) * tv := by
      rw [hm]; rfl
    have hmsi : (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 =
        tvi * algebraMap F (CliffordAlgebra (𝔾).QV) ((s⁻¹ : Fˣ) : F) := by
      have hmul : ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 *
          (tvi * algebraMap F (CliffordAlgebra (𝔾).QV) ((s⁻¹ : Fˣ) : F)) = 1 := by
        rw [hms, mul_assoc, ← mul_assoc tv, Units.mul_inv, one_mul, ← map_mul, Units.mul_inv,
          map_one]
      have hinv := congrArg (fun z => (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 * z)
        hmul
      have hmi : (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 *
          ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 = 1 :=
        congrArg Prod.snd (Units.inv_mul (m : (𝔾).ambientˣ))
      simp only [← mul_assoc, hmi, one_mul, mul_one] at hinv
      exact hinv.symm
    change ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 * Y *
        (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 = tv * Y * tvi
    rw [hms, hmsi]
    calc (algebraMap F (CliffordAlgebra (𝔾).QV) (s : F) * tv) * Y *
          (tvi * algebraMap F (CliffordAlgebra (𝔾).QV) ((s⁻¹ : Fˣ) : F))
        = (algebraMap F (CliffordAlgebra (𝔾).QV) (s : F) * (tv * Y * tvi)) *
            algebraMap F (CliffordAlgebra (𝔾).QV) ((s⁻¹ : Fˣ) : F) := by simp only [mul_assoc]
      _ = (tv * Y * tvi) * (algebraMap F (CliffordAlgebra (𝔾).QV) (s : F) *
            algebraMap F (CliffordAlgebra (𝔾).QV) ((s⁻¹ : Fˣ) : F)) := by
          rw [Algebra.commutes (s : F) (tv * Y * tvi), mul_assoc]
      _ = tv * Y * tvi := by rw [← map_mul, Units.mul_inv, map_one]; exact mul_one _
  have hdiag : LinearMap.toMatrix B B T =
      Matrix.diagonal ![(0 : F), 0, 0, 1 - (c : F)⁻¹, 1 - (c : F)] := by
    have hT : ∀ i : Fin 5, T (B i) = (![(0 : F), 0, 0, 1 - (c : F)⁻¹, 1 - (c : F)] i) • B i := by
      intro i
      rw [hB i]
      apply Subtype.ext
      fin_cases i
      · -- `(1, 0)`
        change ((1 : CliffordAlgebra (𝔾).QW), (0 : CliffordAlgebra (𝔾).QV)) -
          conjAd F (m : (𝔾).ambientˣ) (1, 0) = (0 : F) • (1, 0)
        rw [zero_smul, sub_eq_zero]
        refine Prod.ext ?_ (by simp [conjAd])
        change (1 : CliffordAlgebra (𝔾).QW) = ((m : (𝔾).ambientˣ) : (𝔾).ambient).1 * 1 *
          (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).1
        rw [mul_one]
        exact (congrArg Prod.fst (Units.mul_inv (m : (𝔾).ambientˣ))).symm
      · -- `(0, 1)`
        change ((0 : CliffordAlgebra (𝔾).QW), (1 : CliffordAlgebra (𝔾).QV)) -
          conjAd F (m : (𝔾).ambientˣ) (0, 1) = (0 : F) • (0, 1)
        rw [zero_smul, sub_eq_zero]
        refine Prod.ext (by simp [conjAd]) ?_
        change (1 : CliffordAlgebra (𝔾).QV) = ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 * 1 *
          (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2
        simp only [mul_one]
        exact (congrArg Prod.snd (Units.mul_inv (m : (𝔾).ambientˣ))).symm
      · -- `(0, gl2E)`
        change ((0 : CliffordAlgebra (𝔾).QW), GGPData.gl2E) -
          conjAd F (m : (𝔾).ambientˣ) (0, GGPData.gl2E) = (0 : F) • (0, GGPData.gl2E)
        rw [zero_smul, sub_eq_zero]
        refine Prod.ext (by simp [conjAd]) ?_
        rw [hconjV GGPData.gl2E]
        have hcomm : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
            GGPData.gl2E = GGPData.gl2E * ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) :
              CliffordAlgebra (𝔾).QV) := by
          rw [GGPData.gl2Torus_val]; simp [mul_add, add_mul]
        simp only [hcomm, mul_assoc, Units.mul_inv, mul_one]
      · -- `(0, gl2E0)`
        change ((0 : CliffordAlgebra (𝔾).QW), InducedOrbitCheck.gl2E0) -
          conjAd F (m : (𝔾).ambientˣ) (0, InducedOrbitCheck.gl2E0) =
            (1 - (c : F)⁻¹) • (0, InducedOrbitCheck.gl2E0)
        refine Prod.ext (by simp [conjAd]) ?_
        rw [Prod.snd_sub, hconjV InducedOrbitCheck.gl2E0, InducedOrbitCheck.gl2Torus_conj_gl2E0,
          Prod.smul_snd, sub_smul, one_smul]
      · -- `(0, gl2F0)`
        change ((0 : CliffordAlgebra (𝔾).QW), gl2F0) -
          conjAd F (m : (𝔾).ambientˣ) (0, gl2F0) = (1 - (c : F)) • (0, gl2F0)
        refine Prod.ext (by simp [conjAd]) ?_
        rw [Prod.snd_sub, hconjV gl2F0, gl2Torus_conj_gl2F0, Prod.smul_snd, sub_smul, one_smul]
    ext i j
    rw [LinearMap.toMatrix_apply, hT j, map_smul, Basis.repr_self, smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [Ne.symm h]
  rw [weylDisc, dite_eq_left_of_eq_true (eq_true hstab)]
  change absF T.charpoly.trailingCoeff = _
  have hXtc : (Polynomial.X : Polynomial F).trailingCoeff = 1 := by
    simpa using Polynomial.trailingCoeff_X_pow (R := F) (n := 1)
  have htc1 : (Polynomial.X - Polynomial.C (1 - (c : F)⁻¹)).trailingCoeff = -(1 - (c : F)⁻¹) :=
    Polynomial.trailingCoeff_X_sub_C (sub_ne_zero.2 (Ne.symm (by rwa [ne_eq, inv_eq_one])))
  have htc2 : (Polynomial.X - Polynomial.C (1 - (c : F))).trailingCoeff = -(1 - (c : F)) :=
    Polynomial.trailingCoeff_X_sub_C (sub_ne_zero.2 hc.symm)
  rw [← LinearMap.charpoly_toMatrix T B, hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_five]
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
  rw [hrel, finsum_mem_insert _ (by simpa using hne) (Set.finite_singleton _), finsum_mem_singleton]
  have hout : ∀ m : ↥(𝕄).Mamb, Quotient.out (ConjClasses.mk m) = m := fun m => by
    have hq := Quotient.out_eq (ConjClasses.mk m)
    obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hq)
    rw [gl2_Mamb_comm k _, mul_inv_cancel_right] at hk
    exact hk
  rw [hout (gl2TorusM c), hout (gl2TorusConjM c),
    gl2_weylDisc_levi_eq_one, gl2_weylDisc_levi_eq_one, Real.sqrt_one, Complex.ofReal_one,
    one_mul, one_mul]

/-- Every quasi-character on the abelian Levi `gl2Levi.Mamb` is locally constant and has
`germ = value` at every point (proved axiom-free). -/
private theorem gl2_levi_qc_locallyConstant (ψ : NontrivialAddChar F)
    {θM : ↥(𝕄).Mamb → ℂ} (hθ : IsQuasiCharacter (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM)
    (m : ↥(𝕄).Mamb) :
    (∀ O, germ (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM m O = θM m) ∧
      ∀ᶠ m' in 𝓝 m, θM m' = θM m := by
  have hm_ss : IsSS F ((m : (𝔾).ambientˣ) : (𝔾).ambient) := by
    obtain ⟨mG, hmM, hm_eq⟩ := m.2
    obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
    obtain ⟨a, ha⟩ := toy_gspinW_mem_range (K := F) ((𝔾).fst mG)
    have hval : ((m : (𝔾).ambientˣ) : (𝔾).ambient) =
        (algebraMap F _ (a : F),
          algebraMap F _ (s : F) * ((GGPData.gl2Torus e : (CliffordAlgebra (𝔾).QV)ˣ) :
            CliffordAlgebra (𝔾).QV)) := by
      rw [← hm_eq]
      refine Prod.ext ?_ ?_
      · change (((𝔾).fst mG : (CliffordAlgebra (𝔾).QW)ˣ) : CliffordAlgebra (𝔾).QW) = _
        rw [← ha]; rfl
      · change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) = _
        rw [hV]; rfl
    rw [hval]
    refine isSS_prod (isSS_algebraMap (a : F)) ?_
    refine isSS_mul_of_commute (Algebra.commutes (s : F) _) (isSS_algebraMap (s : F)) ?_
    by_cases he : (e : F) = 1
    · have : e = 1 := Units.ext he
      rw [this, GGPData.gl2Torus_val]; simp [isSS_one]
    · simpa [GGPData.gl2_inr_val] using
        isSS_algHom (AlgHom.snd F (CliffordAlgebra (𝔾).QW) (CliffordAlgebra (𝔾).QV))
          (GGPData.gl2_isSS_torus he)
  have hL_comm : ∀ X ∈ lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient),
      ∀ Y ∈ lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient), X * Y = Y * X :=
    fun X hX Y hY => InducedOrbitCheck.gl2_levi_lie_comm
      (mem_lieCentralizer.1 hX).1 (mem_lieCentralizer.1 hY).1
  have hnil0 : ∀ X ∈ lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient),
      IsNilpotent X → X = 0 := fun X hX hn =>
    InducedOrbitCheck.gl2_levi_part_eq_zero_of_isNilpotent_add
      (mem_lieCentralizer.1 hX).1 (zero_mem _) (by simpa using hn)
  have hreg_all : ∀ X : ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)),
      IsRegularSS (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) (X : (𝔾).ambient) := by
    intro X
    have hX_ss : IsSS F (X : (𝔾).ambient) := by
      have hXlie := (mem_lieCentralizer.1 X.2).1
      have hW_scal : ∃ r : F, X.1.1 = algebraMap F _ r :=
        eq_algebraMap_of_adV_eq_zero (𝔾).nondeg hXlie.1.1 (LinearMap.ext fun v => Subsingleton.elim _ _)
      have hV_lin : ∃ r b : F, X.1.2 = algebraMap F _ r + b • GGPData.gl2E := by
        set b := 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 0)) 0
        have hvals := InducedOrbitCheck.gl2_flagLeviLie_diag_vals hXlie.2
        have had : adV (𝔾).QV (X.1.2 - b • GGPData.gl2E) = 0 := by
          refine 𝐟.ext fun j => ?_
          rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
            sub_eq_zero, InducedOrbitCheck.gl2_flagLeviLie_diag hXlie.2 j]
          fin_cases j
          · simp [gl2E_adV_f0, b]
          · simp [gl2E_adV_f1, hvals.1]
          · simp [gl2E_adV_f2, show 𝐟.repr (adV (𝔾).QV X.1.2 (𝐟 2)) 2 = -b from by
              dsimp [b]; rw [hvals.2, neg_neg], neg_smul]
        obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV
          (sub_mem hXlie.2.1 ((gspin _).smul_mem _ (ι_mul_ι_mem_gspin _ _ _))) had
        exact ⟨r, b, eq_add_of_sub_eq hr⟩
      obtain ⟨rW, hrW⟩ := hW_scal
      obtain ⟨rV, bV, hrV⟩ := hV_lin
      refine isSS_prod (hrW ▸ isSS_algebraMap rW) ?_
      rw [hrV]
      refine isSS_add_of_commute (Algebra.commutes rV _) (isSS_algebraMap rV) ?_
      by_cases hb : bV = 0
      · rw [hb, zero_smul]; exact isSS_zero F
      · have hcop : IsCoprime (Polynomial.X : Polynomial F) (Polynomial.X - Polynomial.C bV) :=
          ⟨Polynomial.C bV⁻¹, -Polynomial.C bV⁻¹, by
            simp [mul_sub, ← map_mul, inv_mul_cancel₀ hb]⟩
        refine isSS_of_aeval_eq_zero (p := Polynomial.X * (Polynomial.X - Polynomial.C bV))
          (Polynomial.separable_X.mul Polynomial.separable_X_sub_C hcop).squarefree ?_
        simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_sub,
          smul_mul_assoc, mul_smul_comm, GGPData.gl2E_mul_self, smul_smul,
          Algebra.algebraMap_eq_smul_one, mul_one, sub_self]
    exact ⟨hX_ss, isLieAbelian_iff_forall_commute.2 fun a ha b hb =>
      hL_comm a (mem_lieCentralizer.1 ha).1 b (mem_lieCentralizer.1 hb).1⟩
  have hsub : Subsingleton (NilOrbit (grpCentralizer (𝕄).Mamb (m : (𝔾).ambientˣ))
      (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))) := ⟨fun a b => by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    have ha0 : a.1 = 0 := hnil0 a.1 a.2.1 a.2.2
    have hb0 : b.1 = 0 := hnil0 b.1 b.2.1 b.2.2
    exact Quotient.sound ⟨1, Subgroup.one_mem _, by simp [ha0, hb0]⟩⟩
  have hreg_O : ∀ O : NilOrbit (grpCentralizer (𝕄).Mamb (m : (𝔾).ambientˣ))
      (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)), O ∈ NilReg _ _ := fun O => by
    rw [Subsingleton.elim O (zeroOrbit _ _)]
    refine (mk_mem_nilReg_iff (fun g hg X hX =>
      conj_mem_lieCentralizer (fun k hk _ hY => (𝕄).conj_mem_lie hk hY) hg hX)
      ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
    have hcent : ∀ X ∈ lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient),
        lieCentralizer (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) X =
          lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient) := fun X hX =>
      le_antisymm inf_le_left fun Z hZ => mem_lieCentralizer.2 ⟨hZ, hL_comm X hX Z hZ⟩
    have : Nonempty ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) := ⟨⟨0, zero_mem _⟩⟩
    unfold lieRank
    have hfun : (fun X : ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) =>
        finrank F ↥(lieCentralizer (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))
          (X : (𝔾).ambient))) =
        fun _ => finrank F ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) :=
      funext fun X => congrArg (fun L : LieSubalgebra F (𝔾).ambient => finrank F ↥L)
        (hcent X.1 X.2)
    rw [hfun, ciInf_const, hcent 0 (zero_mem _)]
  have hsd : ∃ μ, IsSelfDual μ (restrictForm
      (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) (𝔾).bilin) ψ :=
    ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _
      ((𝕄).restrictForm_lieCentralizer_nondegenerate m hm_ss) ψ⟩
  have hcoeff : ∀ c, HasGermExpansion (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM m c →
      ∀ O, c O = θM m := fun c ⟨_, ω, hω, hexp⟩ O => by
    have h0 := hexp 0 (mem_of_mem_nhds hω) (zero_mem _) (hreg_all 0) m (by simp [expA_zero_eq_one])
    rw [finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd hreg_all (zero_mem _), mul_one,
      ← Subsingleton.elim O (zeroOrbit _ _)] at h0
    exact h0.symm
  refine ⟨fun O => ?_, ?_⟩
  · have hE := hθ.2 m hm_ss
    unfold germ
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hreg_O O)), dite_eq_left_of_eq_true (eq_true hE)]
    exact hcoeff _ hE.choose_spec O
  · obtain ⟨c, hcfin, ω, hω, hexp⟩ := hθ.2 m hm_ss
    have hc0 : c (zeroOrbit _ _) = θM m := hcoeff c ⟨hcfin, ω, hω, hexp⟩ _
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
    -- Since `m ∈ L.Mamb` commutes with `L.lie`, `log (u y) ∈ 𝔪_m`.
    have hYc : log (u y) ∈ lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient) := by
      refine mem_lieCentralizer.2 ⟨hYlie, ?_⟩
      obtain ⟨mG, hmM, hm_eq⟩ := m.2
      refine Prod.ext (toyData_cliffW_comm (K := F) _ _).eq ?_
      rw [← hm_eq]
      change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * (log (u y)).2 =
        (log (u y)).2 * (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
      rw [commute_iff_adV (𝔾).nondeg_QV _ hYlie.2.1]
      exact (GGPData.gl2_diag_commute
        (fun i => ⟨_, InducedOrbitCheck.gl2_flagLeviLie_diag hYlie.2 i⟩)
        (fun i => ⟨_, GGPData.gl2_levi_apply hmM.2 i⟩)).symm
    have hyx : ((y : (𝔾).ambientˣ) : (𝔾).ambient) =
        ((m : (𝔾).ambientˣ) : (𝔾).ambient) * expA F (log (u y)) := by
      rw [hy1]; simp [u]
    have h := hexp _ hy2 hYc (hreg_all ⟨_, hYc⟩) y hyx
    rw [h, finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd hreg_all hYc, mul_one, hc0]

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
  have hsub : ∀ p₁ p₂ : ↥(𝕄).Mamb, ConjClasses.mk p₁ = ConjClasses.mk p₂ → p₁ = p₂ :=
    fun p₁ p₂ hp => by
      obtain ⟨k', hk'⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hp)
      rwa [gl2_Mamb_comm k' _, mul_inv_cancel_right] at hk'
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
          have := hsub _ _ h1; rw [hyM_split, ← this, mul_inv_cancel_left])
      · right; exact congrArg ConjClasses.mk (by
          have := hsub _ _ h2; rw [hconj_z, ← this, mul_inv_cancel_left])
    · rintro (rfl | rfl)
      · exact ⟨yM, rfl, 1, (𝔾).G.one_mem, by simp⟩
      · exact ⟨conjW yM, rfl, ((gl2Weyl (F := F) : ↥(𝔾).G) : (𝔾).ambientˣ), gl2Weyl.2,
          (hconjW yM).symm⟩
  · have h := hsub _ _ heq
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
  -- Step 1: On `gl2Data` at `x`, `𝔤_x = 𝔪`, abelian, with sole nilpotent orbit `zeroOrbit`.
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
  have hsub_x : Subsingleton (NilOrbit (grpCentralizer (𝔾).G (x : (𝔾).ambientˣ))
      (lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient))) := ⟨fun a b => by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    have ha0 : a.1 = 0 := eq_zero_of_isSS_of_isNilpotent (hreg_x ⟨a.1, a.2.1⟩).1 a.2.2
    have hb0 : b.1 = 0 := eq_zero_of_isSS_of_isNilpotent (hreg_x ⟨b.1, b.2.1⟩).1 b.2.2
    exact Quotient.sound ⟨1, Subgroup.one_mem _, by simp [ha0, hb0]⟩⟩
  have hsd_x : ∃ μ, IsSelfDual μ (restrictForm
      (lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)) (𝔾).bilin) ψ :=
    ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _
      (restrictForm_lieCentralizer_nondegenerate 𝔾 x hxss) ψ⟩
  -- Step 2: `indFun L θM` is constant on `x * e^X` for small `X ∈ 𝔤_x = 𝔪`.
  have hθ1_lc := (gl2_levi_qc_locallyConstant ψ hθ (gl2TorusM c)).2
  have hθ2_lc := (gl2_levi_qc_locallyConstant ψ hθ (gl2TorusConjM c)).2
  -- Continuous eigenvalue map `e₀ : M → F` on `gl2Levi.Mamb` with `e₀ (gl2TorusM c) = c`.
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
  -- Conjugation by `gl2Weyl` maps `gl2TorusM c ↦ gl2TorusConjM c` continuously on `M`.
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
  have hM_nbhd : {m : ↥(𝕄).Mamb | θM m = θM (gl2TorusM c) ∧
      θM (conjW m) = θM (gl2TorusConjM c) ∧ eig0 m ≠ 0 ∧ eig0 m ≠ 1 ∧
      absF ((1 - (eig0 m)⁻¹) * (1 - eig0 m)) = absF ((1 - (c : F)⁻¹) * (1 - (c : F)))} ∈
      𝓝 (gl2TorusM c) :=
    Filter.inter_mem hθ1_lc (Filter.inter_mem hθ2_pull (Filter.inter_mem
      (heig0_ne.mono fun _ h => h.1) (Filter.inter_mem (heig0_ne.mono fun _ h => h.2) hdisc_lc)))
  have hω_M := eventually_mul_expA_mem F (G := (𝕄).Mamb) (x := gl2TorusM c) hM_nbhd
  have hexp_ind : HasGermExpansion (𝔾).G (𝔾).lie (𝔾).bilin ψ ((𝔾).indFun 𝕄 θM) x
      (fun _ => (𝔾).indFun 𝕄 θM x) := by
    refine ⟨Set.toFinite _, _ ∩ _, Filter.inter_mem hω_M (𝕄).eventually_expA_mem_Mamb,
      fun X hX hXc hXr y hy => ?_⟩
    obtain ⟨mExp, hmExp⟩ := hX.2 (hlie_le hXc)
    let yM : ↥(𝕄).Mamb := gl2TorusM c * mExp
    have hyM_val : (yM : (𝔾).ambientˣ) = (y : (𝔾).ambientˣ) := by
      refine Units.ext ?_
      change ((x : (𝔾).ambientˣ) : (𝔾).ambient) * ((mExp : (𝔾).ambientˣ) : (𝔾).ambient) =
        ((y : (𝔾).ambientˣ) : (𝔾).ambient)
      rw [hmExp, hy]
    have ⟨hθ1, hθ2, he0, he1, hdisc⟩ := hX.1 yM (by rw [hyM_val, hy]; rfl)
    -- Compute `indFun 𝕄 θM y` using `yM = (a, s * gl2Torus e)` where `e = eig0 yM ≠ 1`.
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
    -- `y = z * inr (gl2Torus e)` with `z = (scalarGSpin a, scalarGSpin s)` central in `G(F)`.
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
      change ((yM : (𝔾).ambientˣ) : (𝔾).ambient) =
        (((zM * gl2TorusM e : ↥(𝕄).Mamb) : (𝔾).ambientˣ) : (𝔾).ambient)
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
    -- Evaluate `indFun 𝕄 θM y` and match `indFun 𝕄 θM x`.
    have hout : ∀ m : ↥(𝕄).Mamb, Quotient.out (ConjClasses.mk m) = m := fun m => by
      have hq := Quotient.out_eq (ConjClasses.mk m)
      obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hq)
      rw [gl2_Mamb_comm k _, mul_inv_cancel_right] at hk
      exact hk
    have hDy : weylDisc (𝔾).lie (y : (𝔾).ambientˣ) = weylDisc (𝔾).lie (x : (𝔾).ambientˣ) := by
      rw [← hyM_val, gl2_weylDisc_G_torus he_ne1 hm_pair, he_eq, hdisc]
      have hx_pair : (gl2TorusM c : (𝔾).ambientˣ) =
          ((𝔾).pair (scalarGSpin (𝔾).QW 1, scalarGSpin (𝔾).QV 1 * GGPData.gl2Torus c) :
            (𝔾).ambientˣ) := by simp [gl2TorusM, GGPData.inr]
      exact (gl2_weylDisc_G_torus hc hx_pair).symm
    have hind_y : (𝔾).indFun 𝕄 θM y = (𝔾).indFun 𝕄 θM x := by
      unfold GGPData.indFun
      rw [hrel_y.1, finsum_mem_insert _ (by simpa using hrel_y.2) (Set.finite_singleton _),
        finsum_mem_singleton, hout yM, hout (conjW yM), gl2_weylDisc_levi_eq_one,
        gl2_weylDisc_levi_eq_one, Real.sqrt_one, Complex.ofReal_one, one_mul, one_mul, hθ1, hθ2,
        hDy]
      exact (gl2_indFun_torus θM hc).symm
    rw [hind_y, finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd_x hreg_x hXc, mul_one]
  exact hexp_ind

open Classical in
/-- **(V) Axiom 2 on the proper torus Levi `gl2Data` / `gl2Levi` at split regular
`x = inr (gl2Torus c)` (`c ≠ 1`)**, proved **without `waldspurger2010_lemme_2_3`**: `X^M(x)` has
two distinct classes `{[t₁], [t₂]}`, `indFun L θM` has an explicit local expansion at `x`, and its
regular germ equals both `indFun L θM x` and the right-hand side of `waldspurger2010_lemme_2_3`. -/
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
  have hxreg : x ∈ regularSet (𝔾).G (𝔾).lie := GGPData.gl2_torus_mem_regularSet hc
  have hreg_x : ∀ X : ↥(lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)),
      IsRegularSS (lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient)) (X : (𝔾).ambient) :=
    fun X => (𝔾).isRegularSS_lieCentralizer_of_mem_regularSet hxreg X.2
  have hsub_x : Subsingleton (NilOrbit (grpCentralizer (𝔾).G (x : (𝔾).ambientˣ))
      (lieCentralizer (𝔾).lie ((x : (𝔾).ambientˣ) : (𝔾).ambient))) := ⟨fun a b => by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    have ha0 : a.1 = 0 := eq_zero_of_isSS_of_isNilpotent (hreg_x ⟨a.1, a.2.1⟩).1 a.2.2
    have hb0 : b.1 = 0 := eq_zero_of_isSS_of_isNilpotent (hreg_x ⟨b.1, b.2.1⟩).1 b.2.2
    exact Quotient.sound ⟨1, Subgroup.one_mem _, by simp [ha0, hb0]⟩⟩
  refine ⟨fun _ => (𝔾).indFun 𝕄 θM x, gl2_hasGermExpansion_indFun_torus ψ θM hθ hc,
    fun O hO => ⟨rfl, ?_⟩⟩
  -- Step 3: Evaluate the RHS of `waldspurger2010_lemme_2_3` and match `indFun 𝕄 θM x`.
  have ⟨hrel, hne⟩ := gl2_relConjClasses_torus hc
  rw [gl2_indFun_torus θM hc, hrel,
    finsum_mem_insert _ (by simpa using hne) (Set.finite_singleton _), finsum_mem_singleton]
  congr 1
  -- For any `m ∈ M` that is `G`-conjugate to `x`, `r [m] = m`, `D^M(m) = 1`, `𝔲_m = {0}`,
  -- `Nil(𝔪_m) = {0}`, `IsInducedFrom {0} {0} {0}`, and `germ_M θM m 0 = θM m`.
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
    have hrm : r (ConjClasses.mk m) = m := by
      obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (hr _ hm))
      rwa [gl2_Mamb_comm k _, mul_inv_cancel_right] at hk
    rw [hrm, gl2_weylDisc_levi_eq_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
    obtain ⟨hgG, hgx⟩ := hg _ hm
    -- `Nil(𝔤_x)` has only `zeroOrbit` with underlying set `{0}`, so `conjAd g '' {0} = {0}`.
    have hO_set : Subtype.val '' nilOrbitSet O = {0} := by
      ext Z; constructor
      · rintro ⟨W, ⟨hWn, -⟩, rfl⟩
        exact eq_zero_of_isSS_of_isNilpotent (hreg_x W).1 hWn
      · rintro rfl
        rw [Subsingleton.elim O (zeroOrbit _ _)]
        exact ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
    have hconj_O : conjAd F (g (ConjClasses.mk m)) '' (Subtype.val '' nilOrbitSet O) = {0} := by
      rw [hO_set, Set.image_singleton, map_zero]
    -- `Nil(𝔪_m)` has only `zeroOrbit`, with underlying set `{0}`, and it is regular.
    have hnil_m : ∀ Z ∈ lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient),
        IsNilpotent Z → Z = 0 := fun Z hZ hn =>
      InducedOrbitCheck.gl2_levi_part_eq_zero_of_isNilpotent_add
        (mem_lieCentralizer.1 hZ).1 (zero_mem _) (by simpa using hn)
    let O₀ := zeroOrbit (F := F) (grpCentralizer (𝕄).Mamb (m : (𝔾).ambientˣ))
      (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))
    have hsub_m : Subsingleton (NilOrbit (grpCentralizer (𝕄).Mamb (m : (𝔾).ambientˣ))
        (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))) := ⟨fun a b => by
      induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
      exact Quotient.sound ⟨1, Subgroup.one_mem _, by
        simp [hnil_m a.1 a.2.1 a.2.2, hnil_m b.1 b.2.1 b.2.2]⟩⟩
    have hO₀_reg : O₀ ∈ NilReg _ _ := by
      refine (mk_mem_nilReg_iff (fun k hk X hX =>
        conj_mem_lieCentralizer (fun j hj _ hY => (𝕄).conj_mem_lie hj hY) hk hX)
        ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
      have hcent : ∀ X ∈ lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient),
          lieCentralizer (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) X =
            lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient) := fun X hX =>
        le_antisymm inf_le_left fun Z hZ => mem_lieCentralizer.2
          ⟨hZ, InducedOrbitCheck.gl2_levi_lie_comm
            (mem_lieCentralizer.1 hX).1 (mem_lieCentralizer.1 hZ).1⟩
      have : Nonempty ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) :=
        ⟨⟨0, zero_mem _⟩⟩
      unfold lieRank
      have hfun : (fun X : ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) =>
          finrank F ↥(lieCentralizer (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))
            (X : (𝔾).ambient))) =
          fun _ => finrank F ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) :=
        funext fun X => congrArg (fun L : LieSubalgebra F (𝔾).ambient => finrank F ↥L)
          (hcent X.1 X.2)
      rw [hfun, ciInf_const, hcent 0 (zero_mem _)]
    have hO₀_set : Subtype.val '' nilOrbitSet O₀ = {0} := by
      ext Z; constructor
      · rintro ⟨W, ⟨hWn, -⟩, rfl⟩; exact hnil_m W.1 W.2 hWn
      · rintro rfl; exact ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
    -- `𝔲_m = {0}`: `m` is `t₁` or `t₂`, both have non-1 torus eigenvalue `c` or `c⁻¹` on `gl2E0`.
    have hUm0 : (lieCentralizer ((𝔾).unipLie (𝕄).FW (𝕄).FV) ((m : (𝔾).ambientˣ) : (𝔾).ambient) :
        Set (𝔾).ambient) = {0} := by
      have hm_cases : m = gl2TorusM c ∨ m = gl2TorusConjM c := by
        rw [hrel] at hm
        have hsub : ∀ p₁ p₂ : ↥(𝕄).Mamb, ConjClasses.mk p₁ = ConjClasses.mk p₂ → p₁ = p₂ :=
          fun p₁ p₂ hp => by
            obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hp)
            rwa [gl2_Mamb_comm k _, mul_inv_cancel_right] at hk
        rcases hm with h1 | h2
        · exact Or.inl (hsub _ _ h1)
        · exact Or.inr (hsub _ _ h2)
      ext N
      simp only [SetLike.mem_coe, mem_lieCentralizer, Set.mem_singleton_iff]
      refine ⟨fun ⟨hNu, hNc⟩ => ?_, fun h => h ▸ ⟨zero_mem _, by simp⟩⟩
      have hN1 : N.1 = 0 := by
        have h0 : flagUnipLie (𝔾).QW (𝕄).FW = ⊥ := flagUnipLie_of_len_eq_zero (𝔾).nondeg rfl
        exact (LieSubalgebra.mem_bot (R := F) N.1).1 (h0 ▸ hNu.1)
      obtain ⟨a, ha⟩ := InducedOrbitCheck.mem_gl2_flagUnipLie_iff.1 hNu.2
      have hcomm2 : ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 * N.2 *
          (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 = N.2 := by
        have h2 := congrArg Prod.snd hNc
        have h1 : ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 *
            (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 = 1 :=
          congrArg Prod.snd (show ((m : (𝔾).ambientˣ) : (𝔾).ambient) *
            (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) = 1 from by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
        calc ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 * N.2 *
              (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2
            = (N.2 * ((m : (𝔾).ambientˣ) : (𝔾).ambient).2) *
                (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 :=
              congrArg (· * _) h2
          _ = N.2 * (((m : (𝔾).ambientˣ) : (𝔾).ambient).2 *
                (((m : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2) := mul_assoc _ _ _
          _ = N.2 := (congrArg (N.2 * ·) h1).trans (mul_one N.2)
      have ha0 : a = 0 := by
        rcases hm_cases with rfl | rfl
        · rw [ha, mul_smul_comm, smul_mul_assoc] at hcomm2
          change a • (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
            InducedOrbitCheck.gl2E0 * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
              (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) = a • InducedOrbitCheck.gl2E0
            at hcomm2
          rw [InducedOrbitCheck.gl2Torus_conj_gl2E0, smul_smul] at hcomm2
          have hsub0 : (a * (c : F)⁻¹ - a) • InducedOrbitCheck.gl2E0 (F := F) = 0 := by
            rw [sub_smul, hcomm2, sub_self]
          have hcoef := (smul_eq_zero.1 hsub0).resolve_right InducedOrbitCheck.gl2E0_ne_zero
          by_contra ha0
          have : (c : F)⁻¹ = 1 := mul_left_cancel₀ ha0 (by linear_combination hcoef)
          exact hc (inv_eq_one.1 this)
        · -- `gl2TorusConjM c` has V-part `scalarGSpin c * gl2Torus c⁻¹`, conjugating `gl2E0` by `c`.
          have hmV : ((gl2TorusConjM c : (𝔾).ambientˣ) : (𝔾).ambient).2 * N.2 *
              (((gl2TorusConjM c : (𝔾).ambientˣ)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient).2 =
              ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * N.2 *
              (((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
                (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) := by
            change (algebraMap F (CliffordAlgebra (𝔾).QV) (c : F) *
                ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) * N.2 *
                ((((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
                  (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
                  algebraMap F (CliffordAlgebra (𝔾).QV) ((c⁻¹ : Fˣ) : F)) = _
            set t := ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
            set ti := (((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
              (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
            calc (algebraMap F (CliffordAlgebra (𝔾).QV) (c : F) * t) * N.2 *
                  (ti * algebraMap F (CliffordAlgebra (𝔾).QV) ((c⁻¹ : Fˣ) : F))
                = algebraMap F (CliffordAlgebra (𝔾).QV) (c : F) *
                    ((t * N.2 * ti) * algebraMap F (CliffordAlgebra (𝔾).QV) ((c⁻¹ : Fˣ) : F)) := by
                  simp only [mul_assoc]
              _ = algebraMap F (CliffordAlgebra (𝔾).QV) (c : F) *
                    (algebraMap F (CliffordAlgebra (𝔾).QV) ((c⁻¹ : Fˣ) : F) * (t * N.2 * ti)) := by
                  rw [← Algebra.commutes ((c⁻¹ : Fˣ) : F) (t * N.2 * ti)]
              _ = (algebraMap F (CliffordAlgebra (𝔾).QV) (c : F) *
                    algebraMap F (CliffordAlgebra (𝔾).QV) ((c⁻¹ : Fˣ) : F)) * (t * N.2 * ti) := by
                  rw [← mul_assoc]
              _ = t * N.2 * ti := by
                  rw [← map_mul, show (c : F) * ((c⁻¹ : Fˣ) : F) = 1 from by
                    rw [← Units.val_mul, mul_inv_cancel, Units.val_one], map_one, one_mul]
          rw [hmV, ha, mul_smul_comm, smul_mul_assoc,
            InducedOrbitCheck.gl2Torus_conj_gl2E0, smul_smul] at hcomm2
          simp only [Units.val_inv_eq_inv_val, inv_inv] at hcomm2
          have hsub0 : (a * (c : F) - a) • InducedOrbitCheck.gl2E0 (F := F) = 0 := by
            rw [sub_smul, hcomm2, sub_self]
          have hcoef := (smul_eq_zero.1 hsub0).resolve_right InducedOrbitCheck.gl2E0_ne_zero
          by_contra ha0
          exact hc (mul_left_cancel₀ ha0 (by linear_combination hcoef))
      exact Prod.ext hN1 (by rw [ha, ha0, zero_smul]; rfl)
    have hsum_O : (∑ᶠ O' ∈ NilReg (grpCentralizer (𝕄).Mamb (m : (𝔾).ambientˣ))
        (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)),
        if IsInducedFrom
            (lieCentralizer ((𝔾).unipLie (𝕄).FW (𝕄).FV) ((m : (𝔾).ambientˣ) : (𝔾).ambient) :
              Set (𝔾).ambient)
            (conjAd F (g (ConjClasses.mk m)) '' (Subtype.val '' nilOrbitSet O))
            (Subtype.val '' nilOrbitSet O')
        then germ (𝕄).Mamb (𝕄).lie (𝔾).bilin ψ θM m O' else 0) = θM m := by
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
      rw [hUm0, hconj_O, hO₀_set,
        ite_eq_left_of_eq_true _ _ (eq_true (isInducedFrom_zero_self (Set.singleton_nonempty 0))),
        (gl2_levi_qc_locallyConstant ψ hθ m).1 O₀]
    exact hsum_O
  rw [hterm (gl2TorusM c) (by rw [hrel]; exact Set.mem_insert _ _),
    hterm (gl2TorusConjM c) (by rw [hrel]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))]

/-- A continuous unitary character `χ : G →* Circle` as a 1-dimensional `UnitaryRep G`. -/
def charRep {G : Type} [Group G] [TopologicalSpace G] (χ : G →* Circle) (hχ : Continuous χ) :
    UnitaryRep G :=
  .ofMonoidHom ℂ
    { toFun := fun g => (χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp
      map_mul' := fun g₁ g₂ => by ext; simp [mul_comm] }
    (fun g => by
      have hstar : star ((χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
          (star (χ g : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
        ext
        refine ext_inner_left ℂ fun w => ?_
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        simp
      refine Unitary.mem_iff.2 ⟨?_, ?_⟩
      · change star ((χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ) *
            ((χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ) = 1
        rw [hstar]
        ext
        change (star (χ g : ℂ)) * ((χ g : ℂ) * (1 : ℂ)) = 1
        rw [mul_one, show star (χ g : ℂ) * (χ g : ℂ) = 1 from by
          simpa [Complex.star_def, Circle.norm_coe] using Complex.conj_mul' (χ g : ℂ)]
      · change ((χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ) *
            star ((χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ) = 1
        rw [hstar]
        ext
        change (χ g : ℂ) * ((star (χ g : ℂ)) * (1 : ℂ)) = 1
        rw [mul_one, mul_comm, show star (χ g : ℂ) * (χ g : ℂ) = 1 from by
          simpa [Complex.star_def, Circle.norm_coe] using Complex.conj_mul' (χ g : ℂ)])
    (fun v => (continuous_subtypeVal.comp hχ).smul continuous_const)

theorem charRep_ρ_apply {G : Type} [Group G] [TopologicalSpace G] (χ : G →* Circle)
    (hχ : Continuous χ) (g : G) (v : (charRep χ hχ).H) :
    (charRep χ hχ).ρ g v = ((χ g : ℂ) • v) := rfl

theorem charRep_isIrreducible {G : Type} [Group G] [TopologicalSpace G] (χ : G →* Circle)
    (hχ : Continuous χ) : (charRep χ hχ).IsIrreducible := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun W _ _ => ?_⟩
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    rw [eq_top_iff]
    intro x _
    let w' : ℂ := w
    let x' : ℂ := x
    have hw0' : w' ≠ 0 := hw0
    have hx : x = (x' * w'⁻¹) • w := by
      change x' = (x' * w'⁻¹) * w'
      rw [inv_mul_cancel_right₀ hw0']
    rw [hx]
    exact W.smul_mem _ hw

/-- The character of `charRep χ` is `g ↦ (χ g : ℂ)` (axiom-free). -/
theorem isCharacterOf_charRep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [TotallyDisconnectedSpace G] (χ : G →* Circle) (hχ : Continuous χ) :
    IsCharacterOf (charRep χ hχ) (fun g => (χ g : ℂ)) := by
  refine ⟨(continuous_subtypeVal.comp hχ).locallyIntegrable, fun f hf => ?_⟩
  obtain ⟨K, hKo, hKc, hKb⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
  have : FiniteDimensional ℂ (charRep χ hχ).H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  -- `K` may not act trivially on `χ`; shrink `K` to `K ⊓ ker χ` using continuity of `χ`.
  have hker_open : IsOpen ((χ.ker : Subgroup G) : Set G) := by
    have hnb : {z : Circle | ‖(z : ℂ) - 1‖ < 1} ∈ 𝓝 (1 : Circle) :=
      (isOpen_lt ((continuous_subtypeVal.sub continuous_const).norm) continuous_const).mem_nhds
        (by show ‖((1 : Circle) : ℂ) - 1‖ < 1; simp)
    obtain ⟨U, hUo, -, hUsub⟩ := exists_compactOpenSubgroup_subset (χ ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ < 1})
      (hχ.continuousAt.preimage_mem_nhds (by simpa using hnb))
    have hUle : U ≤ χ.ker := fun u hu => by
      by_contra hne
      have harg : ∀ n : ℕ, ‖((χ (u ^ n) : ℂ)) - 1‖ < 1 := fun n => hUsub (U.pow_mem hu n)
      have h1 : (χ u : ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
      set θ := Complex.arg (χ u : ℂ)
      have hθ0 : θ ≠ 0 := fun h => h1 (by
        have hnorm : ‖(χ u : ℂ)‖ = 1 := Circle.norm_coe _
        have hre : 0 ≤ (χ u : ℂ).re := (Complex.arg_eq_zero_iff.1 h).1
        have him : (χ u : ℂ).im = 0 := (Complex.arg_eq_zero_iff.1 h).2
        have hval : (χ u : ℂ) = ((χ u : ℂ).re : ℂ) := Complex.ext rfl (by simp [him])
        rw [hval, Complex.norm_of_nonneg hre] at hnorm
        rw [hval, hnorm, Complex.ofReal_one])
      have hθ_abs_pos : 0 < |θ| := abs_pos.2 hθ0
      have hθ_le : |θ| ≤ Real.pi := abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      let n : ℕ := Nat.floor (Real.pi / |θ|)
      have hn_pos : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one, one_le_div hθ_abs_pos]; exact hθ_le)
      have hn_le : (n : ℝ) * |θ| ≤ Real.pi :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg Real.pi_pos.le hθ_abs_pos.le))
          hθ_abs_pos.le).trans (by rw [div_mul_cancel₀ _ hθ_abs_pos.ne'])
      have hn_gt : Real.pi / 2 < (n : ℝ) * |θ| := by
        by_cases hhalf : |θ| ≤ Real.pi / 2
        · have hlt := Nat.lt_floor_add_one (Real.pi / |θ|)
          have h1' : Real.pi < ((n : ℝ) + 1) * |θ| := by
            have := mul_lt_mul_of_pos_right hlt hθ_abs_pos
            rwa [div_mul_cancel₀ _ hθ_abs_pos.ne'] at this
          linarith
        · push Not at hhalf
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          nlinarith
      have hcos_neg : Real.cos ((n : ℝ) * θ) < 0 := by
        have habs : Real.cos ((n : ℝ) * θ) = Real.cos ((n : ℝ) * |θ|) := by
          rcases le_or_gt 0 θ with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, mul_neg, Real.cos_neg]
        rw [habs]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt hn_gt (lt_of_le_of_lt hn_le (by linarith [Real.pi_pos]))
      have hpow : (χ (u ^ n) : ℂ) = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [map_pow, Circle.coe_pow]
        have hu_exp : (χ u : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
          have := Complex.norm_mul_exp_arg_mul_I (χ u : ℂ)
          simpa [Circle.norm_coe, θ] using this.symm
        rw [hu_exp, ← Complex.exp_natCast_mul]
        congr 1; push_cast; ring
      have hnorm_ge : 1 ≤ ‖(χ (u ^ n) : ℂ) - 1‖ := by
        rw [hpow]
        have hre : (Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) - 1).re =
            Real.cos ((n : ℝ) * θ) - 1 := by
          rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
        have habs_re := Complex.abs_re_le_norm
          (Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) - 1)
        rw [hre] at habs_re
        have : 1 < |Real.cos ((n : ℝ) * θ) - 1| := by
          rw [abs_of_neg (by linarith)]; linarith
        linarith
      linarith [harg n]
    exact Subgroup.isOpen_mono hUle hUo
  let K' : Subgroup G := K ⊓ χ.ker
  have hK'o : IsOpen (K' : Set G) := hKo.inter hker_open
  have hK'c : IsCompact (K' : Set G) :=
    hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen K' hK'o) Set.inter_subset_left
  have hK'b : ∀ k ∈ K', ∀ g, f (k * g) = f g ∧ f (g * k) = f g := fun k hk g => hKb k hk.1 g
  have hfix : fixedSpace (charRep χ hχ) K' = ⊤ := eq_top_iff.2 fun v _ k hk => by
    rw [charRep_ρ_apply, show χ k = 1 from hk.2, Circle.coe_one, one_smul]
  have hTD : TraceDatum (charRep χ hχ) f K' :=
    ⟨hK'o, hK'c, hK'b, inferInstance, fun v hv => opOf_mem_fixedSpace _ hf hK'b hv⟩
  rw [traceOf_eq _ _ K' hTD]
  have hop : ∀ v : (charRep χ hχ).H, opOf (charRep χ hχ) f v =
      (∫ g, (χ g : ℂ) * f g ∂(Measure.haar : Measure G)) • v := fun v => by
    rw [opOf_apply _ (opIntegrable_of_mem_testFunctions _ hf)]
    have hfun : (fun g => f g • (charRep χ hχ).ρ g v) =
        fun g => ((χ g : ℂ) * f g) • v := by
      funext g
      rw [charRep_ρ_apply, smul_smul, mul_comm]
    rw [hfun, integral_smul_const]
  have hres : (opOf (charRep χ hχ) f).toLinearMap.restrict hTD.2.2.2.2 =
      (∫ g, (χ g : ℂ) * f g ∂(Measure.haar : Measure G)) • LinearMap.id := by
    ext v
    simp only [LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, Submodule.coe_smul]
    exact hop v
  rw [hres, map_smul, LinearMap.trace_id, hfix, finrank_top]
  have hfr : Module.finrank ℂ (charRep χ hχ).H = 1 := Module.finrank_self ℂ
  simp [hfr]

/-- Every continuous unitary character of a closed commutative subgroup `Gs ≤ Aˣ` is tempered
(twist the Følner approximation of the trivial representation in `L²(Gs)` by `χ⁻¹`). -/
theorem isTempered_charRep_of_isClosed_comm {A : Type} [Ring A] [Algebra F A]
    [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]
    (Gs : Subgroup Aˣ) (hG : IsClosed (Gs : Set Aˣ)) (hcomm : ∀ a b : Gs, a * b = b * a)
    [IsTopologicalGroup Gs] [LocallyCompactSpace Gs] [T2Space Gs]
    (χ : Gs →* Circle) (hχ : Continuous χ) :
    IsTempered (charRep χ hχ) := by
  refine ⟨charRep_isIrreducible χ hχ, ?_⟩
  have htriv : WeaklyContainedIn (trivialRep Gs) (leftRegular Gs) :=
    weaklyContainedIn_leftRegular_of_isClosed_comm F Gs hG hcomm (trivialRep Gs) (trivialRep_ρ_apply _)
  intro v K hK ε hε
  obtain ⟨n, w, hw⟩ := htriv v K hK ε hε
  -- Twist each `w i ∈ L²(Gs)` by `x ↦ (χ x⁻¹ : ℂ)`.
  have hχinv_cont : Continuous (fun x : Gs => ((χ x⁻¹ : Circle) : ℂ)) :=
    continuous_subtypeVal.comp (hχ.comp continuous_inv)
  let toLp : (leftRegular Gs).H → Lp ℂ 2 (Measure.haar : Measure Gs) := id
  have hmem : ∀ f : (leftRegular Gs).H,
      MemLp (fun x : Gs => (χ x⁻¹ : ℂ) * (toLp f : Gs → ℂ) x) 2 Measure.haar := fun f =>
    (Lp.memLp (toLp f)).mono
      (hχinv_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (toLp f)))
      (Filter.Eventually.of_forall fun x => by simp)
  let twist : (leftRegular Gs).H → (leftRegular Gs).H :=
    fun f => MemLp.toLp (fun x => (χ x⁻¹ : ℂ) * (toLp f : Gs → ℂ) x) (hmem f)
  have htwist_inner : ∀ (g : Gs) (f : (leftRegular Gs).H),
      inner ℂ ((leftRegular Gs).ρ g (twist f)) (twist f) =
        ((starRingEnd ℂ) (χ g : ℂ)) * inner ℂ ((leftRegular Gs).ρ g f) f := by
    intro g f
    let fLp : Lp ℂ 2 (Measure.haar : Measure Gs) := toLp f
    let tfLp : Lp ℂ 2 (Measure.haar : Measure Gs) := toLp (twist f)
    change inner ℂ (toLp ((leftRegular Gs).ρ g (twist f))) tfLp =
      ((starRingEnd ℂ) (χ g : ℂ)) * inner ℂ (toLp ((leftRegular Gs).ρ g f)) fLp
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    have hae1 : ∀ᵐ x ∂(Measure.haar : Measure Gs),
        (tfLp : Gs → ℂ) x = (χ x⁻¹ : ℂ) * (fLp : Gs → ℂ) x :=
      MemLp.coeFn_toLp (hmem f)
    have hL1 := Measure.coeFn_leftRegular (Measure.haar : Measure Gs) (𝕜 := ℂ) (E := ℂ) 2 g tfLp
    have hL2 := Measure.coeFn_leftRegular (Measure.haar : Measure Gs) (𝕜 := ℂ) (E := ℂ) 2 g fLp
    have hcomp : ∀ᵐ x ∂(Measure.haar : Measure Gs),
        (tfLp : Gs → ℂ) (g⁻¹ * x) = (χ (g⁻¹ * x)⁻¹ : ℂ) * (fLp : Gs → ℂ) (g⁻¹ * x) :=
      (MeasureTheory.measurePreserving_mul_left (Measure.haar : Measure Gs) g⁻¹).quasiMeasurePreserving.ae
        hae1
    refine integral_congr_ae ?_
    filter_upwards [hae1, hL1, hL2, hcomp] with x hx1 hLx1 hLx2 hxc
    change inner ℂ ((((Measure.haar : Measure Gs).leftRegular ℂ ℂ 2 g tfLp :
        Lp ℂ 2 (Measure.haar : Measure Gs)) : Gs → ℂ) x) ((tfLp : Gs → ℂ) x) =
      (starRingEnd ℂ) (χ g : ℂ) *
        inner ℂ ((((Measure.haar : Measure Gs).leftRegular ℂ ℂ 2 g fLp :
          Lp ℂ 2 (Measure.haar : Measure Gs)) : Gs → ℂ) x) ((fLp : Gs → ℂ) x)
    rw [hLx1, hLx2, hxc, hx1]
    simp only [RCLike.inner_apply, mul_inv_rev, inv_inv, map_mul, Circle.coe_mul, map_inv,
      Circle.coe_inv_eq_conj, Complex.conj_conj, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have h1 : (χ x : ℂ) * (starRingEnd ℂ) (χ x : ℂ) = 1 := by
      rw [mul_comm, Complex.conj_mul', Circle.norm_coe]; norm_num
    calc (starRingEnd ℂ) (χ x : ℂ) * (fLp : Gs → ℂ) x *
          ((χ x : ℂ) * (starRingEnd ℂ) (χ g : ℂ) * (starRingEnd ℂ) ((fLp : Gs → ℂ) (g⁻¹ * x)))
        = (starRingEnd ℂ) (χ g : ℂ) * (((χ x : ℂ) * (starRingEnd ℂ) (χ x : ℂ)) *
            ((fLp : Gs → ℂ) x * (starRingEnd ℂ) ((fLp : Gs → ℂ) (g⁻¹ * x)))) := by ring
      _ = (starRingEnd ℂ) (χ g : ℂ) *
            ((fLp : Gs → ℂ) x * (starRingEnd ℂ) ((fLp : Gs → ℂ) (g⁻¹ * x))) := by
          rw [h1, one_mul]
  refine ⟨n, fun i => twist (w i), fun g hg => ?_⟩
  simp_rw [htwist_inner g, ← Finset.mul_sum]
  have hlhs : inner ℂ ((charRep χ hχ).ρ g v) v =
      (starRingEnd ℂ) (χ g : ℂ) * inner ℂ ((trivialRep Gs).ρ g v) v := by
    change inner ℂ ((χ g : ℂ) • v) v = (starRingEnd ℂ) (χ g : ℂ) * inner ℂ v v
    exact inner_smul_left v v (χ g : ℂ)
  rw [hlhs, ← mul_sub, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
  exact hw g hg

private local instance gl2_whittU_normal :
    (((𝔾).whittU (𝕄).FW (𝕄).FV).subgroupOf ((𝔾).whittB (𝕄).FW (𝕄).FV)).Normal :=
  (𝔾).whittU_normal (𝕄).FW (𝕄).FV

/-- Parabolic induction datum on `gl2Data` / `gl2Levi` from any continuous unitary character `χ`
of the Levi subgroup `M(F)`, transported to the Levi quotient `P/U` via `equivLeviQuot.symm`. -/
def gl2ParIndData (χ : ↥(𝕄).Mamb →* Circle) (hχ : Continuous χ) :
    (𝔾).ParIndData where
  FW := (𝕄).FW
  FV := (𝕄).FV
  K := GGPData.gl2K
  isOpen_K := (𝔾).isOpen_latticeK _ _
  isCompact_K := (𝔾).isCompact_latticeK _ _
  mul_eq := GGPData.gl2_iwasawa (𝕄).FW (𝕄).FV
  σ := (charRep χ hχ).comapCME (𝕄).equivLeviQuot.symm

/-- **(C) Axiom 1 on the torus Levi `gl2Data` / `gl2Levi`**: for every continuous unitary
character `χ` of `M(F)` and every split regular `t = inr (gl2Torus c)` (`c ≠ 1`),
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
  haveI := subgroup_t2Space F (𝔾).ambient (𝕄).Mamb
  haveI := subgroup_locallyCompactSpace_of_isClosed F (𝔾).ambient (𝕄).Mamb (𝕄).isClosed_Mamb
  haveI := subgroup_sigmaCompactSpace_of_isClosed F (𝔾).ambient (𝕄).Mamb (𝕄).isClosed_Mamb
  haveI := subgroup_secondCountableTopology F (𝔾).ambient (𝕄).Mamb
  haveI : T2Space ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) := (𝔾).t2Space_leviQuot (𝕄).FW (𝕄).FV
  haveI : R1Space ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) := T2Space.r1Space
  letI : MeasurableSpace ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) := borel _
  haveI : BorelSpace ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) := ⟨rfl⟩
  letI : (((𝔾).whittU D.FW D.FV).subgroupOf ((𝔾).whittB D.FW D.FV)).Normal :=
    (𝔾).whittU_normal D.FW D.FV
  haveI : T2Space ((𝔾).LeviQuot D.FW D.FV) := (𝔾).t2Space_leviQuot D.FW D.FV
  letI : MeasurableSpace ((𝔾).LeviQuot D.FW D.FV) := borel _
  haveI : BorelSpace ((𝔾).LeviQuot D.FW D.FV) := ⟨rfl⟩
  let E := (𝕄).equivLeviQuot
  haveI : LocallyCompactSpace ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) :=
    E.toHomeomorph.isOpenQuotientMap.locallyCompactSpace
  haveI : LocallyCompactSpace ((𝔾).LeviQuot D.FW D.FV) :=
    E.toHomeomorph.isOpenQuotientMap.locallyCompactSpace
  haveI : SecondCountableTopology ((𝔾).LeviQuot (𝕄).FW (𝕄).FV) :=
    E.symm.toHomeomorph.isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology ((𝔾).LeviQuot D.FW D.FV) :=
    E.symm.toHomeomorph.isEmbedding.secondCountableTopology
  -- `D.σ.comapCME E` is unitarily equivalent to `charRep χ hχ` since `E.symm (E m) = m`.
  have hequiv : UnitaryRep.IsEquivalent (D.σ.comapCME E) (charRep χ hχ) :=
    ⟨LinearIsometryEquiv.refl ℂ _, fun g v => by
      change (charRep χ hχ).ρ (E.symm (E g)) v = (charRep χ hχ).ρ g v
      rw [E.symm_apply_apply]⟩
  have htempM : IsTempered (charRep χ hχ) :=
    isTempered_charRep_of_isClosed_comm (F := F) (𝕄).Mamb (𝕄).isClosed_Mamb gl2_Mamb_comm χ hχ
  have htemp : IsTempered D.σ := (isTempered_comapCME_iff E D.σ).1 ((isTempered_congr hequiv).2 htempM)
  have heq := (eqOn_charG_parInd_check (𝔾) ψ D 𝕄 rfl rfl htemp).2
  rw [heq (GGPData.gl2_torus_mem_regularSet hc), gl2_indFun_torus _ hc]
  -- `characterOn (charRep χ) M_reg = χ` on `M_reg` (in fact everywhere since `M_reg = M`).
  have hMreg_univ : regularSet (𝕄).Mamb (𝕄).lie = Set.univ := Set.eq_univ_of_forall fun m => by
    obtain ⟨mG, hmM, hm_eq⟩ := m.2
    obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
    obtain ⟨a, ha⟩ := toy_gspinW_mem_range (K := F) ((𝔾).fst mG)
    refine ⟨?_, isLieAbelian_iff_forall_commute.2 fun X hX Y hY =>
      InducedOrbitCheck.gl2_levi_lie_comm (mem_lieCentralizer.1 hX).1 (mem_lieCentralizer.1 hY).1⟩
    have hval : ((m : (𝔾).ambientˣ) : (𝔾).ambient) =
        (algebraMap F _ (a : F),
          algebraMap F _ (s : F) * ((GGPData.gl2Torus e : (CliffordAlgebra (𝔾).QV)ˣ) :
            CliffordAlgebra (𝔾).QV)) := by
      rw [← hm_eq]
      refine Prod.ext ?_ ?_
      · change (((𝔾).fst mG : (CliffordAlgebra (𝔾).QW)ˣ) : CliffordAlgebra (𝔾).QW) = _
        rw [← ha]; rfl
      · change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) = _
        rw [hV]; rfl
    rw [hval]
    refine isSS_prod (isSS_algebraMap (a : F)) (isSS_mul_of_commute (Algebra.commutes (s : F) _)
      (isSS_algebraMap (s : F)) ?_)
    by_cases he : (e : F) = 1
    · have : e = 1 := Units.ext he
      rw [this, GGPData.gl2Torus_val]; simp [isSS_one]
    · simpa [GGPData.gl2_inr_val] using
        isSS_algHom (AlgHom.snd F (CliffordAlgebra (𝔾).QW) (CliffordAlgebra (𝔾).QV))
          (GGPData.gl2_isSS_torus he)
  have hchar_eq : characterOn (D.σ.comapCME E) (regularSet (𝕄).Mamb (𝕄).lie) =
      fun m => (χ m : ℂ) := by
    rw [characterOn_congr hequiv]
    haveI := subgroup_t2Space F (𝔾).ambient (𝕄).Mamb
    haveI := totallyDisconnectedSpace_subgroup F (𝔾).ambient (𝕄).Mamb
    have hch := isCharacterOf_charRep χ hχ
    have hcont : ContinuousOn (fun m => (χ m : ℂ)) (regularSet (𝕄).Mamb (𝕄).lie) :=
      (continuous_subtypeVal.comp hχ).continuousOn
    obtain ⟨hch_on, hcont_on⟩ :=
      characterOn_spec (charRep χ hχ) (regularSet (𝕄).Mamb (𝕄).lie) ⟨_, hch, hcont⟩
    have hcont_on' : Continuous (characterOn (charRep χ hχ) (regularSet (𝕄).Mamb (𝕄).lie)) :=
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

/-! ## 5. Axiom 2: (C) independence of `(r, g)`, compatibility with `germ_levi_prod`, and probes -/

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

/-- **(C) Compatibility with `germ_levi_prod`**: the summand germ of `waldspurger2010_lemme_2_3` at
`r c = hΦ.grpHom t` and `O' = hΦ.nilOrbitProd t (O₁, O₂)` factors as the product of the `glPart`
germ at `1` and the `G̃` germ at `t`. -/
theorem check_compat_germ_levi_prod {d d' : GGPData F} {L : d.FlagLeviDatum}
    {Φ : d'.ambient →ₐ[F] d.ambient} (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F)
    (t : ↥d'.G) (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    {θM : ↥L.Mamb → ℂ} {θC : ↥L.glPart → ℂ} {θ' : ↥d'.G → ℂ}
    (hθ : ∀ c ∈ regularSet L.glPart L.glLie, ∀ g ∈ regularSet d'.G d'.lie,
      θM (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g) = θC c * θ' g)
    (hC : ∃ c, HasGermExpansion L.glPart L.glLie d.bilin ψ θC 1 c)
    (h' : ∃ c, HasGermExpansion d'.G d'.lie d'.bilin ψ θ' t c)
    (O₁ : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)))
    (O₂ : NilOrbit (grpCentralizer d'.G t)
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))) :
    germ L.Mamb L.lie d.bilin ψ θM (hΦ.grpHom t) (hΦ.nilOrbitProd t (O₁, O₂)) =
      germ L.glPart L.glLie d.bilin ψ θC 1 O₁ * germ d'.G d'.lie d'.bilin ψ θ' t O₂ :=
  hΦ.germ_levi_prod ψ t ht hθ hC h' O₁ O₂

/-! ## 6. Live automation probes -/

set_option maxHeartbeats 400000 in
-- Live `grind`/`simp_all` probe over `gl2Data` / `gl2Levi` needs extra heartbeats.
/-- **Live automation probe on `bp_eq_3_4_3_parInd`** instantiated at `gl2Data` / `gl2Levi` with
the trivial character: `grind` and `simp_all` do not derive `False`. -/
theorem automation_probe_bp (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  let L := gl2Flag (F := F)
  letI : (((GGPData.gl2Data (F := F)).whittU L.FW L.FV).subgroupOf
      ((GGPData.gl2Data (F := F)).whittB L.FW L.FV)).Normal :=
    (GGPData.gl2Data (F := F)).whittU_normal L.FW L.FV
  haveI := subgroup_t2Space F (GGPData.gl2Data (F := F)).ambient L.Mamb
  haveI := subgroup_locallyCompactSpace_of_isClosed F (GGPData.gl2Data (F := F)).ambient
    L.Mamb L.isClosed_Mamb
  haveI := subgroup_secondCountableTopology F (GGPData.gl2Data (F := F)).ambient L.Mamb
  haveI : T2Space ((GGPData.gl2Data (F := F)).LeviQuot L.FW L.FV) :=
    (GGPData.gl2Data (F := F)).t2Space_leviQuot L.FW L.FV
  letI : MeasurableSpace ((GGPData.gl2Data (F := F)).LeviQuot L.FW L.FV) := borel _
  haveI : BorelSpace ((GGPData.gl2Data (F := F)).LeviQuot L.FW L.FV) := ⟨rfl⟩
  haveI : LocallyCompactSpace ((GGPData.gl2Data (F := F)).LeviQuot L.FW L.FV) :=
    L.equivLeviQuot.toHomeomorph.isOpenQuotientMap.locallyCompactSpace
  haveI : SecondCountableTopology ((GGPData.gl2Data (F := F)).LeviQuot L.FW L.FV) :=
    L.equivLeviQuot.symm.toHomeomorph.isEmbedding.secondCountableTopology
  let D := gl2ParIndData (F := F) 1 continuous_const
  letI : (((GGPData.gl2Data (F := F)).whittU D.FW D.FV).subgroupOf
      ((GGPData.gl2Data (F := F)).whittB D.FW D.FV)).Normal :=
    (GGPData.gl2Data (F := F)).whittU_normal D.FW D.FV
  haveI : T2Space ((GGPData.gl2Data (F := F)).LeviQuot D.FW D.FV) :=
    (GGPData.gl2Data (F := F)).t2Space_leviQuot D.FW D.FV
  haveI : R1Space ((GGPData.gl2Data (F := F)).LeviQuot D.FW D.FV) := T2Space.r1Space
  letI : MeasurableSpace ((GGPData.gl2Data (F := F)).LeviQuot D.FW D.FV) := borel _
  haveI : BorelSpace ((GGPData.gl2Data (F := F)).LeviQuot D.FW D.FV) := ⟨rfl⟩
  haveI : LocallyCompactSpace ((GGPData.gl2Data (F := F)).LeviQuot D.FW D.FV) :=
    L.equivLeviQuot.toHomeomorph.isOpenQuotientMap.locallyCompactSpace
  haveI : SecondCountableTopology ((GGPData.gl2Data (F := F)).LeviQuot D.FW D.FV) :=
    L.equivLeviQuot.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have htemp : IsTempered D.σ := by
    have h := isTempered_charRep_of_isClosed_comm (F := F) L.Mamb L.isClosed_Mamb gl2_Mamb_comm
      (1 : ↥L.Mamb →* Circle) continuous_const
    exact (isTempered_comapCME_iff L.equivLeviQuot.symm (charRep 1 continuous_const)).2 h
  have hbp := bp_eq_3_4_3_parInd (GGPData.gl2Data (F := F)) D L rfl rfl htemp
  fail_if_success (exfalso; grind)
  fail_if_success (exfalso; simp_all; done)
  trivial

set_option maxHeartbeats 400000 in
-- Live `grind`/`simp_all` probe over `gl2Data` / `gl2Levi` needs extra heartbeats.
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
    have hq := Quotient.out_eq (ConjClasses.mk m)
    obtain ⟨j, hj⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hq)
    rw [gl2_Mamb_comm j _, mul_inv_cancel_right] at hj
    have hm1 : (m : d.ambientˣ) = 1 := by simpa using hkm.symm
    change 1 * 1 * 1⁻¹ = (r (ConjClasses.mk m) : d.ambientˣ)
    rw [show r (ConjClasses.mk m) = m from hj, hm1]; simp
  obtain ⟨cx, hcx, hform⟩ := waldspurger2010_lemme_2_3 d ψ L 0 hθ0 1 h1ss r g hr hg
  have hO' := hform O hO
  fail_if_success (exfalso; grind)
  fail_if_success (exfalso; simp_all; done)
  trivial

end Axiom2Consistency

end GSpinGGP.AxiomRedTeam.InducedCharacterCheck
