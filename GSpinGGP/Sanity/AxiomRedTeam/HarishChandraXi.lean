/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.XiG
import GSpinGGP.Sanity.AxiomRedTeam.WaldspurgerXi
import GSpinGGP.Sanity.GL2Weight

/-!
# Checks of `exists_iwasawaPair_xi_le_sqrt_rho` and `exists_iwasawaPair_integral_oppU_xi_le`

Checks for the two literature axioms in `Literature/HarishChandraXi.lean`:

* **Axiom 1 (`exists_iwasawaPair_xi_le_sqrt_rho`)** — Beuzart-Plessis Prop. 1.5.1(ii) /
  Waldspurger 2003 Lemme II.4.4: `Ξ(g) ≤ C √(ρ(g)) (1 + log entryMaxNorm b g)^D` for all `g`.
* **Axiom 2 (`exists_iwasawaPair_integral_oppU_xi_le`)** — Waldspurger 2003 Prop. II.4.5 /
  Beuzart-Plessis Prop. 1.5.1(iv): integrability and upper bound of
  `δ_P(m)^{-1/2} ∫_Ū Ξ(m ū) (1 + log entryMaxNorm b (m ū))^{-D'} dū ≤ C Ξ^M(m) (1 + log ...)^{-D}`.

## Checks in this file

1. **(V) Axiom 1 at `toyD`** (`toyD_exists_iwasawaPair_xi_le_sqrt_rho`): `Ξ ≡ ρ ≡ 1`, so the
   conclusion holds with `C = 1`, `D = 0`, without any literature axiom.
2. **(V) Axiom 1 on any anisotropic datum** (`exists_iwasawaPair_xi_le_sqrt_rho_of_anisotropic`):
   when `wittIndex d.QW = 0` and `wittIndex d.QV = 0`, `whittB = ⊤`, `G` is unimodular
   (`modularCharacter_eq_one_of_isMulRightInvariant_top`), so `Ξ ≡ ρ ≡ 1` and the conclusion holds
   with `C = 1`, `D = 0`, without any literature axiom.
3. **Additional checks for Axiom 1**:
   * (3a) `xi_le_one_check`: `I.xi g ≤ 1` for every Iwasawa pair on a unimodular group (via
     `IwasawaPair.xi_le_one`, which uses the Bourbaki integration axiom
     `integral_eq_mul_integral_compact_integral`, so this check is **not** axiom-free).
   * (3b) `xi_le_sqrt_rho_transfer_check`: Axiom 1's bound for `(I, b)` transfers to every
     `(J, b')` with `J.P = I.P` (via `GGPData.exists_xi_le_sqrt_rho_transfer`, showing the
     existential hides no special choice; uses `integral_eq_mul_integral_compact_integral` through
     `IwasawaPair.exists_xi_le_mul_xi`).
   * (3c) `gl2_xi_le_sqrt_rho_hyps`: the hypotheses of Axiom 1 hold at `gl2Data` with the proper
     Borel `gl2Levi.P = gl2Data.whittB gl2Levi.FW gl2Levi.FV`, and `gl2GoodK` gives an explicit
     Iwasawa pair there (`gl2_xi_le_sqrt_rho_hyps`).
4. **(V) Axiom 2 for `L.M = ⊤` on any datum**
   (`exists_iwasawaPair_integral_oppU_xi_le_of_M_eq_top`):
   when `L.M = ⊤` (e.g. empty flags), `L.P = ⊤`, `L.opp.U = ⊥`, `δ_P ≡ 1`, `Measure.haar` on `⊥`
   has mass `1`, and pulling an arbitrary `I : IwasawaPair ↥d.G` back along `L.M ≃ₜ* d.G` gives
   `IM` with `IM.xi m = I.xi m`, so the conclusion holds with `D' = D`, `C = 1`, without any
   literature axiom.
5. **(V) Axiom 2 at `toyD`** (`toyD_exists_iwasawaPair_integral_oppU_xi_le`): the hypotheses hold
   for every `L : toyD.FlagLeviDatum` and the conclusion holds with `D' = D`, `C = 1`, without any
   literature axiom.
6. **Non-vacuity of Axiom 2 at `gl2Data`** (`gl2_integral_oppU_hyps_and_noncompact_oppU`): the
   hypotheses of Axiom 2 hold at `gl2Data` for the proper Levi `gl2Levi` with `hP0 = le_rfl`,
   together with `gl2Levi.toFlagLeviDatum.opp.U ≠ ⊥` (witnessed by `gl2Nbar 1`).
7. **(C) Joint witness for all three `Ξ` axioms at `toyD`** (`toyD_joint_all_three_xi_axioms`):
   one witness simultaneously satisfies the conclusions of `exists_iwasawaPair_xi_sq_integrable`,
   `exists_iwasawaPair_xi_le_sqrt_rho`, and `exists_iwasawaPair_integral_oppU_xi_le` at `toyD`,
   without any literature axiom.
8. **Automation probe** (run in a scratch check, not kept): with both new axioms,
   `exists_iwasawaPair_xi_sq_integrable`, and `bp_sqrt_weylDisc_mul_locallyBounded` instantiated
   at `toyD` and at a general datum `(d, L, hP0)`, `exact?`, `aesop`, `simp_all`, and `linarith`
   find no proof of `False`.
9. **Existence of the Levi Iwasawa pair `IM`** (`exists_iwasawaPair_levi_check`): non-vacuity of
   Axiom 2's witness `IM` for every `(d, L, FW0, FV0, hW0, hV0, hP0)`, proved from
   `FlagLeviDatum.exists_iwasawaPair_of_le` (`GGP/LeviIwasawa.lean`, using
   `tits_iwasawa_specialStab`).

**Checked by hand, not in Lean**: on `GL₂(F)` (`gl2Data`), the opposite unipotent integral
`δ_B(a)^{-1/2} ∫_F Ξ(a n̄(x)) (1 + σ(a n̄(x)))^{-D'} dx` converges for `D' ≥ max(3, D + 2)` and
diverges for `D' ≤ 2`, verifying both the sign of `δ_P(m)^{-1/2}` and that the `Integrable`
conjunct carries genuine weight.

**Axioms used by the (V) and (C) checks**: `#print axioms` on checks (1), (2), (4), (5), (6), (7)
uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); checks (3a) and (3b)
use `integral_eq_mul_integral_compact_integral`; check (9) uses `tits_iwasawa_specialStab`.

Not covered: non-trivial `δ_P` and non-compact `Ū` in the conclusion of Axiom 2, and non-constant
`Ξ` in the conclusion of Axiom 1.
-/

noncomputable section

open MeasureTheory GSpinGGP.Sanity

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false

/-! ## Helper: modular character and Iwasawa pair transport along a `ContinuousMulEquiv` -/

section EquivTransport

variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [LocallyCompactSpace G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂]

private local instance locallyCompactSpace_top_subgroup (G : Type*) [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] :
    LocallyCompactSpace ↥(⊤ : Subgroup G) :=
  isClosed_univ.locallyCompactSpace

/-- Pushing a Haar measure along a topological group isomorphism produces a Haar measure. -/
private theorem isHaarMeasure_map_continuousMulEquiv [MeasurableSpace G₁] [BorelSpace G₁]
    [MeasurableSpace G₂] [BorelSpace G₂] (e : G₁ ≃ₜ* G₂) (μ : Measure G₁) [μ.IsHaarMeasure] :
    (Measure.map e μ).IsHaarMeasure := by
  have hmeas : Measurable e := e.continuous.measurable
  have hmul : (Measure.map e μ).IsMulLeftInvariant :=
    ⟨fun g => by
      rw [Measure.map_map (measurable_const_mul g) hmeas]
      have hcomp : (fun x : G₁ => g * e x) = (e ∘ fun x => e.symm g * x) := by
        ext x; simp
      change Measure.map (fun x : G₁ => g * e x) μ = Measure.map e μ
      rw [hcomp, ← Measure.map_map hmeas (measurable_const_mul (e.symm g)),
        map_mul_left_eq_self]⟩
  have hopen : (Measure.map e μ).IsOpenPosMeasure :=
    ⟨fun U hU hUne => by
      rw [Measure.map_apply hmeas hU.measurableSet]
      have hpre : (e ⁻¹' U).Nonempty := by
        obtain ⟨y, hy⟩ := hUne
        exact ⟨e.symm y, by simpa using hy⟩
      exact (hU.preimage e.continuous).measure_ne_zero μ hpre⟩
  have hfin : IsFiniteMeasureOnCompacts (Measure.map e μ) :=
    ⟨fun K hK => by
      have heq : Measure.map e μ K = μ (e ⁻¹' K) :=
        MeasurableEquiv.map_apply e.toHomeomorph.toMeasurableEquiv K
      exact heq.le.trans_lt (e.toHomeomorph.isCompact_preimage.2 hK).measure_lt_top⟩
  exact ⟨⟩

/-- The modular character is invariant under topological group isomorphisms. -/
theorem modularCharacter_map_continuousMulEquiv (e : G₁ ≃ₜ* G₂) (g : G₁) :
    Measure.modularCharacter g = Measure.modularCharacter (e g) := by
  borelize G₁ G₂
  set μ₂ : Measure G₂ := Measure.haar
  have : (Measure.map e.symm μ₂).IsHaarMeasure :=
    isHaarMeasure_map_continuousMulEquiv e.symm μ₂
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : G₂)
  have hfi : ∫ y, f y ∂μ₂ ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
  have h1 : (Measure.modularCharacter (e g) : ℝ) =
      (∫ y, f (y * e g) ∂μ₂) / ∫ y, f y ∂μ₂ :=
    TauCeti.modularCharacter_eq_integral_div f.continuous hfc hfi (e g)
  have hfe_cont : Continuous (fun x : G₁ => f (e x)) := f.continuous.comp e.continuous
  have hfe_cs : HasCompactSupport (fun x : G₁ => f (e x)) :=
    hfc.comp_homeomorph e.toHomeomorph
  have hes : Measurable (⇑e.symm) := e.symm.continuous.measurable
  have hint_eq : ∫ x, f (e x) ∂(Measure.map (⇑e.symm) μ₂) = ∫ y, f y ∂μ₂ := by
    rw [integral_map hes.aemeasurable hfe_cont.aestronglyMeasurable]
    simp
  have hint_mul : ∫ x, f (e (x * g)) ∂(Measure.map (⇑e.symm) μ₂) = ∫ y, f (y * e g) ∂μ₂ := by
    have hcont' : Continuous fun x : G₁ => f (e (x * g)) :=
      hfe_cont.comp (continuous_id.mul continuous_const)
    rw [integral_map hes.aemeasurable hcont'.aestronglyMeasurable]
    simp [map_mul]
  have h2 : (Measure.modularCharacter g : ℝ) =
      (∫ x, f (e (x * g)) ∂(Measure.map (⇑e.symm) μ₂)) /
        ∫ x, f (e x) ∂(Measure.map (⇑e.symm) μ₂) :=
    TauCeti.modularCharacter_eq_integral_div hfe_cont hfe_cs (hint_eq.symm ▸ hfi) g
  rw [hint_mul, hint_eq, ← h1] at h2
  exact NNReal.coe_injective h2

/-- If `G` is unimodular, its modular character is `1`. -/
theorem modularCharacter_eq_one_of_isMulRightInvariant
    [MeasurableSpace G₁] [BorelSpace G₁] [(Measure.haar : Measure G₁).IsMulRightInvariant]
    (g : G₁) : Measure.modularCharacter g = 1 := by
  change Measure.modularCharacterFun g = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor (Measure.haar : Measure G₁) g]
  simp [map_mul_right_eq_self]

/-- If `G` is unimodular, the modular character on `↥(⊤ : Subgroup G)` is `1`. -/
theorem modularCharacter_eq_one_of_isMulRightInvariant_top
    [MeasurableSpace G₁] [BorelSpace G₁] [(Measure.haar : Measure G₁).IsMulRightInvariant]
    (p : ↥(⊤ : Subgroup G₁)) : Measure.modularCharacter p = 1 := by
  let e : ↥(⊤ : Subgroup G₁) ≃ₜ* G₁ :=
    { toMulEquiv := Subgroup.topEquiv
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk fun _ => trivial }
  rw [modularCharacter_map_continuousMulEquiv e p]
  exact modularCharacter_eq_one_of_isMulRightInvariant (e p)

/-- Pullback of an `IwasawaPair G₂` along a topological group isomorphism `e : G₁ ≃ₜ* G₂`. -/
def iwasawaPairComapEquiv (e : G₁ ≃ₜ* G₂) (I : IwasawaPair G₂) : IwasawaPair G₁ where
  P := I.P.comap e.toMonoidHom
  K := I.K.comap e.toMonoidHom
  isClosed_P := I.isClosed_P.preimage e.continuous
  isOpen_K := I.isOpen_K.preimage e.continuous
  isCompact_K := e.toHomeomorph.isCompact_preimage.2 I.isCompact_K
  mul_eq g := by
    obtain ⟨p, hp, k, hk, hgk⟩ := I.mul_eq (e g)
    refine ⟨e.symm p, by simpa using hp, e.symm k, by simpa using hk, ?_⟩
    apply e.injective
    simp [hgk]

/-- `rho` is preserved by `iwasawaPairComapEquiv`. -/
theorem iwasawaPairComapEquiv_rho (e : G₁ ≃ₜ* G₂) (I : IwasawaPair G₂) (g : G₁) :
    (iwasawaPairComapEquiv e I).rho g = I.rho (e g) := by
  let J := iwasawaPairComapEquiv e I
  let eP : ↥J.P ≃ₜ* ↥I.P :=
    { toFun := fun p => ⟨e p.val, p.property⟩
      invFun := fun p => ⟨e.symm p.val, by simp [J, iwasawaPairComapEquiv]⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun p => Subtype.ext (e.apply_symm_apply p.val)
      map_mul' := fun a b => Subtype.ext (map_mul e a.val b.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk
        fun p => by simp [J, iwasawaPairComapEquiv] }
  have heq : e g = (eP (J.iwP g) : G₂) * e (J.iwK g) := by
    conv_lhs => rw [← J.iwP_mul_iwK g]
    exact map_mul e _ _
  have h1 : J.rho g = J.delta (J.iwP g) := rfl
  have h2 : I.rho (e g) = I.delta (eP (J.iwP g)) :=
    I.rho_eq_delta (J.iwK g).property heq
  rw [h1, h2, IwasawaPair.delta, IwasawaPair.delta,
    modularCharacter_map_continuousMulEquiv eP (J.iwP g)]

/-- `xi` is preserved by `iwasawaPairComapEquiv`. -/
theorem iwasawaPairComapEquiv_xi [MeasurableSpace G₁] [BorelSpace G₁]
    [MeasurableSpace G₂] [BorelSpace G₂] (e : G₁ ≃ₜ* G₂) (I : IwasawaPair G₂) (g : G₁) :
    (iwasawaPairComapEquiv e I).xi g = I.xi (e g) := by
  let J := iwasawaPairComapEquiv e I
  let eK : ↥J.K ≃ₜ* ↥I.K :=
    { toFun := fun k => ⟨e k.val, k.property⟩
      invFun := fun k => ⟨e.symm k.val, by simp [J, iwasawaPairComapEquiv]⟩
      left_inv := fun k => Subtype.ext (e.symm_apply_apply k.val)
      right_inv := fun k => Subtype.ext (e.apply_symm_apply k.val)
      map_mul' := fun a b => Subtype.ext (map_mul e a.val b.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk
        fun p => by simp [J, iwasawaPairComapEquiv] }
  have : CompactSpace ↥J.K := isCompact_iff_compactSpace.1 J.isCompact_K
  set μK₂ : Measure ↥I.K := Measure.haar
  set μK₁ : Measure ↥J.K := Measure.haar
  set ν : Measure ↥J.K := Measure.map (⇑eK.symm) μK₂
  have : ν.IsHaarMeasure := isHaarMeasure_map_continuousMulEquiv eK.symm μK₂
  have heKs : Measurable (⇑eK.symm) := eK.symm.continuous.measurable
  have hfun : (fun k : ↥J.K => Real.sqrt (J.rho ((k : G₁) * g))) =
      fun k : ↥J.K => Real.sqrt (I.rho ((eK k : G₂) * e g)) := by
    ext k; rw [iwasawaPairComapEquiv_rho e I, map_mul]; rfl
  have hcont : Continuous fun k : ↥J.K => Real.sqrt (J.rho ((k : G₁) * g)) :=
    Real.continuous_sqrt.comp (J.continuous_rho.comp (continuous_subtypeVal.mul continuous_const))
  have hcont₂ : Continuous fun k : ↥J.K => Real.sqrt (I.rho ((eK k : G₂) * e g)) :=
    Real.continuous_sqrt.comp
      (I.continuous_rho.comp ((continuous_subtypeVal.comp eK.continuous).mul continuous_const))
  have hint_ν : ∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂ν =
      ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G₂) * e g)) ∂μK₂ := by
    rw [hfun, integral_map heKs.aemeasurable hcont₂.aestronglyMeasurable]
    simp
  have hvol_ν : ν Set.univ = μK₂ Set.univ := by
    rw [Measure.map_apply heKs MeasurableSet.univ, Set.preimage_univ]
  have hν_pos : 0 < (ν Set.univ).toReal := by
    rw [hvol_ν]; exact I.haar_K_toReal_pos
  have hint_ν_pos : 0 < ∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂ν :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
      (fun k => Real.sqrt_nonneg _)
      (x := 1) (Real.sqrt_pos.2 (J.rho_pos _)).ne'
  have hfac1 : (Measure.haarScalarFactor μK₁ ν : ℝ) =
      (∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂μK₁) /
        ∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂ν :=
    Measure.haarScalarFactor_eq_integral_div μK₁ ν hcont (HasCompactSupport.of_compactSpace _)
      hint_ν_pos.ne'
  have hfac2 : (Measure.haarScalarFactor μK₁ ν : ℝ) =
      (μK₁ Set.univ).toReal / (ν Set.univ).toReal := by
    have h1 := Measure.haarScalarFactor_eq_integral_div μK₁ ν (f := fun _ : ↥J.K => (1 : ℝ))
      continuous_const (HasCompactSupport.of_compactSpace _) (by
        rw [integral_const, smul_eq_mul, mul_one, Measure.real]; exact hν_pos.ne')
    simpa only [integral_const, smul_eq_mul, mul_one, Measure.real] using h1
  have hratio : (∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂μK₁) /
        ∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂ν =
      (μK₁ Set.univ).toReal / (ν Set.univ).toReal := hfac1.symm.trans hfac2
  have hμ1_pos : 0 < (μK₁ Set.univ).toReal := J.haar_K_toReal_pos
  have hxi_eq : (μK₁ Set.univ).toReal⁻¹ *
        ∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂μK₁ =
      (ν Set.univ).toReal⁻¹ *
        ∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂ν := by
    rw [div_eq_div_iff hint_ν_pos.ne' hν_pos.ne'] at hratio
    field_simp [hμ1_pos.ne', hν_pos.ne']
    linarith
  change (μK₁ Set.univ).toReal⁻¹ * ∫ k : ↥J.K, Real.sqrt (J.rho ((k : G₁) * g)) ∂μK₁ =
    (μK₂ Set.univ).toReal⁻¹ * ∫ k : ↥I.K, Real.sqrt (I.rho ((k : G₂) * e g)) ∂μK₂
  rw [hxi_eq, hvol_ν, hint_ν]

/-- When `I.P = ⊤` and `G` is unimodular, `I.rho ≡ 1` and `I.xi ≡ 1`. -/
theorem rho_eq_one_and_xi_eq_one_of_P_eq_top
    [MeasurableSpace G₁] [BorelSpace G₁] [(Measure.haar : Measure G₁).IsMulRightInvariant]
    (I : IwasawaPair G₁) (hP : I.P = ⊤) (g : G₁) :
    I.rho g = 1 ∧ I.xi g = 1 := by
  let e : ↥I.P ≃ₜ* ↥(⊤ : Subgroup G₁) :=
    { toFun := fun p => ⟨p.val, trivial⟩
      invFun := fun p => ⟨p.val, hP.symm ▸ trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  have hdelta : ∀ p : ↥I.P, I.delta p = 1 := fun p => by
    rw [IwasawaPair.delta, modularCharacter_map_continuousMulEquiv e p,
      modularCharacter_eq_one_of_isMulRightInvariant_top, NNReal.coe_one]
  have hrho : ∀ x : G₁, I.rho x = 1 := fun x => hdelta (I.iwP x)
  refine ⟨hrho g, ?_⟩
  unfold IwasawaPair.xi
  simp_rw [hrho, Real.sqrt_one]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real,
    inv_mul_cancel₀ I.haar_K_toReal_pos.ne']

end EquivTransport

/-! ## Checks 1–9 -/

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- **(1) (V) Axiom 1 at `toyD`**, without any literature axiom (`C = 1`, `D = 0`). -/
theorem toyD_exists_iwasawaPair_xi_le_sqrt_rho :
    (emptyFlag (𝕋).QW).IsFull ∧ (emptyFlag (𝕋).QV).IsFull ∧
      ∃ (I : IwasawaPair ↥(𝕋).G) (_ : I.P = (𝕋).whittB (emptyFlag _) (emptyFlag _))
        (b : Module.Basis (Fin (Module.finrank F (𝕋).ambient)) F (𝕋).ambient)
        (C : ℝ) (D : ℕ), 0 < C ∧ ∀ g : ↥(𝕋).G,
          I.xi g ≤ C * Real.sqrt (I.rho g) * (1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ D := by
  refine ⟨toyD_xi_sq_integrable_hyps.1, toyD_xi_sq_integrable_hyps.2.1,
    toyXiPair, toyD_xi_sq_integrable_hyps.2.2.symm, Module.finBasis F (𝕋).ambient,
    1, 0, one_pos, fun g => ?_⟩
  have h1 := rho_eq_one_and_xi_eq_one_of_P_eq_top (toyXiPair (F := F)) rfl g
  rw [h1.1, h1.2, Real.sqrt_one, pow_zero, mul_one, mul_one]

/-- The trivial Iwasawa pair `(⊤, latticeStab ∩ G)` on any `GGPData F` (no axiom). -/
def topXiPair (d : GGPData F) : IwasawaPair ↥d.G where
  P := ⊤
  K := (Sanity.latticeStab F (A := d.ambient)).subgroupOf d.G
  isClosed_P := isClosed_univ
  isOpen_K := (isOpen_latticeStab F).preimage continuous_subtypeVal
  isCompact_K := d.isClosed_G.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_latticeStab F)
  mul_eq g := ⟨g, trivial, 1, one_mem _, (mul_one g).symm⟩

/-- **(2) (V) Axiom 1 on any anisotropic datum**, without any literature axiom
(`C = 1`, `D = 0`). -/
theorem exists_iwasawaPair_xi_le_sqrt_rho_of_anisotropic (d : GGPData F)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (hW : FW.IsFull) (hV : FV.IsFull)
    (h0W : wittIndex d.QW = 0) (h0V : wittIndex d.QV = 0) :
    ∃ (I : IwasawaPair ↥d.G) (_ : I.P = d.whittB FW FV)
      (b : Module.Basis (Fin (Module.finrank F d.ambient)) F d.ambient)
      (C : ℝ) (D : ℕ), 0 < C ∧ ∀ g : ↥d.G,
        I.xi g ≤ C * Real.sqrt (I.rho g) * (1 + Real.log (entryMaxNorm b d.G g)) ^ D := by
  have hB : d.whittB FW FV = ⊤ := whittB_eq_top_of_wittIndex_zero d FW FV hW hV h0W h0V
  refine ⟨topXiPair d, hB.symm, Module.finBasis F d.ambient, 1, 0, one_pos, fun g => ?_⟩
  have h1 := rho_eq_one_and_xi_eq_one_of_P_eq_top (topXiPair d) rfl g
  rw [h1.1, h1.2, Real.sqrt_one, pow_zero, mul_one, mul_one]

/-- **(3a) `Ξ(g) ≤ 1`** for any Iwasawa pair on a unimodular group (uses
`integral_eq_mul_integral_compact_integral` through `IwasawaPair.xi_le_one`). -/
theorem xi_le_one_check (d : GGPData F) (I : IwasawaPair ↥d.G) (g : ↥d.G) :
    I.xi g ≤ 1 :=
  I.xi_le_one g

/-- **(3b) Transfer of Axiom 1's bound** from one `(I, b)` to any `(J, b')` with `J.P = I.P`
(uses `integral_eq_mul_integral_compact_integral` through `exists_xi_le_mul_xi`). -/
theorem xi_le_sqrt_rho_transfer_check (d : GGPData F) {I J : IwasawaPair ↥d.G} (hP : I.P = J.P)
    {b b' : Module.Basis (Fin (Module.finrank F d.ambient)) F d.ambient}
    {C : ℝ} {D : ℕ} (hC : 0 < C)
    (hI : ∀ g : ↥d.G, I.xi g ≤ C * Real.sqrt (I.rho g) *
      (1 + Real.log (entryMaxNorm b d.G g)) ^ D) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ g : ↥d.G,
      J.xi g ≤ C' * Real.sqrt (J.rho g) * (1 + Real.log (entryMaxNorm b' d.G g)) ^ D :=
  GGPData.exists_xi_le_sqrt_rho_transfer hP hC hI

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝕃" => (GGPData.gl2Levi (F := F))

/-- `gl2Levi.FW` is a full isotropic flag of `W = 0`. -/
theorem gl2Levi_FW_isFull : (𝕃).FW.IsFull := by
  have hw : wittIndex (𝔾).QW = 0 := by
    refine le_antisymm ?_ (Nat.zero_le _)
    refine csSup_le (Set.nonempty_of_mem (x := 0)
      ⟨⊥, fun _ hx => by rw [(Submodule.mem_bot F).1 hx]; simp, finrank_bot _ _⟩) ?_
    rintro _ ⟨U, -, rfl⟩
    have : Subsingleton U := inferInstanceAs (Subsingleton ↥U)
    exact Module.finrank_zero_of_subsingleton.le
  have hlen : (𝕃).FW.len = 0 := rfl
  refine ⟨hlen.trans hw.symm, fun i => ?_⟩
  have hi : i = 0 := Fin.ext (by have : (i : ℕ) < 0 + 1 := i.isLt; simp only [Fin.val_zero]; omega)
  subst hi
  rw [(𝕃).FW.sub_zero, finrank_bot, Fin.val_zero]

/-- `gl2Levi.FV` is a full isotropic flag of `V` (length `1 = wittIndex QV`). -/
theorem gl2Levi_FV_isFull : (𝕃).FV.IsFull := by
  have hlen : (𝕃).FV.len = 1 := rfl
  have h1le : 1 ≤ wittIndex (𝔾).QV := by
    have hle : Module.finrank F ((𝕃).FV.sub (Fin.last (𝕃).FV.len)) ≤ wittIndex (𝔾).QV :=
      le_csSup (wittIndex_bdd _) ⟨_, (𝕃).FV.isotropic (Fin.last _), rfl⟩
    have hlt : ⊥ < (𝕃).FV.sub (Fin.last (𝕃).FV.len) := by
      have h := (𝕃).FV.strictMono (show (0 : Fin ((𝕃).FV.len + 1)) < Fin.last _ from
        Fin.mk_lt_mk.2 (by simp [hlen]))
      rwa [(𝕃).FV.sub_zero] at h
    have hpos : 0 < Module.finrank F ((𝕃).FV.sub (Fin.last (𝕃).FV.len)) :=
      by simpa [finrank_bot] using Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hle1 : wittIndex (𝔾).QV ≤ 1 := by
    refine csSup_le (Set.nonempty_of_mem (x := 0)
      ⟨⊥, fun _ hx => by rw [(Submodule.mem_bot F).1 hx]; simp, finrank_bot _ _⟩) ?_
    rintro _ ⟨U, hU, rfl⟩
    exact GGPData.gl2_finrank_le_one hU
  refine ⟨by omega, fun i => ?_⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · have h0 : i = 0 := Fin.ext hi
    rw [h0, (𝕃).FV.sub_zero, finrank_bot, Fin.val_zero]
  · have h1 : i = Fin.last (𝕃).FV.len :=
      Fin.ext (by have := i.isLt; simp only [Fin.val_last, hlen] at this ⊢; omega)
    rw [h1]
    have hlt : ⊥ < (𝕃).FV.sub (Fin.last (𝕃).FV.len) := by
      have h := (𝕃).FV.strictMono (show (0 : Fin ((𝕃).FV.len + 1)) < Fin.last _ from
        Fin.mk_lt_mk.2 (by simp [hlen]))
      rwa [(𝕃).FV.sub_zero] at h
    have hpos : 0 < Module.finrank F ((𝕃).FV.sub (Fin.last (𝕃).FV.len)) :=
      by simpa [finrank_bot] using Submodule.finrank_lt_finrank_of_lt hlt
    have hle' := GGPData.gl2_finrank_le_one ((𝕃).FV.isotropic (Fin.last (𝕃).FV.len))
    simp only [Fin.val_last, hlen]; omega

/-- **(3c) Hypotheses of Axiom 1 at `gl2Data`** with the proper Borel `gl2Levi.P`, together with
an explicit Iwasawa pair built from `gl2GoodK` (no literature axiom). -/
theorem gl2_xi_le_sqrt_rho_hyps :
    (𝕃).FW.IsFull ∧ (𝕃).FV.IsFull ∧
      ∃ I : IwasawaPair ↥(𝔾).G, I.P = (𝔾).whittB (𝕃).FW (𝕃).FV := by
  refine ⟨gl2Levi_FW_isFull, gl2Levi_FV_isFull, ?_⟩
  refine ⟨{ P := (𝔾).whittB (𝕃).FW (𝕃).FV
            K := GGPData.gl2K
            isClosed_P := (𝔾).isClosed_whittB _ _
            isOpen_K := GGPData.gl2GoodK.isOpen
            isCompact_K := GGPData.gl2GoodK.isCompact
            mul_eq := GGPData.gl2_iwasawa (𝕃).FW (𝕃).FV }, rfl⟩

/-- **(4) (V) Axiom 2 for `L.M = ⊤` on any datum**, without any literature axiom:
given any `I : IwasawaPair ↥d.G` with `I.P = d.whittB FW0 FV0`, the pulled-back pair `IM` on `L.M`
satisfies the integral bound with `D' = D`, `C = 1`. -/
theorem exists_iwasawaPair_integral_oppU_xi_le_of_M_eq_top (d : GGPData F) (L : d.FlagLeviDatum)
    (hM : L.M = ⊤) (hUopp : L.opp.U = ⊥)
    (FW0 : IsotropicFlag d.QW) (FV0 : IsotropicFlag d.QV)
    (I : IwasawaPair ↥d.G) (hIP : I.P = d.whittB FW0 FV0) :
    ∃ (I' : IwasawaPair ↥d.G) (_ : I'.P = d.whittB FW0 FV0)
      (IM : IwasawaPair ↥L.M) (_ : IM.P = (d.whittB FW0 FV0).subgroupOf L.M)
      (b : Module.Basis (Fin (Module.finrank F d.ambient)) F d.ambient),
      ∀ D : ℕ, ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ m : ↥L.M,
        Integrable (fun u : ↥L.opp.U =>
            I'.xi ((m : ↥d.G) * (u : ↥d.G)) *
              ((1 + Real.log (entryMaxNorm b d.G ((m : ↥d.G) * (u : ↥d.G)))) ^ D')⁻¹)
          (Measure.haar : Measure ↥L.opp.U) ∧
        (Real.sqrt (Measure.modularCharacter
            (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ))⁻¹ *
          ∫ u : ↥L.opp.U,
            I'.xi ((m : ↥d.G) * (u : ↥d.G)) *
              ((1 + Real.log (entryMaxNorm b d.G ((m : ↥d.G) * (u : ↥d.G)))) ^ D')⁻¹
            ∂(Measure.haar : Measure ↥L.opp.U) ≤
          C * IM.xi m * ((1 + Real.log (entryMaxNorm b d.G (m : ↥d.G))) ^ D)⁻¹ := by
  let eM : ↥L.M ≃ₜ* ↥d.G :=
    { toFun := Subtype.val
      invFun := fun g => ⟨g, hM.symm ▸ trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  have hP_top : L.P = ⊤ := eq_top_iff.2 (hM ▸ L.isLevi.le)
  let eP : ↥L.P ≃ₜ* ↥d.G :=
    { toFun := Subtype.val
      invFun := fun g => ⟨g, hP_top.symm ▸ trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  have hδ1 : ∀ m : ↥L.M,
      Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) = 1 := fun m => by
    rw [modularCharacter_map_continuousMulEquiv eP,
      modularCharacter_eq_one_of_isMulRightInvariant]
  have : Subsingleton ↥L.opp.U :=
    ⟨fun a b => Subtype.ext (by
      have ha : (a : ↥d.G) = 1 := by simpa [hUopp] using a.property
      have hb : (b : ↥d.G) = 1 := by simpa [hUopp] using b.property
      rw [ha, hb])⟩
  have hvol : (Measure.haar : Measure ↥L.opp.U).real Set.univ = 1 :=
    haar_univ_eq_one_of_subsingleton'
  let IM : IwasawaPair ↥L.M := iwasawaPairComapEquiv eM I
  have hIMP : IM.P = (d.whittB FW0 FV0).subgroupOf L.M := by
    ext m
    change (m : ↥d.G) ∈ I.P ↔ (m : ↥d.G) ∈ d.whittB FW0 FV0
    rw [hIP]
  refine ⟨I, hIP, IM, hIMP, Module.finBasis F d.ambient, fun D => ⟨D, 1, one_pos, fun m => ?_⟩⟩
  have hconst : ∀ u : ↥L.opp.U,
      I.xi ((m : ↥d.G) * (u : ↥d.G)) *
        ((1 + Real.log (entryMaxNorm (Module.finBasis F d.ambient) d.G
            ((m : ↥d.G) * (u : ↥d.G)))) ^ D)⁻¹ =
      I.xi (m : ↥d.G) *
        ((1 + Real.log (entryMaxNorm (Module.finBasis F d.ambient) d.G (m : ↥d.G))) ^ D)⁻¹ := by
    intro u
    have hu : (u : ↥d.G) = 1 := by simpa [hUopp] using u.property
    rw [hu, mul_one]
  refine ⟨?_, ?_⟩
  · simp_rw [hconst]
    have : IsFiniteMeasure (Measure.haar : Measure ↥L.opp.U) := inferInstance
    exact integrable_const _
  · simp_rw [hconst, hδ1]
    rw [integral_const, smul_eq_mul, hvol, one_mul,
      NNReal.coe_one, Real.sqrt_one, inv_one, one_mul, one_mul,
      iwasawaPairComapEquiv_xi eM I m]
    rfl

/-- Every flag Levi datum at `toyD` has `L.M = ⊤` and `L.opp.U = ⊥`. -/
private theorem toyD_flagLevi_M_eq_top_and_oppU_eq_bot (L : (𝕋).FlagLeviDatum) :
    L.M = ⊤ ∧ L.opp.U = ⊥ := by
  have hlen0 : ∀ {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {Q : QuadraticForm F V} (Fl : IsotropicFlag Q), wittIndex Q = 0 → Fl.len = 0 := by
    intro V _ _ _ Q Fl h0
    have hle : Module.finrank F (Fl.sub (Fin.last Fl.len)) ≤ wittIndex Q :=
      le_csSup (wittIndex_bdd Q) ⟨_, Fl.isotropic (Fin.last Fl.len), rfl⟩
    have hge : Fl.len ≤ Module.finrank F (Fl.sub (Fin.last Fl.len)) := by
      have : ∀ k : ℕ, (hk : k ≤ Fl.len) → k ≤ Module.finrank F (Fl.sub ⟨k, by omega⟩) := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hlt := Submodule.finrank_lt_finrank_of_lt
            (Fl.strictMono (show (⟨k, by omega⟩ : Fin (Fl.len + 1)) < ⟨k + 1, by omega⟩ from
              Fin.mk_lt_mk.2 (Nat.lt_succ_self k)))
          have := ih (by omega)
          omega
      exact this Fl.len le_rfl
    omega
  have hM_of_zero : ∀ (L' : (𝕋).FlagLeviDatum), L'.M = ⊤ := fun L' => by
    have hW0 : L'.FW.len = 0 := hlen0 L'.FW toyData_wittIndex_QW
    have hV0 : L'.FV.len = 0 := hlen0 L'.FV toyData_wittIndex_QV
    have hwtW0 : ∀ i, L'.wtW i = 0 := fun i => by
      have h1 := L'.hsW.wt_le i
      have h2 := L'.hsW.neg_len_le i
      omega
    have hwtV0 : ∀ i, L'.wtV i = 0 := fun i => by
      have h1 := L'.hsV.wt_le i
      have h2 := L'.hsV.neg_len_le i
      omega
    ext g
    simp only [Subgroup.mem_top, iff_true]
    change (𝕋).fst g ∈ flagLevi L'.bW L'.wtW ∧ (𝕋).snd g ∈ flagLevi L'.bV L'.wtV
    rw [mem_flagLevi_iff, mem_flagLevi_iff]
    exact ⟨fun i j hne => (hne (by rw [hwtW0, hwtW0])).elim,
      fun i j hne => (hne (by rw [hwtV0, hwtV0])).elim⟩
  refine ⟨hM_of_zero L, ?_⟩
  have hMopp : L.opp.M = ⊤ := hM_of_zero L.opp
  have hinf := L.opp.isLevi.inf_eq_bot
  rwa [hMopp, top_inf_eq] at hinf

/-- **(5) (V) Axiom 2 at `toyD`**, completely axiom-free (`D' = D`, `C = 1`). -/
theorem toyD_exists_iwasawaPair_integral_oppU_xi_le (L : (𝕋).FlagLeviDatum)
    (_ : (𝕋).whittB (emptyFlag _) (emptyFlag _) ≤ L.P) :
    (emptyFlag (𝕋).QW).IsFull ∧ (emptyFlag (𝕋).QV).IsFull ∧
      ∃ (I : IwasawaPair ↥(𝕋).G) (_ : I.P = (𝕋).whittB (emptyFlag _) (emptyFlag _))
        (IM : IwasawaPair ↥L.M)
        (_ : IM.P = ((𝕋).whittB (emptyFlag _) (emptyFlag _)).subgroupOf L.M)
        (b : Module.Basis (Fin (Module.finrank F (𝕋).ambient)) F (𝕋).ambient),
        ∀ D : ℕ, ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ m : ↥L.M,
          Integrable (fun u : ↥L.opp.U =>
              I.xi ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)) *
                ((1 + Real.log (entryMaxNorm b (𝕋).G ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)))) ^ D')⁻¹)
            (Measure.haar : Measure ↥L.opp.U) ∧
          (Real.sqrt (Measure.modularCharacter
              (⟨(m : ↥(𝕋).G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ))⁻¹ *
            ∫ u : ↥L.opp.U,
              I.xi ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)) *
                ((1 + Real.log (entryMaxNorm b (𝕋).G ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)))) ^ D')⁻¹
              ∂(Measure.haar : Measure ↥L.opp.U) ≤
            C * IM.xi m * ((1 + Real.log (entryMaxNorm b (𝕋).G (m : ↥(𝕋).G))) ^ D)⁻¹ := by
  obtain ⟨hM, hUopp⟩ := toyD_flagLevi_M_eq_top_and_oppU_eq_bot L
  exact ⟨toyD_xi_sq_integrable_hyps.1, toyD_xi_sq_integrable_hyps.2.1,
    exists_iwasawaPair_integral_oppU_xi_le_of_M_eq_top (𝕋) L hM hUopp _ _
      toyXiPair toyD_xi_sq_integrable_hyps.2.2.symm⟩

/-- **(6) Hypotheses of Axiom 2 at `gl2Data`** for the proper Levi `gl2Levi` with `hP0 = le_rfl`,
together with `gl2Levi.opp.U ≠ ⊥` (witnessed by `gl2Nbar 1`, completely axiom-free). -/
theorem gl2_integral_oppU_hyps_and_noncompact_oppU :
    (𝕃).FW.IsFull ∧ (𝕃).FV.IsFull ∧
      (𝔾).whittB (𝕃).FW (𝕃).FV ≤ (𝕃).toFlagLeviDatum.P ∧
      (𝕃).toFlagLeviDatum.opp.U ≠ ⊥ := by
  refine ⟨gl2Levi_FW_isFull, gl2Levi_FV_isFull, le_rfl, fun hbot => ?_⟩
  have hmem : GGPData.gl2Nbar (1 : F) ∈ (𝕃).toFlagLeviDatum.opp.U :=
    GGPData.gl2_nbar_mem_whittU (1 : F)
  rw [hbot, Subgroup.mem_bot] at hmem
  have h2 := GGPData.gl2_nbar_inv_two (1 : F)
  rw [hmem, map_one, inv_one, map_one] at h2
  have h0 : GGPData.gl2Basis.repr (GGPData.gl2Basis (F := F) 2) 1 =
      GGPData.gl2Basis.repr
        (GGPData.gl2Basis (F := F) 2 - (1 : F) • GGPData.gl2Basis 1 -
          (1 : F) ^ 2 • GGPData.gl2Basis 0) 1 := congrArg (fun v => GGPData.gl2Basis.repr v 1) h2
  simp at h0

/-- **(7) (C) Joint model for all three `Ξ` axioms at `toyD`**, completely axiom-free:
one witness simultaneously satisfies `exists_iwasawaPair_xi_sq_integrable`,
`exists_iwasawaPair_xi_le_sqrt_rho`, and `exists_iwasawaPair_integral_oppU_xi_le` at `toyD`. -/
theorem toyD_joint_all_three_xi_axioms (L : (𝕋).FlagLeviDatum) :
    ∃ (I : IwasawaPair ↥(𝕋).G) (_ : I.P = (𝕋).whittB (emptyFlag _) (emptyFlag _))
      (IM : IwasawaPair ↥L.M)
      (_ : IM.P = ((𝕋).whittB (emptyFlag _) (emptyFlag _)).subgroupOf L.M)
      (b : Module.Basis (Fin (Module.finrank F (𝕋).ambient)) F (𝕋).ambient),
      (∃ D : ℕ, Integrable (fun g : ↥(𝕋).G =>
          I.xi g ^ 2 * ((1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ D)⁻¹)
        (Measure.haar : Measure ↥(𝕋).G)) ∧
      (∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ g : ↥(𝕋).G,
          I.xi g ≤ C * Real.sqrt (I.rho g) * (1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ D) ∧
      (∀ D : ℕ, ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ m : ↥L.M,
        Integrable (fun u : ↥L.opp.U =>
            I.xi ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)) *
              ((1 + Real.log (entryMaxNorm b (𝕋).G ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)))) ^ D')⁻¹)
          (Measure.haar : Measure ↥L.opp.U) ∧
        (Real.sqrt (Measure.modularCharacter
            (⟨(m : ↥(𝕋).G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ))⁻¹ *
          ∫ u : ↥L.opp.U,
            I.xi ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)) *
              ((1 + Real.log (entryMaxNorm b (𝕋).G ((m : ↥(𝕋).G) * (u : ↥(𝕋).G)))) ^ D')⁻¹
            ∂(Measure.haar : Measure ↥L.opp.U) ≤
          C * IM.xi m * ((1 + Real.log (entryMaxNorm b (𝕋).G (m : ↥(𝕋).G))) ^ D)⁻¹) := by
  have hP0 : (𝕋).whittB (emptyFlag _) (emptyFlag _) ≤ L.P := by
    obtain ⟨hM, _⟩ := toyD_flagLevi_M_eq_top_and_oppU_eq_bot L
    have hPtop : L.P = ⊤ := eq_top_iff.2 (hM ▸ L.isLevi.le)
    rw [hPtop]
    exact le_top
  obtain ⟨_, _, I, hIP, IM, hIM, b, h2⟩ := toyD_exists_iwasawaPair_integral_oppU_xi_le L hP0
  have hI_top : I.P = ⊤ := hIP.trans toyD_xi_sq_integrable_hyps.2.2
  have hI_one : ∀ g : ↥(𝕋).G, I.rho g = 1 ∧ I.xi g = 1 :=
    rho_eq_one_and_xi_eq_one_of_P_eq_top I hI_top
  refine ⟨I, hIP, IM, hIM, b, ?_, ⟨1, 0, one_pos, fun g => by
      rw [(hI_one g).1, (hI_one g).2, Real.sqrt_one, pow_zero, mul_one, mul_one]⟩, h2⟩
  obtain ⟨C', hC', hσ⟩ := logNorm_equiv_entryMaxNorm b (𝕋).G
  refine ⟨4, ((toyD_integrable_logNorm_rpow_neg (F := F) (d := 4) (by norm_num)).const_mul
    (C' ^ 4)).mono' ?_ (Filter.Eventually.of_forall fun g => ?_)⟩
  · have hc : Continuous fun g : ↥(𝕋).G => 1 + Real.log (entryMaxNorm b (𝕋).G g) :=
      continuous_const.add ((continuous_entryMaxNorm b (𝕋).G).log fun g =>
        (zero_lt_one.trans_le (one_le_entryMaxNorm b (𝕋).G g)).ne')
    exact ((I.continuous_xi.pow 2).mul ((hc.pow 4).inv₀ fun g =>
      (pow_pos (by linarith [Real.log_nonneg (one_le_entryMaxNorm b (𝕋).G g)]) 4).ne'))
      |>.aestronglyMeasurable
  · have hσ1 := one_le_logNorm (F := F) (𝕋).G g
    have hE1 : 1 ≤ 1 + Real.log (entryMaxNorm b (𝕋).G g) := by
      linarith [Real.log_nonneg (one_le_entryMaxNorm b (𝕋).G g)]
    have h4 : logNorm F (𝕋).G g ^ (4 : ℝ) = logNorm F (𝕋).G g ^ (4 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (logNorm F (𝕋).G g) 4
    rw [(hI_one g).2, one_pow, one_mul, Real.rpow_neg (by linarith), h4,
      Real.norm_of_nonneg (by positivity)]
    have hle : logNorm F (𝕋).G g ^ 4 ≤ C' ^ 4 * (1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (hσ g).1 4
    have hp : 0 < logNorm F (𝕋).G g ^ 4 := by positivity
    have hq : 0 < (1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ 4 := by positivity
    calc ((1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ 4)⁻¹
        = ((1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ 4)⁻¹ *
            (logNorm F (𝕋).G g ^ 4 * (logNorm F (𝕋).G g ^ 4)⁻¹) := by
          rw [mul_inv_cancel₀ hp.ne', mul_one]
      _ ≤ ((1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ 4)⁻¹ *
            (C' ^ 4 * (1 + Real.log (entryMaxNorm b (𝕋).G g)) ^ 4 *
              (logNorm F (𝕋).G g ^ 4)⁻¹) := by gcongr
      _ = C' ^ 4 * (logNorm F (𝕋).G g ^ 4)⁻¹ := by field_simp

/-- **(9) Non-vacuity of Axiom 2's Levi Iwasawa pair `IM`**: for every datum `d`, flag Levi
datum `L`, and full flags `(FW0, FV0)` with `d.whittB FW0 FV0 ≤ L.P`, there exists an
`IwasawaPair ↥L.M` with `IM.P = (d.whittB FW0 FV0).subgroupOf L.M` (from
`GGPData.FlagLeviDatum.exists_iwasawaPair_of_le`, using `tits_iwasawa_specialStab`). -/
theorem exists_iwasawaPair_levi_check (d : GGPData F) (L : d.FlagLeviDatum)
    (FW0 : IsotropicFlag d.QW) (FV0 : IsotropicFlag d.QV)
    (hW0 : FW0.IsFull) (hV0 : FV0.IsFull) (hP0 : d.whittB FW0 FV0 ≤ L.P) :
    ∃ (IM : IwasawaPair ↥L.M), IM.P = (d.whittB FW0 FV0).subgroupOf L.M := by
  obtain ⟨_, _, _, _, IM, hIM, -⟩ := L.exists_iwasawaPair_of_le FW0 FV0 hW0 hV0 hP0
  exact ⟨IM, hIM⟩

end GSpinGGP.AxiomRedTeam
