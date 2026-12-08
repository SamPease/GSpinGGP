/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentGlue
import GSpinGGP.TraceFormula.Geometric
import GSpinGGP.TraceFormula.GoodNhdAwayH

/-!
# The limit `m_geom` and its linearity, and what rests on them

The existence of `lim_{s → 0⁺} m_{geom,s}(θ)` for `θ ∈ QC(G(F), χ)` (Thesis Prop 12.1.1(i),
(12.1.4)) is proved by the thesis's induction on `dim G` in `TraceFormula/DescentGlue.lean`,
which builds on `MGeom.lean`, `Spectral.lean` and `Geometric.lean`.  The statements below use that
limit, so they come after it:

* §1 `tendsto_mGeomS_of_mem_QC` and the linearity of `m_geom` on `QCfin d` (`tendsto_mGeomS`,
  `mGeom_add`, `mGeom_smul`, `mGeom_finset_sum_of_mem`; the setting is `MGeom.lean`);
* §2 the spectral statements that use the linearity of `m_geom` (Thesis Prop 7.4.1(i); the
  setting is `Spectral.lean`);
* §3 the existence of `J_qc` (Thesis Prop 12.2.3) and §4 the geometric expansion away from `1`
  (Thesis Prop 12.3.1); the setting is `Geometric.lean`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-! ## 1. The limit `m_geom` and its linearity (Thesis Prop 12.1.1(i)) -/

section Convergence

/-- **Thesis Prop 12.1.1(i), (12.1.4): the limit `lim_{s → 0⁺} m_{geom,s}(θ)` exists for
`θ ∈ QC(G(F), χ)`** (BP Astérisque 418, Prop 11.2.1(i)).  The thesis's proof
is an induction on `dim G`: away from `1` by semisimple descent to `G_x = G'_x × G''_x`
((12.1.6)–(12.1.8), BP Lemma 11.1.1, BP Prop 4.4.1(v), the uniform boundedness principle,
BP Appendix A), near `1` by descent to the Lie algebra and homogeneity ((12.1.9)–(12.1.15), BP
Lemma 11.1.2 and Lemma B.1.2(ii)).  Status: proved, as `tendsto_mGeomS_of_mem_QC_of_descent`
(`TraceFormula/DescentGlue.lean`). -/
theorem tendsto_mGeomS_of_mem_QC {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_mem_QC_of_descent ψ d hθ

/-- The elements of `QCfin d` for which `lim_{s → 0⁺} m_{geom,s}` exists: a submodule (by
`mGeomS_add_of_mem_qcGood`, `mGeomS_smul_of_isQuasiCharacter`) containing every `QC d χ`
(`tendsto_mGeomS_of_mem_QC`), hence equal to `QCfin d`. -/
def qcLim : Submodule ℂ (↥d.G → ℂ) where
  carrier := {θ | θ ∈ QCfin d ∧ ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)}
  add_mem' := fun {θ₁ θ₂} h₁ h₂ => by
    obtain ⟨h₁, L₁, hL₁⟩ := h₁
    obtain ⟨h₂, L₂, hL₂⟩ := h₂
    refine ⟨add_mem h₁ h₂, L₁ + L₂, (hL₁.add hL₂).congr' ?_⟩
    exact eventually_nhdsWithin_of_forall fun s hs => (mGeomS_add_of_mem_qcGood ψ d
      (QCfin_le_qcGood ψ d h₁) (QCfin_le_qcGood ψ d h₂) hs).symm
  zero_mem' := ⟨zero_mem _, 0, tendsto_const_nhds.congr' (Eventually.of_forall fun s =>
    (mGeomS_zero ψ d s).symm)⟩
  smul_mem' := fun c θ h => by
    obtain ⟨h, L, hL⟩ := h
    refine ⟨Submodule.smul_mem _ c h, c * L, (hL.const_mul c).congr' ?_⟩
    exact Eventually.of_forall fun s => (mGeomS_smul_of_isQuasiCharacter ψ d c
      (isQuasiCharacter_of_mem_QCfin d h ψ) s).symm

theorem QCfin_le_qcLim : QCfin d ≤ qcLim ψ d :=
  iSup_le fun _ _ hθ => ⟨mem_QCfin_of_mem_QC d hθ, tendsto_mGeomS_of_mem_QC ψ d hθ⟩

end Convergence

/-- **Thesis Prop 12.1.1(i), existence of the limit** (BP Prop 11.2.1,
Lemma B.1.2): for `θ ∈ QCfin d` the limit `m_geom(θ) = lim_{s → 0⁺} m_{geom,s}(θ)` exists.
(The thesis states it for `θ ∈ QC(G(F), χ)`; for finite sums over central characters it follows
from `mGeomS_add`.)  Status: proved from the single-`χ` limit `tendsto_mGeomS_of_mem_QC`
and the additivity `mGeomS_add_of_mem_qcGood` (`MGeom.lean`), via the submodule `qcLim`. -/
theorem tendsto_mGeomS {θ : ↥d.G → ℂ} (hθ : θ ∈ QCfin d) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  exact (QCfin_le_qcLim ψ d hθ).2

/-- `m_{geom,s}(θ) → m_geom(θ)` as `s → 0⁺`, for `θ ∈ QCfin d`. -/
theorem tendsto_mGeomS_mGeom {θ : ↥d.G → ℂ} (hθ : θ ∈ QCfin d) :
    Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 (mGeom ψ d θ)) := by
  obtain ⟨L, hL⟩ := tendsto_mGeomS ψ d hθ
  rwa [mGeom, hL.limUnder_eq]

/-- **`m_geom` is additive on `QCfin d`** (Thesis Prop 12.1.1(i), "`m_geom` is a linear form"). -/
theorem mGeom_add {θ₁ θ₂ : ↥d.G → ℂ} (h₁ : θ₁ ∈ QCfin d) (h₂ : θ₂ ∈ QCfin d) :
    mGeom ψ d (θ₁ + θ₂) = mGeom ψ d θ₁ + mGeom ψ d θ₂ := by
  have hsum := (tendsto_mGeomS_mGeom ψ d h₁).add (tendsto_mGeomS_mGeom ψ d h₂)
  have heq : (fun s => mGeomS ψ d θ₁ s + mGeomS ψ d θ₂ s) =ᶠ[𝓝[>] (0 : ℝ)]
      mGeomS ψ d (θ₁ + θ₂) :=
    eventually_nhdsWithin_of_forall fun s hs => (mGeomS_add ψ d h₁ h₂ hs).symm
  exact tendsto_nhds_unique (tendsto_mGeomS_mGeom ψ d (add_mem h₁ h₂)) (hsum.congr' heq)

/-- **`m_geom` is homogeneous on `QCfin d`.** -/
theorem mGeom_smul (c : ℂ) {θ : ↥d.G → ℂ} (hθ : θ ∈ QCfin d) :
    mGeom ψ d (c • θ) = c * mGeom ψ d θ := by
  have hlim := (tendsto_mGeomS_mGeom ψ d hθ).const_mul c
  have heq : (fun s => c * mGeomS ψ d θ s) =ᶠ[𝓝[>] (0 : ℝ)] mGeomS ψ d (c • θ) :=
    eventually_nhdsWithin_of_forall fun s hs => (mGeomS_smul ψ d c hθ hs).symm
  exact tendsto_nhds_unique (tendsto_mGeomS_mGeom ψ d (Submodule.smul_mem _ c hθ))
    (hlim.congr' heq)

/-- **`m_geom` of a finite sum** of elements of `QCfin d`. -/
theorem mGeom_finset_sum_of_mem {ι : Type*} (s : Finset ι) (θ : ι → ↥d.G → ℂ)
    (h : ∀ i ∈ s, θ i ∈ QCfin d) :
    mGeom ψ d (∑ i ∈ s, θ i) = ∑ i ∈ s, mGeom ψ d (θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using mGeom_smul ψ d 0 (Submodule.zero_mem (QCfin d))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      mGeom_add ψ d (h i (Finset.mem_insert_self i s))
        (Submodule.sum_mem _ fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-! ## 2. The spectral side: `m_geom` of a virtual representation, Thesis Prop 7.4.1(i) -/

/-- `vMGeom(Π) = m_geom(θ_Π)` (Thesis §7.2, "`m_geom(π) = m_geom(θ_π)` for all
`π ∈ R_temp(G,χ)`"): the linear extension of `π ↦ m_geom(θ_π)` agrees with `m_geom` of the
character, by the linearity of `m_geom` on `QCfin` (Thesis Prop 12.1.1(i); `mGeom_add`,
`mGeom_smul`) and `θ_π ∈ QC(G, η⁻¹)` (`charG_mem_QC`). -/
theorem vMGeom_eq_mGeom_vChar {η : CentralCharOn d} (P : VirtualTemp d η) :
    vMGeom ψ d P = mGeom ψ d (vChar d P) := by
  induction P using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    have := mGeom_smul ψ d 0 (Submodule.zero_mem (QCfin d))
    rw [zero_smul, zero_mul] at this
    exact this.symm
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, mGeom_add ψ d (mem_QCfin_of_mem_QC d (vChar_mem_QC d P))
      (mem_QCfin_of_mem_QC d (vChar_mem_QC d Q))]
  | single c a =>
    rw [vMGeom_single, vChar_single,
      mGeom_smul ψ d a (mem_QCfin_of_mem_QC d (charG_mem_QC d c.isTempCC_rep))]

/-- **The defect vanishes on properly induced virtual representations** (Thesis
Prop 7.4.1(i), extended linearly).  On a generator `Π` with
`θ_Π = θ_{i_Q^G σ}` on `G_reg(F)`: `m(Π) = m(i_Q^G σ)` (`hc_vMult_eq_mult_parInd`),
`m_geom(Π) = m_geom(θ_Π) = m_geom(θ_{i_Q^G σ})` (`vMGeom_eq_mGeom_vChar`,
`mGeom_congr_regularSet`), and the two agree by `mult_parInd_eq_mGeom`. -/
theorem defect_eq_zero_of_mem_Rind (h : HYP ψ d) (η : CentralCharOn d) {P : VirtualTemp d η}
    (hP : P ∈ d.Rind η) : defect ψ d P = 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨D, hD, hPD⟩ := hP
    rw [defect, LinearMap.sub_apply, hc_vMult_eq_mult_parInd ψ d η D hD P hPD,
      vMGeom_eq_mGeom_vChar, mGeom_congr_regularSet ψ d hPD, mult_parInd_eq_mGeom ψ d h η D hD,
      sub_self]
  | zero => exact map_zero _
  | add P Q _ _ hP hQ => rw [map_add, hP, hQ, add_zero]
  | smul a P _ hP => rw [map_smul, hP, smul_zero]

/-- **The defect vanishes on `R_ind(G, χ)`, characterized on the elliptic set** (Thesis
Prop 7.4.1(i); Arthur, Acta Math. 171 (1993); BP §2.7, (2.7.1); van Dijk's
formula, BP (3.4.2)/(3.4.3)).  Assume (HYP).  If `θ_P = 0` on `G_ell,reg(F)`, then
`m(P) = m_geom(P)`.

Derivation: `R_ind(G,χ) = {P : θ_P = 0 on G_ell,reg(F)}` ("⊆" van Dijk, "⊇" linear independence
of the elliptic characters, A93), and the defect vanishes on `R_ind(G,χ)` by Thesis Prop 7.4.1(i)
(Thesis Cor 9.5.1, Thesis Lemma 7.3.1 = Luo Lemma 7.2.2 for GSpin, BP (3.4.3),
BP Prop 4.8.1(i), Zelevinsky 1980 Thm 9.7, and (HYP) for the Levi datum).
Status: **proved** from `arthur_mem_Rind_of_vChar_ell` (ASSUME) and
`defect_eq_zero_of_mem_Rind` (proved here from the sorries of §2). -/
theorem defect_eq_zero_of_vChar_eq_zero_ell (h : HYP ψ d) (η : CentralCharOn d)
    (P : VirtualTemp d η) (hP : ∀ x ∈ d.ellRegSet, vChar d P x = 0) : defect ψ d P = 0 :=
  defect_eq_zero_of_mem_Rind ψ d h η (arthur_mem_Rind_of_vChar_ell d η P hP)

/-! ## 3. Existence and uniqueness of `J_qc` (Thesis Prop 12.2.3) -/

private theorem distribJ_zero : distribJ d ψ (0 : ↥d.G → ℂ) = 0 := by
  have := GGPData.distribJ_smul d ψ 0 (0 : ↥d.G → ℂ)
  simpa using this

private theorem mGeom_zero : mGeom ψ d (0 : ↥d.G → ℂ) = 0 := by
  have := mGeom_smul ψ d 0 (Submodule.zero_mem (QCfin d))
  simpa using this

section Existence

variable (χ : CentralCharOn d)

/-- **`J(f) − m_geom(θ_f)` only depends on `θ_f` on `G_ell,reg(F)`** (Thesis Prop 7.4.1(ii)):
both sides are the defect of a virtual representation with character `θ_f` on the elliptic set
(`exists_virtual_spectral_ell`), and the defect vanishes on characters vanishing there
(`defect_eq_zero_of_vChar_eq_zero_ell`). -/
theorem distribJ_sub_mGeom_eq_of_eqOn_ell (h : HYP ψ d) {f f' : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) (hf' : f' ∈ ScuspTestFn d χ)
    (he : Set.EqOn (thetaF d f) (thetaF d f') d.ellRegSet) :
    distribJ d ψ f - mGeom ψ d (thetaF d f) = distribJ d ψ f' - mGeom ψ d (thetaF d f') := by
  have hf₁ : f ∈ ScuspTestFn d χ.inv.inv := by rwa [CentralCharOn.inv_inv]
  have hf₁' : f' ∈ ScuspTestFn d χ.inv.inv := by rwa [CentralCharOn.inv_inv]
  obtain ⟨P, hP, hJ⟩ := exists_virtual_spectral_ell ψ d h χ.inv hf₁
  obtain ⟨P', hP', hJ'⟩ := exists_virtual_spectral_ell ψ d h χ.inv hf₁'
  have h0 := defect_eq_zero_of_vChar_eq_zero_ell ψ d h χ.inv (P - P') fun x hx => by
    rw [map_sub, Pi.sub_apply, hP x hx, hP' x hx, he hx, sub_self]
  rw [hJ, hJ', ← sub_eq_zero, ← map_sub, h0]

/-- `jqcFun` may be computed with any `f` with `θ_f = θ` on `G_ell,reg(F)`. -/
theorem jqcFun_eq (h : HYP ψ d) (θ : ↥(QC d χ)) {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ)
    (he : Set.EqOn (thetaF d f) θ d.ellRegSet) :
    jqcFun ψ d χ θ = mGeom ψ d θ + (distribJ d ψ f - mGeom ψ d (thetaF d f)) := by
  obtain ⟨hf₀, he₀⟩ := (exists_scusp_eqOn_ell d χ θ.2).choose_spec
  unfold jqcFun
  rw [distribJ_sub_mGeom_eq_of_eqOn_ell ψ d χ h hf₀ hf fun x hx => (he₀ hx).trans (he hx).symm]

theorem jqcFun_add (h : HYP ψ d) (θ₁ θ₂ : ↥(QC d χ)) :
    jqcFun ψ d χ (θ₁ + θ₂) = jqcFun ψ d χ θ₁ + jqcFun ψ d χ θ₂ := by
  obtain ⟨f₁, hf₁, e₁⟩ := exists_scusp_eqOn_ell d χ θ₁.2
  obtain ⟨f₂, hf₂, e₂⟩ := exists_scusp_eqOn_ell d χ θ₂.2
  have hf := add_mem_scuspTestFn d χ hf₁ hf₂
  have hθ := thetaF_add d χ hf₁ hf₂
  have e : Set.EqOn (thetaF d (f₁ + f₂)) ((θ₁ + θ₂ : ↥(QC d χ)) : ↥d.G → ℂ) d.ellRegSet := by
    intro x hx
    rw [hθ (d.ellRegSet_subset_regularSet hx)]
    simp [e₁ hx, e₂ hx]
  -- rewrite the sum first: matching `jqcFun θ₁` against `jqcFun (θ₁ + θ₂)` is an expensive failure
  rw [jqcFun_eq ψ d χ h (θ₁ + θ₂) hf e, jqcFun_eq ψ d χ h θ₁ hf₁ e₁,
    jqcFun_eq ψ d χ h θ₂ hf₂ e₂]
  have h1 := GGPData.distribJ_add d χ ψ f₁ f₂ hf₁ hf₂
  have h2 : mGeom ψ d (thetaF d (f₁ + f₂)) =
      mGeom ψ d (thetaF d f₁) + mGeom ψ d (thetaF d f₂) :=
    (mGeom_congr_regularSet ψ d hθ).trans (mGeom_add ψ d
      (mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ hf₁))
      (mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ hf₂)))
  have h3 : mGeom ψ d ((θ₁ + θ₂ : ↥(QC d χ)) : ↥d.G → ℂ) = mGeom ψ d θ₁ + mGeom ψ d θ₂ :=
    mGeom_add ψ d (mem_QCfin_of_mem_QC d θ₁.2) (mem_QCfin_of_mem_QC d θ₂.2)
  linear_combination h1 - h2 + h3

theorem jqcFun_smul (h : HYP ψ d) (c : ℂ) (θ : ↥(QC d χ)) :
    jqcFun ψ d χ (c • θ) = c * jqcFun ψ d χ θ := by
  obtain ⟨f, hf, e⟩ := exists_scusp_eqOn_ell d χ θ.2
  have hcf := smul_mem_scuspTestFn d χ c hf
  have hθ := thetaF_smul d χ c hf
  have e' : Set.EqOn (thetaF d (c • f)) ((c • θ : ↥(QC d χ)) : ↥d.G → ℂ) d.ellRegSet := by
    intro x hx
    rw [hθ (d.ellRegSet_subset_regularSet hx), Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      e hx]
  have h2 : mGeom ψ d (thetaF d (c • f)) = c * mGeom ψ d (thetaF d f) :=
    (mGeom_congr_regularSet ψ d hθ).trans
      (mGeom_smul ψ d c (mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ hf)))
  have h3 : mGeom ψ d ((c • θ : ↥(QC d χ)) : ↥d.G → ℂ) = c * mGeom ψ d θ :=
    mGeom_smul ψ d c (mem_QCfin_of_mem_QC d θ.2)
  rw [jqcFun_eq ψ d χ h (c • θ) hcf e', jqcFun_eq ψ d χ h θ hf e, GGPData.distribJ_smul d ψ c f,
    h2, h3]
  ring

/-- `J_qc` as a linear map (Thesis Prop 12.2.3; linear by `distribJ_add`, `thetaF_add`,
`mGeom_add` and their scalar versions). -/
def jqcLin (h : HYP ψ d) : ↥(QC d χ) →ₗ[ℂ] ℂ where
  toFun := jqcFun ψ d χ
  map_add' := jqcFun_add ψ d χ h
  map_smul' := jqcFun_smul ψ d χ h

/-- **Thesis Prop 12.2.3, existence**.
Assume (HYP).  Then `J` extends to a continuous linear form on `QC(G, χ⁻¹)` (Lean: `QC d χ`) with
`Supp(J_qc − m_geom) ⊆ G_ell` (see `IsJqc` for why not `Supp J_qc ⊆ G_ell`).
Formula: `J_qc(θ) = m_geom(θ) + Σ_{π ∈ 𝒳_ell(G,χ)} D(π)(m(π̄) − m_geom(π̄)) ∫_{Γ_ell(G)} D^G θ θ_π`.
Here: `J_qc(θ) = m_geom(θ) + (J(f) − m_geom(θ_f))` for any `f` with `θ_f = θ` on `G_ell,reg(F)`
(`jqcLin`), which is the same by Prop 7.4.1(ii); it avoids BP Cor 5.7.2(ii), Prop 4.8.1(ii) and
(2.7.2).  Continuity in the `p`-adic topology is compact support (`continuous_qc_of_local`).
Status: **proved** from `exists_qcCutoff_ellRegSet`, `exists_scusp_eqOn_ell` (both from BP Cor 5.7.2(i)),
`exists_qcCutoff_mGeom` (proved from the `InvariantSets` statements and `finite_gammaClass`),
`exists_virtual_spectral_ell`, `defect_eq_zero_of_vChar_eq_zero_ell`, and the linearity of
`m_geom`. -/
theorem exists_isJqc (h : HYP ψ d) (χ : CentralCharOn d) : ∃ J, IsJqc ψ d χ J := by
  refine ⟨jqcLin ψ d χ h, ⟨fun θ θ' he => ?_, fun f hf => ?_, ?_, fun θ hθ => ?_⟩⟩
  · obtain ⟨f, hf, e⟩ := exists_scusp_eqOn_ell d χ θ.2
    change jqcFun ψ d χ θ = jqcFun ψ d χ θ'
    rw [jqcFun_eq ψ d χ h θ hf e,
      jqcFun_eq ψ d χ h θ' hf fun x hx => (e hx).trans (he (d.ellRegSet_subset_regularSet hx)),
      mGeom_congr_regularSet ψ d he]
  · change distribJ d ψ f = jqcFun ψ d χ ⟨thetaF d f, thetaF_mem_QC d χ hf⟩
    rw [jqcFun_eq ψ d χ h _ hf fun _ _ => rfl]
    ring
  · obtain ⟨Ωe, hΩe, hell⟩ := exists_qcCutoff_ellRegSet d
    obtain ⟨Ωm, hΩm, hm⟩ := exists_qcCutoff_mGeom ψ d
    refine continuous_qc_of_local d χ _ (isQCCutoff_union d hΩe hΩm) fun θ hθ => ?_
    change jqcFun ψ d χ θ = 0
    rw [jqcFun_eq ψ d χ h θ (zero_mem_scuspTestFn d χ) fun x hx => by
        rw [thetaF_zero d (d.ellRegSet_subset_regularSet hx)]
        exact (hθ ⟨Or.inl (hell hx), d.ellRegSet_subset_regularSet hx⟩).symm,
      hm χ θ θ.2 (fun g hg => hθ ⟨Or.inr hg.1, hg.2⟩),
      mGeom_congr_regularSet ψ d (thetaF_zero d), mGeom_zero, distribJ_zero]
    ring
  · change jqcFun ψ d χ θ = mGeom ψ d θ
    rw [jqcFun_eq ψ d χ h θ (zero_mem_scuspTestFn d χ) fun x hx =>
        (thetaF_zero d (d.ellRegSet_subset_regularSet hx)).trans (hθ hx).symm,
      mGeom_congr_regularSet ψ d (thetaF_zero d), mGeom_zero, distribJ_zero]
    ring

end Existence

set_option maxHeartbeats 400000 in
/-- **Uniqueness of `J_qc`** (Thesis Prop 12.2.3, unicity; BP Cor 5.7.2(i)).  Two linear forms
with `IsJqc` agree: since `J − m_geom` only sees `θ` on `G_ell,reg(F)` (`eq_mGeom_of_eqOn_ell`),
`J(θ) = m_geom(θ) + J(f) − m_geom(θ_f)` for any `f` with `θ_f = θ` there (`exists_scusp_eqOn_ell`).
(Continuity gives a second proof, by cutting `θ` with a set of the projective system.) -/
theorem IsJqc.unique {χ : CentralCharOn d} {J J' : ↥(QC d χ) →ₗ[ℂ] ℂ} (hJ : IsJqc ψ d χ J)
    (hJ' : IsJqc ψ d χ J') : J = J' := by
  ext θ
  obtain ⟨f, hf, e⟩ := exists_scusp_eqOn_ell d χ θ.2
  obtain ⟨θf, hθf⟩ : ∃ θf : ↥(QC d χ), θf = ⟨thetaF d f, thetaF_mem_QC d χ hf⟩ := ⟨_, rfl⟩
  have hθfv : (θf : ↥d.G → ℂ) = thetaF d f := by rw [hθf]
  have hm : mGeom ψ d ((θ - θf : ↥(QC d χ)) : ↥d.G → ℂ) = mGeom ψ d θ - mGeom ψ d θf := by
    have e1 : ((θ - θf : ↥(QC d χ)) : ↥d.G → ℂ) = (θ : ↥d.G → ℂ) + (-1 : ℂ) • (θf : ↥d.G → ℂ) := by
      rw [Submodule.coe_sub, neg_one_smul, sub_eq_add_neg]
    have hq : (θf : ↥d.G → ℂ) ∈ QCfin d := mem_QCfin_of_mem_QC d θf.2
    rw [e1, mGeom_add ψ d (mem_QCfin_of_mem_QC d θ.2) (Submodule.smul_mem _ _ hq),
      mGeom_smul ψ d (-1) hq]
    ring
  have h0 : Set.EqOn ((θ - θf : ↥(QC d χ)) : ↥d.G → ℂ) 0 d.ellRegSet := fun x hx => by
    rw [Submodule.coe_sub, Pi.sub_apply, hθfv, e hx, sub_self, Pi.zero_apply]
  -- (`rw` would try to close goals by `rfl`, an expensive failing unfolding of `mGeom`)
  have k : J θ - J θf = mGeom ψ d θ - mGeom ψ d θf :=
    (map_sub J θ θf).symm.trans ((hJ.eq_mGeom_of_eqOn_ell _ h0).trans hm)
  have k' : J' θ - J' θf = mGeom ψ d θ - mGeom ψ d θf :=
    (map_sub J' θ θf).symm.trans ((hJ'.eq_mGeom_of_eqOn_ell _ h0).trans hm)
  have d1 : J θf = J' θf := by
    subst hθf
    exact (hJ.distribJ_eq f hf).symm.trans (hJ'.distribJ_eq f hf)
  rw [eq_add_of_sub_eq k, eq_add_of_sub_eq k', d1]

theorem isJqc_jqc (h : HYP ψ d) (χ : CentralCharOn d) : IsJqc ψ d χ (jqc ψ d χ) := by
  classical
  have hex := exists_isJqc ψ d h χ
  unfold jqc
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- **Under (HYP), `J(f)` depends only on `θ_f|_{G_reg}`** (Thesis Prop 12.2.3). -/
theorem distribJ_eq_of_thetaF_eqOn (h : HYP ψ d) (χ : CentralCharOn d) {f f' : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) (hf' : f' ∈ ScuspTestFn d χ)
    (he : Set.EqOn (thetaF d f) (thetaF d f') (regularSet d.G d.lie)) :
    distribJ d ψ f = distribJ d ψ f' := by
  have hJ := isJqc_jqc ψ d h χ
  rw [hJ.distribJ_eq f hf, hJ.distribJ_eq f' hf']
  exact hJ.congr_regularSet _ _ he

/-! ## 4. Localization away from `1` (Thesis Prop 12.3.1) -/

section Away

variable (χ : CentralCharOn d)

/-- **Away from the elliptic set the expansion is free** (the case of non-elliptic
points): if the invariant clopen `Ω` contains no
elliptic regular element, then `θ_f = 0` on `G_ell,reg(F)` for `f` supported in `Ω`, and
`J(f) = J_qc(θ_f) = m_geom(θ_f)` by `Supp(J_qc − m_geom) ⊆ G_ell` (`IsJqc.eq_mGeom_of_eqOn_ell`). -/
theorem isGeomGood_of_disjoint_ell (h : HYP ψ d) {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω)
    (hell : ∀ g ∈ Ω, g ∉ d.ellRegSet) : IsGeomGood ψ d χ Ω := by
  intro f hf hs
  have hJ := isJqc_jqc ψ d h χ
  rw [hJ.distribJ_eq f hf]
  refine hJ.eq_mGeom_of_eqOn_ell _ fun g hg => ?_
  exact thetaF_eq_zero_of_support_subset d χ hf hΩ hs g (d.ellRegSet_subset_regularSet hg)
    fun hgΩ => hell g hgΩ hg

/-- The good neighbourhoods of points that are not near-central (both cases). -/
theorem exists_isGeomGood_of_not_nearCentral (h : HYP ψ d) {c : ↥d.G}
    (hc : ¬ IsNearCentral d c) : ∃ Ω, IsInvariantClopen d Ω ∧ c ∈ Ω ∧ IsGeomGood ψ d χ Ω := by
  obtain ⟨Ω, hΩ, hcΩ, hor⟩ := exists_good_nhd_of_not_nearCentral ψ d χ h hc
  rcases hor with hell | hg
  · exact ⟨Ω, hΩ, hcΩ, isGeomGood_of_disjoint_ell ψ d χ h hΩ hell⟩
  · exact ⟨Ω, hΩ, hcΩ, hg⟩

/-- If `θ_f = 0` on `G_reg(F)`, the geometric expansion holds for `f` (both sides vanish; uses
(HYP) through `distribJ_eq_of_thetaF_eqOn`). -/
theorem geomAt_of_thetaF_eqOn_zero (h : HYP ψ d) {f : ↥d.G → ℂ} (hf : f ∈ ScuspTestFn d χ)
    (h0 : Set.EqOn (thetaF d f) 0 (regularSet d.G d.lie)) :
    distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  rw [distribJ_eq_of_thetaF_eqOn ψ d h χ hf (zero_mem_scuspTestFn d χ)
      (fun g hg => (h0 hg).trans (thetaF_zero d hg).symm),
    distribJ_zero, mGeom_congr_regularSet ψ d h0, mGeom_zero]

/-- **The partition of unity of Thesis Prop 12.3.1** (BP §11.6): if every `Ω i` is invariant clopen
and either good or a set where `θ` vanishes, and `θ_f` is supported (on `G_reg(F)`) in
`⋃_{i ∈ s} Ω i` and inside the support of `θ`, then `J(f) = m_geom(θ_f)`.  Induction on `s`,
cutting `f` by `Ω i` (`exists_scusp_cut`). -/
theorem geomAt_glue (h : HYP ψ d) {ι : Type*} (Ω : ι → Set ↥d.G)
    (hΩ : ∀ i, IsInvariantClopen d (Ω i)) (θ : ↥d.G → ℂ)
    (hgood : ∀ i, IsGeomGood ψ d χ (Ω i) ∨ ∀ g ∈ Ω i, g ∈ regularSet d.G d.lie → θ g = 0)
    (s : Finset ι) : ∀ f ∈ ScuspTestFn d χ,
      (∀ g ∈ regularSet d.G d.lie, thetaF d f g ≠ 0 → θ g ≠ 0 ∧ g ∈ ⋃ i ∈ s, Ω i) →
      distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hs
    refine geomAt_of_thetaF_eqOn_zero ψ d χ h hf fun g hg => ?_
    by_contra hne
    simpa using (hs g hg hne).2
  | insert i s _ ih =>
    intro f hf hs
    obtain ⟨f₁, hf₁, hsupp, hθ₁⟩ := exists_scusp_cut d χ hf (hΩ i)
    have hf₂ : f - f₁ ∈ ScuspTestFn d χ := sub_mem_scuspTestFn d χ hf hf₁
    have hsum : f₁ + (f - f₁) = f := add_sub_cancel f₁ f
    have hθsum : Set.EqOn (thetaF d f) (thetaF d f₁ + thetaF d (f - f₁))
        (regularSet d.G d.lie) := by
      have e := thetaF_add d χ hf₁ hf₂
      rwa [hsum] at e
    -- `θ_{f − f₁} = 1_{(Ω i)ᶜ} θ_f` on the regular set
    have hθ₂ : ∀ g ∈ regularSet d.G d.lie,
        thetaF d (f - f₁) g = thetaF d f g - (Ω i).indicator (thetaF d f) g := by
      intro g hg
      have e₁ := hθsum hg
      have e₂ := hθ₁ hg
      simp only [Pi.add_apply] at e₁
      rw [← e₂]
      linear_combination -e₁
    -- the piece in `Ω i`
    have hJ₁ : distribJ d ψ f₁ = mGeom ψ d (thetaF d f₁) := by
      rcases hgood i with hg | hnull
      · exact hg f₁ hf₁ hsupp
      · refine geomAt_of_thetaF_eqOn_zero ψ d χ h hf₁ fun g hg => ?_
        rw [hθ₁ hg]
        by_cases hgi : g ∈ Ω i
        · rw [Set.indicator_of_mem hgi]
          by_contra hne
          exact (hs g hg hne).1 (hnull g hgi hg)
        · rw [Set.indicator_of_notMem hgi]; rfl
    -- the rest, by induction
    have hJ₂ : distribJ d ψ (f - f₁) = mGeom ψ d (thetaF d (f - f₁)) := by
      refine ih (f - f₁) hf₂ fun g hg hne => ?_
      rw [hθ₂ g hg] at hne
      by_cases hgi : g ∈ Ω i
      · rw [Set.indicator_of_mem hgi, sub_self] at hne
        exact absurd rfl hne
      · rw [Set.indicator_of_notMem hgi, sub_zero] at hne
        obtain ⟨hθg, hmem⟩ := hs g hg hne
        refine ⟨hθg, ?_⟩
        rw [Finset.set_biUnion_insert] at hmem
        exact hmem.resolve_left hgi
    have hJ := GGPData.distribJ_add d χ ψ f₁ (f - f₁) hf₁ hf₂
    rw [hsum] at hJ
    rw [hJ, hJ₁, hJ₂, mGeom_congr_regularSet ψ d hθsum,
      mGeom_add ψ d (mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ hf₁))
        (mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ hf₂))]

/-- **Thesis Prop 12.3.1, test-function form**.  Assume
(HYP).  If `f ∈ ScuspTestFn d χ` and `1 ∉ Supp θ_f`, then `J(f) = m_geom(θ_f)`.
Status: **proved** from the partition of unity `geomAt_glue`, the compact support of `θ_f`
modulo conjugation and `A_G(F)` (`thetaF_hasCompactSupportModConjAG`), the cut
`exists_scusp_cut`, and the two local statements `exists_null_nhd_of_nearCentral` (near `A_G(F)`)
and `exists_good_nhd_of_not_nearCentral` (semisimple descent with (HYP) for `restrictFix`, at
elliptic points; non-elliptic points by `isGeomGood_of_disjoint_ell`). -/
theorem geomAt_away (h : HYP ψ d) (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) (h1 : VanishesNearOne d (thetaF d f)) :
    distribJ d ψ f = mGeom ψ d (thetaF d f) := by
  classical
  obtain ⟨C, hC, hsupp⟩ := thetaF_hasCompactSupportModConjAG d χ hf
  have hloc : ∀ c : ↥d.G, ∃ Ω, IsInvariantClopen d Ω ∧ c ∈ Ω ∧ (IsGeomGood ψ d χ Ω ∨
      ∀ g ∈ Ω, g ∈ regularSet d.G d.lie → thetaF d f g = 0) := by
    intro c
    by_cases hc : IsNearCentral d c
    · obtain ⟨Ω, hΩ, hcΩ, h0⟩ :=
        exists_null_nhd_of_nearCentral d χ (thetaF_mem_QC d χ hf) h1 hc
      exact ⟨Ω, hΩ, hcΩ, Or.inr h0⟩
    · obtain ⟨Ω, hΩ, hcΩ, hg⟩ := exists_isGeomGood_of_not_nearCentral ψ d χ h hc
      exact ⟨Ω, hΩ, hcΩ, Or.inl hg⟩
  choose Ω hΩ hcΩ hgood using hloc
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : C => Ω c) (fun c => (hΩ c).1)
    (fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, hcΩ c⟩)
  refine geomAt_glue ψ d χ h (fun c : C => Ω c) (fun c => hΩ c) (thetaF d f)
    (fun c => hgood c) t f hf fun g hg hne => ⟨hne, ?_⟩
  obtain ⟨a, x, c, hc, rfl⟩ := hsupp g hg hne
  obtain ⟨i, hi, hci⟩ := Set.mem_iUnion₂.1 (ht hc)
  exact Set.mem_biUnion hi ((hΩ i).2.2.2 a _ ((hΩ i).2.2.1 x c hci))

end Away

end GSpinGGP
