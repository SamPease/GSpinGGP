/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenProductNhds
import GSpinGGP.Foundations.VanDantzig
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.GGP.ParIndRegular
import GSpinGGP.GGP.TwistSlice
import GSpinGGP.HarmonicAnalysis.CosetWeight
import GSpinGGP.HarmonicAnalysis.TemperedCoefficient
import GSpinGGP.TraceFormula.GoodConjugate
import GSpinGGP.TraceFormula.GoodLevi
import GSpinGGP.TraceFormula.ParIndSmoothCoeff

/-!
# The forms `𝓛_σ` and `𝓛_π` for a parabolically induced representation in codimension one

Let `Q̄ = L U` be a parabolic subgroup of `G = GSpin(W) × GSpin(V)`, `H_Q̄ = H ∩ Q̄` with modular
character `δ_{H_Q̄}`, and `σ` a unitary representation of `Q̄/U`.

* `GGPData.Lsigma`: the form `𝓛_σ(v, v') = ∫_{H_Q̄/A_{G,H}} (v, σ(s)v') δ_{H_Q̄}(s)^{1/2} d_L s`.
* `GGPData.Lsigma_rho_rho`: `𝓛_σ(σ(s)v, σ(t)v') = δ_{H_Q̄}(s)^{1/2} δ_{H_Q̄}(t)^{1/2} 𝓛_σ(v, v')`.
* `GGPData.integrable_Lsigma`: the integral converges absolutely on smooth vectors if `r = 0`,
  `H Q̄` is open and `σ` is tempered.
* `GGPData.integrable_matCoeff_and_Lpi_eq_integral`: for `r = 0` the form `𝓛_π` is an absolutely
  convergent integral.
* `GGPData.exists_Lpi_parInd_eq`: `𝓛_π(f, f') = c ∫∫_{(H_Q̄\H)²} 𝓛_σ(f(x), f'(y)) dx dy` for
  `π = i_Q̄^G(σ)`, if `r = 0` and `H Q̄` is open with null complement.
* `GGPData.exists_section`: a smooth induced function supported near `Q̄` with a given value at `1`.
* `GGPData.exists_Lpi_parInd_ne_zero_iff`: under the same hypotheses `𝓛_π ≠ 0 ⇔ 𝓛_σ ≠ 0`, where `π`
  and `σ` are tested on smooth vectors.
* `GGPData.exists_conj_Lpi_parInd_ne_zero_iff`: the same for an arbitrary parabolic subgroup, after
  conjugation to one with `H Q̄` open (`exists_conj_isOpen_and_haar_compl_eq_zero`).

`σ` may be reducible and is not assumed admissible.

Source: Thesis Prop. 9.3.7, first part of the proof, (9.3.8)–(9.3.12); Beuzart-Plessis,
Astérisque 418, Prop. 7.4.1, (7.4.7)–(7.4.11), pp. 172–174.

## The three cases

`Lsigma` and `Lsigma_rho_rho` are for every local field of characteristic zero. The convergence
statement and what follows from it have the same form in all cases, and this file proves the
non-archimedean half, where `σ^∞` is `smoothVectors D.σ`. Over `ℝ` and `ℂ` (Beuzart-Plessis,
p. 174) `exists_section` is replaced by a smooth section of `H → H_Q̄\H` over a small open set, and
`𝓛_σ ≠ 0` is tested on smooth compactly supported functions on that set with values in `σ^∞`. This
needs the continuity of `𝓛_σ` on `σ^∞` (Beuzart-Plessis (7.4.10)), which is not needed here.
-/

open Filter MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F]

section AnyLocalField
variable [LocalField F] {d : GGPData F}

/-- `𝓛_σ(v, v') = ∫_{H_Q̄/A_{G,H}} (v, σ(s)v') δ_{H_Q̄}(s)^{1/2} d_L s`, where `Q̄ = D.P`. -/
def Lsigma (D : d.ParIndData) (v v' : D.σ.H) : ℂ :=
  ∫ q : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV,
    ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.HQ D.FW D.FV)) : ↥d.G),
        (Quotient.out q : ↥(d.HQ D.FW D.FV)).2.2⟩) v', v⟫_ℂ ∂haar

/-- `s ↦ σ(s)` on `H_Q̄`. -/
private def rhoHQ (D : d.ParIndData) : ↥(d.HQ D.FW D.FV) →* (D.σ.H →L[ℂ] D.σ.H) :=
  D.σ.ρ.comp ((QuotientGroup.mk' _).comp (Subgroup.inclusion inf_le_right))

/-- `A_{G,H} = A_G ∩ H` is closed in `H_Q̄`. -/
private theorem isClosed_AGHinHQ' (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    IsClosed (d.AGHinHQ FW FV : Set ↥(d.HQ FW FV)) := by
  have h : (d.AGHinHQ FW FV : Set ↥(d.HQ FW FV)) =
      (fun s : ↥(d.HQ FW FV) => d.fst s) ⁻¹' (splitCentralGSpin d.QW : Set _) ∩
        (fun s : ↥(d.HQ FW FV) => d.snd s) ⁻¹' (splitCentralGSpin d.QV : Set _) := by
    ext s
    have h1 : (s : ↥d.G) ∈ d.AGH ↔ (s : ↥d.G) ∈ d.AG := by
      rw [← d.AG_inf_H]
      exact ⟨fun h => h.1, fun h => ⟨h, s.2.1⟩⟩
    refine h1.trans ⟨?_, fun h => ⟨(d.fst s, d.snd s), h, d.G_ext rfl rfl⟩⟩
    rintro ⟨p, hp, hps⟩
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, ← hps]
    exact hp
  rw [h]
  exact ((isClosed_splitCentralGSpin d.QW).preimage
      (d.continuous_fst.comp continuous_subtypeVal)).inter
    ((isClosed_splitCentralGSpin d.QV).preimage (d.continuous_snd.comp continuous_subtypeVal))

private theorem AGHinHQ_le_center (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    d.AGHinHQ FW FV ≤ Subgroup.center ↥(d.HQ FW FV) := fun _ ha =>
  Subgroup.mem_center_iff.2 fun s => Subtype.ext
    (Subgroup.mem_center_iff.1 (d.AG_le_center (d.AGH_le_AG ha)) s)

/-- `𝓛_σ(σ(s)v, σ(t)v') = δ(s)^{1/2} δ(t)^{1/2} 𝓛_σ(v, v')` for `s, t ∈ H_Q̄`, `δ = δ_{H_Q̄}`. -/
theorem Lsigma_rho_rho (D : d.ParIndData)
    (hA : ∀ (a : ↥d.G) (haP : a ∈ D.P), a ∈ d.AGH → D.σ.ρ (QuotientGroup.mk ⟨a, haP⟩) = 1)
    (s t : ↥(d.HQ D.FW D.FV)) (v v' : D.σ.H) :
    d.Lsigma D (D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v) (D.σ.ρ (QuotientGroup.mk ⟨t, t.2.2⟩) v') =
      ((√(modularCharacter s : ℝ) * √(modularCharacter t : ℝ) : ℝ) : ℂ) *
        d.Lsigma D v v' :=
  integral_sqrt_modularCharacter_mul_inner (d.AGHinHQ D.FW D.FV) (isClosed_AGHinHQ' _ _)
    (AGHinHQ_le_center _ _) (rhoHQ D) (fun _ a b => D.σ.isUnitary.inner_map_map _ a b)
    (fun a ha => hA a a.2.2 ha) s t v v'

end AnyLocalField

variable [PAdicField F] {d : GGPData F}

/-- `𝓛_σ` converges absolutely on smooth vectors if `r = 0`, `H Q̄` is open and `σ` is tempered. -/
theorem integrable_Lsigma (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hA : ∀ (a : ↥d.G) (haP : a ∈ D.P), a ∈ d.AGH → D.σ.ρ (QuotientGroup.mk ⟨a, haP⟩) = 1)
    {v v' : D.σ.H} (hv : v ∈ smoothVectors D.σ) (hv' : v' ∈ smoothVectors D.σ) :
    Integrable (fun q : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV =>
      ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
        ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.HQ D.FW D.FV)) : ↥d.G),
          (Quotient.out q : ↥(d.HQ D.FW D.FV)).2.2⟩) v', v⟫_ℂ) haar := by
  -- the integrand is measurable
  have hm : Measurable (fun q : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV =>
      ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
        ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.HQ D.FW D.FV)) : ↥d.G),
          (Quotient.out q : ↥(d.HQ D.FW D.FV)).2.2⟩) v', v⟫_ℂ) := by
    have : IsClosed (d.AGHinHQ D.FW D.FV : Set ↥(d.HQ D.FW D.FV)) := isClosed_AGHinHQ' _ _
    have hc : Continuous fun s : ↥(d.HQ D.FW D.FV) =>
        ((√(modularCharacter s : ℝ) : ℝ) : ℂ) * ⟪rhoHQ D s v', v⟫_ℂ :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
        TauCeti.continuous_modularCharacter))).mul (((D.σ.strongCont v').comp
          (continuous_quotient_mk'.comp (continuous_subtypeVal.subtype_mk _))).inner
            continuous_const)
    refine measurable_comp_out_of_invariant (d.AGHinHQ D.FW D.FV) hc.measurable fun s a ha => ?_
    have h : rhoHQ D a = 1 := hA a a.2.2 ha
    rw [map_mul, map_mul, h, TauCeti.modularCharacter_eq_one_of_mem_center
      (AGHinHQ_le_center _ _ ha), mul_one, mul_one]
  clear hA
  obtain ⟨FW, FV, _, _, _, σ⟩ := D
  obtain ⟨L, rfl, rfl⟩ := exists_flagLeviDatum FW FV
  -- a minimal parabolic subgroup below `Q̄` and the corresponding function `Ξ^L`
  obtain ⟨FW₀, hW₀, hWle⟩ := L.FW.exists_isFull_flagStab_le d.nondeg
  obtain ⟨FV₀, hV₀, hVle⟩ := L.FV.exists_isFull_flagStab_le d.nondeg_QV
  obtain ⟨IW, rfl, rfl⟩ := exists_iwasawaDatum_of_isFull hW₀ hV₀
  have hP : IW.P0 ≤ L.P := fun _ h => ⟨hWle h.1, hVle h.2⟩
  obtain ⟨I, IM, hI, hIM, -⟩ := L.exists_compatible_iwasawaPairs IW.FW IW.FV hW₀ hV₀ hP
  have hξ := integrable_xiHQ_of_r_eq_zero hr L hopen IW hP (IM : IwasawaDecomp ↥L.M)
    (hIM.trans (by rw [hI])) 0
  -- the bound of the coefficient of `σ` by `Ξ^L`
  have : SecondCountableTopology ↥L.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hs := smoothVectors_comapCME L.isLevi.leviQuotContinuousMulEquiv σ
  obtain ⟨C, -, hC⟩ := (IM : IwasawaDecomp ↥L.M).exists_norm_coeff_le_of_mem_smoothVectors
    ((weaklyContainedIn_comapCME_iff L.isLevi.leviQuotContinuousMulEquiv σ).2 hσ)
    (v := v') (w := v) (hs ▸ hv') (hs ▸ hv)
  refine (hξ.const_mul C).mono' hm.aestronglyMeasurable (.of_forall fun q => ?_)
  have h := hC (L.isLevi.proj ⟨(Quotient.out q : ↥(d.HQ L.FW L.FV)),
    (Quotient.out q : ↥(d.HQ L.FW L.FV)).2.2⟩)
  have e : L.isLevi.leviQuotContinuousMulEquiv (L.isLevi.proj
      ⟨(Quotient.out q : ↥(d.HQ L.FW L.FV)), (Quotient.out q : ↥(d.HQ L.FW L.FV)).2.2⟩) =
      QuotientGroup.mk ⟨(Quotient.out q : ↥(d.HQ L.FW L.FV)),
        (Quotient.out q : ↥(d.HQ L.FW L.FV)).2.2⟩ := by
    rw [← L.isLevi.leviQuotEquiv_symm_mk]
    exact L.isLevi.leviQuotEquiv.apply_symm_apply _
  rw [UnitaryRep.comapCME_ρ, e] at h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_zero, mul_one,
    ← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

/-- `∫_{H/A_{G,H}} Ξ^G < ∞` for `r = 0`. -/
private theorem integrable_xiHC_out (IW : d.IwasawaDatum) (hr : d.r = 0) :
    Integrable (fun q : d.HmodAGH => IW.xiHC (Quotient.out q : ↥d.H)) haar := by
  obtain ⟨ε, hε, hint⟩ := d.lemma_6_5_1_i hr IW
  refine hint.mono' (d.measurable_xiHC_out IW).aestronglyMeasurable (.of_forall fun q => ?_)
  have hξ : 0 ≤ IW.xiHC (Quotient.out q : ↥d.H) := IW.toIwasawaDecomp.xi_nonneg _
  rw [Real.norm_of_nonneg hξ]
  exact le_mul_of_one_le_right hξ
    (Real.one_le_exp (mul_nonneg hε.le (d.isLogNorm_logNormMod.nonneg _)))

/-- For `r = 0` the form `𝓛_π` is an absolutely convergent integral (Thesis §9.2;
Beuzart-Plessis, Astérisque 418, §7.2, p. 162, with `ξ = 1`). -/
theorem integrable_matCoeff_and_Lpi_eq_integral (hr : d.r = 0) {χ : CentralCharOn d}
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G}
    (hπ : d.IsTemperedChi χ π) {e e' : π.H}
    (he : e ∈ localSmoothVectors F π) (he' : e' ∈ localSmoothVectors F π) :
    Integrable (fun q : d.HmodAGH => d.matCoeff π e e' (Quotient.out q : ↥d.H)) haar ∧
      d.Lpi χ ψ IW π e e' =
        ∫ q : d.HmodAGH, d.matCoeff π e e' (Quotient.out q : ↥d.H) ∂haar := by
  have hmem := d.matCoeff_mem_weakSchwartzChi IW hπ he he'
  rw [localSmoothVectors_of_isUltrametricDist] at he he'
  obtain ⟨C, hC, hle⟩ := IW.toIwasawaDecomp.exists_norm_coeff_le_of_mem_smoothVectors
    hπ.weaklyContainedIn he' he
  -- the coefficient is right `A_{G,H}`-invariant
  have hinv : ∀ h : ↥d.H, ∀ a ∈ d.AGHinH,
      d.matCoeff π e e' ((h * a : ↥d.H) : ↥d.G) = d.matCoeff π e e' h := fun h a ha => by
    have h1 : π.ρ (a : ↥d.G) = 1 := by
      refine (hπ.hasCentralChar ⟨a, d.AGH_le_AG ha⟩).trans ?_
      change (χ.toHom ⟨a, d.AGH_le_AG ha⟩ : ℂ) • _ = _
      rw [χ.trivial_AGH a ha, Circle.coe_one, one_smul]
    rw [matCoeff, Subgroup.coe_mul, map_mul, h1, mul_one, matCoeff]
  have hm : Measurable fun q : d.HmodAGH => d.matCoeff π e e' (Quotient.out q : ↥d.H) :=
    measurable_comp_out_of_invariant d.AGHinH (f := fun h : ↥d.H => d.matCoeff π e e' h)
      (((π.strongCont e').comp continuous_subtypeVal).inner continuous_const).measurable hinv
  have hi : Integrable (fun q : d.HmodAGH => d.matCoeff π e e' (Quotient.out q : ↥d.H)) haar :=
    ((integrable_xiHC_out IW hr).const_mul C).mono' hm.aestronglyMeasurable
      (.of_forall fun q => hle _)
  refine ⟨hi, ?_⟩
  -- `ξ = 1`, since `λ` is an empty sum
  have hξ : ∀ h : ↥d.H, d.xi ψ.toAddChar h = 1 := fun h => by
    have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
    have hlam : d.lam h = 0 := Finset.sum_of_isEmpty _
    rw [xi, hlam, AddChar.map_zero_eq_one, Circle.coe_one]
  have h := d.xiIntegral_eq_integral ψ hmem (by simpa only [hξ, mul_one] using hi)
  simp only [hξ, mul_one] at h
  exact h

section ParInd

variable (D : d.ParIndData)

/-- `(f, i_Q̄^G(σ)(g)f') = ∫_K (f(k), f'(k g)) dk`. -/
private theorem matCoeff_parInd_coe (f f' : D.Pre) (g : ↥d.G) :
    d.matCoeff (d.parInd D) (f : D.Hil) (f' : D.Hil) g =
      ∫ k : ↥D.K, ⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ ∂haar := by
  change ⟪D.rho g (f' : D.Hil), (f : D.Hil)⟫_ℂ = _
  rw [D.rho_coe, UniformSpace.Completion.inner_coe]
  rfl

private theorem mem_preFix_of_toFun {K' : Subgroup ↥d.G} (f : D.Pre)
    (h : ∀ x, ∀ k ∈ K', D.toFun f (x * k) = D.toFun f x) : f ∈ D.preFix K' := fun k hk => by
  have e : D.toFun (D.rightTransLin k f) = D.toFun f := funext fun x => h x k hk
  exact Subtype.val_injective e

/-- Two smooth induced functions are fixed by a common compact open subgroup. -/
private theorem exists_mem_preFix (f f' : D.Pre) (hf : D.toFun f ∈ D.smoothSpace)
    (hf' : D.toFun f' ∈ D.smoothSpace) : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      f ∈ D.preFix K' ∧ f' ∈ D.preFix K' := by
  have hh1 := hf
  obtain ⟨-, K₁, ho₁, h₁⟩ := hh1
  have hh2 := hf'
  obtain ⟨-, K₂, ho₂, h₂⟩ := hh2
  exact ⟨K₁ ⊓ K₂, ho₁.inter ho₂, mem_preFix_of_toFun D f fun x k hk => h₁ x k hk.1,
    mem_preFix_of_toFun D f' fun x k hk => h₂ x k hk.2⟩

/-- A smooth induced function is a smooth vector of `i_Q̄^G(σ)`. -/
private theorem coe_mem_localSmoothVectors (f : D.Pre) (hf : D.toFun f ∈ D.smoothSpace) :
    (f : D.Hil) ∈ localSmoothVectors F (d.parInd D) := by
  rw [localSmoothVectors_of_isUltrametricDist]
  have hh3 := exists_mem_preFix D f f hf hf
  obtain ⟨K', ho, h, -⟩ := hh3
  have hfix : (f : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f : D.Hil) = f
    rw [D.rho_coe, h k hk]
  exact fixedSpace_le_smoothVectors (d.parInd D) ho hfix

/-- `x ↦ (f(x), f'(x g))` is multiplied by `δ_Q̄(p)` under `x ↦ p x`. -/
private theorem inner_toFun_mul_mul (f f' : D.Pre) (g : ↥d.G) (p : ↥D.P) (x : ↥d.G) :
    ⟪D.toFun f' ((p : ↥d.G) * x * g), D.toFun f ((p : ↥d.G) * x)⟫_ℂ =
      ((modularCharacter p : ℝ) : ℂ) * ⟪D.toFun f' (x * g), D.toFun f x⟫_ℂ :=
  D.inner_toFun_mul (D.rightTransLin g f') f p x

/-- `σ` is trivial on `A_{G,H}`. -/
private def TrivialOnAGH : Prop :=
  ∀ (a : ↥d.G) (haP : a ∈ D.P), a ∈ d.AGH → D.σ.ρ (QuotientGroup.mk ⟨a, haP⟩) = 1

variable {D} in
private theorem trivialOnAGH_of_centralChar {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1) :
    TrivialOnAGH D := fun a haP ha => by
  have h := hχ ⟨a, d.AGH_le_AG ha⟩
  rw [χ.trivial_AGH a ha, Circle.coe_one, one_smul] at h
  exact h

/-- An induced function is invariant under `A_{G,H}` if `σ` is trivial on it. -/
private theorem toFun_mul_AGH
    (hA : TrivialOnAGH D)
    (f : D.Pre) (x : ↥d.G) {a : ↥d.G} (ha : a ∈ d.AGH) : D.toFun f (x * a) = D.toFun f x := by
  have hac := d.AGH_le_center ha
  have haP : a ∈ D.P := d.AG_le_whittB _ _ (d.AGH_le_AG ha)
  have hcP : (⟨a, haP⟩ : ↥D.P) ∈ Subgroup.center ↥D.P :=
    Subgroup.mem_center_iff.2 fun g => Subtype.ext (Subgroup.mem_center_iff.1 hac (g : ↥d.G))
  have h1 : √(D.toIwasawaDecomp.delta ⟨a, haP⟩) = 1 := by
    change √(modularCharacter (⟨a, haP⟩ : ↥D.P) : ℝ) = 1
    rw [TauCeti.modularCharacter_eq_one_of_mem_center hcP, NNReal.coe_one, Real.sqrt_one]
  rw [Subgroup.mem_center_iff.1 hac x]
  refine (D.apply_mul_of_mem (D.toFun_mem f) ⟨a, haP⟩ x).trans ?_
  refine (congrArg₂ (fun (r : ℝ) (T : D.σ.H →L[ℂ] D.σ.H) => (r : ℂ) • T (D.toFun f x)) h1
    (hA a haP ha)).trans ?_
  simp

/-- `𝓛_σ(v, f'(y)) = ∫_{H_Q̄/A_{G,H}} (v, f'(s y)) d_L s`. -/
private theorem integral_inner_toFun_eq_Lsigma
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))) (f' : D.Pre) (v : D.σ.H) (y : ↥d.G) :
    ∫ q : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV,
      ⟪D.toFun f' ((Quotient.out q : ↥(d.HQ D.FW D.FV)) * y), v⟫_ℂ ∂haar =
        d.Lsigma D v (D.toFun f' y) := by
  have := d.isMulRightInvariant_haar_H
  refine integral_congr_ae (.of_forall fun q => ?_)
  set s : ↥(d.HQ D.FW D.FV) := Quotient.out q
  have h1 : D.toFun f' ((s : ↥d.G) * y) = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) •
      D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) (D.toFun f' y) := by
    rw [← modularCharacter_HQ hopen s]
    exact D.apply_mul_of_mem (D.toFun_mem f') ⟨s, s.2.2⟩ y
  change ⟪D.toFun f' ((s : ↥d.G) * y), v⟫_ℂ = _
  rw [h1, inner_smul_left, Complex.conj_ofReal]

/-- The double integral formula for `D`, with a bound `Ξ` for the integral over `K`. -/
private theorem exists_integral_integral_K_inner_eq (hA : TrivialOnAGH D)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hnull : (haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))ᶜ = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ↥d.H → ℝ≥0, IsCosetWeight d.H D.P w → ∀ (f f' : D.Pre) (Ξ : ↥d.G → ℝ),
      (∀ g, ∫ k : ↥D.K, ‖⟪D.toFun f' ((k : ↥d.G) * g), D.toFun f k⟫_ℂ‖ ∂haar ≤ Ξ g) →
      Integrable (fun q : d.HmodAGH => Ξ (Quotient.out q : ↥d.H)) haar →
      Integrable (fun z : ↥d.H × ↥d.H =>
        ((w z.1 : ℂ) * w z.2) * d.Lsigma D (D.toFun f z.1) (D.toFun f' z.2)) (haar.prod haar) ∧
      ∫ q : d.HmodAGH, ∫ k : ↥D.K,
          ⟪D.toFun f' ((k : ↥d.G) * (Quotient.out q : ↥d.H)), D.toFun f k⟫_ℂ ∂haar ∂haar =
        c * ∫ x : ↥d.H, ∫ y : ↥d.H, ((w x : ℂ) * w y) *
          d.Lsigma D (D.toFun f x) (D.toFun f' y) ∂haar ∂haar := by
  have := d.isMulRightInvariant_haar_H
  have : LocallyCompactSpace ↥(d.H ⊓ D.toIwasawaDecomp.P) := locallyCompactSpace_HQ D.FW D.FV
  let _ : MeasurableSpace (↥(d.H ⊓ D.toIwasawaDecomp.P) ⧸
    d.AGH.subgroupOf (d.H ⊓ D.toIwasawaDecomp.P)) := measurableSpace_HQmodAGH D.FW D.FV
  have : BorelSpace (↥(d.H ⊓ D.toIwasawaDecomp.P) ⧸
    d.AGH.subgroupOf (d.H ⊓ D.toIwasawaDecomp.P)) := borelSpace_HQmodAGH D.FW D.FV
  have h₀ := D.toIwasawaDecomp.exists_integral_quotient_integral_K_inner_eq (E := D.σ.H)
    d.H d.AGH d.isClosed_H_in_G
    (by rw [← d.AG_inf_H]; exact d.isClosed_AG.inter d.isClosed_H_in_G)
    d.AGH_le_H (d.AGH_le_AG.trans (d.AG_le_whittB D.FW D.FV)) d.AGH_le_center hopen hnull
  obtain ⟨c, hc, h₁⟩ := h₀
  refine ⟨c, hc, fun w hw f f' Ξ hΞ hΞi => ?_⟩
  have h := h₁ w hw (D.toFun f) (D.toFun f') (D.continuous_toFun f) (D.continuous_toFun f')
    (fun p x g => inner_toFun_mul_mul D f f' g p x) (fun x a ha => toFun_mul_AGH D hA f' x ha)
    Ξ hΞ hΞi
  have hL := integral_inner_toFun_eq_Lsigma D hopen f'
  exact ⟨h.1.congr (.of_forall fun z => congrArg _ (hL _ _)),
    h.2.trans (congrArg _ (integral_congr_ae (.of_forall fun x =>
      integral_congr_ae (.of_forall fun y => congrArg _ (hL _ _)))))⟩

end ParInd

/-- **The form `𝓛_π` of an induced representation in codimension one** (Thesis Prop. 9.3.7, proof,
(9.3.8)–(9.3.12); Beuzart-Plessis, Astérisque 418, Prop. 7.4.1, (7.4.7)–(7.4.10), pp. 172–174): if
`r = 0`, `Q̄` is a parabolic subgroup with `H Q̄` open with null complement, and `σ` is tempered,
then `𝓛_{i_Q̄^G(σ)}(f, f') = c ∫∫_{(H_Q̄\H)²} 𝓛_σ(f(x), f'(y)) dx dy` for smooth induced functions,
with absolute convergence and a constant `c > 0` that depends only on the Haar measures. The
integral over `H_Q̄\H` is written with a weight (`IsCosetWeight`). -/
theorem exists_Lpi_parInd_eq (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hnull : (haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))ᶜ = 0)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ↥d.H → ℝ≥0, IsCosetWeight d.H D.P w → ∀ f f' : D.Pre,
      D.toFun f ∈ D.smoothSpace → D.toFun f' ∈ D.smoothSpace →
      Integrable (fun z : ↥d.H × ↥d.H =>
        ((w z.1 : ℂ) * w z.2) * d.Lsigma D (D.toFun f z.1) (D.toFun f' z.2))
          (haar.prod haar) ∧
      d.Lpi χ ψ IW (d.parInd D) (f : D.Hil) (f' : D.Hil) =
        c * ∫ x : ↥d.H, ∫ y : ↥d.H, ((w x : ℂ) * w y) *
          d.Lsigma D (D.toFun f x) (D.toFun f' y) ∂haar ∂haar := by
  have hA := trivialOnAGH_of_centralChar (D := D) (χ := χ) hχ
  have hπ : d.IsTemperedChi χ (d.parInd D) :=
    ⟨weaklyContainedIn_parInd D hσ, D.hasCentralChar_parInd_of_sigma hχ⟩
  have h₀ := exists_integral_integral_K_inner_eq D hA hopen hnull
  obtain ⟨c, hc, h₁⟩ := h₀
  refine ⟨c, hc, fun w hw f f' hf hf' => ?_⟩
  have hsm := exists_mem_preFix D f f' hf hf'
  obtain ⟨K', hK'o, hfK, hf'K⟩ := hsm
  obtain ⟨C, -, hle⟩ := D.exists_integral_norm_inner_le_xiHC IW hσ hK'o
  have h := h₁ w hw f f' (fun g => C * ‖f‖ * ‖f'‖ * IW.xiHC g) (hle f hfK f' hf'K)
    ((integrable_xiHC_out IW hr).const_mul _)
  refine ⟨h.1, ?_⟩
  rw [(integrable_matCoeff_and_Lpi_eq_integral hr ψ IW hπ (coe_mem_localSmoothVectors D f hf)
    (coe_mem_localSmoothVectors D f' hf')).2, ← h.2]
  exact integral_congr_ae (.of_forall fun q => matCoeff_parInd_coe D f f' _)

/-! ## Nonvanishing -/

/-- A function on `P K₁` with `f(p k) = T(p) v`, extended by `0`, if `T` is multiplicative on `P`
and `P ∩ K₁` fixes `v`. -/
private theorem exists_equivariant_extension {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (P K₁ : Subgroup G) (T : ↥P → E →L[ℂ] E)
    (hT : ∀ p q e, T (p * q) e = T p (T q e)) {v : E} (hv : ∀ p : ↥P, (p : G) ∈ K₁ → T p v = v) :
    ∃ f : G → E, (∀ (p : ↥P) (x : G), f (p * x) = T p (f x)) ∧
      (∀ x, ∀ k ∈ K₁, f (x * k) = f x) ∧ (∀ p : ↥P, ∀ k ∈ K₁, f (p * k) = T p v) ∧
      ∀ x, (¬∃ p : ↥P, ∃ k ∈ K₁, x = p * k) → f x = 0 := by
  classical
  let f : G → E := fun x => if h : ∃ p : ↥P, ∃ k ∈ K₁, x = p * k then T h.choose v else 0
  have h1 : ∀ p : ↥P, ∀ k ∈ K₁, f (p * k) = T p v := fun p k hk => by
    have h : ∃ p' : ↥P, ∃ k' ∈ K₁, (p : G) * k = p' * k' := ⟨p, k, hk, rfl⟩
    obtain ⟨k', hk', e⟩ := h.choose_spec
    have hm : ((h.choose⁻¹ * p : ↥P) : G) ∈ K₁ := by
      have : ((h.choose⁻¹ * p : ↥P) : G) = k' * k⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e,
          mul_inv_cancel_right]
      rw [this]
      exact K₁.mul_mem hk' (K₁.inv_mem hk)
    have h2 : f (p * k) = T h.choose v := dite_eq_left h
    rw [h2]
    conv_rhs => rw [← mul_inv_cancel_left h.choose p, hT, hv _ hm]
  have h0 : ∀ x, (¬∃ p : ↥P, ∃ k ∈ K₁, x = p * k) → f x = 0 := fun x hx => dite_eq_right hx
  refine ⟨f, fun p x => ?_, fun x k hk => ?_, h1, h0⟩
  · by_cases hx : ∃ p : ↥P, ∃ k ∈ K₁, x = p * k
    · obtain ⟨q, k, hk, rfl⟩ := hx
      rw [h1 q k hk, ← mul_assoc, ← Subgroup.coe_mul, h1 _ k hk, hT]
    · rw [h0 x hx, map_zero]
      refine h0 _ fun ⟨q, k, hk, e⟩ => hx ⟨p⁻¹ * q, k, hk, ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← e, inv_mul_cancel_left]
  · by_cases hx : ∃ p : ↥P, ∃ k ∈ K₁, x = p * k
    · obtain ⟨q, k', hk', rfl⟩ := hx
      rw [mul_assoc, h1 q _ (K₁.mul_mem hk' hk), h1 q k' hk']
    · rw [h0 x hx]
      refine h0 _ fun ⟨q, k', hk', e⟩ => hx ⟨q, k' * k⁻¹, K₁.mul_mem hk' (K₁.inv_mem hk), ?_⟩
      rw [← mul_assoc, ← e, mul_inv_cancel_right]

/-- A bounded additive function on a subspace `S` vanishes if it vanishes on a dense subspace. -/
private theorem eq_zero_of_le_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S M : Submodule ℂ E} (hMS : M ≤ S) (hSM : S ≤ M.topologicalClosure)
    {T : E → ℂ} {C : ℝ} (hadd : ∀ a ∈ S, ∀ b ∈ S, T (a + b) = T a + T b)
    (hT : ∀ a ∈ S, ‖T a‖ ≤ C * ‖a‖) (h0 : ∀ a ∈ M, T a = 0) : ∀ e ∈ S, T e = 0 := by
  intro e he
  have h : Tendsto (fun a : E => C * ‖e - a‖) (𝓝[M] e) (𝓝 0) := by
    have hc : Continuous fun a : E => C * ‖e - a‖ := by fun_prop
    simpa using (hc.tendsto e).mono_left nhdsWithin_le_nhds
  have : (𝓝[M] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hSM he)
  refine norm_le_zero_iff.1 (ge_of_tendsto h (eventually_nhdsWithin_of_forall fun a ha => ?_))
  have h1 : T e = T (e - a) := by
    have := hadd (e - a) (S.sub_mem he (hMS ha)) a (hMS ha)
    rwa [sub_add_cancel, h0 a ha, add_zero] at this
  rw [h1]
  exact hT _ (S.sub_mem he (hMS ha))

/-- For a unitary representation `ρ` of `S` and `L(v, v') = ∫_{S/N} (v, ρ(q)v') δ_S(q)^{1/2} d_L q`:
if each of `u`, `u'` is `0` or `δ_S(s)^{1/2} ρ(s)` applied to `v`, `v'`, then
`L(u, u') ‖v‖² ‖v'‖² = ‖u‖² ‖u'‖² L(v, v')`. -/
private theorem integral_inner_mul_norm_sq {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S] (N : Subgroup S) [N.Normal]
    (hN : IsClosed (N : Set S)) (hNc : N ≤ Subgroup.center S) [MeasurableSpace (S ⧸ N)]
    [BorelSpace (S ⧸ N)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : S →* (E →L[ℂ] E)) (hρ : ∀ x a b, ⟪ρ x a, ρ x b⟫_ℂ = ⟪a, b⟫_ℂ) (hρN : ∀ a ∈ N, ρ a = 1)
    {v v' u u' : E} (hu : u = 0 ∨ ∃ s, u = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v)
    (hu' : u' = 0 ∨ ∃ s, u' = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v') :
    (∫ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪ρ (Quotient.out q) u', u⟫_ℂ ∂haar) * ((‖v‖ ^ 2 * ‖v'‖ ^ 2 : ℝ) : ℂ) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) * ((‖u'‖ ^ 2 : ℝ) : ℂ) *
        ∫ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
          ⟪ρ (Quotient.out q) v', v⟫_ℂ ∂haar := by
  have hn : ∀ s v, ‖((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v‖ ^ 2 =
      √(modularCharacter s : ℝ) ^ 2 * ‖v‖ ^ 2 := fun s v => by
    have h : ‖ρ s v‖ = ‖v‖ := by
      rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ E _ _ _ v, hρ]
    rw [norm_smul, h, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases hu with rfl | ⟨s, rfl⟩
  · simp
  rcases hu' with rfl | ⟨t, rfl⟩
  · simp
  have e : ∀ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪ρ (Quotient.out q) (((√(modularCharacter t : ℝ) : ℝ) : ℂ) • ρ t v'),
        ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v⟫_ℂ =
      ((√(modularCharacter s : ℝ) : ℝ) : ℂ) * ((√(modularCharacter t : ℝ) : ℝ) : ℂ) *
        (((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
          ⟪ρ (Quotient.out q) (ρ t v'), ρ s v⟫_ℂ) := fun q => by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  simp only [e]
  rw [integral_const_mul, integral_sqrt_modularCharacter_mul_inner N hN hNc ρ hρ hρN, hn, hn]
  push_cast
  ring

/-- If `L(x, y) N = a(x) b(y) l` with `N, l ≠ 0` and `∫ w a, ∫ w b ≠ 0`, then
`∫∫ w(x) w(y) L(x, y) ≠ 0`. -/
private theorem integral_integral_ne_zero_of_mul_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w : X → ℝ≥0) (L : X → X → ℂ) (a b : X → ℂ) {N l : ℂ} (hN : N ≠ 0) (hl : l ≠ 0)
    (h : ∀ x y, L x y * N = a x * b y * l) (ha : ∫ x, (w x : ℂ) * a x ∂μ ≠ 0)
    (hb : ∫ x, (w x : ℂ) * b x ∂μ ≠ 0) :
    ∫ x, ∫ y, ((w x : ℂ) * w y) * L x y ∂μ ∂μ ≠ 0 := by
  have e : ∀ x y, ((w x : ℂ) * w y) * L x y =
      ((w x : ℂ) * a x * (l / N)) * ((w y : ℂ) * b y) := fun x y => by
    rw [eq_div_of_mul_eq hN (h x y)]; ring
  simp only [e, integral_const_mul, integral_mul_const]
  exact mul_ne_zero (mul_ne_zero ha (div_ne_zero hl hN)) hb

/-- **A section supported near `Q̄`**: for `v ∈ σ^∞` there is a smooth induced function with value
`v` at `1`, whose value at each point of `H` is `0` or `δ(s)^{1/2} σ(s) v` for some `s ∈ H_Q̄`. In
the source a local section of `H → H_Q̄\H` is used (Beuzart-Plessis, Astérisque 418, p. 174); here
a small open compact subgroup replaces it. -/
theorem exists_section (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))) {v : D.σ.H}
    (hv : v ∈ smoothVectors D.σ) :
    ∃ f : D.Pre, D.toFun f ∈ D.smoothSpace ∧ D.toFun f 1 = v ∧
      ∀ x : ↥d.H, D.toFun f x = 0 ∨ ∃ s : ↥(d.HQ D.FW D.FV),
        D.toFun f x = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) •
          D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v := by
  have := d.isMulRightInvariant_haar_H
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  -- `K₀` is compact open and `Q̄ ∩ K₀` fixes `v`
  obtain ⟨U, hU, hUv⟩ := (mem_smoothVectors_iff D.σ).1 hv
  have hU' : {p : ↥D.P | (QuotientGroup.mk p : d.LeviQuot D.FW D.FV) ∈ U} ∈ 𝓝 (1 : ↥D.P) :=
    (hU.preimage QuotientGroup.continuous_mk).mem_nhds (by
      rw [Set.mem_preimage, QuotientGroup.mk_one]; exact U.one_mem)
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU'
  obtain ⟨K₀, hK₀o, hK₀c, hK₀V⟩ := exists_compactOpenSubgroup_subset V hV
  let T : ↥D.P → D.σ.H →L[ℂ] D.σ.H := fun p =>
    ((√(modularCharacter p : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk p)
  have hTm : ∀ p q e, T (p * q) e = T p (T q e) := fun p q e => by
    change ((√(modularCharacter (p * q) : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk (p * q)) e =
      ((√(modularCharacter p : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk p)
        (((√(modularCharacter q : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk q) e)
    rw [map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (NNReal.coe_nonneg _),
      ← NNReal.coe_mul, ← map_mul, QuotientGroup.mk_mul, map_mul D.σ.ρ]
    rfl
  have hTv : ∀ p : ↥D.P, (p : ↥d.G) ∈ K₀ → T p v = v := fun p hp => by
    have hδ : modularCharacter p = 1 := by
      refine TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := K₀.subgroupOf D.P) ?_ hp
      exact (d.isClosed_whittB D.FW D.FV).isClosedEmbedding_subtypeVal.isCompact_preimage hK₀c
    have hσ : D.σ.ρ (QuotientGroup.mk p) v = v := hUv _ (hVU (hK₀V hp))
    change ((√(modularCharacter p : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk p) v = v
    rw [hδ, hσ, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, one_smul]
  -- `K₁ ⊆ (H ∩ K₀)(Q̄ ∩ K₀)`
  obtain ⟨K₁, hK₁o, -, hK₁⟩ := exists_compactOpenSubgroup_subset _
    (Subgroup.inter_mul_inter_mem_nhds_one d.isClosed_H_in_G (d.isClosed_whittB D.FW D.FV) hopen
      (hK₀o.mem_nhds K₀.one_mem))
  have hK₁₀ : K₁ ≤ K₀ := fun k hk => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hK₁ hk
    exact K₀.mul_mem ha.2 hb.2
  obtain ⟨f, hfP, hfK, hfv, hf0⟩ := exists_equivariant_extension D.P K₁ T hTm
    fun p hp => hTv p (hK₁₀ hp)
  have hfs : f ∈ D.smoothSpace := ⟨fun p x => hfP p x, K₁, hK₁o, hfK⟩
  refine ⟨(⟨f, D.smoothSpace_le_contSpace hfs⟩ : ↥D.contSpace), hfs, ?_, fun x => ?_⟩
  · change f 1 = v
    have h := hfv 1 1 K₁.one_mem
    rw [Subgroup.coe_one, mul_one] at h
    rw [h]
    exact hTv 1 K₀.one_mem
  change f x = 0 ∨ ∃ s : ↥(d.HQ D.FW D.FV), f x = _
  by_cases hx : ∃ p : ↥D.P, ∃ k ∈ K₁, (x : ↥d.G) = p * k
  · obtain ⟨p, k, hk, e⟩ := hx
    obtain ⟨a, ha, b, hb, hab⟩ := hK₁ (K₁.inv_mem hk)
    -- `k = b⁻¹ a⁻¹`, so `x = s a⁻¹` with `s = p b⁻¹ ∈ H ∩ Q̄`
    have hk' : k = b⁻¹ * a⁻¹ := by
      rw [← mul_inv_rev]; exact (inv_eq_iff_eq_inv.1 hab.symm)
    have hs : (p : ↥d.G) * b⁻¹ = x * a := by rw [e, hk']; group
    have hsP : (p : ↥d.G) * b⁻¹ ∈ D.P := D.P.mul_mem p.2 (D.P.inv_mem hb.1)
    have hsH : (p : ↥d.G) * b⁻¹ ∈ d.H := hs ▸ d.H.mul_mem x.2 ha.1
    refine .inr ⟨⟨(p : ↥d.G) * b⁻¹, hsH, hsP⟩, ?_⟩
    have h1 : T (p * ⟨b⁻¹, D.P.inv_mem hb.1⟩) v = T p v := by
      rw [hTm, hTv _ (K₀.inv_mem hb.2)]
    rw [e, hfv p k hk, ← h1, ← modularCharacter_HQ hopen]
    rfl
  · exact .inl (hf0 x hx)

section ParInd

variable (D : d.ParIndData)

private theorem Lsigma_zero_left (v' : D.σ.H) : d.Lsigma D (0 : D.σ.H) v' = 0 :=
  integral_eq_zero_of_ae (.of_forall fun _ =>
    (congrArg _ (inner_zero_right (𝕜 := ℂ) (E := D.σ.H) _)).trans (mul_zero _))

private theorem Lsigma_zero_right (v : D.σ.H) : d.Lsigma D v (0 : D.σ.H) = 0 :=
  integral_eq_zero_of_ae (.of_forall fun _ =>
    (congrArg _ ((congrArg (fun u : D.σ.H => ⟪u, v⟫_ℂ) (map_zero _)).trans
      (inner_zero_left (𝕜 := ℂ) (E := D.σ.H) _))).trans (mul_zero _))

/-- A smooth induced function takes values in `σ^∞`. -/
private theorem toFun_mem_smoothVectors (f : D.Pre) {K' : Subgroup ↥d.G}
    (ho : IsOpen (K' : Set ↥d.G)) (hc : IsCompact (K' : Set ↥d.G)) (hf : f ∈ D.preFix K')
    (x : ↥d.G) : D.toFun f x ∈ smoothVectors D.σ :=
  fixedSpace_le_smoothVectors D.σ (D.isOpen_leviFix ho x) (D.toFun_mem_fixedSpace ho hc hf x)

/-- The `K'`-fixed induced functions as vectors of `i_Q̄^G(σ)`. -/
private theorem map_preFix_le (K' : Subgroup ↥d.G) : (D.preFix K').map
    (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil).toLinearMap ≤
      fixedSpace (d.parInd D) K' := by
  rintro _ ⟨f, hf, rfl⟩ k hk
  exact (D.rho_coe k f).trans (congrArg _ (hf k hk))

private theorem toFun_mem_smoothSpace (f : D.Pre) {K' : Subgroup ↥d.G}
    (ho : IsOpen (K' : Set ↥d.G)) (hf : f ∈ D.preFix K') : D.toFun f ∈ D.smoothSpace :=
  ⟨(D.toFun_mem f).1, K', ho, fun x _ hk => D.toFun_mul_of_mem_preFix hf x hk⟩

/-- `𝓛_π = 0` if it vanishes on the smooth induced functions: these are dense in the vectors fixed
by a compact open subgroup, on which `𝓛_π` is bounded. -/
private theorem Lpi_parInd_eq_zero {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hπ : d.IsTemperedChi χ (d.parInd D))
    (h0 : ∀ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) → IsCompact (K' : Set ↥d.G) →
      ∀ f ∈ D.preFix K', ∀ f' ∈ D.preFix K', d.Lpi χ ψ IW (d.parInd D) (f : D.Hil) (f' : D.Hil) = 0)
    {e e' : (d.parInd D).H} (he : e ∈ localSmoothVectors F (d.parInd D))
    (he' : e' ∈ localSmoothVectors F (d.parInd D)) : d.Lpi χ ψ IW (d.parInd D) e e' = 0 := by
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  -- a compact open subgroup that fixes `e` and `e'`
  rw [localSmoothVectors_of_isUltrametricDist] at he he'
  obtain ⟨U, hU, hUe⟩ := (mem_smoothVectors_iff _).1 he
  obtain ⟨U', hU', hUe'⟩ := (mem_smoothVectors_iff _).1 he'
  obtain ⟨K', ho, hc, hKU⟩ := exists_compactOpenSubgroup_subset _
    ((hU.inter hU').mem_nhds ⟨U.one_mem, U'.one_mem⟩)
  have heK : e ∈ fixedSpace (d.parInd D) K' := fun k hk => hUe k (hKU hk).1
  have heK' : e' ∈ fixedSpace (d.parInd D) K' := fun k hk => hUe' k (hKU hk).2
  obtain ⟨C, hC, hle⟩ := d.exists_norm_Lpi_le (χ := χ) ψ IW ho hc
  have hs : fixedSpace (d.parInd D) K' ≤ localSmoothVectors F (d.parInd D) :=
    (fixedSpace_le_smoothVectors _ ho).trans (localSmoothVectors_of_isUltrametricDist _).ge
  have hM := map_preFix_le D K'
  have hcl := D.fixedSpace_parInd_le hc
  -- first in the variable `e`, for `e'` an induced function, then in `e'`
  have h1 : ∀ f' ∈ D.preFix K', ∀ e ∈ fixedSpace (d.parInd D) K',
      d.Lpi χ ψ IW (d.parInd D) e (f' : D.Hil) = 0 := fun f' hf' => by
    have hf'K : (f' : D.Hil) ∈ fixedSpace (d.parInd D) K' := hM ⟨f', hf', rfl⟩
    refine eq_zero_of_le_topologicalClosure (T := fun e => d.Lpi χ ψ IW (d.parInd D) e (f' : D.Hil))
      (C := C * ‖(f' : D.Hil)‖) hM hcl
      (fun a ha b hb => d.Lpi_add_left ψ IW hπ (hs ha) (hs hb) (hs hf'K)) (fun a ha => ?_) ?_
    · exact (hle _ hπ a ha _ hf'K).trans_eq (mul_right_comm _ _ _)
    · rintro _ ⟨f, hf, rfl⟩
      exact h0 K' ho hc f hf f' hf'
  refine eq_zero_of_le_topologicalClosure (T := fun e' => d.Lpi χ ψ IW (d.parInd D) e e')
    (C := C * ‖e‖) hM hcl
    (fun a ha b hb => d.Lpi_add_right ψ IW hπ (hs heK) (hs ha) (hs hb))
    (fun a ha => hle _ hπ e heK a ha) ?_ e' heK'
  rintro _ ⟨f', hf', rfl⟩
  exact h1 f' hf' e heK

/-- `∫_H w ‖f‖² ≠ 0` for an induced function with `f(1) ≠ 0`. -/
private theorem integral_weight_norm_sq_ne_zero
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hnull : (haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))ᶜ = 0)
    {w : ↥d.H → ℝ≥0} (hw : IsCosetWeight d.H D.P w) (f : D.Pre) (hf : D.toFun f 1 ≠ 0) :
    ∫ x : ↥d.H, (w x : ℂ) * ((‖D.toFun f x‖ ^ 2 : ℝ) : ℂ) ∂haar ≠ 0 := by
  have := d.isMulRightInvariant_haar_H
  have : LocallyCompactSpace ↥(d.H ⊓ D.toIwasawaDecomp.P) := locallyCompactSpace_HQ D.FW D.FV
  have h₀ := D.toIwasawaDecomp.exists_integral_K_eq_integral_weight d.H d.isClosed_H_in_G
    hopen hnull
  obtain ⟨c, hc, h⟩ := h₀
  have hcont : Continuous fun x : ↥d.G => ‖D.toFun f x‖ ^ 2 := (D.continuous_toFun f).norm.pow 2
  have h1 := (h w hw (fun x => ((‖D.toFun f x‖ ^ 2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hcont) fun p x => by
      have h2 := D.inner_toFun_mul f f p x
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
      push_cast
      exact h2).2
  intro h0
  rw [h0, mul_zero, integral_complex_ofReal, Complex.ofReal_eq_zero] at h1
  have hpos : 0 < ∫ k : ↥D.K, ‖D.toFun f k‖ ^ 2 ∂haar :=
    (hcont.comp continuous_subtypeVal).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun _ => sq_nonneg _) (x := 1)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hf))
  exact hpos.ne' h1

/-- For the sections `f`, `f'` of `v`, `v'`:
`𝓛_σ(f(x), f'(y)) ‖v‖² ‖v'‖² = ‖f(x)‖² ‖f'(y)‖² 𝓛_σ(v, v')` for all `x, y ∈ H`. -/
private theorem Lsigma_section (hA : TrivialOnAGH D) {v v' u u' : D.σ.H}
    (hu : u = 0 ∨ ∃ s : ↥(d.HQ D.FW D.FV), u = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) •
      D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v)
    (hu' : u' = 0 ∨ ∃ s : ↥(d.HQ D.FW D.FV), u' = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) •
      D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v') :
    d.Lsigma D u u' * ((‖v‖ ^ 2 * ‖v'‖ ^ 2 : ℝ) : ℂ) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) * ((‖u'‖ ^ 2 : ℝ) : ℂ) * d.Lsigma D v v' :=
  integral_inner_mul_norm_sq (d.AGHinHQ D.FW D.FV) (isClosed_AGHinHQ _ _) (AGHinHQ_le_center _ _)
    (rhoHQ D) (fun _ a b => D.σ.isUnitary.inner_map_map _ a b) (fun a ha => hA a a.2.2 ha) hu hu'

end ParInd

/-- The double integral of `𝓛_σ(f(x), f'(y))` does not vanish for sections `f`, `f'` of `v`, `v'`
with `𝓛_σ(v, v') ≠ 0`: it is a multiple of `𝓛_σ(v, v') ∫_H w ‖f‖² ∫_H w ‖f'‖²`. -/
private theorem integral_Lsigma_section_ne_zero (D : d.ParIndData) (hA : TrivialOnAGH D)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hnull : (haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))ᶜ = 0)
    {w : ↥d.H → ℝ≥0} (hw : IsCosetWeight d.H D.P w) {v v' : D.σ.H} (hv : d.Lsigma D v v' ≠ 0)
    (f f' : D.Pre) (hf1 : D.toFun f 1 = v) (hf'1 : D.toFun f' 1 = v')
    (hf : ∀ x : ↥d.H, D.toFun f x = 0 ∨ ∃ s : ↥(d.HQ D.FW D.FV),
      D.toFun f x = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v)
    (hf' : ∀ x : ↥d.H, D.toFun f' x = 0 ∨ ∃ s : ↥(d.HQ D.FW D.FV),
      D.toFun f' x =
        ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v') :
    ∫ x : ↥d.H, ∫ y : ↥d.H, ((w x : ℂ) * w y) *
      d.Lsigma D (D.toFun f x) (D.toFun f' y) ∂haar ∂haar ≠ 0 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ Lsigma_zero_left D v')
  have hv0' : v' ≠ 0 := fun h => hv (h ▸ Lsigma_zero_right D v)
  have hI := integral_weight_norm_sq_ne_zero D hopen hnull hw f (hf1 ▸ hv0)
  have hI' := integral_weight_norm_sq_ne_zero D hopen hnull hw f' (hf'1 ▸ hv0')
  have hN : (((‖v‖ ^ 2 * ‖v'‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hv0)) (pow_ne_zero 2 (norm_ne_zero_iff.2 hv0')))
  exact integral_integral_ne_zero_of_mul_eq w (fun x y => d.Lsigma D (D.toFun f x) (D.toFun f' y))
    (fun x => ((‖D.toFun f x‖ ^ 2 : ℝ) : ℂ)) (fun y => ((‖D.toFun f' y‖ ^ 2 : ℝ) : ℂ)) hN hv
    (fun x y => Lsigma_section D hA (hf x) (hf' y)) hI hI'

/-- **`𝓛_π ≠ 0 ⇔ 𝓛_σ ≠ 0`** for `π = i_Q̄^G(σ)`, `r = 0`, `H Q̄` open with null complement and `σ`
tempered (Thesis Prop. 9.3.7, proof; Beuzart-Plessis, Astérisque 418, Prop. 7.4.1, (7.4.11),
p. 174). -/
theorem exists_Lpi_parInd_ne_zero_iff (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hnull : (haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))ᶜ = 0)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    (∃ e ∈ localSmoothVectors F (d.parInd D), ∃ e' ∈ localSmoothVectors F (d.parInd D),
      d.Lpi χ ψ IW (d.parInd D) e e' ≠ 0) ↔
      ∃ v ∈ smoothVectors D.σ, ∃ v' ∈ smoothVectors D.σ, d.Lsigma D v v' ≠ 0 := by
  have h₀ := exists_Lpi_parInd_eq hr D hopen hnull hσ (χ := χ)
  obtain ⟨c, hc, h⟩ := h₀ hχ ψ IW
  obtain ⟨w, hw⟩ := exists_isCosetWeight d.isClosed_H_in_G (d.isClosed_whittB D.FW D.FV)
  constructor
  · rintro ⟨e, he, e', he', hne⟩
    by_contra hcon
    have h0 : ∀ v ∈ smoothVectors D.σ, ∀ v' ∈ smoothVectors D.σ, d.Lsigma D v v' = 0 :=
      fun v hv v' hv' => by_contra fun hn => hcon ⟨v, hv, v', hv', hn⟩
    refine hne (Lpi_parInd_eq_zero D ψ IW ⟨weaklyContainedIn_parInd D hσ,
      D.hasCentralChar_parInd_of_sigma hχ⟩ (fun K' ho hc' f hf f' hf' => ?_) he he')
    rw [(h w hw f f' (toFun_mem_smoothSpace D f ho hf) (toFun_mem_smoothSpace D f' ho hf')).2]
    have h1 : ∀ x y : ↥d.H, d.Lsigma D (D.toFun f x) (D.toFun f' y) = 0 := fun x y =>
      h0 _ (toFun_mem_smoothVectors D f ho hc' hf x) _ (toFun_mem_smoothVectors D f' ho hc' hf' y)
    simp only [h1, mul_zero, integral_zero]
  · rintro ⟨v, hv, v', hv', hne⟩
    have h₁ := exists_section D hopen hv
    have h₂ := exists_section D hopen hv'
    obtain ⟨f, hfs, hf1, hf⟩ := h₁
    obtain ⟨f', hfs', hf1', hf'⟩ := h₂
    refine ⟨_, coe_mem_localSmoothVectors D f hfs, _, coe_mem_localSmoothVectors D f' hfs', ?_⟩
    rw [(h w hw f f' hfs hfs').2]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (integral_Lsigma_section_ne_zero D
      (trivialOnAGH_of_centralChar (D := D) (χ := χ) hχ) hopen hnull hw hne f f' hf1 hf1' hf hf')

/-- The central character of `σ` does not change under conjugation of `Q̄`. -/
private theorem conj_σ_mk_eq_smul (D : d.ParIndData) (g : ↥d.G) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (a : ↥d.AG) : (D.conj g).σ.ρ (QuotientGroup.mk (⟨(a : ↥d.G),
      d.AG_le_whittB (D.conj g).FW (D.conj g).FV a.property⟩ : ↥(D.conj g).P)) =
        (χ.toHom a : ℂ) • 1 := by
  let S : D.σ.H →L[ℂ] D.σ.H := (D.conj g).σ.ρ (QuotientGroup.mk (⟨(a : ↥d.G),
    d.AG_le_whittB (D.conj g).FW (D.conj g).FV a.property⟩ : ↥(D.conj g).P))
  have h : S = D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) :=
    ContinuousLinearMap.ext fun v => conj_σ_mk_center D g (d.AG_le_center a.2) _ _ v
  exact h.trans (hχ a)

/-- **`𝓛_π ≠ 0 ⇔ 𝓛_σ ≠ 0` for an arbitrary parabolic subgroup**, after conjugation to one for which
`H Q̄` is open (Thesis Prop. 9.3.7, proof: "up to conjugating `Q`"). -/
theorem exists_conj_Lpi_parInd_ne_zero_iff (hr : d.r = 0) (D : d.ParIndData)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    ∃ g : ↥d.G, IsOpen ((d.H : Set ↥d.G) * ((D.conj g).P : Set ↥d.G)) ∧
      ((∃ e ∈ localSmoothVectors F (d.parInd D), ∃ e' ∈ localSmoothVectors F (d.parInd D),
        d.Lpi χ ψ IW (d.parInd D) e e' ≠ 0) ↔
        ∃ v ∈ smoothVectors (D.conj g).σ, ∃ v' ∈ smoothVectors (D.conj g).σ,
          d.Lsigma (D.conj g) v v' ≠ 0) := by
  obtain ⟨g, hopen, hnull, -⟩ := exists_conj_isOpen_and_haar_compl_eq_zero D.FW D.FV
  have hσ' := (weaklyContainedIn_conj_σ_iff D g).2 hσ
  have hχ' := conj_σ_mk_eq_smul D g (χ := χ)
  have h := exists_Lpi_parInd_ne_zero_iff hr (D.conj g) hopen hnull hσ' (χ := χ)
  have h₁ := exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW (parInd_conj D g)
  exact ⟨g, hopen, h₁.trans (h (hχ' hχ) ψ IW)⟩

end GGPData

end GSpinGGP
