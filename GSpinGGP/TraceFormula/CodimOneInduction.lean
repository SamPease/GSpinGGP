/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.EquivariantExtension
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
* `GGPData.Lsigma_rho_rho`: `𝓛_σ(σ(s)v, σ(t)v') = δ_{H_Q̄}(s)^{1/2} δ_{H_Q̄}(t)^{1/2} 𝓛_σ(v, v')`
  if `σ` is trivial on `A_{G,H}`.
* `GGPData.integrable_Lsigma`: the integral converges absolutely on smooth vectors if `r = 0`,
  `H Q̄` is open, and `σ` is tempered and trivial on `A_{G,H}`.
* `GGPData.exists_norm_Lsigma_le`: under the same hypotheses on `H Q̄` and `σ`, `𝓛_σ` is bounded on
  the vectors fixed by an open subgroup; `GGPData.Lsigma_eq_zero_of_le_closure_span`: its
  vanishing there can be tested on a set with dense span.
* `GGPData.integrable_matCoeff_and_Lpi_eq_integral`: for `r = 0` the form `𝓛_π` is an absolutely
  convergent integral.
* `GGPData.exists_Lpi_parInd_eq`: `𝓛_π(f, f') = c ∫∫_{(H_Q̄\H)²} 𝓛_σ(f(x), f'(y)) dx dy` for
  `π = i_Q̄^G(σ)`, if `r = 0` and `H Q̄` is open. Then `H Q̄` has null complement
  (`haar_compl_eq_zero_of_isOpen`).
* `GGPData.ParIndData.exists_smooth_toFun_one_eq`: a smooth induced function supported near `Q̄`
  with a given value at `1`.
* `GGPData.exists_Lpi_parInd_ne_zero_iff`: under the same hypotheses `𝓛_π ≠ 0 ⇔ 𝓛_σ ≠ 0`, where `π`
  and `σ` are tested on smooth vectors.
* `GGPData.exists_conj_Lpi_parInd_ne_zero_iff`: the same for an arbitrary parabolic subgroup, after
  conjugation to one with `H Q̄` open (`exists_conj_isOpen_and_haar_compl_eq_zero`).
* `GGPData.exists_Lsigma_eq_of_HQ_le_AGH`, `GGPData.exists_Lpi_parInd_ne_zero_of_HQ_le_AGH`: if
  `H_Q̄ = A_{G,H}`, then `𝓛_σ` is a positive multiple of the scalar product, and `𝓛_π ≠ 0`.

`σ` may be reducible and is not assumed admissible.

Source: Thesis Prop. 9.3.7, first part of the proof, (9.3.8)–(9.3.12); Beuzart-Plessis,
Astérisque 418, Prop. 7.4.1, (7.4.7)–(7.4.11), pp. 172–174.

## The three cases

`Lsigma` and `Lsigma_rho_rho` are for every local field of characteristic zero. The convergence
statement and what follows from it have the same form in all cases, and this file proves the
non-archimedean half, where `σ^∞` is `smoothVectors D.σ`. Over `ℝ` and `ℂ` (Beuzart-Plessis,
p. 174) `ParIndData.exists_smooth_toFun_one_eq` is replaced by a smooth section of `H → H_Q̄\H` over
a small open set, and `𝓛_σ ≠ 0` is tested on smooth compactly supported functions on that set with
values in `σ^∞`. This needs the continuity of `𝓛_σ` on `σ^∞` (Beuzart-Plessis (7.4.10)), of which
`exists_norm_Lsigma_le` is the non-archimedean form.
-/

open Filter MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F]

section AnyLocalField
variable [LocalField F] {d : GGPData F}

/-- `𝓛_σ(v, v') = ∫_{H_Q̄/A_{G,H}} (v, σ(s)v') δ_{H_Q̄}(s)^{1/2} d_L s`, where `Q̄ = D.P`.
This is the form of the codimension-one case `r = 0`, where `ξ = 1`. It is meaningful for `σ`
trivial on `A_{G,H}`, when the integrand does not depend on the representative of `s`. -/
def Lsigma (D : d.ParIndData) (v v' : D.σ.H) : ℂ :=
  ∫ q : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV,
    ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.HQ D.FW D.FV)) : ↥d.G),
        (Quotient.out q : ↥(d.HQ D.FW D.FV)).2.2⟩) v', v⟫_ℂ ∂haar

/-- `s ↦ σ(s)` on `H_Q̄`. -/
private def rhoHQ (D : d.ParIndData) : ↥(d.HQ D.FW D.FV) →* (D.σ.H →L[ℂ] D.σ.H) :=
  D.σ.ρ.comp ((QuotientGroup.mk' _).comp (Subgroup.inclusion inf_le_right))

/-- `σ` is trivial on `A_{G,H}`. -/
def TrivialOnAGH (D : d.ParIndData) : Prop :=
  ∀ (a : ↥d.G) (haP : a ∈ D.P), a ∈ d.AGH → D.σ.ρ (QuotientGroup.mk ⟨a, haP⟩) = 1

/-- `𝓛_σ(σ(s)v, σ(t)v') = δ(s)^{1/2} δ(t)^{1/2} 𝓛_σ(v, v')` for `s, t ∈ H_Q̄`, `δ = δ_{H_Q̄}`,
if `σ` is trivial on `A_{G,H}`. -/
theorem Lsigma_rho_rho (D : d.ParIndData) (hA : TrivialOnAGH D)
    (s t : ↥(d.HQ D.FW D.FV)) (v v' : D.σ.H) :
    d.Lsigma D (D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v) (D.σ.ρ (QuotientGroup.mk ⟨t, t.2.2⟩) v') =
      ((√(modularCharacter s : ℝ) * √(modularCharacter t : ℝ) : ℝ) : ℂ) *
        d.Lsigma D v v' :=
  integral_sqrt_modularCharacter_mul_inner (d.AGHinHQ D.FW D.FV) (isClosed_AGHinHQ _ _)
    (AGHinHQ_le_center _ _) (rhoHQ D) (fun _ a b => D.σ.isUnitary.inner_map_map _ a b)
    (fun a ha => hA a a.2.2 ha) s t v v'

/-- The integrand of `𝓛_σ` is measurable on `H_Q̄/A_{G,H}`. -/
private theorem measurable_Lsigma_integrand (D : d.ParIndData) (hA : TrivialOnAGH D)
    (v v' : D.σ.H) : Measurable (fun q : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV =>
      ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
        ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.HQ D.FW D.FV)) : ↥d.G),
          (Quotient.out q : ↥(d.HQ D.FW D.FV)).2.2⟩) v', v⟫_ℂ) := by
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

end AnyLocalField

variable [PAdicField F] {d : GGPData F}

/-- **The bound of the integrand of `𝓛_σ`** if `r = 0`, `H Q̄` is open and `σ` is tempered: there is
an integrable function `Φ` on `H_Q̄/A_{G,H}`, namely `Ξ^L δ^{1/2}`, such that the integrand of
`𝓛_σ(v, v')` is at most `C ‖v‖ ‖v'‖ Φ` on the vectors fixed by a given open subgroup. -/
private theorem exists_norm_Lsigma_integrand_le (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) :
    ∃ Φ : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV → ℝ, Integrable Φ haar ∧
      ∀ K' : Subgroup (d.LeviQuot D.FW D.FV), IsOpen (K' : Set (d.LeviQuot D.FW D.FV)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ fixedSpace D.σ K', ∀ v' ∈ fixedSpace D.σ K', ∀ q,
          ‖((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
            ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.HQ D.FW D.FV)) : ↥d.G),
              (Quotient.out q : ↥(d.HQ D.FW D.FV)).property.2⟩) v', v⟫_ℂ‖ ≤
            C * ‖v‖ * ‖v'‖ * Φ q := by
  obtain ⟨FW, FV, _, _, _, σ⟩ := D
  obtain ⟨L, rfl, rfl⟩ := exists_flagLeviDatum FW FV
  -- a minimal parabolic subgroup below `Q̄` and the corresponding function `Ξ^L`
  obtain ⟨FW₀, hW₀, hWle⟩ := L.FW.exists_isFull_flagStab_le d.nondeg
  obtain ⟨FV₀, hV₀, hVle⟩ := L.FV.exists_isFull_flagStab_le d.nondeg_QV
  obtain ⟨IW, rfl, rfl⟩ := exists_iwasawaDatum_of_isFull hW₀ hV₀
  have hP : IW.P0 ≤ L.P := fun _ h => ⟨hWle h.1, hVle h.2⟩
  obtain ⟨I, IM, hI, hIM, -⟩ := L.exists_compatible_iwasawaPairs IW.FW IW.FV hW₀ hV₀ hP
  refine ⟨_, integrable_xiHQ_of_r_eq_zero hr L hopen IW hP (IM : IwasawaDecomp ↥L.M)
    (hIM.trans (by rw [hI])) 0, fun K' hK' => ?_⟩
  -- the bound of the coefficients of `σ` by `Ξ^L`
  have : SecondCountableTopology ↥L.M := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let ε := L.isLevi.leviQuotContinuousMulEquiv
  obtain ⟨C, hC0, hC⟩ := (IM : IwasawaDecomp ↥L.M).exists_norm_coeff_le
    (K' := K'.comap ε.toMulEquiv.toMonoidHom) (hK'.preimage ε.continuous)
  have hs : fixedSpace σ K' ≤ fixedSpace (σ.comapCME ε) (K'.comap ε.toMulEquiv.toMonoidHom) :=
    fun v hv k hk => hv (ε k) hk
  refine ⟨C, hC0, fun v hv v' hv' q => ?_⟩
  have h := hC _ ((weaklyContainedIn_comapCME_iff ε σ).2 hσ) v' (hs hv') v (hs hv)
    (L.isLevi.proj ⟨(Quotient.out q : ↥(d.HQ L.FW L.FV)),
      (Quotient.out q : ↥(d.HQ L.FW L.FV)).property.2⟩)
  have e : ε (L.isLevi.proj ⟨(Quotient.out q : ↥(d.HQ L.FW L.FV)),
      (Quotient.out q : ↥(d.HQ L.FW L.FV)).property.2⟩) =
      QuotientGroup.mk ⟨(Quotient.out q : ↥(d.HQ L.FW L.FV)),
        (Quotient.out q : ↥(d.HQ L.FW L.FV)).property.2⟩ := by
    rw [← L.isLevi.leviQuotEquiv_symm_mk]
    exact L.isLevi.leviQuotEquiv.apply_symm_apply _
  rw [UnitaryRep.comapCME_ρ, e] at h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_zero, mul_one,
    ← mul_assoc, mul_comm, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

/-- `𝓛_σ` converges absolutely on smooth vectors if `r = 0`, `H Q̄` is open, and `σ` is tempered
and trivial on `A_{G,H}`. -/
theorem integrable_Lsigma (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hA : TrivialOnAGH D)
    {v v' : D.σ.H} (hv : v ∈ smoothVectors D.σ) (hv' : v' ∈ smoothVectors D.σ) :
    Integrable (fun q : ↥(d.HQ D.FW D.FV) ⧸ d.AGHinHQ D.FW D.FV =>
      ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
        ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.HQ D.FW D.FV)) : ↥d.G),
          (Quotient.out q : ↥(d.HQ D.FW D.FV)).2.2⟩) v', v⟫_ℂ) haar := by
  obtain ⟨Φ, hΦ, h⟩ := exists_norm_Lsigma_integrand_le hr D hopen hσ
  obtain ⟨U, hU, hUv⟩ := (mem_smoothVectors_iff D.σ).1 hv
  obtain ⟨U', hU', hUv'⟩ := (mem_smoothVectors_iff D.σ).1 hv'
  obtain ⟨C, -, hC⟩ := h (U ⊓ U') (hU.inter hU')
  exact (hΦ.const_mul _).mono' (measurable_Lsigma_integrand D hA v v').aestronglyMeasurable
    (.of_forall (hC v (fun k hk => hUv k hk.1) v' fun k hk => hUv' k hk.2))

/-- **`𝓛_σ` is bounded on the vectors fixed by an open subgroup** (Thesis, (9.3.11);
Beuzart-Plessis, Astérisque 418, (7.4.10), p. 174: `𝓛_σ` is continuous), if `r = 0`, `H Q̄` is open
and `σ` is tempered. -/
theorem exists_norm_Lsigma_le (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    {K' : Subgroup (d.LeviQuot D.FW D.FV)} (hK' : IsOpen (K' : Set (d.LeviQuot D.FW D.FV))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ fixedSpace D.σ K', ∀ v' ∈ fixedSpace D.σ K',
      ‖d.Lsigma D v v'‖ ≤ C * ‖v‖ * ‖v'‖ := by
  obtain ⟨Φ, hΦ, h⟩ := exists_norm_Lsigma_integrand_le hr D hopen hσ
  obtain ⟨C, hC0, hC⟩ := h K' hK'
  refine ⟨C * |∫ q, Φ q ∂haar|, by positivity, fun v hv v' hv' => ?_⟩
  refine (norm_integral_le_of_norm_le (hΦ.const_mul (C * ‖v‖ * ‖v'‖))
    (.of_forall (hC v hv v' hv'))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans_eq ?_
  ring

/-- `𝓛_σ` is additive in the first variable on smooth vectors. -/
theorem Lsigma_add_left (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) (hA : TrivialOnAGH D)
    {a b v' : D.σ.H} (ha : a ∈ smoothVectors D.σ) (hb : b ∈ smoothVectors D.σ)
    (hv' : v' ∈ smoothVectors D.σ) :
    d.Lsigma D (a + b) v' = d.Lsigma D a v' + d.Lsigma D b v' := by
  refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) (integral_add
    (integrable_Lsigma hr D hopen hσ hA ha hv') (integrable_Lsigma hr D hopen hσ hA hb hv'))
  exact (congrArg _ (inner_add_right (𝕜 := ℂ) (E := D.σ.H) _ _ _)).trans (mul_add _ _ _)

/-- `𝓛_σ` is additive in the second variable on smooth vectors. -/
theorem Lsigma_add_right (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) (hA : TrivialOnAGH D)
    {v a b : D.σ.H} (hv : v ∈ smoothVectors D.σ) (ha : a ∈ smoothVectors D.σ)
    (hb : b ∈ smoothVectors D.σ) :
    d.Lsigma D v (a + b) = d.Lsigma D v a + d.Lsigma D v b := by
  refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) (integral_add
    (integrable_Lsigma hr D hopen hσ hA hv ha) (integrable_Lsigma hr D hopen hσ hA hv hb))
  exact (congrArg _ ((congrArg (fun u : D.σ.H => ⟪u, v⟫_ℂ) (map_add _ _ _)).trans
    (inner_add_left (𝕜 := ℂ) (E := D.σ.H) _ _ _))).trans (mul_add _ _ _)

/-- **The vanishing of `𝓛_σ` can be tested on a set** `S` of vectors fixed by an open subgroup, if
`S` is stable under scalars and its span is dense in the fixed vectors (Beuzart-Plessis,
Astérisque 418, p. 175), by `exists_norm_Lsigma_le`. -/
theorem Lsigma_eq_zero_of_le_closure_span (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) (hA : TrivialOnAGH D)
    {K' : Subgroup (d.LeviQuot D.FW D.FV)} (hK' : IsOpen (K' : Set (d.LeviQuot D.FW D.FV)))
    {S : Set D.σ.H} (hS : S ⊆ fixedSpace D.σ K') (hsmul : ∀ (a : ℂ), ∀ x ∈ S, a • x ∈ S)
    (hcl : fixedSpace D.σ K' ≤ (Submodule.span ℂ S).topologicalClosure)
    (h0 : ∀ v ∈ S, ∀ v' ∈ S, d.Lsigma D v v' = 0) :
    ∀ v ∈ fixedSpace D.σ K', ∀ v' ∈ fixedSpace D.σ K', d.Lsigma D v v' = 0 := by
  obtain ⟨C, -, hle⟩ := exists_norm_Lsigma_le hr D hopen hσ hK'
  have hs : fixedSpace D.σ K' ≤ smoothVectors D.σ := fixedSpace_le_smoothVectors _ hK'
  have hM : Submodule.span ℂ S ≤ fixedSpace D.σ K' := Submodule.span_le.2 hS
  have hMs := hM.trans hs
  have hl := @Lsigma_add_left _ _ _ d hr D hopen hσ hA
  have hr := @Lsigma_add_right _ _ _ d hr D hopen hσ hA
  have h1 : ∀ x ∈ S, ∀ y ∈ Submodule.span ℂ S, d.Lsigma D x y = 0 := by
    intro x hx y hy
    have hxs := hs (hS hx)
    induction hy using Submodule.closure_induction with
    | zero => simpa using hr hxs (Submodule.zero_mem _) (Submodule.zero_mem _)
    | add a b ha hb iha ihb => rw [hr hxs (hMs ha) (hMs hb), iha, ihb, add_zero]
    | smul_mem a y hy => exact h0 x hx _ (hsmul a y hy)
  have h2 : ∀ x ∈ Submodule.span ℂ S, ∀ y ∈ Submodule.span ℂ S, d.Lsigma D x y = 0 := by
    intro x hx y hy
    have hys := hMs hy
    induction hx using Submodule.closure_induction with
    | zero => simpa using hl (Submodule.zero_mem _) (Submodule.zero_mem _) hys
    | add a b ha hb iha ihb => rw [hl (hMs ha) (hMs hb) hys, iha, ihb, add_zero]
    | smul_mem a x hx => exact h1 _ (hsmul a x hx) y hy
  exact eq_zero_of_le_topologicalClosure₂ (T := d.Lsigma D) hM hcl
    (fun a ha b hb v' hv' => hl (hs ha) (hs hb) (hs hv'))
    (fun v hv a ha b hb => hr (hs hv) (hs ha) (hs hb)) hle h2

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
    have h1 : π.ρ (a : ↥d.G) = 1 := hπ.rho_eq_one ha
    rw [matCoeff, Subgroup.coe_mul, map_mul, h1, mul_one, matCoeff]
  have hm : Measurable fun q : d.HmodAGH => d.matCoeff π e e' (Quotient.out q : ↥d.H) :=
    measurable_comp_out_of_invariant d.AGHinH (f := fun h : ↥d.H => d.matCoeff π e e' h)
      (((π.strongCont e').comp continuous_subtypeVal).inner continuous_const).measurable hinv
  have hi : Integrable (fun q : d.HmodAGH => d.matCoeff π e e' (Quotient.out q : ↥d.H)) haar :=
    ((d.integrable_xiHC_out hr IW).const_mul C).mono' hm.aestronglyMeasurable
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

/-- `x ↦ (f(x), f'(x g))` is multiplied by `δ_Q̄(p)` under `x ↦ p x`. -/
private theorem inner_toFun_mul_mul (f f' : D.Pre) (g : ↥d.G) (p : ↥D.P) (x : ↥d.G) :
    ⟪D.toFun f' ((p : ↥d.G) * x * g), D.toFun f ((p : ↥d.G) * x)⟫_ℂ =
      ((modularCharacter p : ℝ) : ℂ) * ⟪D.toFun f' (x * g), D.toFun f x⟫_ℂ :=
  D.inner_toFun_mul (D.rightTransLin g f') f p x

variable {D} in
private theorem trivialOnAGH_of_centralChar {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1) :
    TrivialOnAGH D := fun a haP ha => by
  have h := hχ ⟨a, d.AGH_le_AG ha⟩
  rw [χ.trivial_AGH a ha, Circle.coe_one, one_smul] at h
  exact h

/-- An induced function is invariant under `A_{G,H}` if `σ` is trivial on it. -/
private theorem toFun_mul_AGH (hA : TrivialOnAGH D) (f : D.Pre) (x : ↥d.G) {a : ↥d.G}
    (ha : a ∈ d.AGH) : D.toFun f (x * a) = D.toFun f x := by
  have haP : a ∈ D.P := d.AG_le_whittB _ _ (d.AGH_le_AG ha)
  exact (D.toFun_mul_of_mem_center f x (d.AGH_le_center ha) haP).trans
    (congrArg (fun T : D.σ.H →L[ℂ] D.σ.H => T (D.toFun f x)) (hA a haP ha))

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

private instance : LocallyCompactSpace ↥(d.H ⊓ D.toIwasawaDecomp.P) :=
  locallyCompactSpace_HQ D.FW D.FV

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
  let _ : MeasurableSpace (↥(d.H ⊓ D.toIwasawaDecomp.P) ⧸
    d.AGH.subgroupOf (d.H ⊓ D.toIwasawaDecomp.P)) := measurableSpace_HQmodAGH D.FW D.FV
  have : BorelSpace (↥(d.H ⊓ D.toIwasawaDecomp.P) ⧸
    d.AGH.subgroupOf (d.H ⊓ D.toIwasawaDecomp.P)) := borelSpace_HQmodAGH D.FW D.FV
  obtain ⟨c, hc, h₁⟩ := D.toIwasawaDecomp.exists_integral_quotient_integral_K_inner_eq (E := D.σ.H)
    d.H d.AGH d.isClosed_H_in_G
    (by rw [← d.AG_inf_H]; exact d.isClosed_AG.inter d.isClosed_H_in_G)
    d.AGH_le_H (d.AGH_le_AG.trans (d.AG_le_whittB D.FW D.FV)) d.AGH_le_center hopen hnull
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
`r = 0`, `Q̄` is a parabolic subgroup with `H Q̄` open, and `σ` is tempered, then
`𝓛_{i_Q̄^G(σ)}(f, f') = c ∫∫_{(H_Q̄\H)²} 𝓛_σ(f(x), f'(y)) dx dy` for smooth induced functions, with
absolute convergence and a constant `c > 0` that does not depend on `f`, `f'` or the weight. The
integral over `H_Q̄\H` is written with a weight (`IsCosetWeight`). -/
theorem exists_Lpi_parInd_eq (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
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
  have hnull := haar_compl_eq_zero_of_isOpen hopen
  have hA := trivialOnAGH_of_centralChar (D := D) (χ := χ) hχ
  have hπ : d.IsTemperedChi χ (d.parInd D) :=
    ⟨weaklyContainedIn_parInd D hσ, D.hasCentralChar_parInd_of_sigma hχ⟩
  obtain ⟨c, hc, h₁⟩ := exists_integral_integral_K_inner_eq D hA hopen hnull
  refine ⟨c, hc, fun w hw f f' hf hf' => ?_⟩
  have hsm := D.exists_mem_preFix f f' hf hf'
  obtain ⟨K', hK'o, hfK, hf'K⟩ := hsm
  obtain ⟨C, -, hle⟩ := D.exists_integral_norm_inner_le_xiHC IW hσ hK'o
  have h := h₁ w hw f f' (fun g => C * ‖f‖ * ‖f'‖ * IW.xiHC g) (hle f hfK f' hf'K)
    ((d.integrable_xiHC_out hr IW).const_mul _)
  refine ⟨h.1, ?_⟩
  rw [(integrable_matCoeff_and_Lpi_eq_integral hr ψ IW hπ (D.coe_mem_localSmoothVectors f hf)
    (D.coe_mem_localSmoothVectors f' hf')).2, ← h.2]
  exact integral_congr_ae (.of_forall fun q => matCoeff_parInd_coe D f f' _)

/-! ## Nonvanishing -/

/-- The operators `δ_Q̄(p)^{1/2} σ(p)` by which `Q̄` acts on the values of induced functions. -/
private def twistedAct (D : d.ParIndData) (p : ↥D.P) : D.σ.H →L[ℂ] D.σ.H :=
  ((√(modularCharacter p : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk p)

private theorem twistedAct_mul (D : d.ParIndData) (p q : ↥D.P) (e : D.σ.H) :
    twistedAct D (p * q) e = twistedAct D p (twistedAct D q e) := by
  change ((√(modularCharacter (p * q) : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk (p * q)) e =
    ((√(modularCharacter p : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk p)
      (((√(modularCharacter q : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk q) e)
  rw [map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (NNReal.coe_nonneg _),
    ← NNReal.coe_mul, ← map_mul, QuotientGroup.mk_mul, map_mul D.σ.ρ]
  rfl

/-- A smooth vector of `σ` is fixed by `δ_Q̄(p)^{1/2} σ(p)` for `p` in `Q̄ ∩ K₀`, for some compact
open subgroup `K₀` of `G`. -/
private theorem exists_twistedAct_eq (D : d.ParIndData) {v : D.σ.H} (hv : v ∈ smoothVectors D.σ) :
    ∃ K₀ : Subgroup ↥d.G, IsOpen (K₀ : Set ↥d.G) ∧
      ∀ p : ↥D.P, (p : ↥d.G) ∈ K₀ → twistedAct D p v = v := by
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hU, hUv⟩ := (mem_smoothVectors_iff D.σ).1 hv
  have hU' : {p : ↥D.P | (QuotientGroup.mk p : d.LeviQuot D.FW D.FV) ∈ U} ∈ 𝓝 (1 : ↥D.P) :=
    (hU.preimage QuotientGroup.continuous_mk).mem_nhds (by
      rw [Set.mem_preimage, QuotientGroup.mk_one]; exact U.one_mem)
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU'
  obtain ⟨K₀, hK₀o, hK₀c, hK₀V⟩ := exists_compactOpenSubgroup_subset V hV
  refine ⟨K₀, hK₀o, fun p hp => ?_⟩
  have hδ : modularCharacter p = 1 := by
    refine TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := K₀.subgroupOf D.P) ?_ hp
    exact (d.isClosed_whittB D.FW D.FV).isClosedEmbedding_subtypeVal.isCompact_preimage hK₀c
  have hσ : D.σ.ρ (QuotientGroup.mk p) v = v := hUv _ (hVU (hK₀V hp))
  change ((√(modularCharacter p : ℝ) : ℝ) : ℂ) • D.σ.ρ (QuotientGroup.mk p) v = v
  rw [hδ, hσ, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, one_smul]

/-- **A section supported near `Q̄`**: for `v ∈ σ^∞` there is a smooth induced function with value
`v` at `1`, whose value at each point of `H` is `0` or `δ(s)^{1/2} σ(s) v` for some `s ∈ H_Q̄`. In
the source a local section of `H → H_Q̄\H` is used (Beuzart-Plessis, Astérisque 418, p. 174); here
a small open compact subgroup replaces it. -/
theorem ParIndData.exists_smooth_toFun_one_eq (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))) {v : D.σ.H}
    (hv : v ∈ smoothVectors D.σ) :
    ∃ f : D.Pre, D.toFun f ∈ D.smoothSpace ∧ D.toFun f 1 = v ∧
      ∀ x : ↥d.H, D.toFun f x = 0 ∨ ∃ s : ↥(d.HQ D.FW D.FV),
        D.toFun f x = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) •
          D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v := by
  have := d.isMulRightInvariant_haar_H
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have h₀ := exists_twistedAct_eq D hv
  obtain ⟨K₀, hK₀o, hTv⟩ := h₀
  -- `K₁ ⊆ (H ∩ K₀)(Q̄ ∩ K₀)`
  obtain ⟨K₁, hK₁o, -, hK₁⟩ := exists_compactOpenSubgroup_subset _
    (Subgroup.inter_mul_inter_mem_nhds_one d.isClosed_H_in_G (d.isClosed_whittB D.FW D.FV) hopen
      (hK₀o.mem_nhds K₀.one_mem))
  have hK₁₀ : K₁ ≤ K₀ := fun k hk => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hK₁ hk
    exact K₀.mul_mem ha.2 hb.2
  obtain ⟨f, hfP, hfK, hfv, hf0⟩ := exists_equivariant_extension D.P K₁ (twistedAct D)
    (twistedAct_mul D) fun p hp => hTv p (hK₁₀ hp)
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
    have h1 : twistedAct D (p * ⟨b⁻¹, D.P.inv_mem hb.1⟩) v = twistedAct D p v := by
      rw [twistedAct_mul, hTv _ (K₀.inv_mem hb.2)]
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
  have hM := D.map_preFix_le K'
  have hcl := D.fixedSpace_parInd_le hc
  refine eq_zero_of_le_topologicalClosure₂ (T := d.Lpi χ ψ IW (d.parInd D)) hM hcl
    (fun a ha b hb e' he' => d.Lpi_add_left ψ IW hπ (hs ha) (hs hb) (hs he'))
    (fun e he a ha b hb => d.Lpi_add_right ψ IW hπ (hs he) (hs ha) (hs hb))
    (hle _ hπ) ?_ e heK e' heK'
  rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩
  exact h0 K' ho hc f hf f' hf'

/-- `∫_H w ‖f‖² ≠ 0` for an induced function with `f(1) ≠ 0`. -/
private theorem integral_weight_norm_sq_ne_zero
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hnull : (haar : Measure ↥d.G) ((d.H : Set ↥d.G) * (D.P : Set ↥d.G))ᶜ = 0)
    {w : ↥d.H → ℝ≥0} (hw : IsCosetWeight d.H D.P w) (f : D.Pre) (hf : D.toFun f 1 ≠ 0) :
    ∫ x : ↥d.H, (w x : ℂ) * ((‖D.toFun f x‖ ^ 2 : ℝ) : ℂ) ∂haar ≠ 0 := by
  have := d.isMulRightInvariant_haar_H
  obtain ⟨c, hc, h⟩ := D.toIwasawaDecomp.exists_integral_K_eq_integral_weight d.H d.isClosed_H_in_G
    hopen hnull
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

/-- **`𝓛_π ≠ 0 ⇔ 𝓛_σ ≠ 0`** for `π = i_Q̄^G(σ)`, `r = 0`, `H Q̄` open and `σ` tempered (Thesis
Prop. 9.3.7, proof; Beuzart-Plessis, Astérisque 418, Prop. 7.4.1, (7.4.11), p. 174). -/
theorem exists_Lpi_parInd_ne_zero_iff (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    (∃ e ∈ localSmoothVectors F (d.parInd D), ∃ e' ∈ localSmoothVectors F (d.parInd D),
      d.Lpi χ ψ IW (d.parInd D) e e' ≠ 0) ↔
      ∃ v ∈ smoothVectors D.σ, ∃ v' ∈ smoothVectors D.σ, d.Lsigma D v v' ≠ 0 := by
  have hnull := haar_compl_eq_zero_of_isOpen hopen
  have h₀ := exists_Lpi_parInd_eq hr D hopen hσ (χ := χ)
  obtain ⟨c, hc, h⟩ := h₀ hχ ψ IW
  obtain ⟨w, hw⟩ := exists_isCosetWeight d.isClosed_H_in_G (d.isClosed_whittB D.FW D.FV)
  constructor
  · rintro ⟨e, he, e', he', hne⟩
    by_contra hcon
    have h0 : ∀ v ∈ smoothVectors D.σ, ∀ v' ∈ smoothVectors D.σ, d.Lsigma D v v' = 0 :=
      fun v hv v' hv' => by_contra fun hn => hcon ⟨v, hv, v', hv', hn⟩
    refine hne (Lpi_parInd_eq_zero D ψ IW ⟨weaklyContainedIn_parInd D hσ,
      D.hasCentralChar_parInd_of_sigma hχ⟩ (fun K' ho hc' f hf f' hf' => ?_) he he')
    rw [(h w hw f f' (D.toFun_mem_smoothSpace f ho hf) (D.toFun_mem_smoothSpace f' ho hf')).2]
    have h1 : ∀ x y : ↥d.H, d.Lsigma D (D.toFun f x) (D.toFun f' y) = 0 := fun x y =>
      h0 _ (D.toFun_mem_smoothVectors f ho hc' hf x) _ (D.toFun_mem_smoothVectors f' ho hc' hf' y)
    simp only [h1, mul_zero, integral_zero]
  · rintro ⟨v, hv, v', hv', hne⟩
    have h₁ := D.exists_smooth_toFun_one_eq hopen hv
    have h₂ := D.exists_smooth_toFun_one_eq hopen hv'
    obtain ⟨f, hfs, hf1, hf⟩ := h₁
    obtain ⟨f', hfs', hf1', hf'⟩ := h₂
    refine ⟨_, D.coe_mem_localSmoothVectors f hfs, _, D.coe_mem_localSmoothVectors f' hfs', ?_⟩
    rw [(h w hw f f' hfs hfs').2]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (integral_Lsigma_section_ne_zero D
      (trivialOnAGH_of_centralChar (D := D) (χ := χ) hχ) hopen hnull hw hne f f' hf1 hf1' hf hf')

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
  obtain ⟨g, hopen, -⟩ := exists_conj_isOpen_and_haar_compl_eq_zero D.FW D.FV
  have hσ' := (weaklyContainedIn_conj_σ_iff D g).2 hσ
  have hχ' := conj_σ_mk_eq_smul D g (χ := χ)
  have h := exists_Lpi_parInd_ne_zero_iff hr (D.conj g) hopen hσ' (χ := χ)
  have h₁ := exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW (parInd_conj D g)
  exact ⟨g, hopen, h₁.trans (h (hχ' hχ) ψ IW)⟩

/-! ## The case `H_Q̄ = A_{G,H}` -/

/-- The integrand of `𝓛_σ(v, v')` at a central `s ∈ H_Q̄` with `σ(s) v' = v'` is `(v, v')`. -/
theorem Lsigma_integrand_eq (D : d.ParIndData) {v v' : D.σ.H}
    {s : ↥(d.HQ D.FW D.FV)} (hs : s ∈ Subgroup.center ↥(d.HQ D.FW D.FV))
    (hσ : D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v' = v') :
    ((√(modularCharacter s : ℝ) : ℝ) : ℂ) * ⟪D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v', v⟫_ℂ =
      ⟪v', v⟫_ℂ := by
  rw [TauCeti.modularCharacter_eq_one_of_mem_center hs, hσ]
  simp

/-- If `H_Q̄ = A_{G,H}`, then `𝓛_σ` is a positive multiple of the scalar product. -/
theorem exists_Lsigma_eq_of_HQ_le_AGH (D : d.ParIndData)
    (h : d.HQ D.FW D.FV ≤ d.AGH) (hA : TrivialOnAGH D) :
    ∃ c : ℝ, 0 < c ∧ ∀ v v' : D.σ.H, d.Lsigma D v v' = c * ⟪v', v⟫_ℂ := by
  obtain ⟨c, hc, hI⟩ := exists_integral_quotient_eq_mul (d.AGHinHQ D.FW D.FV)
    (Subgroup.subgroupOf_eq_top.2 h)
  refine ⟨c, hc, fun v v' => hI (fun s => ((√(modularCharacter s : ℝ) : ℝ) : ℂ) *
    ⟪D.σ.ρ (QuotientGroup.mk ⟨s, s.2.2⟩) v', v⟫_ℂ) _ fun s => Lsigma_integrand_eq D ?_ ?_⟩
  · exact AGHinHQ_le_center _ _ (h s.2)
  · exact congrArg (fun T : D.σ.H →L[ℂ] D.σ.H => T v') (hA _ s.2.2 (h s.2))

/-- If `H Q̄'` is open and `H_Q̄' = A_{G,H}` for a conjugate `Q̄'` of `Q̄`, then
`𝓛_π ≠ 0` for `π = i_Q̄^G(σ)`, `σ ≠ 0` tempered. -/
theorem exists_Lpi_parInd_ne_zero_of_HQ_le_AGH (hr : d.r = 0)
    (D : d.ParIndData) [Nontrivial D.σ.H] (g : ↥d.G)
    (hopen : IsOpen ((d.H : Set ↥d.G) * ((D.conj g).P : Set ↥d.G)))
    (hsub : d.HQ (D.conj g).FW (D.conj g).FV ≤ d.AGH)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) {χ : CentralCharOn d}
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = (χ.toHom a : ℂ) • 1)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    ∃ e ∈ localSmoothVectors F (d.parInd D), ∃ e' ∈ localSmoothVectors F (d.parInd D),
      d.Lpi χ ψ IW (d.parInd D) e e' ≠ 0 := by
  have hχ' := conj_σ_mk_eq_smul D g (χ := χ) hχ
  obtain ⟨c, hc, hL⟩ := exists_Lsigma_eq_of_HQ_le_AGH (D.conj g) hsub
    (trivialOnAGH_of_centralChar (D := D.conj g) (χ := χ) hχ')
  have h := exists_Lpi_parInd_ne_zero_iff hr (D.conj g) hopen
    ((weaklyContainedIn_conj_σ_iff D g).2 hσ) (χ := χ)
  refine (exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW (parInd_conj D g)).2 ((h hχ' ψ IW).2 ?_)
  have hN : Nontrivial (D.conj g).σ.H := ‹Nontrivial D.σ.H›
  have hdense := (D.conj g).σ.dense_smoothVectors fun U hU => by
    obtain ⟨K, hK, -, hKU⟩ := d.exists_compactOpenSubgroup_subset_leviQuot _ _ U hU
    exact ⟨K, hK, hKU⟩
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (smoothVectors_ne_bot_of_dense hdense)
  refine ⟨u, hu, u, hu, ?_⟩
  rw [hL]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (inner_self_ne_zero.2 hu0)

end GGPData

end GSpinGGP
