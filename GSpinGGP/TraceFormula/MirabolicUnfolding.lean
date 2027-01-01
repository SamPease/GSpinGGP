/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MirabolicConvergence

/-!
# The Whittaker expansion for functions of compact support modulo the centre

Notation of `GSpinGGP.TraceFormula.MirabolicLift` and `GSpinGGP.TraceFormula.MirabolicConvergence`.

* `GGPData.mirabolicIntegral` is
  `𝒫²_{w,w'}(f) = ∫_{H_Q̄/F^×} f(y) (w, μ(p(y))w') δ(y)^{1/2} d_L y`.
* `GGPData.exists_mirabolicIntegral_eq_of_hasCompactSupportModAG`: `𝒫² = c 𝒫¹` with `c > 0` on the
  functions in `𝒞^w` of compact support modulo `A_G̃`.

The coefficient `(w, μ(p)w')` is an integral of Whittaker functions over `N_r\GL_r`
(`waldspurger2010_lemme_3_7_ii_top`), and the identity is the unfolding of
`integral_mul_coefficient_eq`, on `H_Q̄/F^×`, transported from `(H̃/A)\(H_Q̄/F^×)` to `N_r\GL_r`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F]

/-! ## 1. The integral `𝒫²` -/

section AnyLocalField

variable [LocalField F] (d : GGPData F)

/-- `𝒫²_{w,w'}(f) = ∫_{H_Q̄/F^×} f(y) (w, μ(p(y))w') δ(y)^{1/2} d_L y`, where `p : H_Q̄ → P_{Z'}`.
It is a Bochner integral, so its value is `0` where it does not converge.
Unified: every local field. -/
def mirabolicIntegral (μ : UnitaryRep (GL (Fin (d.r + 1)) F)) (w w' : μ.H) (f : ↥d.G → ℂ) : ℂ :=
  ∫ q : d.auxBar, f (d.auxToG (Quotient.out q)) *
    ⟪μ.ρ (d.auxProj (Quotient.out q)).1 w', w⟫_ℂ * ((√(modularCharacter q : ℝ) : ℝ) : ℂ) ∂haar

end AnyLocalField

/-! ## 2. The groups `H_Q̄/F^×` and `H̃/A_{G̃,H̃}` -/

section Groups

variable [LocalField F] (d : GGPData F)

/-- `p : H̃/A_{G̃,H̃} → N_{Z'}`, the unitriangular group of `GL(Z')`. -/
private def auxBarUnip : ↥d.auxBarH →* ↥(upperUnitriangularGroup (Fin (d.r + 1)) F) :=
  (((glMirabolic d.r F).subtype.comp d.auxBarMirabolic).comp d.auxBarH.subtype).codRestrict _
    fun s => (mem_upperUnitriangularGroup_iff_corner (d.auxBarMirabolic s)).2 (by
      have h := s.property
      rwa [Subgroup.mem_comap, auxBarProj_eq_comp] at h)

/-- `ξ̃` on `H̃/A_{G̃,H̃} ⊂ H_Q̄/F^×` (`auxBarXi_symm`). -/
private def auxBarXi (ψ : NontrivialAddChar F) : ↥d.auxBarH →* Circle :=
  ((glWhittakerChar (ψ.scale (-d.ν)) d.r).comp d.auxBarUnip)⁻¹

private theorem conj_auxBarXi (ψ : NontrivialAddChar F) (s : ↥d.auxBarH) :
    conj (d.auxBarXi ψ s : ℂ) = glWhittakerChar (ψ.scale (-d.ν)) d.r (d.auxBarUnip s) := by
  rw [← Circle.coe_inv_eq_conj]
  exact congrArg _ (inv_inv _)

/-- The lift `GL_r → H_Q̄/F^×`. -/
private def auxBarLevi : GL (Fin d.r) F →* ↥d.auxStab ⧸ d.auxCent :=
  (QuotientGroup.mk' d.auxCent).comp (d.auxLevi.comp (MonoidHom.inl _ _))

private theorem auxBarProj_auxBarLevi (γ : GL (Fin d.r) F) :
    d.auxBarProj (d.auxBarLevi γ) = γ :=
  congrArg Prod.fst (d.auxLeviProj_auxLevi (γ, 1))

private theorem auxBarMirabolic_auxBarLevi (γ : GL (Fin d.r) F) :
    (d.auxBarMirabolic (d.auxBarLevi γ) : GL (Fin (d.r + 1)) F) = leftCornerGL γ 0 :=
  congrArg Prod.fst (d.auxProj_auxLevi γ 1)

private theorem rpow_modularCharacter_auxBarLevi (γ : GL (Fin d.r) F) :
    (modularCharacter (d.auxBarLevi γ) : ℝ) ^ (-(1 / 2) : ℝ) = d.mirabWeight γ := by
  rw [modularCharacter_auxBar, auxBarProj_auxBarLevi, mirabWeight_eq, Real.sqrt_eq_rpow,
    Real.rpow_neg (pow_nonneg (absF_nonneg _) _)]

variable {d} in
/-- `f ∘ auxToG` at a representative of the class of `y` in `H_Q̄/F^×`, for `f` right invariant
under `A_{G̃,H̃}`.  Unified: every local field. -/
theorem apply_auxToG_out_of_invariant {β : Type*} {f : ↥d.G → β}
    (hf : ∀ g, ∀ a ∈ d.AGH, f (g * a) = f g) (y : ↥d.auxStab) :
    f (d.auxToG (Quotient.out (QuotientGroup.mk y : ↥d.auxStab ⧸ d.auxCent))) =
      f (d.auxToG y) :=
  comp_out_mk_of_invariant d.auxCent (f := fun y => f (d.auxToG y)) (fun g n hn => by
    change f (d.auxToG (g * n)) = _
    rw [map_mul]
    exact hf _ _ (d.auxToG_mem_AGH_iff.2 hn)) y

end Groups

section Integrand

variable [PAdicField F] {d : GGPData F}

/-- `f ∘ auxToG` on `H_Q̄/F^×`, for `f` equivariant under `A_G̃` with `χ` trivial on
`A_{G̃,H̃}`. -/
theorem apply_auxToG_out {χ : CentralCharOn d} {f : ↥d.G → ℂ} (hχ : IsChiEquivariant d χ f)
    (y : ↥d.auxStab) :
    f (d.auxToG (Quotient.out (QuotientGroup.mk y : ↥d.auxStab ⧸ d.auxCent))) =
      f (d.auxToG y) :=
  apply_auxToG_out_of_invariant (fun g a ha => by
    have h := hχ ⟨a, d.AGH_le_AG ha⟩ g
    rw [χ.trivial_AGH _ ha, inv_one, Circle.coe_one, one_mul] at h
    rw [Subgroup.mem_center_iff.1 (d.AGH_le_center ha) g]
    exact h) y

/-- `f ∘ auxToG` is measurable on `H_Q̄/F^×` for `f` locally constant. -/
theorem measurable_apply_auxToG_out {χ : CentralCharOn d} {f : ↥d.G → ℂ}
    (hχ : IsChiEquivariant d χ f) (hf : IsLocallyConstant f) :
    Measurable fun y : d.auxBar => f (d.auxToG (Quotient.out y)) :=
  Continuous.measurable
    ((QuotientGroup.isOpenQuotientMap_mk (N := d.auxCent)).isQuotientMap.continuous_iff.2
      ((hf.continuous.comp d.isClosedEmbedding_auxToG.continuous).congr fun y =>
        (apply_auxToG_out hχ y).symm))

/-- `e : H_Q̄ ∩ H̃ / F^× ≅ H̃/A_{G̃,H̃}` is the isomorphism of `exists_auxBarH_equiv`. -/
private def IsAuxBarHEquiv (d : GGPData F) (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : Prop :=
  ∀ q : d.HmodAGH, ∃ y₀ ∈ d.auxH, d.auxToG y₀ = (Quotient.out q : ↥d.H) ∧
    (e.symm q : ↥d.auxStab ⧸ d.auxCent) = QuotientGroup.mk y₀

private theorem exists_isAuxBarHEquiv (d : GGPData F) :
    ∃ e : ↥d.auxBarH ≃ₜ* d.HmodAGH, d.IsAuxBarHEquiv e := by
  obtain ⟨e, he⟩ := d.exists_auxBarH_equiv
  exact ⟨e, d.exists_symm_eq_mk he⟩

/-- **The isomorphism `H̃/A_{G̃,H̃} ≅ H_Q̄ ∩ H̃ / F^×` on the integrand**: it carries `ξ̃` to
`auxBarXi`, and `φ(ȳ⁻¹ s ȳ')` to `f(y⁻¹ h y')` for the function `φ = f ∘ auxToG`. -/
private theorem auxBarXi_symm (ψ : NontrivialAddChar F) {e : ↥d.auxBarH ≃ₜ* d.HmodAGH}
    (he : d.IsAuxBarHEquiv e) (q : d.HmodAGH) :
    (d.auxBarXi ψ (e.symm q) : ℂ) = d.xi ψ.toAddChar (Quotient.out q) ∧
      ∀ {χ : CentralCharOn d} {f : ↥d.G → ℂ}, IsChiEquivariant d χ f → ∀ y y' : ↥d.auxStab,
        f (d.auxToG (Quotient.out ((QuotientGroup.mk y : ↥d.auxStab ⧸ d.auxCent)⁻¹ *
          (e.symm q : ↥d.auxStab ⧸ d.auxCent) * QuotientGroup.mk y'))) =
          f ((d.auxToG y)⁻¹ * (Quotient.out q : ↥d.H) * d.auxToG y') := by
  obtain ⟨y₀, hy₀, hh, hs⟩ := he q
  refine ⟨?_, fun {χ f} hχ y y' => ?_⟩
  · have h1 : d.xi ψ.toAddChar (Quotient.out q) = d.xi ψ.toAddChar ⟨d.auxToG y₀, hh ▸
        (Quotient.out q : ↥d.H).property⟩ := congrArg _ (Subtype.ext hh.symm)
    rw [h1, d.xi_auxToG ψ hy₀, ← Complex.conj_conj (d.auxBarXi ψ _ : ℂ), conj_auxBarXi]
    refine congrArg (fun u => conj (glWhittakerChar (ψ.scale (-d.ν)) d.r u : ℂ)) (Subtype.ext ?_)
    change (d.auxBarMirabolic (e.symm q : ↥d.auxStab ⧸ d.auxCent) : GL (Fin (d.r + 1)) F) = _
    rw [hs]
    rfl
  · rw [hs]
    refine (apply_auxToG_out hχ (y⁻¹ * y₀ * y')).trans ?_
    rw [map_mul, map_mul, map_inv, hh]

end Integrand

/-! ## 3. Transport of the double integral -/

section Transport

variable [LocalField F] {d : GGPData F}
  {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
  {ē : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ≃ₜ CosetSpace d.auxBarH.subtype}
  (hē : ∀ y, ē (CosetSpace.mk _ (d.auxBarProj y)) = CosetSpace.mk _ y) (c : ℝ≥0∞)
include hē

private theorem apply_out_transport {E : Type*} {K : ↥d.auxStab ⧸ d.auxCent → E}
    (hK : ∀ (s : ↥d.auxBarH) x, K (s * x) = K x)
    (q : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype) :
    K (CosetSpace.out _ (ē q)) = K (d.auxBarLevi (CosetSpace.out _ q)) := by
  have h : ē q = CosetSpace.mk _ (d.auxBarLevi (CosetSpace.out _ q)) := by
    rw [← hē, auxBarProj_auxBarLevi, CosetSpace.mk_out]
  rw [h]
  exact CosetSpace.apply_out_mk d.auxBarH.subtype (Φ := K) hK _

private theorem integral_transport {K : ↥d.auxStab ⧸ d.auxCent → ℂ}
    (hK : ∀ (s : ↥d.auxBarH) x, K (s * x) = K x) :
    ∫ q, K (CosetSpace.out _ q) ∂(c • m.map ē) =
      (c.toReal : ℂ) * ∫ q, K (d.auxBarLevi (CosetSpace.out _ q)) ∂m := by
  rw [integral_smul_measure, ē.measurableEmbedding.integral_map, Complex.real_smul]
  congr 1
  exact integral_congr_ae (.of_forall fun q => apply_out_transport hē hK q)

private theorem lintegral_transport {K : ↥d.auxStab ⧸ d.auxCent → ℝ≥0∞}
    (hK : ∀ (s : ↥d.auxBarH) x, K (s * x) = K x) :
    ∫⁻ q, K (CosetSpace.out _ q) ∂(c • m.map ē) =
      c * ∫⁻ q, K (d.auxBarLevi (CosetSpace.out _ q)) ∂m := by
  rw [lintegral_smul_measure, ē.measurableEmbedding.lintegral_map, smul_eq_mul]
  congr 1
  exact lintegral_congr fun q => apply_out_transport hē hK q

end Transport

/-! ## 4. The functions on `H_Q̄/F^×` -/

section Functions

variable [PAdicField F] (d : GGPData F) {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
  (ℓ : Module.Dual ℂ ↥(smoothVectors μ))

/-- `W_w` on `H_Q̄/F^×`. -/
private def auxBarWhit (w : ↥(smoothVectors μ)) (y : ↥d.auxStab ⧸ d.auxCent) : ℂ :=
  whittakerFn ℓ w (d.auxBarMirabolic y : GL (Fin (d.r + 1)) F)

/-- `f ∘ auxToG` on `H_Q̄/F^×`. -/
private def auxBarFun (f : ↥d.G → ℂ) (y : ↥d.auxStab ⧸ d.auxCent) : ℂ :=
  f (d.auxToG (Quotient.out y))

variable {d} {ℓ}

private theorem auxBarWhit_mul {ψ : NontrivialAddChar F}
    (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ) (w : ↥(smoothVectors μ)) (s : ↥d.auxBarH)
    (x : ↥d.auxStab ⧸ d.auxCent) :
    d.auxBarWhit ℓ w ((s : ↥d.auxStab ⧸ d.auxCent) * x) =
      conj (d.auxBarXi ψ s : ℂ) * d.auxBarWhit ℓ w x := by
  rw [conj_auxBarXi]
  refine Eq.trans ?_ (hℓ (d.auxBarUnip s) (smoothAction μ (d.auxBarMirabolic x) w))
  change ℓ (smoothAction μ (d.auxBarMirabolic (s * x)) w) = _
  rw [map_mul, Subgroup.coe_mul, smoothAction, map_mul]
  rfl

private theorem measurable_auxBarWhit (w : ↥(smoothVectors μ)) :
    Measurable (d.auxBarWhit ℓ w) :=
  Continuous.measurable
    ((QuotientGroup.isOpenQuotientMap_mk (N := d.auxCent)).isQuotientMap.continuous_iff.2
      ((isLocallyConstant_whittakerFn ℓ w).continuous.comp d.continuous_auxProj.fst))

private theorem measurable_auxBarFun {χ : CentralCharOn d} {f : ↥d.G → ℂ}
    (hχ : IsChiEquivariant d χ f) (hf : IsLocallyConstant f) : Measurable (d.auxBarFun f) :=
  measurable_apply_auxToG_out hχ hf

end Functions

section Measures

variable [PAdicField F] {d : GGPData F}

/-- The Haar measure of `H̃/A_{G̃,H̃}` on `auxBarH`. -/
private def auxBarHaar (d : GGPData F) (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : Measure ↥d.auxBarH :=
  (haar : Measure d.HmodAGH).map e.symm

private instance (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : (d.auxBarHaar e).IsHaarMeasure := by
  have : IsTopologicalGroup d.HmodAGH := inferInstance
  exact ContinuousMulEquiv.isHaarMeasure_map (G := d.HmodAGH) haar e.symm

private instance (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : (d.auxBarHaar e).IsMulRightInvariant := by
  have := d.isMulRightInvariant_haar_HmodAGH
  have hem : Measurable e.symm := e.symm.continuous.measurable
  have : MeasurableMul d.HmodAGH := inferInstance
  exact Measure.isMulRightInvariant_map (G := d.HmodAGH) e.symm.toMulEquiv.toMulHom hem
    e.symm.surjective

private theorem integral_auxBarHaar (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) (g : ↥d.auxBarH → ℂ) :
    ∫ s, g s ∂d.auxBarHaar e = ∫ q : d.HmodAGH, g (e.symm q) ∂haar :=
  e.symm.toHomeomorph.measurableEmbedding.integral_map _

private theorem lintegral_auxBarHaar (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) (g : ↥d.auxBarH → ℝ≥0∞) :
    ∫⁻ s, g s ∂d.auxBarHaar e = ∫⁻ q : d.HmodAGH, g (e.symm q) ∂haar :=
  e.symm.toHomeomorph.measurableEmbedding.lintegral_map _

end Measures

section Unfold

/-- A translate `f(x⁻¹ · y)` of a function in `𝒞^w` of compact support modulo `A_G` is in `𝒞`. -/
private theorem translate_mem_HCSchwartzChi_of_hasCompactSupportModAG [PAdicField F]
    {d : GGPData F} {χ : CentralCharOn d} {IW : d.IwasawaDatum} {f : ↥d.G → ℂ}
    (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hfc : HasCompactSupportModAG d f) (x y : ↥d.G) :
    (fun g => f (x⁻¹ * g * y)) ∈ d.HCSchwartzChi χ IW := by
  obtain ⟨⟨K', hK'o, -, hfK⟩, hχ, -⟩ := mem_weakSchwartzChi_iff.1 hf
  exact translate_mem_HCSchwartzChi (d.mem_HCSchwartzChi_of_hasCompactSupportModAG χ IW
    (isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hfK k hk g).2) hχ hfc) x y

variable [PAdicField F] {d : GGPData F} (ψ : NontrivialAddChar F) {e : ↥d.auxBarH ≃ₜ* d.HmodAGH}
  (he : d.IsAuxBarHEquiv e)
  {χ : CentralCharOn d} {IW : d.IwasawaDatum} {f : ↥d.G → ℂ}
include ψ he

private theorem auxBarFun_symm (hχ : IsChiEquivariant d χ f) (γ γ' : GL (Fin d.r) F)
    (q : d.HmodAGH) :
    d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (e.symm q : ↥d.auxStab ⧸ d.auxCent) * d.auxBarLevi γ') =
      f ((d.mirabLift γ)⁻¹ * (Quotient.out q : ↥d.H) * d.mirabLift γ') :=
  (auxBarXi_symm ψ he q).2 hχ (d.auxLevi (γ, 1)) (d.auxLevi (γ', 1))

/-- The integral over `auxBarH` at the lifts of `γ` and `γ'` is `𝒫_{H̃,ξ̃}(f(γ⁻¹ · γ'))`. -/
private theorem integral_auxBarFun_auxBarLevi (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hfc : HasCompactSupportModAG d f) (γ γ' : GL (Fin d.r) F) :
    ∫ s : ↥d.auxBarH, d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
      d.auxBarLevi γ') * (d.auxBarXi ψ s : ℂ) ∂d.auxBarHaar e =
      d.xiIntegral χ ψ IW fun g => f ((d.mirabLift γ)⁻¹ * g * d.mirabLift γ') := by
  have hχ := (mem_weakSchwartzChi_iff.1 hf).2.1
  rw [xiIntegral_eq_integral_of_exists (existsUnique_isXiExtension d χ ψ IW).exists
    (translate_mem_HCSchwartzChi_of_hasCompactSupportModAG hf hfc _ _), integral_auxBarHaar]
  refine integral_congr_ae (.of_forall fun q => ?_)
  exact congrArg₂ (· * ·) (auxBarFun_symm ψ he hχ γ γ' q) (auxBarXi_symm ψ he q).1

private theorem lintegral_auxBarFun_auxBarLevi
    (hχ : IsChiEquivariant d χ f) (γ γ' : GL (Fin d.r) F) :
    ∫⁻ s : ↥d.auxBarH, ‖d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
      d.auxBarLevi γ')‖ₑ ∂d.auxBarHaar e = ∫⁻ h : d.HmodAGH,
        ‖f ((d.mirabLift γ)⁻¹ * (Quotient.out h : ↥d.H) * d.mirabLift γ')‖ₑ ∂haar := by
  rw [lintegral_auxBarHaar]
  refine lintegral_congr fun q => ?_
  exact congrArg _ (auxBarFun_symm ψ he hχ γ γ' q)

omit he in
/-- The Haar measure of `H̃/A_{G̃,H̃}` on `auxBarH`, and the integrals of `f ∘ auxToG` for it. -/
private theorem exists_measure_auxBarH (d : GGPData F) :
    ∃ μS : Measure ↥d.auxBarH, μS.IsHaarMeasure ∧ μS.IsMulRightInvariant ∧
      (∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum), ∀ f ∈ d.WeakSchwartzChi χ IW,
        HasCompactSupportModAG d f → ∀ γ γ' : GL (Fin d.r) F,
          ∫ s : ↥d.auxBarH, d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
            d.auxBarLevi γ') * (d.auxBarXi ψ s : ℂ) ∂μS =
            d.xiIntegral χ ψ IW fun g => f ((d.mirabLift γ)⁻¹ * g * d.mirabLift γ')) ∧
      ∀ (χ : CentralCharOn d) (f : ↥d.G → ℂ), IsChiEquivariant d χ f → ∀ γ γ' : GL (Fin d.r) F,
        ∫⁻ s : ↥d.auxBarH, ‖d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
          d.auxBarLevi γ')‖ₑ ∂μS = ∫⁻ h : d.HmodAGH,
            ‖f ((d.mirabLift γ)⁻¹ * (Quotient.out h : ↥d.H) * d.mirabLift γ')‖ₑ ∂haar := by
  obtain ⟨e, he⟩ := exists_isAuxBarHEquiv d
  exact ⟨d.auxBarHaar e, inferInstance, inferInstance,
    fun _ _ _ hf hfc => integral_auxBarFun_auxBarLevi ψ he hf hfc,
    fun _ _ hχ => lintegral_auxBarFun_auxBarLevi ψ he hχ⟩

omit ψ he in
private theorem auxBarWhit_auxBarLevi_mul {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
    (ℓ : Module.Dual ℂ ↥(smoothVectors μ)) (w' : ↥(smoothVectors μ)) (γ : GL (Fin d.r) F)
    (y : ↥d.auxStab ⧸ d.auxCent) : d.auxBarWhit ℓ w' (d.auxBarLevi γ * y) =
      whittakerFn ℓ (smoothAction μ (d.auxProj (Quotient.out y)).1 w') (leftCornerGL γ 0) := by
  have h : (d.auxBarMirabolic (d.auxBarLevi γ * y) : GL (Fin (d.r + 1)) F) =
      leftCornerGL γ 0 * (d.auxProj (Quotient.out y)).1 := by
    rw [map_mul, Subgroup.coe_mul, auxBarMirabolic_auxBarLevi, d.auxProj_out_fst]
  rw [auxBarWhit, h, whittakerFn, whittakerFn, smoothAction, map_mul]
  rfl

end Unfold

/-! ## 5. `𝒫² = c 𝒫¹` -/

section Unfolding

variable [PAdicField F] {d : GGPData F} [MeasurableSpace (GL (Fin d.r) F)]
  [BorelSpace (GL (Fin d.r) F)] [MeasurableSpace (GL (Fin (d.r + 1)) F)]
  [BorelSpace (GL (Fin (d.r + 1)) F)]
  {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) (ψ : NontrivialAddChar F)
  {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
  (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
  {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
  (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype haar μU m)

include hμ hℓ hm

/-- The double integral of the absolute values, for `f` compactly supported modulo `A_G̃`. -/
private theorem lintegral_lintegral_lt_top {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (w w' : ↥(smoothVectors μ)) {f : ↥d.G → ℂ} (hf : IsLocallyConstant f)
    (hχ : IsChiEquivariant d χ f) (hfc : HasCompactSupportModAG d f) :
    ∫⁻ q, ∫⁻ q', ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0)‖ₑ *
        ‖whittakerFn ℓ w' (leftCornerGL (CosetSpace.out _ q') 0)‖ₑ *
      (∫⁻ h : d.HmodAGH, ‖f ((d.mirabLift (CosetSpace.out _ q))⁻¹ * (Quotient.out h : ↥d.H) *
        d.mirabLift (CosetSpace.out _ q'))‖ₑ ∂haar) *
      ENNReal.ofReal (d.mirabWeight (CosetSpace.out _ q) * d.mirabWeight (CosetSpace.out _ q'))
        ∂m ∂m < ∞ := by
  obtain ⟨C₀, hC₀, h1⟩ := exists_compact_mem_nhds (1 : ↥d.G)
  have hC₀' : (interior C₀).Nonempty := ⟨1, mem_interior_iff_mem_nhds.2 h1⟩
  obtain ⟨N, C, hC, h⟩ := exists_lintegral_translate_le IW hC₀ hC₀' hf hχ hfc
  let Φ : ↥(smoothVectors μ) → GL (Fin d.r) F → ℝ := fun w γ =>
    ‖whittakerFn ℓ w (leftCornerGL γ 0)‖ * (d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N * d.mirabWeight γ)
  have hΦ : ∀ w, ∫⁻ q, ENNReal.ofReal (Φ w (CosetSpace.out _ q)) ∂m < ∞ := fun w =>
    (integrable_whittakerFn_mul_xiHG hμ ψ hℓ μU hm hC₀ hC₀' N w).lintegral_lt_top
  have hX : ∀ γ, 0 ≤ d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N := fun γ =>
    mul_nonneg (d.xiHG_nonneg _ _) (pow_nonneg (zero_le_one.trans (d.one_le_logNormHG _)) _)
  have hle : ∀ γ γ', ‖whittakerFn ℓ w (leftCornerGL γ 0)‖ₑ *
      ‖whittakerFn ℓ w' (leftCornerGL γ' 0)‖ₑ * (∫⁻ h : d.HmodAGH, ‖f ((d.mirabLift γ)⁻¹ *
        (Quotient.out h : ↥d.H) * d.mirabLift γ')‖ₑ ∂haar) *
      ENNReal.ofReal (d.mirabWeight γ * d.mirabWeight γ') ≤
        ENNReal.ofReal C * (ENNReal.ofReal (Φ w γ) * ENNReal.ofReal (Φ w' γ')) := fun γ γ' => by
    have h2 := (d.mirabWeight_pos γ).le
    have h3 := (d.mirabWeight_pos γ').le
    have h4 := hX γ
    have h5 := hX γ'
    refine (mul_le_mul_left (mul_le_mul_right (h _ _) _) _).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
    congr 1
    simp only [Φ]
    ring
  refine (lintegral_mono fun q => lintegral_mono fun q' => hle _ _).trans_lt ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_mul_const' _ _ (hΦ w').ne]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (hΦ w) (hΦ w'))

/-- **`𝒫² = c 𝒫¹` on the functions of compact support modulo `A_G̃`** (Beuzart-Plessis, Astérisque
418, (7.4.16) and (7.4.18), pp. 178-180; Thesis, (9.3.17) and (9.3.19)).  Both sides converge for
these `f`.  Over `ℝ` the Schwartz space `𝒞` replaces the functions of compact support, and the inner
product formula used here, Waldspurger's Lemme 3.7(ii), is p. 178 there. -/
theorem exists_mirabolicIntegral_eq_of_hasCompactSupportModAG (hℓ0 : ℓ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum) (w w' : ↥(smoothVectors μ)),
      ∀ f ∈ d.WeakSchwartzChi χ IW, HasCompactSupportModAG d f →
        d.mirabolicIntegral μ w w' f = c * d.whittakerExpansion χ ψ IW m
          (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
          (fun γ => whittakerFn ℓ w' (leftCornerGL γ 0)) f := by
  have := isMulRightInvariant_unitriangular μU
  obtain ⟨C, hC, hW⟩ := waldspurger2010_lemme_3_7_ii_top (ψ.scale (-d.ν)) hμ hℓ hℓ0 μU hm
  obtain ⟨μS, _, _, hS1, hS2⟩ := exists_measure_auxBarH ψ d
  have hν := d.exists_isWeilMeasure_auxBar μU hm
  obtain ⟨ē, c, hē, hc0, hc, hσ, hw⟩ := hν μS
  have hcpos := ENNReal.toReal_pos hc0 hc
  refine ⟨c.toReal / C, by positivity, fun χ IW w w' f hf hfc => ?_⟩
  obtain ⟨⟨K', hK'o, -, hfK⟩, hχ, -⟩ := mem_weakSchwartzChi_iff.1 hf
  have hfl : IsLocallyConstant f :=
    isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hfK k hk g).2
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have key := integral_mul_coefficient_eq_of_transport (d.auxBarXi ψ) μS
    d.isClosed_auxBarH haar d.modularCharacter_auxBarH hw hc0 hc
    (l := fun q => d.auxBarLevi (CosetSpace.out _ q)) (integral_transport hē c)
    (lintegral_transport hē c) (auxBarWhit_mul hℓ w) (auxBarWhit_mul hℓ w')
    (measurable_auxBarWhit w) (measurable_auxBarWhit w') (measurable_auxBarFun hχ hfl) (by
      simp only [hS2 χ f hχ, rpow_modularCharacter_auxBarLevi,
        auxBarWhit, auxBarMirabolic_auxBarLevi]
      exact lintegral_lintegral_lt_top hμ ψ hℓ μU hm IW w w' hfl hχ hfc)
  simp only [hS1 χ IW f hf hfc, rpow_modularCharacter_auxBarLevi,
    auxBarWhit_auxBarLevi_mul] at key
  simp only [auxBarWhit, auxBarMirabolic_auxBarLevi, fun w'' => (hW w w'').2] at key
  have h2 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff h2, mul_comm _ (C : ℂ)]
  refine Eq.trans ?_ key
  rw [mirabolicIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [auxBarFun, Real.sqrt_eq_rpow]
  change _ = _ * (_ * ⟪μ.ρ (d.auxProj (Quotient.out y)).1 w', w⟫_ℂ) * _
  ring

end Unfolding

end GGPData

end GSpinGGP
