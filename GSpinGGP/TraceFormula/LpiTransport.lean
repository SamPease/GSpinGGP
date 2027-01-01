/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import GSpinGGP.TraceFormula.MirabolicComparison
import GSpinGGP.GGP.GGPIsoOfIsometry

/-!
# The explicit intertwining and isomorphisms of GGP triples

An isomorphism `Φ` of GGP triples carries the explicit intertwining `𝓛_π` to a positive multiple of
`𝓛_{π ∘ Φ}` (the constant compares the Haar measures of `H/A_{G,H}`).  In particular `𝓛_π ≠ 0` is
invariant.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti
open scoped InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

namespace GGPIso

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d d' : GGPData F}

/-- `H(F) ≅ H'(F)` for an isomorphism of GGP triples. -/
def toCMEH (Φ : GGPIso d d') : ↥d.H ≃ₜ* ↥d'.H where
  toFun h := ⟨Φ.e h, (Φ.mem_H h).1 h.2⟩
  invFun h := ⟨Φ.e.symm h, (Φ.mem_H_iff _).2 (by rw [Φ.e.apply_symm_apply]; exact h.2)⟩
  left_inv h := Subtype.ext (Φ.e.symm_apply_apply _)
  right_inv h := Subtype.ext (Φ.e.apply_symm_apply _)
  map_mul' h h' := Subtype.ext (map_mul Φ.e _ _)
  continuous_toFun := (Φ.continuous_e.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (Φ.continuous_e_symm.comp continuous_subtypeVal).subtype_mk _

private theorem map_AGHinH (Φ : GGPIso d d') :
    d.AGHinH.map Φ.toCMEH.toMulEquiv.toMonoidHom = d'.AGHinH := by
  ext h
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (Φ.mem_AGH_iff _).1 ha
  · intro hh
    refine ⟨Φ.toCMEH.symm h, (Φ.mem_AGH_iff _).2 ?_, Φ.toCMEH.apply_symm_apply h⟩
    change Φ.e (Φ.e.symm h) ∈ _
    rw [Φ.e.apply_symm_apply]; exact hh

/-- Transport of integrals over `H(F)/A_{G,H}(F)`, up to a positive constant. -/
private theorem exists_integral_out_eq (Φ : GGPIso d d') : ∃ c : ℝ, 0 < c ∧ ∀ f : ↥d'.H → ℂ,
    (∀ h a : ↥d'.H, a ∈ d'.AGHinH → f (h * a) = f h) →
      ∫ q : d.HmodAGH, f (Φ.toCMEH (Quotient.out q)) ∂Measure.haar =
        c • ∫ q : d'.HmodAGH, f (Quotient.out q) ∂Measure.haar := by
  let E : d.HmodAGH ≃ₜ* d'.HmodAGH := Φ.toCMEH.quotientCongr _ _ Φ.map_AGHinH
  refine ⟨haarFactor E, haarFactor_pos E, fun f hf => ?_⟩
  rw [← integral_comp_cme E fun q => f (Quotient.out q)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have hq : (QuotientGroup.mk (Φ.toCMEH (Quotient.out q)) : d'.HmodAGH) = E q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul d'.AGHinH (Φ.toCMEH (Quotient.out q))
  change _ = f (Quotient.out (E q))
  rw [← hq]
  exact ((congrArg f ha).trans (hf _ _ a.2)).symm

/-- `𝓛` is carried to a positive multiple of `𝓛` by an isomorphism of GGP triples. -/
theorem exists_Lpi_pullback_eq (Φ : GGPIso d d') {χ : CentralCharOn d}
    {χ' : CentralCharOn d'} {π : UnitaryRep ↥d'.G} (hπ : d'.IsTemperedChi χ' π)
    (hχ : d.IsTemperedChi χ (Φ.pullback π)) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (IW' : d'.IwasawaDatum) : ∃ c : ℝ, 0 < c ∧ ∀ e ∈ localSmoothVectors F π,
      ∀ e' ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW (Φ.pullback π) e e' = c • d'.Lpi χ' ψ IW' π e e' := by
  obtain ⟨c, hc, hI⟩ := Φ.exists_integral_out_eq
  refine ⟨c, hc, fun e he e' he' => ?_⟩
  have hs : localSmoothVectors F (Φ.pullback π) = localSmoothVectors F π := by
    rw [localSmoothVectors_of_isUltrametricDist, localSmoothVectors_of_isUltrametricDist]
    exact smoothVectors_comapCME Φ.toCME π
  have hf' := d'.matCoeff_mem_weakSchwartzChi IW' hπ he he'
  have hf := d.matCoeff_mem_weakSchwartzChi IW hχ (hs ▸ he) (hs ▸ he')
  rw [localSmoothVectors_of_isUltrametricDist] at he he'
  obtain ⟨U, hU, h⟩ := (mem_smoothVectors_iff π).1 he
  obtain ⟨U', hU', h'⟩ := (mem_smoothVectors_iff π).1 he'
  obtain ⟨K', hK'o, hK'c, hK'⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d'.G)
    ((U ⊓ U' : Subgroup ↥d'.G) : Set ↥d'.G) ((hU.inter hU').mem_nhds (one_mem (U ⊓ U')))
  have hb' : IsBiInvariant K' (d'.matCoeff π e e') :=
    d'.isBiInvariant_matCoeff (fun k hk => h k (hK' hk).1) fun k hk => h' k (hK' hk).2
  let K := K'.comap Φ.toCME.toMulEquiv.toMonoidHom
  have hKc : IsCompact (K : Set ↥d.G) := Φ.toCME.toHomeomorph.isCompact_preimage.2 hK'c
  have hb : IsBiInvariant K (d.matCoeff (Φ.pullback π) e e') :=
    d.isBiInvariant_matCoeff (fun k hk => h _ (hK' hk).1) fun k hk => h' _ (hK' hk).2
  borelize F
  obtain ⟨ρ, hρ, -, H⟩ := GGPData.xiIntegral_eq_average d χ ψ IW (addHaar : Measure F) K
    (hK'o.preimage Φ.continuous_e) hKc
  obtain ⟨ρ', hρ', -, H'⟩ := GGPData.xiIntegral_eq_average d' χ' ψ IW' (addHaar : Measure F) K'
    hK'o hK'c
  have hm : 0 < min ρ ρ' := lt_min hρ hρ'
  rw [GGPData.Lpi, GGPData.Lpi, (H _ hm (min_le_left _ _) _ hf hb).2,
    (H' _ hm (min_le_right _ _) _ hf' hb').2]
  refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) (hI (fun h => d'.matCoeff π e e' h *
    ⨍ s in Metric.closedBall (0 : F) (min ρ ρ'), ψ ((1 + s) * d'.lam h) ∂addHaar) fun h a ha => ?_)
  · have hl : d'.lam (Φ.toCMEH (Quotient.out q)) = d.lam (Quotient.out q) :=
      Φ.lam_eq _ (Quotient.out q).2
    simp only [hl]
    rfl
  · have ha' : (a : ↥d'.G) ∈ d'.AGH := ha
    have h1 : π.ρ (a : ↥d'.G) e' = e' := by
      rw [hπ.hasCentralChar ⟨a, d'.AGH_le_AG ha'⟩]
      change ((χ'.toHom _ : Circle) : ℂ) • e' = e'
      rw [χ'.trivial_AGH _ ha', Circle.coe_one, one_smul]
    have h2 : d'.matCoeff π e e' ((h * a : ↥d'.H) : ↥d'.G) = d'.matCoeff π e e' h := by
      rw [GGPData.matCoeff, GGPData.matCoeff, Subgroup.coe_mul, map_mul]
      change ⟪π.ρ h (π.ρ a e'), e⟫_ℂ = _
      rw [h1]
    simp only [h2, d'.lam_mul, d'.lam_eq_zero_of_mem_AGH ha', add_zero]

/-- **`𝓛_π ≠ 0` is invariant under isomorphisms of GGP triples.** -/
theorem exists_Lpi_ne_zero_iff (Φ : GGPIso d d') {χ : CentralCharOn d}
    {χ' : CentralCharOn d'} {π : UnitaryRep ↥d'.G} (hπ : d'.IsTemperedChi χ' π)
    (hχ : d.IsTemperedChi χ (Φ.pullback π)) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (IW' : d'.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (Φ.pullback π) ↔ d'.LpiNeZero χ' ψ IW' π := by
  obtain ⟨c, hc, h⟩ := Φ.exists_Lpi_pullback_eq hπ hχ ψ IW IW'
  have hs : localSmoothVectors F (Φ.pullback π) = localSmoothVectors F π := by
    rw [localSmoothVectors_of_isUltrametricDist, localSmoothVectors_of_isUltrametricDist]
    exact smoothVectors_comapCME Φ.toCME π
  rw [GGPData.LpiNeZero, GGPData.LpiNeZero, hs]
  refine exists_congr fun e => and_congr_right fun he => exists_congr fun e' =>
    and_congr_right fun he' => not_congr ?_
  rw [h e he e' he', smul_eq_zero, or_iff_right hc.ne']
end GGPIso

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d d' : GGPData F}

/-- **`𝓛_π ≠ 0` depends only on the isometry classes of `W` and `V`** (Thesis §9.3): isometries
`a : W ≅ W'`, `b : V ≅ V'`, not assumed compatible, carry `𝓛_{π'} ≠ 0` to `𝓛_π ≠ 0`, where
`π = π' ∘ (GSpin(a), GSpin(b))`. -/
theorem lpiNeZero_iff_of_isometryEquiv (a : d.QW.IsometryEquiv d'.QW)
    (b : d.QV.IsometryEquiv d'.QV) {χ : CentralCharOn d} {χ' : CentralCharOn d'}
    {π : UnitaryRep ↥d.G} {π' : UnitaryRep ↥d'.G} (hπ : d.IsTemperedChi χ π)
    (hπ' : d'.IsTemperedChi χ' π') (T : π'.H ≃ₗᵢ[ℂ] π.H)
    (hT : ∀ g v, T (π'.ρ (d'.pair (GSpin.map a.toIsometry d.nondeg (d.fst g),
      GSpin.map b.toIsometry d.nondeg_QV (d.snd g))) v) = π.ρ g (T v))
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (IW' : d'.IwasawaDatum) :
    d.LpiNeZero χ ψ IW π ↔ d'.LpiNeZero χ' ψ IW' π' := by
  obtain ⟨Φ, x, hx⟩ := exists_ggpIso_conj_of_isometryEquiv a b
  -- `T ∘ π'(x)` intertwines `π' ∘ Φ` and `π`
  let U : (Φ.pullback π').H ≃ₗᵢ[ℂ] π.H := (π'.isUnitary.toLinearIsometryEquiv x).trans T
  have hU : ∀ g v, U ((Φ.pullback π').ρ g v) = π.ρ g (U v) := fun g v => by
    refine Eq.trans (congrArg T ?_) (hT g (π'.ρ x v))
    have h1 : x * Φ.e g = (x * Φ.e g * x⁻¹) * x := by group
    rw [hx]
    change (π'.ρ x * π'.ρ (Φ.e g)) v = (π'.ρ (x * Φ.e g * x⁻¹) * π'.ρ x) v
    rw [← map_mul, ← map_mul, ← h1]
  exact (exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW ⟨U, hU⟩).symm.trans
    (Φ.exists_Lpi_ne_zero_iff hπ' (hπ.of_isometry U.toLinearIsometry hU) ψ IW IW')

end GGPData

end GSpinGGP
