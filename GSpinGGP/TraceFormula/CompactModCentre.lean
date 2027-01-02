/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RegularQuotient
import GSpinGGP.Foundations.RepresentationTwist
import GSpinGGP.Foundations.TrivialRepresentation
import GSpinGGP.GGP.SpecPOpen
import GSpinGGP.TraceFormula.MirabolicComparison

/-!
# Data whose groups are compact modulo the centre

* `GGPData.compactSpace_GmodAG`, `GGPData.compactSpace_HmodAGH`: `G(F)/A_G(F)` is compact for
  anisotropic `W` and `V`, and `H(F)/A_{G,H}(F)` is compact for `r = 0` and an anisotropic `W`.
* `GGPData.isTempered_twist_trivialRep`: if `G(F)/A_G(F)` is compact, the unitary characters of
  `G(F)` are tempered.  A character `χ` is written as the twist of the trivial representation.
* `GGPData.Lpi_self_ne_zero_of_fixed`: for `r = 0` and `H(F)/A_{G,H}(F)` compact, `𝓛_π(e, e) ≠ 0`
  for every smooth `e ≠ 0` fixed by `H(F)`.
* `GGPData.LpiNeZero_of_m_le_one`: `𝓛_π ≠ 0` for every irreducible `π` if `dim W ≤ 1` and `r = 0`.
* `GGPData.not_LpiNeZero_twist_trivialRep`: `𝓛 = 0` for a character of `G(F)` that is not trivial on
  `H(F)`, if `r = 0`.

`F` is `p`-adic, because `G(F)/A_G(F)` and `𝓛` are defined here for such `F`; over `ℝ` and `ℂ` the
statements are the same, with smooth vectors in the archimedean sense.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Module

namespace GSpinGGP.GGPData

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Compactness and temperedness -/

section Compact

variable {d : GGPData F}

/-- `G(F)/A_G(F)` is compact for an anisotropic datum. -/
theorem compactSpace_GmodAG (hW : d.QW.Anisotropic) (hV : d.QV.Anisotropic) :
    CompactSpace d.GmodAG := by
  obtain ⟨C₁, h₁, k₁⟩ := exists_isCompact_mul_scalarGSpin d.nondeg hW
  obtain ⟨C₂, h₂, k₂⟩ := exists_isCompact_mul_scalarGSpin d.nondeg_QV hV
  refine ⟨((h₁.prod h₂).image (QuotientGroup.continuous_mk.comp
    d.pairEquiv.continuous)).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨⟨a, b⟩, rfl⟩ := d.pairEquiv.surjective g
  obtain ⟨a', ha, s, rfl⟩ := k₁ a
  obtain ⟨b', hb, t, rfl⟩ := k₂ b
  refine ⟨(a', b'), ⟨ha, hb⟩, QuotientGroup.eq.2 ?_⟩
  change (d.pair (a', b'))⁻¹ * d.pair (a' * _, b' * _) ∈ d.AG
  rw [← map_inv, ← map_mul]
  exact ⟨(scalarGSpin d.QW s, scalarGSpin d.QV t), ⟨scalarGSpin_mem_splitCentralGSpin _ _,
    scalarGSpin_mem_splitCentralGSpin _ _⟩, congrArg d.pair (Prod.ext
      (inv_mul_cancel_left _ _).symm (inv_mul_cancel_left _ _).symm)⟩

/-- `H(F)/A_{G,H}(F)` is compact for `r = 0` and an anisotropic `W`. -/
theorem compactSpace_HmodAGH (hr : d.r = 0) (hW : d.QW.Anisotropic) :
    CompactSpace d.HmodAGH := by
  obtain ⟨C, hC, k⟩ := exists_isCompact_mul_scalarGSpin d.nondeg hW
  have hc : Continuous fun a : ↥(GSpin d.QW) =>
      (QuotientGroup.mk ⟨d.diag a, d.diag_mem_H a⟩ : d.HmodAGH) :=
    QuotientGroup.continuous_mk.comp ((continuous_diag d).subtype_mk _)
  refine ⟨(hC.image hc).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha, t, hat⟩ := k (d.fst h)
  refine ⟨a, ha, QuotientGroup.eq.2 ⟨t, ?_⟩⟩
  change d.diag (scalarGSpin d.QW t) = (d.diag a)⁻¹ * h
  rw [d.eq_diag_fst_of_r_eq_zero hr hh, hat, map_mul, inv_mul_cancel_left]

variable (d)

/-- `A_G(F)` is amenable: it is commutative. -/
theorem isCoeffLimit_one_AG : IsCoeffLimit (leftRegular ↥d.AG) fun _ => 1 := by
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have : LocallyCompactSpace ↥d.AG := d.isClosed_AG.locallyCompactSpace
  obtain ⟨C, hCo, hCc, -⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.AG) _ Filter.univ_mem
  have h1 : WeaklyContainedIn (trivialRep ↥d.AG) (leftRegular ↥d.AG) :=
    weaklyContainedIn_leftRegular_of_comm
      (fun a b : ↥d.AG => Subtype.ext (Subgroup.mem_center_iff.1 (d.AG_le_center b.2) a))
      C hCc hCo (trivialRep ↥d.AG) (trivialRep_ρ_apply _)
  have h3 := weaklyContainedIn_iff_isCoeffLimit.1 h1 (1 : ℂ)
  have h4 : (fun g => inner ℂ ((trivialRep ↥d.AG).ρ g (1 : ℂ)) (1 : ℂ)) = fun _ => (1 : ℂ) :=
    funext fun g => (congrArg (inner ℂ · (1 : ℂ)) (trivialRep_ρ_apply _ g (1 : ℂ))).trans
      (by simp)
  exact h4 ▸ h3

variable {d}

/-- **The characters of `G(F)` are tempered if `G(F)/A_G(F)` is compact.** -/
theorem isTempered_twist_trivialRep [CompactSpace d.GmodAG] (χ : ↥d.G →ₜ* Circle) :
    IsTempered ((trivialRep ↥d.G).twist χ) := by
  have : LocallyCompactSpace ↥d.AG := d.isClosed_AG.locallyCompactSpace
  have h : WeaklyContainedIn (trivialRep d.GmodAG) (leftRegular d.GmodAG) :=
    weaklyContainedIn_leftRegular_of_compactSpace _ (trivialRep_ρ_apply _)
  exact ⟨(UnitaryRep.isIrreducible_twist_iff _ χ).2 (trivialRep_isIrreducible _),
    WeaklyContainedIn.twist_leftRegular (h.comap_mk (isCoeffLimit_one_AG d)) χ⟩

end Compact

/-! ## 2. The value of `𝓛` -/

section Lpi

variable {d : GGPData F}

/-- **`𝓛_π(e, e) ≠ 0` for a vector fixed by `H(F)`**, if `r = 0` and `H(F)/A_{G,H}(F)` is compact:
`𝓛_π(e, e) = vol(H(F)/A_{G,H}(F)) ‖e‖²`. -/
theorem Lpi_self_ne_zero_of_fixed (hr : d.r = 0) [CompactSpace d.HmodAGH] {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {e : π.H} (he : e ∈ localSmoothVectors F π) (he0 : e ≠ 0)
    (hfix : ∀ h ∈ d.H, π.ρ h e = e) : d.Lpi χ ψ IW π e e ≠ 0 := by
  have h1 : (fun q : d.HmodAGH => d.matCoeff π e e (Quotient.out q : ↥d.H)) =
      fun _ => inner ℂ e e := funext fun q => congrArg (inner ℂ · e) (hfix _ (Quotient.out q).2)
  rw [Lpi, xiIntegral_eq_integral_of_r_eq_zero ψ hr
    (d.matCoeff_mem_weakSchwartzChi IW hπ he he), h1, integral_const]
  refine smul_ne_zero (ENNReal.toReal_pos ?_ isCompact_univ.measure_lt_top.ne).ne'
    (inner_self_ne_zero.2 he0)
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty

/-- **`𝓛_π ≠ 0` for every irreducible `π` if `dim W ≤ 1` and `r = 0`**: `H(F) = A_{G,H}(F)`. -/
theorem LpiNeZero_of_m_le_one (hm : d.m ≤ 1) (hr : d.r = 0) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπi : π.IsIrreducible) (hπ : d.IsTemperedChi χ π)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) : d.LpiNeZero χ ψ IW π := by
  have hH : ∀ h ∈ d.H, h ∈ d.AGH := fun h hh => by
    obtain ⟨t, ht⟩ := HypVAux.exists_eq_scalarGSpin_of_finrank_le_one d.nondeg
      ((finrank_fin_fun F).trans_le hm) (d.fst h)
    exact ⟨t, (congrArg d.diag ht).trans (d.eq_diag_fst_of_r_eq_zero hr hh).symm⟩
  have : Subsingleton d.HmodAGH := ⟨fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.2 (hH _ (a⁻¹ * b).2)⟩
  have := hπi.1
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨e, he, he0⟩ := (dense_smoothVectors_of_compactOpen exists_compactOpenSubgroup_subset
    π).exists_mem_open isOpen_compl_singleton (exists_ne (0 : π.H))
  rw [SetLike.mem_coe, ← localSmoothVectors_of_isUltrametricDist (F := F)] at he
  exact ⟨e, he, e, he, Lpi_self_ne_zero_of_fixed hr hπ ψ IW he he0 fun h hh => by
    rw [hπ.rho_eq_one (hH h hh)]; rfl⟩

/-- **`𝓛 = 0` for a character of `G(F)` that is not trivial on `H(F)`**, if `r = 0`. -/
theorem not_LpiNeZero_twist_trivialRep (hr : d.r = 0) {χ : CentralCharOn d} {η : ↥d.G →ₜ* Circle}
    (hη : d.IsTemperedChi χ ((trivialRep ↥d.G).twist η)) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {h : ↥d.G} (hh : h ∈ d.H) (hne : η h ≠ 1) :
    ¬ d.LpiNeZero χ ψ IW ((trivialRep ↥d.G).twist η) := by
  rintro ⟨e, he, e', he', h0⟩
  have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  have hξ : d.xi ψ.toAddChar ⟨h, hh⟩ = 1 := by
    rw [xi, show d.lam ⟨h, hh⟩ = 0 from Finset.sum_of_isEmpty _, AddChar.map_zero_eq_one,
      Circle.coe_one]
  have h1 := d.Lpi_rho_rho ψ IW hη he he' ⟨h, hh⟩ 1
  rw [hξ, xi_one, map_one, one_mul, one_mul, OneMemClass.coe_one, map_one] at h1
  have h2 : d.Lpi χ ψ IW ((trivialRep ↥d.G).twist η) ((η h : ℂ) • e) e' =
      (η h : ℂ) * d.Lpi χ ψ IW ((trivialRep ↥d.G).twist η) e e' := d.Lpi_smul_left ψ IW _ e e'
  exact hne (Circle.ext ((mul_eq_right₀ h0).1 (h2.symm.trans h1)))

end Lpi

end GSpinGGP.GGPData
