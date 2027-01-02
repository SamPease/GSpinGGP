/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.UnitaryIndStages
import GSpinGGP.GGP.Levi
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.GGP.GSpinIsomAut
import GSpinGGP.GGP.LeviModulus
import GSpinGGP.GGP.LeviSubgroup
import GSpinGGP.Foundations.IsotropicFlagMap
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Induction in stages and conjugation invariance for `GGPData.parInd`

This file specializes the general normalized unitary induction framework of
`HarmonicAnalysis/UnitaryInd.lean` and `HarmonicAnalysis/UnitaryIndStages.lean` to the parabolic
induction `d.parInd` (`GGP/Levi.lean`, defined directly as `unitaryInd D.toIwasawaDecomp D.sigmaP`)
over an arbitrary local field `F` (`[LocalField F]`, covering non-archimedean, real, and complex
fields uniformly).

## Main definitions

* `GGPData.leviQuotConjEquiv`: topological group isomorphism
  `d.LeviQuot FW FV ≃ₜ* d.LeviQuot (FW.conj g_W) (FV.conj g_V)`.
* `GGPData.ParIndData.conj`: conjugate parabolic induction datum by `g ∈ G(F)`.
* `GGPData.parabolicInLevi`, `GGPData.parabolicInLeviMk`, `GGPData.parabolicInLeviProj`,
  `GGPData.leviIwasawaDecomp`: the parabolic subgroup `P/U_Q` inside the Levi quotient
  `M_Q = Q/U_Q`, its canonical projection to `M_P = P/U_P`, and the induced Iwasawa decomposition
  of `M_Q`.
* `GGPData.ParIndData.coarsen`: coarsening a `ParIndData` from `(FW, FV)` to `(QW, QV)`.
* `GGPData.parabolicInLeviSubgroupProj`, `GGPData.leviSubgroupIwasawaDecomp`: canonical projection
  `P ∩ L_Q →* P/U_P` and existence of an Iwasawa decomposition of any closed Levi complement
  `L_Q ≤ Q` with parabolic `P ∩ L_Q`.

## Main results

* `GGPData.modularCharacter_leviQuot_eq_one`, `GGPData.isMulRightInvariant_haar_leviQuot`:
  `d.LeviQuot FW FV` is unimodular over every local field.
* `GGPData.parIndMapIsometry`, `GGPData.parIndMapIsometry_intertwines`,
  `GGPData.parInd_isEquivalent_of_K`: functoriality on isometric intertwiners and independence of
  the compact subgroup `K` (compare `ParIndData.changeKEquiv` in `GGP/WavePacket.lean`).
* **Conjugation invariance** (`GGPData.parInd_conj`, `GGPData.parInd_conj_of_K`): `d.parInd D` is
  unchanged up to unitary equivalence when `(D.FW, D.FV)` is conjugated by `g ∈ G(F)` and `D.σ`
  is transported along conjugation (for any compact subgroup `K'` with `G = P' K'`).
* **Induction in stages** (`GGPData.parInd_stages`, `GGPData.parInd_stages_of_iwasawaDecomp`,
  `GGPData.parInd_stages_leviSubgroup`, `GGPData.parInd_stages_leviSubgroup_canonical`,
  `GGPData.parInd_stages_of_isLevi`, `GGPData.parInd_stages_of_isLevi_canonical`): for flags
  `(FW, FV)` refining `(QW, QV)`, `d.parInd D` is unitarily equivalent to induction from `Q` to `G`
  of induction from `P/U_Q` to `M_Q = Q/U_Q` (and equivalently from `P ∩ L_Q` to any closed Levi
  complement `L_Q ≤ Q`), with the existing `δ^{1/2}` normalizations (Beuzart-Plessis, Astérisque
  418, §2.4 (2.4.5), p. 49, and §7.4, p. 180; Thesis §3.2, §9.3).
* **Direct-summand corollary** (`GGPData.parInd_directSummand_of_isometry_stages`,
  `GGPData.parInd_directSummand_of_isometry_stages_leviSubgroup`): if `σ_Q` embeds isometrically
  and equivariantly into an induced representation of the Levi `M_Q` (or `L_Q`), then `i_Q^G(σ_Q)`
  embeds as an orthogonal direct summand of `i_P^G(σ_P)`.
-/

noncomputable section

open MeasureTheory Topology Filter Module
open scoped InnerProductSpace NNReal ENNReal

namespace GSpinGGP

namespace GGPData

/-! ## 1. Flag refinement and conjugation for `GGPData` -/

section FlagOps

variable {K : Type*} [Field K] [Invertible (2 : K)]

theorem whittB_le_of_refines (d : GGPData K) {FW QW : IsotropicFlag d.QW}
    {FV QV : IsotropicFlag d.QV} (hW : FW.Refines QW) (hV : FV.Refines QV) :
    d.whittB FW FV ≤ d.whittB QW QV :=
  inf_le_inf (Subgroup.comap_mono (flagStab_le_of_refines hW))
    (Subgroup.comap_mono (flagStab_le_of_refines hV))

theorem whittU_le_of_refines (d : GGPData K) {FW QW : IsotropicFlag d.QW}
    {FV QV : IsotropicFlag d.QV} (hW : FW.Refines QW) (hV : FV.Refines QV) :
    d.whittU QW QV ≤ d.whittU FW FV :=
  inf_le_inf (Subgroup.comap_mono (flagUnip_le_of_refines hW))
    (Subgroup.comap_mono (flagUnip_le_of_refines hV))

theorem whittB_conj (d : GGPData K) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (g : ↥d.G) :
    d.whittB (FW.conj (d.fst g)) (FV.conj (d.snd g)) =
      (d.whittB FW FV).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [whittB, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, flagStab_conj d.nondeg,
    flagStab_conj d.nondeg_QV]
  constructor
  · rintro ⟨⟨xW, hxW, hW⟩, ⟨xV, hxV, hV⟩⟩
    refine ⟨g⁻¹ * h * g, ⟨?_, ?_⟩, by group⟩
    · rw [map_mul, map_mul, map_inv, ← hW]; simpa [mul_assoc] using hxW
    · rw [map_mul, map_mul, map_inv, ← hV]; simpa [mul_assoc] using hxV
  · rintro ⟨x, ⟨hxW, hxV⟩, rfl⟩
    exact ⟨⟨d.fst x, hxW, by simp [map_mul, map_inv]⟩,
      ⟨d.snd x, hxV, by simp [map_mul, map_inv]⟩⟩

theorem whittU_conj (d : GGPData K) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (g : ↥d.G) :
    d.whittU (FW.conj (d.fst g)) (FV.conj (d.snd g)) =
      (d.whittU FW FV).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [whittU, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, flagUnip_conj_eq d.nondeg,
    flagUnip_conj_eq d.nondeg_QV]
  constructor
  · rintro ⟨⟨xW, hxW, hW⟩, ⟨xV, hxV, hV⟩⟩
    refine ⟨g⁻¹ * h * g, ⟨?_, ?_⟩, by group⟩
    · rw [map_mul, map_mul, map_inv, ← hW]; simpa [mul_assoc] using hxW
    · rw [map_mul, map_mul, map_inv, ← hV]; simpa [mul_assoc] using hxV
  · rintro ⟨x, ⟨hxW, hxV⟩, rfl⟩
    exact ⟨⟨d.fst x, hxW, by simp [map_mul, map_inv]⟩,
      ⟨d.snd x, hxV, by simp [map_mul, map_inv]⟩⟩

/-- A conjugate of a proper parabolic subgroup is proper. -/
theorem IsProperFlagPair.conj {d : GGPData K} {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hP : d.IsProperFlagPair FW FV) (g : ↥d.G) :
    d.IsProperFlagPair (FW.conj (d.fst g)) (FV.conj (d.snd g)) := fun h => hP <| by
  rw [whittB_conj] at h
  refine Subgroup.map_injective (MulAut.conj g).injective (h.trans ?_)
  exact (Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective).symm

end FlagOps

/-! ## 2. Second countability and unimodularity of `d.LeviQuot FW FV` over any local field -/

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- The Levi quotient `M = P/U` is second countable (`QuotientGroup.instSecondCountableTopology`).
-/
instance secondCountableTopology_leviQuot (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    SecondCountableTopology (d.LeviQuot FW FV) := by
  have := d.secondCountableTopology_whittB FW FV
  exact QuotientGroup.instSecondCountableTopology _

/-- **Unimodularity of the Levi quotient `M = P/U` over any local field**: a flag Levi datum `L`
gives `L.M ≃ₜ* d.LeviQuot FW FV`, and `L.M` is unimodular
(`FlagLeviDatum.modularCharacter_M_eq_one`). -/
theorem modularCharacter_leviQuot_eq_one (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (m : d.LeviQuot FW FV) : Measure.modularCharacter m = 1 := by
  obtain ⟨L, rfl, rfl⟩ := exists_flagLeviDatum (d := d) FW FV
  obtain ⟨x, rfl⟩ := L.isLevi.leviQuotContinuousMulEquiv.surjective m
  rw [L.isLevi.leviQuotContinuousMulEquiv.modularCharacter_apply]
  exact L.modularCharacter_M_eq_one x

/-- Left Haar measure on `d.LeviQuot FW FV` is right-invariant (unimodularity). -/
instance isMulRightInvariant_haar_leviQuot (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    (Measure.haar : Measure (d.LeviQuot FW FV)).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_modularCharacter_eq_one
    (Measure.haar : Measure (d.LeviQuot FW FV))
    (d.modularCharacter_leviQuot_eq_one FW FV)

/-! ## 3. Functoriality and independence of `K` for `d.parInd` -/

/-- **Functoriality of `d.parInd` on isometric intertwiners**: an isometric intertwiner
`T : D.σ.H →ₗᵢ[ℂ] D'.σ.H` (for data with the same flags) lifts to a linear isometry
`(d.parInd D).H →ₗᵢ[ℂ] (d.parInd D').H` (`parIndMapIsometry_intertwines` for equivariance). -/
def parIndMapIsometry {d : GGPData F} {D D' : d.ParIndData} (hFW : D.FW = D'.FW)
    (hFV : D.FV = D'.FV) (T : D.σ.H →ₗᵢ[ℂ] D'.σ.H)
    (hT : ∀ (p : ↥D.P) (v : D.σ.H),
      T (D.σ.ρ (QuotientGroup.mk p) v) =
        D'.σ.ρ (QuotientGroup.mk ⟨p.val, by rw [← hFW, ← hFV]; exact p.property⟩) (T v)) :
    (d.parInd D).H →ₗᵢ[ℂ] (d.parInd D').H := by
  rcases D with ⟨FW, FV, K, hKc, hmul, σ⟩
  rcases D' with ⟨FW', FV', K', hKc', hmul', σ'⟩
  dsimp only at hFW hFV ⊢
  subst hFW; subst hFV
  let D : d.ParIndData := ⟨FW, FV, K, hKc, hmul, σ⟩
  let D' : d.ParIndData := ⟨FW, FV, K', hKc', hmul', σ'⟩
  exact (UnitaryInd.changeKEquiv D.toIwasawaDecomp K' hKc' hmul' D'.sigmaP).toLinearIsometry.comp
    (UnitaryInd.mapIsometry D.toIwasawaDecomp (σ := D.sigmaP) (τ := D'.sigmaP) T hT)

theorem parIndMapIsometry_intertwines {d : GGPData F} {D D' : d.ParIndData} (hFW : D.FW = D'.FW)
    (hFV : D.FV = D'.FV) (T : D.σ.H →ₗᵢ[ℂ] D'.σ.H)
    (hT : ∀ (p : ↥D.P) (v : D.σ.H),
      T (D.σ.ρ (QuotientGroup.mk p) v) =
        D'.σ.ρ (QuotientGroup.mk ⟨p.val, by rw [← hFW, ← hFV]; exact p.property⟩) (T v))
    (g : ↥d.G) (v : (d.parInd D).H) :
    d.parIndMapIsometry hFW hFV T hT ((d.parInd D).ρ g v) =
      (d.parInd D').ρ g (d.parIndMapIsometry hFW hFV T hT v) := by
  rcases D with ⟨FW, FV, K, hKc, hmul, σ⟩
  rcases D' with ⟨FW', FV', K', hKc', hmul', σ'⟩
  dsimp only at hFW hFV ⊢
  subst hFW; subst hFV
  let D : d.ParIndData := ⟨FW, FV, K, hKc, hmul, σ⟩
  let D' : d.ParIndData := ⟨FW, FV, K', hKc', hmul', σ'⟩
  change UnitaryInd.changeKEquiv D.toIwasawaDecomp K' hKc' hmul' D'.sigmaP
      (UnitaryInd.mapIsometry D.toIwasawaDecomp (σ := D.sigmaP) (τ := D'.sigmaP) T hT
        ((unitaryInd D.toIwasawaDecomp D.sigmaP).ρ g v)) =
    (unitaryInd D'.toIwasawaDecomp D'.sigmaP).ρ g
      (UnitaryInd.changeKEquiv D.toIwasawaDecomp K' hKc' hmul' D'.sigmaP
        (UnitaryInd.mapIsometry D.toIwasawaDecomp (σ := D.sigmaP) (τ := D'.sigmaP) T hT v))
  exact (congrArg _ (UnitaryInd.mapIsometry_intertwines D.toIwasawaDecomp
      (σ := D.sigmaP) (τ := D'.sigmaP) T hT g v)).trans
    (UnitaryInd.changeKEquiv_rho D.toIwasawaDecomp K' hKc' hmul' D'.sigmaP g _)

/-- **Independence of the compact subgroup `K` for `d.parInd`**: two `ParIndData` with the same
flags and equivalent inducing representations (but arbitrary compact `K`, `K'`) produce unitarily
equivalent induced representations (compare `ParIndData.changeKEquiv` in `GGP/WavePacket.lean`,
which gives the explicit linear isometry when `D.σ = D'.σ`). -/
theorem parInd_isEquivalent_of_K {d : GGPData F} {D D' : d.ParIndData} (hFW : D.FW = D'.FW)
    (hFV : D.FV = D'.FV) (hσ : D.σ.IsEquivalent (hFW ▸ hFV ▸ D'.σ)) :
    (d.parInd D).IsEquivalent (d.parInd D') := by
  rcases D with ⟨FW, FV, K, hKc, hmul, σ⟩
  rcases D' with ⟨FW', FV', K', hKc', hmul', σ'⟩
  dsimp only at hFW hFV ⊢
  subst hFW; subst hFV
  let D : d.ParIndData := ⟨FW, FV, K, hKc, hmul, σ⟩
  let D' : d.ParIndData := ⟨FW, FV, K', hKc', hmul', σ'⟩
  have hσP : D.sigmaP.IsEquivalent D'.sigmaP := by
    obtain ⟨U, hU⟩ := hσ; exact ⟨U, fun p v => hU (QuotientGroup.mk p) v⟩
  exact (unitaryInd_isEquivalent_of_isEquivalent D.toIwasawaDecomp hσP).trans
    ⟨UnitaryInd.changeKEquiv D.toIwasawaDecomp K' hKc' hmul' D'.sigmaP,
      UnitaryInd.changeKEquiv_rho D.toIwasawaDecomp K' hKc' hmul' D'.sigmaP⟩

/-! ## 4. Conjugation invariance of `d.parInd` -/

/-- Topological group isomorphism between Levi quotients induced by conjugation by `g ∈ G(F)`:
`P/U ≃ₜ* (g P g⁻¹)/(g U g⁻¹)`, built via `ContinuousMulEquiv.quotientCongr`. -/
def leviQuotConjEquiv (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (g : ↥d.G) :
    d.LeviQuot FW FV ≃ₜ* d.LeviQuot (FW.conj (d.fst g)) (FV.conj (d.snd g)) :=
  (((TauCeti.ContinuousAut.conj g).subgroupMap (d.whittB FW FV)).trans
      (subgroupEquivOfEqCME (d.whittB_conj FW FV g).symm)).quotientCongr _ _ <| by
    ext p
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      d.whittU_conj FW FV g, Subgroup.mem_map_equiv]
    rfl

theorem leviQuotConjEquiv_mk (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (g : ↥d.G)
    (p : ↥(d.whittB FW FV)) :
    d.leviQuotConjEquiv FW FV g (QuotientGroup.mk p) =
      QuotientGroup.mk ⟨g * (p : ↥d.G) * g⁻¹, by
        rw [d.whittB_conj FW FV g]; exact ⟨p.val, p.property, rfl⟩⟩ := rfl

/-- The conjugated parabolic induction datum: flags `(FW, FV)` conjugated by `g`, compact subgroup
`g K g⁻¹`, and `σ` transported along `leviQuotConjEquiv`. -/
def ParIndData.conj {d : GGPData F} (D : d.ParIndData) (g : ↥d.G) : d.ParIndData where
  FW := D.FW.conj (d.fst g)
  FV := D.FV.conj (d.snd g)
  K := (D.toIwasawaDecomp.map (TauCeti.ContinuousAut.conj g)).K
  isCompact_K := (D.toIwasawaDecomp.map (TauCeti.ContinuousAut.conj g)).isCompact_K
  mul_eq x := by
    obtain ⟨p, hp, k, hk, h⟩ := (D.toIwasawaDecomp.map (TauCeti.ContinuousAut.conj g)).mul_eq x
    exact ⟨p, (d.whittB_conj D.FW D.FV g).symm ▸ hp, k, hk, h⟩
  σ := D.σ.comapCME (d.leviQuotConjEquiv D.FW D.FV g).symm

/-- **Conjugation invariance of `d.parInd`**: conjugating the flag pair `(D.FW, D.FV)` by
`g ∈ G(F)` and transporting `D.σ` along conjugation preserves `d.parInd D` up to unitary
equivalence (over any local field). This is the isomorphism (2.4.6) of Beuzart-Plessis,
Astérisque 418, p. 49. -/
theorem parInd_conj {d : GGPData F} (D : d.ParIndData) (g : ↥d.G) :
    (d.parInd D).IsEquivalent (d.parInd (D.conj g)) := by
  have hP : (D.conj g).toIwasawaDecomp.P =
      D.toIwasawaDecomp.P.map (MulAut.conj g).toMonoidHom :=
    d.whittB_conj D.FW D.FV g
  let eP : ↥D.toIwasawaDecomp.P ≃ₜ* ↥(D.conj g).toIwasawaDecomp.P :=
    ((TauCeti.ContinuousAut.conj g).subgroupMap D.toIwasawaDecomp.P).trans
      (subgroupEquivOfEqCME hP.symm)
  have hσ_eq : D.sigmaP.IsEquivalent ((D.conj g).sigmaP.comap eP.toMonoidHom eP.continuous) :=
    ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun p v => by
      change D.σ.ρ (QuotientGroup.mk p) v =
        D.σ.ρ ((d.leviQuotConjEquiv D.FW D.FV g).symm
          (d.leviQuotConjEquiv D.FW D.FV g (QuotientGroup.mk p))) v
      rw [(d.leviQuotConjEquiv D.FW D.FV g).symm_apply_apply]⟩
  exact (unitaryInd_isEquivalent_of_isEquivalent D.toIwasawaDecomp hσ_eq).trans
    (unitaryInd_conj D.toIwasawaDecomp (D.conj g).toIwasawaDecomp g hP (D.conj g).sigmaP)

/-- **Conjugation invariance with arbitrary compact subgroup `D'.K`**: if `D'` has conjugated flags
`(D.FW.conj g_W, D.FV.conj g_V)`, any compact subgroup `D'.K` with `G = P' D'.K`, and `D'.σ`
equivalent to the transported representation, then `d.parInd D` is unitarily equivalent to
`d.parInd D'`. -/
theorem parInd_conj_of_K {d : GGPData F} (D D' : d.ParIndData) (g : ↥d.G)
    (hFW : (D.conj g).FW = D'.FW) (hFV : (D.conj g).FV = D'.FV)
    (hσ : (D.conj g).σ.IsEquivalent (hFW ▸ hFV ▸ D'.σ)) :
    (d.parInd D).IsEquivalent (d.parInd D') :=
  (d.parInd_conj D g).trans (d.parInd_isEquivalent_of_K hFW hFV hσ)

/-! ## 5. Parabolic in Levi quotient, Levi subgroup helpers, and Iwasawa existence -/

/-- The parabolic subgroup `P/U_Q` inside the coarser Levi quotient `M_Q = Q/U_Q` attached to a
refinement `(FW, FV)` of `(QW, QV)`. -/
abbrev parabolicInLevi (FW QW : IsotropicFlag d.QW) (FV QV : IsotropicFlag d.QV) :
    Subgroup (d.LeviQuot QW QV) :=
  ((d.whittB FW FV).subgroupOf (d.whittB QW QV)).map
    (QuotientGroup.mk' ((d.whittU QW QV).subgroupOf (d.whittB QW QV)))

/-- The canonical surjection `P →* P/U_Q`. -/
def parabolicInLeviMk {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) :
    ↥(d.whittB FW FV) →* ↥(d.parabolicInLevi FW QW FV QV) :=
  ((QuotientGroup.mk' ((d.whittU QW QV).subgroupOf (d.whittB QW QV))).comp
    (Subgroup.inclusion (d.whittB_le_of_refines hW hV))).codRestrict _ fun p =>
      ⟨⟨p, d.whittB_le_of_refines hW hV p.property⟩, p.property, rfl⟩

theorem surjective_parabolicInLeviMk {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) :
    Function.Surjective (d.parabolicInLeviMk hW hV) := by
  rintro ⟨_, q, hqP, rfl⟩
  exact ⟨⟨q, hqP⟩, Subtype.ext rfl⟩

/-- The canonical projection `P/U_Q →* P/U_P` from the parabolic in the coarser Levi quotient to
the finer Levi quotient (well-defined because `U_Q ≤ U_P`, via `MonoidHom.liftOfSurjective`). -/
def parabolicInLeviProj {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) :
    ↥(d.parabolicInLevi FW QW FV QV) →* d.LeviQuot FW FV :=
  (d.parabolicInLeviMk hW hV).liftOfSurjective (d.surjective_parabolicInLeviMk hW hV)
    ⟨QuotientGroup.mk' ((d.whittU FW FV).subgroupOf (d.whittB FW FV)), fun p hp =>
      (QuotientGroup.eq_one_iff p).2 (d.whittU_le_of_refines hW hV
        ((QuotientGroup.eq_one_iff (N := (d.whittU QW QV).subgroupOf (d.whittB QW QV))
          (Subgroup.inclusion (d.whittB_le_of_refines hW hV) p)).1 (congrArg Subtype.val hp)))⟩

theorem parabolicInLeviProj_apply {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) (p : ↥(d.whittB FW FV)) :
    d.parabolicInLeviProj hW hV (d.parabolicInLeviMk hW hV p) = QuotientGroup.mk p :=
  (d.parabolicInLeviMk hW hV).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (d.surjective_parabolicInLeviMk hW hV)) _ p

theorem continuous_parabolicInLeviProj {FW QW : IsotropicFlag d.QW} {FV QV : IsotropicFlag d.QV}
    (hW : FW.Refines QW) (hV : FV.Refines QV) :
    Continuous (d.parabolicInLeviProj hW hV) := by
  have hπP := isOpenQuotientMap_restrict_of_ker_le
    (π := QuotientGroup.mk' ((d.whittU QW QV).subgroupOf (d.whittB QW QV)))
    (d.whittB_le_of_refines hW hV)
    ((d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB FW FV))
    QuotientGroup.isOpenQuotientMap_mk
    (fun q => QuotientGroup.eq_one_iff q)
  refine hπP.isQuotientMap.continuous_iff.2 ?_
  have hcomp : d.parabolicInLeviProj hW hV ∘ d.parabolicInLeviMk hW hV =
      QuotientGroup.mk' ((d.whittU FW FV).subgroupOf (d.whittB FW FV)) :=
    funext fun p => d.parabolicInLeviProj_apply hW hV p
  exact hcomp ▸ continuous_quotient_mk'

/-- The induced Iwasawa decomposition of `M_Q = Q/U_Q` with parabolic `P/U_Q` and compact subgroup
`π_Q(D.K ∩ Q)`. -/
abbrev leviIwasawaDecomp {d : GGPData F} (D : d.ParIndData) {QW : IsotropicFlag d.QW}
    {QV : IsotropicFlag d.QV} (hW : D.FW.Refines QW) (hV : D.FV.Refines QV) :
    IwasawaDecomp (d.LeviQuot QW QV) :=
  D.toIwasawaDecomp.quotientDecomp (d.isClosed_whittB QW QV)
    (d.whittB_le_of_refines hW hV)
    ((d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB D.FW D.FV))
    (π := QuotientGroup.mk' ((d.whittU QW QV).subgroupOf (d.whittB QW QV)))
    QuotientGroup.isOpenQuotientMap_mk
    (fun q => QuotientGroup.eq_one_iff q)

/-- Coarsen a `ParIndData` from `(D.FW, D.FV)` to `(QW, QV)` keeping `D.K` and replacing the
inducing representation by `τ` on `M_Q = Q/U_Q`. -/
def ParIndData.coarsen {d : GGPData F} (D : d.ParIndData) {QW : IsotropicFlag d.QW}
    {QV : IsotropicFlag d.QV} (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    (τ : UnitaryRep (d.LeviQuot QW QV)) : d.ParIndData where
  FW := QW
  FV := QV
  K := D.K
  isCompact_K := D.isCompact_K
  mul_eq g := let ⟨p, hp, k, hk, h⟩ := D.mul_eq g
    ⟨p, d.whittB_le_of_refines hW hV hp, k, hk, h⟩
  σ := τ

/-- Unimodularity of any closed subgroup `LQ ≤ G` topologically isomorphic to `d.LeviQuot QW QV`. -/
theorem isMulRightInvariant_haar_of_leviQuotEquiv {QW : IsotropicFlag d.QW}
    {QV : IsotropicFlag d.QV} {LQ : Subgroup ↥d.G} (hLQc : IsClosed (LQ : Set ↥d.G))
    (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV) :
    haveI : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
    (Measure.haar : Measure ↥LQ).IsMulRightInvariant := by
  have : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
  exact Measure.isMulRightInvariant_of_modularCharacter_eq_one
    (Measure.haar : Measure ↥LQ) fun m => by
      rw [← eL.modularCharacter_apply m]
      exact d.modularCharacter_leviQuot_eq_one QW QV (eL m)

/-- The canonical projection `P ∩ L_Q →* P/U_P` from an Iwasawa decomposition `IL` of `LQ` whose
parabolic is `P ∩ L_Q`. -/
def parabolicInLeviSubgroupProj {d : GGPData F} (D : d.ParIndData) {LQ : Subgroup ↥d.G}
    (IL : IwasawaDecomp ↥LQ) (hIL : IL.P = D.P.subgroupOf LQ) :
    ↥IL.P →* d.LeviQuot D.FW D.FV :=
  (QuotientGroup.mk' ((d.whittU D.FW D.FV).subgroupOf D.P)).comp
    { toFun := fun x => ⟨x.val.val, (SetLike.ext_iff.1 hIL x.val).1 x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem continuous_parabolicInLeviSubgroupProj {d : GGPData F} (D : d.ParIndData)
    {LQ : Subgroup ↥d.G} (IL : IwasawaDecomp ↥LQ) (hIL : IL.P = D.P.subgroupOf LQ) :
    Continuous (d.parabolicInLeviSubgroupProj D IL hIL) :=
  continuous_quotient_mk'.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)

/-- **Existence of an Iwasawa decomposition of any Levi complement `L_Q` with parabolic `P ∩ L_Q`**:
pulling back `d.leviIwasawaDecomp D hW hV` along `eL.symm : M_Q ≃ₜ* L_Q` produces an Iwasawa
decomposition of `L_Q` whose parabolic subgroup is `(d.whittB D.FW D.FV).subgroupOf LQ`
(`leviSubgroupIwasawaDecomp_P`). -/
def leviSubgroupIwasawaDecomp {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV) :
    IwasawaDecomp ↥LQ :=
  (d.leviIwasawaDecomp D hW hV).map eL.symm

/-- Pushing forward an Iwasawa decomposition of `L_Q` with `IL.P = P ∩ L_Q` along `eL : L_Q ≃ₜ* M_Q`
recovers `P/U_Q`. -/
private theorem map_parabolicInLeviSubgroup {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hLQ : LQ ≤ d.whittB QW QV) (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV)
    (heL : ∀ m : ↥LQ, eL m = QuotientGroup.mk ⟨m, hLQ m.property⟩) :
    (D.P.subgroupOf LQ).map eL.toMulEquiv.toMonoidHom = d.parabolicInLevi D.FW QW D.FV QV := by
  ext m
  simp only [parabolicInLevi, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hxP, rfl⟩
    exact ⟨⟨x, hLQ x.property⟩, hxP, (heL x).symm⟩
  · rintro ⟨q, hqP, rfl⟩
    let x : ↥LQ := eL.symm (QuotientGroup.mk q)
    have hu : ((⟨x, hLQ x.property⟩⁻¹ * q : ↥(d.whittB QW QV)) : ↥d.G) ∈ d.whittU QW QV := by
      have hx_eq : QuotientGroup.mk ⟨x, hLQ x.property⟩ =
          (QuotientGroup.mk q : d.LeviQuot QW QV) := by
        rw [← heL x, eL.apply_symm_apply]
      simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 hx_eq
    have hxP : (x : ↥d.G) ∈ D.P := by
      have hUQ_P : d.whittU QW QV ≤ D.P :=
        (d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB D.FW D.FV)
      have : (x : ↥d.G) = (q : ↥d.G) *
          (((⟨x, hLQ x.property⟩⁻¹ * q : ↥(d.whittB QW QV)) : ↥d.G))⁻¹ := by simp
      rw [this]
      exact D.P.mul_mem hqP (D.P.inv_mem (hUQ_P hu))
    exact ⟨x, hxP, eL.apply_symm_apply _⟩

theorem leviSubgroupIwasawaDecomp_P {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hLQ : LQ ≤ d.whittB QW QV) (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV)
    (heL : ∀ m : ↥LQ, eL m = QuotientGroup.mk ⟨m, hLQ m.property⟩) :
    (d.leviSubgroupIwasawaDecomp D hW hV eL).P = D.P.subgroupOf LQ := by
  rw [leviSubgroupIwasawaDecomp, IwasawaDecomp.map]
  change (d.parabolicInLevi D.FW QW D.FV QV).map eL.symm.toMulEquiv.toMonoidHom = D.P.subgroupOf LQ
  rw [← d.map_parabolicInLeviSubgroup D hW hV hLQ eL heL, Subgroup.map_map]
  ext x
  simp [Subgroup.mem_map]

/-! ## 6. Induction in stages and the orthogonal direct-summand corollary -/

/-- **Induction in stages for `d.parInd` (canonical Levi quotient, arbitrary compact subgroups)**
(Beuzart-Plessis, Astérisque 418, §2.4 (2.4.5), p. 49, and §7.4, p. 180; Thesis §3.2, §9.3):
for `D : d.ParIndData` refining `(QW, QV)`, any Iwasawa decomposition `IM` of `M_Q = Q/U_Q` with
`IM.P = P/U_Q`, and any `DQ : d.ParIndData` on `(QW, QV)` whose inducing representation `DQ.σ` is
`unitaryInd IM (D.σ ∘ (P/U_Q → P/U_P))`, `d.parInd D` is unitarily equivalent to `d.parInd DQ`. -/
theorem parInd_stages_of_iwasawaDecomp {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    (IM : IwasawaDecomp (d.LeviQuot QW QV))
    (hIM : IM.P = d.parabolicInLevi D.FW QW D.FV QV)
    (DQ : d.ParIndData) (hDQW : DQ.FW = QW) (hDQV : DQ.FV = QV)
    (hDQσ : let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
        (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
      let hprojc : Continuous proj :=
        (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
      (unitaryInd IM (D.σ.comap proj hprojc)).IsEquivalent (hDQW ▸ hDQV ▸ DQ.σ)) :
    (d.parInd D).IsEquivalent (d.parInd DQ) := by
  cases hDQW; cases hDQV
  let Q := d.whittB DQ.FW DQ.FV
  let UQ := d.whittU DQ.FW DQ.FV
  let hPQ := d.whittB_le_of_refines hW hV
  let πQ : ↥Q →* d.LeviQuot DQ.FW DQ.FV := QuotientGroup.mk' (UQ.subgroupOf Q)
  let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
    (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
  have hprojc : Continuous proj :=
    (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
  let σM : UnitaryRep ↥IM.P := D.σ.comap proj hprojc
  have hstages := unitaryInd_stages_of_iwasawaDecomp D.toIwasawaDecomp
    (d.isClosed_whittB DQ.FW DQ.FV) (d.isClosed_whittU DQ.FW DQ.FV) hPQ
    ((d.whittU_le_of_refines hW hV).trans (d.whittU_le_whittB D.FW D.FV))
    (π := πQ) QuotientGroup.isOpenQuotientMap_mk
    (fun q => QuotientGroup.eq_one_iff q) DQ.toIwasawaDecomp rfl IM hIM σM
  have hσP : D.sigmaP.IsEquivalent (σM.comap
      ((πQ.comp (Subgroup.inclusion hPQ)).codRestrict IM.P fun x =>
        hIM.symm ▸ ⟨⟨x, hPQ x.property⟩, x.property, rfl⟩)
      ((continuous_quotient_mk'.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _)) :=
    ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun p v => by
      change D.σ.ρ (QuotientGroup.mk p) v =
        D.σ.ρ (d.parabolicInLeviProj hW hV (d.parabolicInLeviMk hW hV p)) v
      rw [d.parabolicInLeviProj_apply hW hV p]⟩
  let eQ : ↥DQ.toIwasawaDecomp.P ≃ₜ* ↥Q := subgroupEquivOfEqCME rfl
  have hτQ : ((unitaryInd IM σM).comap (πQ.comp eQ.toMonoidHom)
      (continuous_quotient_mk'.comp eQ.continuous)).IsEquivalent
      DQ.sigmaP := by
    obtain ⟨U, hU⟩ := hDQσ; exact ⟨U, fun q v => hU (QuotientGroup.mk q) v⟩
  exact (unitaryInd_isEquivalent_of_isEquivalent D.toIwasawaDecomp hσP).trans
    (hstages.trans (unitaryInd_isEquivalent_of_isEquivalent DQ.toIwasawaDecomp hτQ))

/-- **Induction in stages for `d.parInd` (canonical `leviIwasawaDecomp` form)**:
for flags `(D.FW, D.FV)` refining `(QW, QV)`, `d.parInd D` is unitarily equivalent to inducing from
`Q` to `G` the induced representation from `P/U_Q` to `M_Q = Q/U_Q` of `D.σ`. -/
theorem parInd_stages {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV) :
    let IM := d.leviIwasawaDecomp D hW hV
    let σM : UnitaryRep ↥IM.P :=
      D.σ.comap (d.parabolicInLeviProj hW hV) (d.continuous_parabolicInLeviProj hW hV)
    (d.parInd D).IsEquivalent (d.parInd (D.coarsen hW hV (unitaryInd IM σM))) := by
  intro IM σM
  exact d.parInd_stages_of_iwasawaDecomp D hW hV IM rfl
    (D.coarsen hW hV (unitaryInd IM σM)) rfl rfl
    (unitaryInd_isEquivalent_of_isEquivalent IM ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun _ _ => rfl⟩)

/-- **Induction in stages for a Levi subgroup `L_Q ≤ Q` (unified over any local field)**:
given any closed Levi subgroup `L_Q ≤ Q` with topological group isomorphism `eL : ↥L_Q ≃ₜ* M_Q`
compatible with `Q → M_Q`, and any Iwasawa decomposition `IL` of `L_Q` with `IL.P = P ∩ L_Q`,
`d.parInd D` is unitarily equivalent to inducing from `Q` to `G` the transport along `eL⁻¹` of
`unitaryInd IL (D.σ ∘ (P ∩ L_Q → P/U_P))`. -/
theorem parInd_stages_leviSubgroup {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hLQc : IsClosed (LQ : Set ↥d.G)) (hLQ : LQ ≤ d.whittB QW QV)
    (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV)
    (heL : ∀ m : ↥LQ, eL m = QuotientGroup.mk ⟨m, hLQ m.property⟩)
    (IL : IwasawaDecomp ↥LQ) (hIL : IL.P = D.P.subgroupOf LQ) :
    let : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
    let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
      d.isMulRightInvariant_haar_of_leviQuotEquiv hLQc eL
    (d.parInd D).IsEquivalent
      (d.parInd (D.coarsen hW hV
        ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
          (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME eL.symm))) := by
  have : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
  have : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
    d.isMulRightInvariant_haar_of_leviQuotEquiv hLQc eL
  let IM : IwasawaDecomp (d.LeviQuot QW QV) := IL.map eL
  have hIM : IM.P = d.parabolicInLevi D.FW QW D.FV QV := by
    change IL.P.map eL.toMulEquiv.toMonoidHom = _
    rw [hIL]
    exact d.map_parabolicInLeviSubgroup D hW hV hLQ eL heL
  let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
    (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
  have hprojc : Continuous proj :=
    (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
  let σM : UnitaryRep ↥IM.P := D.σ.comap proj hprojc
  have htr : ((unitaryInd IM σM).comap eL.toMonoidHom eL.continuous).IsEquivalent
      (unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
        (d.continuous_parabolicInLeviSubgroupProj D IL hIL))) :=
    (unitaryInd_comapCME IL eL σM).trans (unitaryInd_isEquivalent_of_isEquivalent IL
      ⟨LinearIsometryEquiv.refl ℂ D.σ.H, fun x v => by
        have hxP : (x.val : ↥d.G) ∈ D.P := (SetLike.ext_iff.1 hIL x.val).1 x.property
        have hmk : (subgroupEquivOfEqCME hIM (eL.subgroupMap IL.P x) :
            ↥(d.parabolicInLevi D.FW QW D.FV QV)) =
            d.parabolicInLeviMk hW hV ⟨x.val.val, hxP⟩ := Subtype.ext (heL x.val)
        change D.σ.ρ (d.parabolicInLeviProj hW hV
          (subgroupEquivOfEqCME hIM (eL.subgroupMap IL.P x))) v = _
        rw [hmk, d.parabolicInLeviProj_apply hW hV ⟨x.val.val, hxP⟩]; rfl⟩)
  have hτ : (unitaryInd IM σM).IsEquivalent
      ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
        (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME eL.symm) := by
    obtain ⟨U, hU⟩ := htr
    refine ⟨U, fun m v => ?_⟩
    have := hU (eL.symm m) v
    change U ((unitaryInd IM σM).ρ (eL (eL.symm m)) v) = _ at this
    rwa [eL.apply_symm_apply] at this
  exact d.parInd_stages_of_iwasawaDecomp D hW hV IM hIM
    (D.coarsen hW hV ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
      (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME eL.symm)) rfl rfl hτ

/-- **Induction in stages for a Levi subgroup `L_Q ≤ Q`, with its Iwasawa decomposition
supplied**: using the canonical
Iwasawa decomposition `d.leviSubgroupIwasawaDecomp D hW hV eL` of `L_Q`, no external Iwasawa
decomposition `IL` needs to be supplied. -/
theorem parInd_stages_leviSubgroup_canonical {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hLQc : IsClosed (LQ : Set ↥d.G)) (hLQ : LQ ≤ d.whittB QW QV)
    (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV)
    (heL : ∀ m : ↥LQ, eL m = QuotientGroup.mk ⟨m, hLQ m.property⟩) :
    let : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
    let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
      d.isMulRightInvariant_haar_of_leviQuotEquiv hLQc eL
    let IL := d.leviSubgroupIwasawaDecomp D hW hV eL
    let hIL := d.leviSubgroupIwasawaDecomp_P D hW hV hLQ eL heL
    (d.parInd D).IsEquivalent
      (d.parInd (D.coarsen hW hV
        ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
          (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME eL.symm))) :=
  d.parInd_stages_leviSubgroup D hW hV hLQc hLQ eL heL _
    (d.leviSubgroupIwasawaDecomp_P D hW hV hLQ eL heL)

/-- Specialization of `parInd_stages_leviSubgroup` to a Levi subgroup `hL : d.IsLevi QW QV LQ`
(unified over any local field). -/
theorem parInd_stages_of_isLevi {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hL : d.IsLevi QW QV LQ)
    (IL : IwasawaDecomp ↥LQ) (hIL : IL.P = D.P.subgroupOf LQ) :
    let : LocallyCompactSpace ↥LQ := hL.isClosed.locallyCompactSpace
    let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
      d.isMulRightInvariant_haar_of_leviQuotEquiv hL.isClosed hL.leviQuotContinuousMulEquiv
    (d.parInd D).IsEquivalent
      (d.parInd (D.coarsen hW hV
        ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
          (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME
            hL.leviQuotContinuousMulEquiv.symm))) :=
  d.parInd_stages_leviSubgroup D hW hV hL.isClosed hL.le hL.leviQuotContinuousMulEquiv
    (fun _ => rfl) IL hIL

/-- Specialization of `parInd_stages_of_isLevi` in which the Iwasawa decomposition of the Levi
is `leviSubgroupIwasawaDecomp`, so that none has to be supplied. -/
theorem parInd_stages_of_isLevi_canonical {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hL : d.IsLevi QW QV LQ) :
    let : LocallyCompactSpace ↥LQ := hL.isClosed.locallyCompactSpace
    let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
      d.isMulRightInvariant_haar_of_leviQuotEquiv hL.isClosed hL.leviQuotContinuousMulEquiv
    let IL := d.leviSubgroupIwasawaDecomp D hW hV hL.leviQuotContinuousMulEquiv
    let hIL := d.leviSubgroupIwasawaDecomp_P D hW hV hL.le hL.leviQuotContinuousMulEquiv
      (fun _ => rfl)
    (d.parInd D).IsEquivalent
      (d.parInd (D.coarsen hW hV
        ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
          (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME
            hL.leviQuotContinuousMulEquiv.symm))) :=
  d.parInd_stages_leviSubgroup_canonical D hW hV hL.isClosed hL.le hL.leviQuotContinuousMulEquiv
    (fun _ => rfl)

/-- **Orthogonal direct summand via induction in stages**: if `(D.FW, D.FV)` refines `(QW, QV)` and
`σ_Q` (on `M_Q = Q/U_Q`) embeds isometrically and equivariantly into the intermediate induction
`unitaryInd IM (D.σ ∘ (P/U_Q → P/U_P))`, then `d.parInd DQ` embeds isometrically and
equivariantly into `d.parInd D` as an **orthogonal direct summand** (closed invariant range `W`,
invariant complement `Wᗮ`, and intertwining left-inverse `S†`). -/
theorem parInd_directSummand_of_isometry_stages {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    (IM : IwasawaDecomp (d.LeviQuot QW QV))
    (hIM : IM.P = d.parabolicInLevi D.FW QW D.FV QV)
    (DQ : d.ParIndData) (hDQW : DQ.FW = QW) (hDQV : DQ.FV = QV)
    (T : let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
        (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
      let hprojc : Continuous proj :=
        (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
      DQ.σ.H →ₗᵢ[ℂ] (unitaryInd IM (D.σ.comap proj hprojc)).H)
    (hT : let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
        (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
      let hprojc : Continuous proj :=
        (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
      ∀ (m : d.LeviQuot DQ.FW DQ.FV) (v : DQ.σ.H),
        T (DQ.σ.ρ m v) = (unitaryInd IM (D.σ.comap proj hprojc)).ρ (hDQW ▸ hDQV ▸ m) (T v)) :
    ∃ (S : (d.parInd DQ).H →ₗᵢ[ℂ] (d.parInd D).H),
      (∀ g v, S ((d.parInd DQ).ρ g v) = (d.parInd D).ρ g (S v)) ∧
      ∃ (W : Submodule ℂ (d.parInd D).H) (hWc : IsClosed (W : Set (d.parInd D).H))
        (hWi : ∀ g, ∀ v ∈ W, (d.parInd D).ρ g v ∈ W),
        (d.parInd DQ).IsEquivalent ((d.parInd D).subrep W hWc hWi) ∧
        IsCompl W Wᗮ ∧
        (∀ g, ∀ v ∈ Wᗮ, (d.parInd D).ρ g v ∈ Wᗮ) ∧
        ∃ L : (d.parInd D).H →L[ℂ] (d.parInd DQ).H,
          (∀ v, L (S v) = v) ∧ (∀ g v, L ((d.parInd D).ρ g v) = (d.parInd DQ).ρ g (L v)) := by
  cases hDQW; cases hDQV
  let proj : ↥IM.P →* d.LeviQuot D.FW D.FV :=
    (d.parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
  have hprojc : Continuous proj :=
    (d.continuous_parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).continuous
  let DQ' : d.ParIndData := D.coarsen hW hV (unitaryInd IM (D.σ.comap proj hprojc))
  exact UnitaryRep.exists_directSummand_of_isometry_equiv
    (d.parIndMapIsometry (D := DQ) (D' := DQ') rfl rfl T fun q v => hT (QuotientGroup.mk q) v)
    (d.parIndMapIsometry_intertwines (D := DQ) (D' := DQ') rfl rfl T
      fun q v => hT (QuotientGroup.mk q) v)
    (d.parInd_stages_of_iwasawaDecomp D hW hV IM hIM DQ' rfl rfl
      (UnitaryRep.IsEquivalent.refl _)).symm

/-- **Orthogonal direct summand via induction in stages on a Levi subgroup `L_Q ≤ Q`**:
same as `parInd_directSummand_of_isometry_stages`, stated for an isometric intertwiner into
`unitaryInd IL (D.σ ∘ (P ∩ L_Q → P/U_P))` on a closed Levi complement `L_Q ≤ Q`. -/
theorem parInd_directSummand_of_isometry_stages_leviSubgroup {d : GGPData F} (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV)
    {LQ : Subgroup ↥d.G} (hLQc : IsClosed (LQ : Set ↥d.G)) (hLQ : LQ ≤ d.whittB QW QV)
    (eL : ↥LQ ≃ₜ* d.LeviQuot QW QV)
    (heL : ∀ m : ↥LQ, eL m = QuotientGroup.mk ⟨m, hLQ m.property⟩)
    (IL : IwasawaDecomp ↥LQ) (hIL : IL.P = D.P.subgroupOf LQ)
    (DQ : d.ParIndData) (hDQW : DQ.FW = QW) (hDQV : DQ.FV = QV)
    (T : let : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
      let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
      let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
        d.isMulRightInvariant_haar_of_leviQuotEquiv hLQc eL
      DQ.σ.H →ₗᵢ[ℂ] (unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
        (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).H)
    (hT : let : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
      let : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
      let : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
        d.isMulRightInvariant_haar_of_leviQuotEquiv hLQc eL
      ∀ (m : ↥LQ) (v : DQ.σ.H),
        T (DQ.σ.ρ (hDQW.symm ▸ hDQV.symm ▸ eL m) v) =
          (unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
            (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).ρ m (T v)) :
    ∃ (S : (d.parInd DQ).H →ₗᵢ[ℂ] (d.parInd D).H),
      (∀ g v, S ((d.parInd DQ).ρ g v) = (d.parInd D).ρ g (S v)) ∧
      ∃ (W : Submodule ℂ (d.parInd D).H) (hWc : IsClosed (W : Set (d.parInd D).H))
        (hWi : ∀ g, ∀ v ∈ W, (d.parInd D).ρ g v ∈ W),
        (d.parInd DQ).IsEquivalent ((d.parInd D).subrep W hWc hWi) ∧
        IsCompl W Wᗮ ∧
        (∀ g, ∀ v ∈ Wᗮ, (d.parInd D).ρ g v ∈ Wᗮ) ∧
        ∃ L : (d.parInd D).H →L[ℂ] (d.parInd DQ).H,
          (∀ v, L (S v) = v) ∧
          (∀ g v, L ((d.parInd D).ρ g v) = (d.parInd DQ).ρ g (L v)) := by
  cases hDQW; cases hDQV
  have : LocallyCompactSpace ↥LQ := hLQc.locallyCompactSpace
  have : SecondCountableTopology ↥LQ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : (Measure.haar : Measure ↥LQ).IsMulRightInvariant :=
    d.isMulRightInvariant_haar_of_leviQuotEquiv hLQc eL
  let DQ' : d.ParIndData := D.coarsen hW hV
    ((unitaryInd IL (D.σ.comap (d.parabolicInLeviSubgroupProj D IL hIL)
      (d.continuous_parabolicInLeviSubgroupProj D IL hIL))).comapCME eL.symm)
  have hT' : ∀ (q : ↥DQ.P) (v : DQ.σ.H),
      T (DQ.σ.ρ (QuotientGroup.mk q) v) = DQ'.σ.ρ (QuotientGroup.mk q) (T v) := fun q v => by
    have := hT (eL.symm (QuotientGroup.mk q)) v
    change T (DQ.σ.ρ (eL (eL.symm (QuotientGroup.mk q))) v) = _ at this
    rwa [eL.apply_symm_apply] at this
  exact UnitaryRep.exists_directSummand_of_isometry_equiv
    (d.parIndMapIsometry (D := DQ) (D' := DQ') rfl rfl T hT')
    (d.parIndMapIsometry_intertwines (D := DQ) (D' := DQ') rfl rfl T hT')
    (d.parInd_stages_leviSubgroup D hW hV hLQc hLQ eL heL IL hIL).symm

end LocalField

end GGPData

end GSpinGGP
