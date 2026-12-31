/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndStages
import GSpinGGP.Sanity.GL2GoodK
import GSpinGGP.Sanity.GL2TorusLevi
import GSpinGGP.Sanity.Witnesses

/-!
# Sanity checks for induction in stages and conjugation invariance

Non-vacuity and concrete probes of `GSpinGGP.GGP.ParIndStages`:

1. **Strict flag refinement on `gl2Data`** (`G = GL₁ × GSpin₃`): `gl2Flag.FV` (length `1`,
   `⟨z₁⟩`) strictly refines `emptyFlag` (length `0`), giving `P = B < Q = G`.
2. **Concrete induction in stages and orthogonal direct summand on `gl2Data`**: instantiating
   `GGPData.parInd_stages`, `GGPData.parInd_stages_of_isLevi`, and
   `GGPData.parInd_directSummand_of_isometry_stages` on the concrete Borel parabolic `B` of
   `gl2Data` with compact subgroup `gl2K` and the trivial representation `trivialRep`.
3. **Non-trivial conjugation on `gl2Data`**: conjugating `gl2Flag.FV` by the Weyl element
   `gl2Weyl` produces a genuinely distinct flag (`gl2Flag_FV_conj_weyl_ne`), and `parInd_conj` /
   `parInd_conj_of_K` connect the induced representation from `B` to the induced representation
   from the opposite Borel `w B w⁻¹` with the same compact subgroup `gl2K`.
4. **All three local fields (`[LocalField F]`, including `¬ IsUltrametricDist F`)**: verifying
   that unimodularity of `LeviQuot`, `parInd_stages`, `parInd_stages_of_iwasawaDecomp`,
   `parInd_stages_leviSubgroup`, `parInd_directSummand_of_isometry_stages`, `parInd_conj`, and
   `parInd_conj_of_K` all instantiate without `[IsUltrametricDist F]` or `[PAdicField F]`.
-/

noncomputable section

open Module GSpinGGP

namespace GSpinGGP.Sanity

section ConcreteGL2

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- Non-`abbrev` alias for `GGPData.gl2Data` so typeclass search on `G(F)` and `LeviQuot`
matches the general `GGPData` instances without unfolding the structure literal. -/
def gl2D : GGPData F := GGPData.gl2Data

local notation "𝔾" => (GGPData.gl2Data (F := F))

/-- `gl2Flag.FV` (the isotropic line `⟨z₁⟩`) refines the empty flag of `V`. -/
theorem gl2_refines_empty :
    (gl2Flag (F := F)).FV.Refines (emptyFlag (𝔾).QV) :=
  IsotropicFlag.Refines.of_len_zero _ rfl

/-- Helper: `specP gl2WeylV (𝐟 2) = -(𝐟 0)` does not lie in `gl2Flag.FV.top = span {z₁}`. -/
private theorem gl2WeylV_apply_f2_not_mem :
    specP (𝔾).QV (gl2WeylV (F := F)) ((GGPData.gl2Basis (F := F)) 2) ∉
      (𝔾).flag.top := by
  intro him
  have hspec : specP (𝔾).QV (gl2WeylV (F := F)) ((GGPData.gl2Basis (F := F)) 2) =
      -((GGPData.gl2Basis (F := F)) 0) := by
    change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V)
        ((GGPData.gl2Basis (F := F)) 2) = _
    rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply,
      quadReflection_apply, GGPData.gl2_QV_eq, GGPData.gl2_QV_eq, GGPData.gl2_polar,
      GGPData.gl2_polar]
    simp
  rw [hspec] at him
  have hf0 : (GGPData.gl2Basis (F := F)) 0 ∈ (𝔾).flag.top := neg_mem_iff.1 him
  have hwt1 : flagWt (𝔾).flag 1 = (𝔾).flag.top := by
    simp only [flagWt, le_refl, ↓reduceIte]; rfl
  have hstd0 : (𝔾).stdBasis (Sum.inr 0) ∈ flagWt (𝔾).flag 1 := by
    rw [hwt1]
    simpa [GGPData.gl2Basis_eq] using hf0
  have hzero := (𝔾).isFlagSplitting_stdBasis.repr_eq_zero 1
    ((𝔾).stdBasis (Sum.inr 0)) hstd0 (Sum.inr 0) (by simp [GGPData.stdWt])
  rw [(𝔾).stdBasis.repr_self, Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

private theorem gl2Basis_two_mem_flag :
    (GGPData.gl2Basis (F := F)) 2 ∈ (𝔾).flag.top := by
  rw [GGPData.gl2Basis_eq 2]
  refine Submodule.smul_mem _ _ ?_
  have hmem := (𝔾).isFlagSplitting_stdBasis.mem (Sum.inr (2 : Fin 3))
  have hwt : (𝔾).stdWt (Sum.inr (2 : Fin 3)) = 1 := by simp [GGPData.stdWt]
  rw [hwt] at hmem
  exact hmem

/-- The Borel parabolic `B` of `gl2Data` is strictly smaller than `Q = G`: `gl2Weyl ∉ B`. -/
theorem gl2_borel_ne_top :
    (𝔾).whittB (emptyFlag (𝔾).QW) (𝔾).flag ≠ ⊤ := by
  intro h
  have hw : gl2Weyl (F := F) ∈ (𝔾).whittB (emptyFlag (𝔾).QW) (𝔾).flag := by
    rw [h]; trivial
  have hstab : gl2WeylV (F := F) ∈ flagStab (𝔾).flag := by
    simpa [gl2Weyl, GGPData.snd_inr] using hw.2
  exact gl2WeylV_apply_f2_not_mem (flagStab_mapsTo hstab (Fin.last _) gl2Basis_two_mem_flag)

/-- Conjugating `gl2Flag.FV` by the Weyl element `gl2WeylV` produces a strictly different flag. -/
theorem gl2Flag_FV_conj_weyl_ne :
    (𝔾).flag.conj (gl2WeylV (F := F)) ≠ (𝔾).flag := by
  intro heq
  have htop : ((𝔾).flag.conj (gl2WeylV (F := F))).top = (𝔾).flag.top := by
    rw [heq]
  apply gl2WeylV_apply_f2_not_mem (F := F)
  rw [← htop, IsotropicFlag.conj_top]
  exact Submodule.mem_map_of_mem gl2Basis_two_mem_flag

/-- Concrete `ParIndData` on `gl2Data` for the standard Borel `B`, compact `gl2K`, and trivial
representation `1`. -/
def gl2TrivialParIndData : (gl2D (F := F)).ParIndData where
  FW := emptyFlag (gl2D (F := F)).QW
  FV := (gl2D (F := F)).flag
  K := GGPData.gl2K
  isCompact_K := (gl2D (F := F)).isCompact_latticeK _ _
  mul_eq := GGPData.gl2_iwasawa _ _
  σ := trivialRep _

/-- Concrete `ParIndData` on `gl2Data` for the opposite Borel `w B w⁻¹` with the same compact
subgroup `gl2K` and trivial representation `1`. -/
def gl2OppTrivialParIndData : (gl2D (F := F)).ParIndData where
  FW := (emptyFlag (gl2D (F := F)).QW).conj ((gl2D (F := F)).fst gl2Weyl)
  FV := (gl2D (F := F)).flag.conj ((gl2D (F := F)).snd gl2Weyl)
  K := GGPData.gl2K
  isCompact_K := (gl2D (F := F)).isCompact_latticeK _ _
  mul_eq := GGPData.gl2_iwasawa _ _
  σ := trivialRep _

/-- Concrete probes of `parInd_stages` and `parInd_conj_of_K` on `gl2Data` (`P = B < Q = G`, and
`B` vs opposite Borel `w B w⁻¹` with the same compact subgroup `gl2K`). -/
example :
    let D := gl2TrivialParIndData (F := F)
    let D' := gl2OppTrivialParIndData (F := F)
    let hW : D.FW.Refines (emptyFlag (gl2D (F := F)).QW) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hV : D.FV.Refines (emptyFlag (gl2D (F := F)).QV) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let IM := (gl2D (F := F)).leviIwasawaDecomp D hW hV
    let σM : UnitaryRep ↥IM.P :=
      D.σ.comap ((gl2D (F := F)).parabolicInLeviProj hW hV)
        ((gl2D (F := F)).continuous_parabolicInLeviProj hW hV)
    ((gl2D (F := F)).parInd D).IsEquivalent
      ((gl2D (F := F)).parInd (D.coarsen hW hV (unitaryInd IM σM))) ∧
    ((gl2D (F := F)).parInd D).IsEquivalent ((gl2D (F := F)).parInd D') :=
  ⟨(gl2D (F := F)).parInd_stages (gl2TrivialParIndData (F := F))
      (IsotropicFlag.Refines.of_len_zero _ rfl) (IsotropicFlag.Refines.of_len_zero _ rfl),
    (gl2D (F := F)).parInd_conj_of_K (gl2TrivialParIndData (F := F))
      (gl2OppTrivialParIndData (F := F)) gl2Weyl rfl rfl
      ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩⟩

/-- Concrete probe of `parInd_directSummand_of_isometry_stages` on `gl2Data` (`P = B < Q = G`). -/
example :
    let D := gl2TrivialParIndData (F := F)
    let hW : D.FW.Refines (emptyFlag (gl2D (F := F)).QW) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hV : D.FV.Refines (emptyFlag (gl2D (F := F)).QV) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let IM := (gl2D (F := F)).leviIwasawaDecomp D hW hV
    let hIM : IM.P = (gl2D (F := F)).parabolicInLevi D.FW (emptyFlag (gl2D (F := F)).QW)
        D.FV (emptyFlag (gl2D (F := F)).QV) := rfl
    let proj : ↥IM.P →* (gl2D (F := F)).LeviQuot D.FW D.FV :=
      ((gl2D (F := F)).parabolicInLeviProj hW hV).comp (subgroupEquivOfEqCME hIM).toMonoidHom
    let hprojc : Continuous proj :=
      ((gl2D (F := F)).continuous_parabolicInLeviProj hW hV).comp
        (subgroupEquivOfEqCME hIM).continuous
    let DQ := D.coarsen hW hV (unitaryInd IM (D.σ.comap proj hprojc))
    ∃ (S : ((gl2D (F := F)).parInd DQ).H →ₗᵢ[ℂ] ((gl2D (F := F)).parInd D).H),
      (∀ g v, S (((gl2D (F := F)).parInd DQ).ρ g v) = ((gl2D (F := F)).parInd D).ρ g (S v)) ∧
      ∃ (W : Submodule ℂ ((gl2D (F := F)).parInd D).H)
        (hWc : IsClosed (W : Set ((gl2D (F := F)).parInd D).H))
        (hWi : ∀ g, ∀ v ∈ W, ((gl2D (F := F)).parInd D).ρ g v ∈ W),
        ((gl2D (F := F)).parInd DQ).IsEquivalent (((gl2D (F := F)).parInd D).subrep W hWc hWi) ∧
        IsCompl W Wᗮ ∧
        (∀ g, ∀ v ∈ Wᗮ, ((gl2D (F := F)).parInd D).ρ g v ∈ Wᗮ) ∧
        ∃ L : ((gl2D (F := F)).parInd D).H →L[ℂ] ((gl2D (F := F)).parInd DQ).H,
          (∀ v, L (S v) = v) ∧
          (∀ g v,
            L (((gl2D (F := F)).parInd D).ρ g v) = ((gl2D (F := F)).parInd DQ).ρ g (L v)) := by
  intro D hW hV IM hIM proj hprojc DQ
  exact (gl2D (F := F)).parInd_directSummand_of_isometry_stages D hW hV IM hIM DQ rfl rfl
    LinearIsometry.id fun _ _ => rfl

/-- On a nondegenerate finite-dimensional quadratic space, the unipotent radical of the empty flag
is trivial. -/
private theorem flagUnip_emptyFlag_eq_bot {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : IsNondeg Q) :
    flagUnip (emptyFlag Q) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  have hspec : specP Q u = 1 := by
    ext v
    have hdiff : specP Q u v - v ∈ (emptyFlag Q).top := hu.2.2.1 v fun z hz => by
      change z ∈ (⊥ : Submodule F V) at hz
      rw [(Submodule.mem_bot F).1 hz, map_zero, LinearMap.zero_apply]
    change specP Q u v - v ∈ (⊥ : Submodule F V) at hdiff
    exact sub_eq_zero.1 ((Submodule.mem_bot F).1 hdiff)
  have hker : u ∈ (specP Q).ker := hspec
  rw [ker_specP hQ] at hker
  obtain ⟨c, rfl⟩ := hker
  obtain ⟨n, hn⟩ := hu.2.2.2
  have hmap : (((scalarGSpin Q c : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1 =
      algebraMap F (CliffordAlgebra Q) ((c : F) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [hmap, ← map_pow] at hn
  have hpow : ((c : F) - 1) ^ n = 0 :=
    (RingHom.injective (algebraMap F (CliffordAlgebra Q))) (by rw [hn, map_zero])
  have hc1 : (c : F) = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero hpow)
  have hc : c = 1 := Units.ext hc1
  rw [hc, map_one, Subgroup.mem_bot]

/-- `G` itself is a Levi subgroup of the full parabolic
`Q = G = whittB (emptyFlag _) (emptyFlag _)`. -/
theorem gl2_isLevi_top :
    (gl2D (F := F)).IsLevi (emptyFlag (gl2D (F := F)).QW) (emptyFlag (gl2D (F := F)).QV) ⊤ where
  isClosed := isClosed_univ
  le := by
    intro g _
    exact ⟨by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial,
      by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial⟩
  isComplement' := by
    have hU : (gl2D (F := F)).whittU (emptyFlag (gl2D (F := F)).QW)
        (emptyFlag (gl2D (F := F)).QV) = ⊥ := by
      rw [eq_bot_iff]
      rintro g ⟨hgW, hgV⟩
      change (gl2D (F := F)).fst g ∈ flagUnip (emptyFlag (gl2D (F := F)).QW) at hgW
      change (gl2D (F := F)).snd g ∈ flagUnip (emptyFlag (gl2D (F := F)).QV) at hgV
      rw [flagUnip_emptyFlag_eq_bot (gl2D (F := F)).nondeg, Subgroup.mem_bot] at hgW
      rw [flagUnip_emptyFlag_eq_bot (gl2D (F := F)).nondeg_QV, Subgroup.mem_bot] at hgV
      rw [Subgroup.mem_bot, ← (gl2D (F := F)).pair_fst_snd g, hgW, hgV]
      exact map_one (gl2D (F := F)).pair
    have h1 : (⊤ : Subgroup ↥(gl2D (F := F)).G).subgroupOf
        ((gl2D (F := F)).whittB (emptyFlag (gl2D (F := F)).QW)
          (emptyFlag (gl2D (F := F)).QV)) = ⊤ := by
      ext x; simp
    have h2 : ((gl2D (F := F)).whittU (emptyFlag (gl2D (F := F)).QW)
        (emptyFlag (gl2D (F := F)).QV)).subgroupOf
        ((gl2D (F := F)).whittB (emptyFlag (gl2D (F := F)).QW)
          (emptyFlag (gl2D (F := F)).QV)) = ⊥ := by
      rw [hU]; exact Subgroup.bot_subgroupOf _
    rw [h1, h2]
    exact Subgroup.isComplement'_top_bot

/-- Probe of the Levi-subgroup stages theorem `parInd_stages_of_isLevi` on `gl2Data`
(`P = B < Q = G`, `L_Q = G`). -/
example :
    let D := gl2TrivialParIndData (F := F)
    let hW : D.FW.Refines (emptyFlag (gl2D (F := F)).QW) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hV : D.FV.Refines (emptyFlag (gl2D (F := F)).QV) :=
      IsotropicFlag.Refines.of_len_zero _ rfl
    let hL := gl2_isLevi_top (F := F)
    let IL : IwasawaDecomp ↥(⊤ : Subgroup ↥(gl2D (F := F)).G) :=
      { P := D.P.subgroupOf ⊤
        K := D.K.subgroupOf ⊤
        isClosed_P := ((gl2D (F := F)).isClosed_whittB D.FW D.FV).preimage continuous_subtypeVal
        isCompact_K := isClosed_univ.isClosedEmbedding_subtypeVal.isCompact_preimage D.isCompact_K
        mul_eq := fun g => let ⟨p, hp, k, hk, h⟩ := D.mul_eq g.val
          ⟨⟨p, trivial⟩, hp, ⟨k, trivial⟩, hk, Subtype.ext h⟩ }
    let : LocallyCompactSpace ↥(⊤ : Subgroup ↥(gl2D (F := F)).G) :=
      hL.isClosed.locallyCompactSpace
    let : SecondCountableTopology ↥(⊤ : Subgroup ↥(gl2D (F := F)).G) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : (MeasureTheory.Measure.haar :
        MeasureTheory.Measure ↥(⊤ : Subgroup ↥(gl2D (F := F)).G)).IsMulRightInvariant :=
      MeasureTheory.Measure.isMulRightInvariant_of_modularCharacter_eq_one
        (MeasureTheory.Measure.haar :
          MeasureTheory.Measure ↥(⊤ : Subgroup ↥(gl2D (F := F)).G)) fun m => by
        rw [← hL.leviQuotContinuousMulEquiv.modularCharacter_apply m]
        exact (gl2D (F := F)).modularCharacter_leviQuot_eq_one _ _ _
    let incP : ↥IL.P →* (gl2D (F := F)).LeviQuot D.FW D.FV :=
      (QuotientGroup.mk' (((gl2D (F := F)).whittU D.FW D.FV).subgroupOf D.P)).comp
        { toFun := fun x => ⟨x.val.val, x.property⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    let hincPc : Continuous incP :=
      continuous_quotient_mk'.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    ((gl2D (F := F)).parInd D).IsEquivalent
      ((gl2D (F := F)).parInd (D.coarsen hW hV
        ((unitaryInd IL (D.σ.comap incP hincPc)).comapCME
          hL.leviQuotContinuousMulEquiv.symm))) :=
  (gl2D (F := F)).parInd_stages_of_isLevi (gl2TrivialParIndData (F := F))
    (IsotropicFlag.Refines.of_len_zero _ rfl) (IsotropicFlag.Refines.of_len_zero _ rfl)
    gl2_isLevi_top _ rfl

end ConcreteGL2

section AllLocalFields

/-! ## All three local fields (`[LocalField F]`, including archimedean `ℝ`, `ℂ`) -/

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- Unimodularity of `LeviQuot`, `parInd_stages`, and `parInd_conj` hold over archimedean local
fields (`¬ IsUltrametricDist F`, i.e., `ℝ` and `ℂ`) as well as non-archimedean local fields. -/
example (_hArch : ¬ IsUltrametricDist F) (d : GGPData F) (D : d.ParIndData)
    {QW : IsotropicFlag d.QW} {QV : IsotropicFlag d.QV}
    (hW : D.FW.Refines QW) (hV : D.FV.Refines QV) (g : ↥d.G) :
    (∀ m : d.LeviQuot QW QV, MeasureTheory.Measure.modularCharacter m = 1) ∧
    (d.parInd D).IsEquivalent (d.parInd (D.conj g)) ∧
    let IM := d.leviIwasawaDecomp D hW hV
    let σM : UnitaryRep ↥IM.P :=
      D.σ.comap (d.parabolicInLeviProj hW hV) (d.continuous_parabolicInLeviProj hW hV)
    (d.parInd D).IsEquivalent (d.parInd (D.coarsen hW hV (unitaryInd IM σM))) :=
  ⟨d.modularCharacter_leviQuot_eq_one QW QV, d.parInd_conj D g, d.parInd_stages D hW hV⟩

end AllLocalFields

end GSpinGGP.Sanity
