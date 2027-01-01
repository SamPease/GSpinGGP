/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.Foundations.WeilUnfolding
import GSpinGGP.GGP.MirabolicTopology

/-!
# The stabilizer `H_{Q̄}` modulo the scalars

Notation of `GSpinGGP.GGP.MirabolicTopology`: `D = d.auxStab` is the group `H_{Q̄}` of
Thesis (9.3.14).  The scalars `F^× ⊆ GSpin(Ṽ)` lie in `D`; write `D̄ = D / F^×`.

* `GGPData.auxBarProj : D̄ → GL_r`, an open quotient map (`GGPData.isOpenQuotientMap_auxBarProj`),
  and the modular character `|det|^{m + r}` of `D̄` (`GGPData.modularCharacter_auxBar`).
* `GGPData.auxBarMirabolic : D̄ → P_{Z'}`, of which `auxBarProj` is the corner.
* `GGPData.auxBarH`, the preimage of the unitriangular group `N_r`, is `H̃ / A_{G̃,H̃}`
  (`GGPData.exists_auxBarH_equiv`); it is closed and the modular character is `1` on it.
* `GGPData.isWeilMeasure_auxBar`: the invariant measure on `(H̃/A)\D̄` for a right Haar measure of
  `D̄` is, up to a positive constant, the invariant measure of `N_r\GL_r`;
  `GGPData.exists_isWeilMeasure_auxBar`: it exists and is σ-finite.

Everything is stated for every local field, so for the non-archimedean, real and complex cases
alike, including `r = 0` and `W̃ = 0`.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap Topology MeasureTheory MeasureTheory.Measure TauCeti

namespace GSpinGGP

namespace GGPData

section Algebra

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-- The scalars `K^×` as a subgroup of `H_{Q̄}`.  Unified: any field with `2` invertible. -/
def auxCent : Subgroup ↥d.auxStab := (scalarGSpin d.QV).range.subgroupOf d.auxStab

theorem auxCent_le_center : d.auxCent ≤ Subgroup.center ↥d.auxStab := by
  rintro z ⟨c, hc⟩
  refine Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_
  change (y : GSpin d.QV) * z = z * y
  rw [show (z : GSpin d.QV) = scalarGSpin d.QV c from hc.symm]
  exact Subgroup.mem_center_iff.1 (scalarGSpin_mem_center d.QV c) y

instance normal_auxCent : d.auxCent.Normal := Subgroup.normal_of_le_center d.auxCent_le_center

/-- A scalar `c` has component `(1, c)`. -/
theorem auxProj_of_mem_auxCent {z : ↥d.auxStab} (hz : z ∈ d.auxCent) :
    ∃ c, (z : GSpin d.QV) = scalarGSpin d.QV c ∧ d.auxProj z = (1, scalarGSpin d.QW c) := by
  obtain ⟨c, hc⟩ := hz
  have hc' : (z : GSpin d.QV) = scalarGSpin d.QV c := hc.symm
  have : z = ⟨d.incl (scalarGSpin d.QW c), d.incl_mem_auxStab _⟩ :=
    Subtype.ext (hc'.trans (d.incl_scalarGSpin c).symm)
  exact ⟨c, hc', this ▸ d.auxProj_incl _⟩

/-- The component in the mirabolic subgroup `P_{Z'}` of `GL(Z')` is trivial on the scalars. -/
theorem auxProj_fst_of_mem_auxCent {z : ↥d.auxStab} (hz : z ∈ d.auxCent) :
    (⟨(d.auxProj z).1, d.auxProj_fst_mem z⟩ : ↥(glMirabolic d.r K)) = 1 := by
  obtain ⟨c, -, h⟩ := d.auxProj_of_mem_auxCent hz
  exact Subtype.ext (congrArg (fun x => x.1) h :)

theorem auxLeviProj_fst_of_mem_auxCent {z : ↥d.auxStab} (hz : z ∈ d.auxCent) :
    (d.auxLeviProj z).1 = 1 := by
  rw [auxLeviProj_fst, d.auxProj_fst_of_mem_auxCent hz, map_one]

/-- The group `H_{Q̄} / K^×`. -/
abbrev auxBar : Type _ := ↥d.auxStab ⧸ d.auxCent

/-- **The projection `H_{Q̄} / K^× → P_{Z'}`** onto the mirabolic subgroup of `GL(Z')`.
Unified: any field with `2` invertible. -/
def auxBarMirabolic : d.auxBar →* ↥(glMirabolic d.r K) :=
  QuotientGroup.lift d.auxCent
    (((MonoidHom.fst _ _).comp d.auxProj).codRestrict _ d.auxProj_fst_mem) fun _ hz =>
      d.auxProj_fst_of_mem_auxCent hz

/-- `auxBarMirabolic` at a chosen representative. -/
theorem auxProj_out_fst (q : d.auxBar) :
    (d.auxProj (Quotient.out q)).1 = (d.auxBarMirabolic q : GL (Fin (d.r + 1)) K) := by
  conv_rhs => rw [← Quotient.out_eq q]
  rfl

/-- **The projection `H_{Q̄} / K^× → GL(Z' ∩ Ṽ)`.**  Unified: any field with `2` invertible. -/
def auxBarProj : ↥d.auxStab ⧸ d.auxCent →* GL (Fin d.r) K :=
  QuotientGroup.lift d.auxCent ((MonoidHom.fst _ _).comp d.auxLeviProj) fun _ hz =>
    d.auxLeviProj_fst_of_mem_auxCent hz

theorem auxBarProj_mk (y : ↥d.auxStab) : d.auxBarProj (QuotientGroup.mk y) =
    glMirabolicCorner d.r K ⟨(d.auxProj y).1, d.auxProj_fst_mem y⟩ := rfl

/-- `auxBarProj` is the block of the first `r` rows and columns of `auxBarMirabolic`. -/
theorem auxBarProj_eq_comp : d.auxBarProj = (glMirabolicCorner d.r K).comp d.auxBarMirabolic :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun _ => rfl)

/-- **`H̃ / A_{G̃,H̃}` in `H_{Q̄} / K^×`** (`exists_auxBarH_equiv`): the preimage of the upper
unitriangular group.  Unified: any field with `2` invertible. -/
abbrev auxBarH : Subgroup (↥d.auxStab ⧸ d.auxCent) :=
  (upperUnitriangularGroup (Fin d.r) K).comap d.auxBarProj

theorem mk_mem_auxBarH_iff {y : ↥d.auxStab} :
    (QuotientGroup.mk y : ↥d.auxStab ⧸ d.auxCent) ∈ d.auxBarH ↔ y ∈ d.auxH := by
  rw [auxH_eq]; rfl

/-- `auxToG y ∈ A_{G̃,H̃}` iff `y` is a scalar. -/
theorem auxToG_mem_AGH_iff {y : ↥d.auxStab} : d.auxToG y ∈ d.AGH ↔ y ∈ d.auxCent := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h := congrArg d.snd hc
    rw [snd_auxToG] at h
    exact (d.incl_scalarGSpin c).symm.trans h
  · intro hy
    obtain ⟨c, h1, h2⟩ := d.auxProj_of_mem_auxCent hy
    refine ⟨c, ?_⟩
    rw [auxToG_apply, h1, h2, ← incl_scalarGSpin]
    rfl

end Algebra

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

instance isClosed_auxCent : IsClosed (d.auxCent : Set ↥d.auxStab) :=
  (isClosed_range_scalarGSpin d.QV).preimage continuous_subtypeVal

instance locallyCompactSpace_auxBar : LocallyCompactSpace (↥d.auxStab ⧸ d.auxCent) :=
  inferInstance

/-- The Borel σ-algebra on `H_{Q̄} / F^×` (high priority, to beat Mathlib's pushforward σ-algebra
`QuotientGroup.measurableSpace`, as for `HmodAGH`). -/
instance (priority := 1100) measurableSpace_auxBar : MeasurableSpace d.auxBar := borel _

instance borelSpace_auxBar : BorelSpace d.auxBar := ⟨rfl⟩

/-- **`H_{Q̄} / F^× → GL_r` is an open quotient map.**  Unified: every local field. -/
theorem isOpenQuotientMap_auxBarProj : IsOpenQuotientMap d.auxBarProj := by
  have h : IsOpenQuotientMap (d.auxBarProj ∘ (QuotientGroup.mk : ↥d.auxStab → _)) :=
    (show IsOpenQuotientMap (Prod.fst : GL (Fin d.r) F × GSpin d.QW → _) from
      isOpenQuotientMap_fst).comp d.isOpenQuotientMap_auxLeviProj
  exact QuotientGroup.isOpenQuotientMap_mk.of_comp_iff.1 h

/-- `H̃ / A_{G̃,H̃}` is closed in `H_{Q̄} / F^×`.  Unified: every local field. -/
theorem isClosed_auxBarH : IsClosed (d.auxBarH : Set d.auxBar) :=
  (isClosed_upperUnitriangularGroup _ _).preimage d.isOpenQuotientMap_auxBarProj.continuous

/-- **The modular character of `H_{Q̄} / F^×`** is `|det|^{m + r}` of the component in `GL_r`; same
convention as `modularCharacter_auxStab`.  Unified: every local field. -/
theorem modularCharacter_auxBar (y : ↥d.auxStab ⧸ d.auxCent) :
    (modularCharacter y : ℝ) =
      absF (d.auxBarProj y : Matrix (Fin d.r) (Fin d.r) F).det ^ (d.m + d.r) := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  have hSES : TopologicalGroup.IsSES d.auxCent.subtype (QuotientGroup.mk' d.auxCent) :=
    .ofIsOpenQuotientMap QuotientGroup.isOpenQuotientMap_mk _ d.isClosed_auxCent
      fun b => QuotientGroup.eq_one_iff b
  have h := hSES.modularCharacter_eq_of_commute (b := y) fun a =>
    (Subgroup.mem_center_iff.1 (d.auxCent_le_center a.2) y).symm
  rw [QuotientGroup.mk'_apply] at h
  rw [← h, modularCharacter_auxStab]
  rfl

/-- **The modular character of `H_{Q̄} / F^×` is `1` on `H̃ / A_{G̃,H̃}`.**
Unified: every local field. -/
theorem modularCharacter_auxBarH (s : ↥d.auxBarH) : modularCharacter (s : d.auxBar) = 1 := by
  apply NNReal.coe_injective
  rw [modularCharacter_auxBar, (UpperUnitriangularGroup.mem_iff.1 s.2).det_eq_one, absF_one,
    one_pow, NNReal.coe_one]

/-- **The invariant measure on `(H̃/A)\(H_{Q̄}/F^×)` is that of `N_r\GL_r`** up to a positive
constant, for the right Haar measure `δ · μD` of `H_{Q̄}/F^×`.  Unified: every local field. -/
theorem isWeilMeasure_auxBar
    [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)]
    (μD : Measure (↥d.auxStab ⧸ d.auxCent)) [μD.IsHaarMeasure]
    (μS : Measure ↥d.auxBarH) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
    [μU.IsMulRightInvariant]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype Measure.haar μU m)
    (ē : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ≃ₜ CosetSpace d.auxBarH.subtype)
    (hē : ∀ y, ē (CosetSpace.mk _ (d.auxBarProj y)) = CosetSpace.mk _ y) :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ IsWeilMeasure d.auxBarH.subtype
      (μD.withDensity fun y => (modularCharacter y : ENNReal)) μS (c • m.map ē) := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : (Measure.haar : Measure (GL (Fin d.r) F)).IsMulRightInvariant :=
    isMulRightInvariant_haar_GL
  have hψ := d.isOpenQuotientMap_auxBarProj
  have hSES : TopologicalGroup.IsSES d.auxBarProj.ker.subtype d.auxBarProj :=
    .ofIsOpenQuotientMap hψ _ (isClosed_singleton.preimage hψ.continuous) fun _ => Iff.rfl
  have he : ⇑ē =
      (CosetSpace.quotHomeomorphOfSES hSES (upperUnitriangularGroup (Fin d.r) F)).symm := by
    funext q
    induction q using CosetSpace.ind with
    | h g =>
      obtain ⟨y, rfl⟩ := hψ.surjective g
      rw [hē]
      exact ((Homeomorph.symm_apply_eq _).2 rfl).symm
  rw [he]
  exact isWeilMeasure_comap_of_isSES hSES (isClosed_upperUnitriangularGroup _ _) _ μU m hm μD μS

/-- **The invariant measure of `(H̃/A)\(H_{Q̄}/F^×)` exists**, as a multiple of the image of the one
of `N_r\GL_r` under the homeomorphism `ē` inverse to `auxBarProj`.  Unified: every local field. -/
theorem exists_isWeilMeasure_auxBar
    [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)]
    (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype Measure.haar μU m) :
    ∀ (μS : Measure ↥d.auxBarH) [μS.IsHaarMeasure] [μS.IsMulRightInvariant],
      ∃ (ē : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ≃ₜ
          CosetSpace d.auxBarH.subtype) (c : ENNReal),
        (∀ y, ē (CosetSpace.mk _ (d.auxBarProj y)) = CosetSpace.mk _ y) ∧ c ≠ 0 ∧ c ≠ ⊤ ∧
        SigmaFinite (c • m.map ē) ∧ IsWeilMeasure d.auxBarH.subtype
          ((Measure.haar : Measure (↥d.auxStab ⧸ d.auxCent)).withDensity fun y =>
            (modularCharacter y : ENNReal)) μS (c • m.map ē) := by
  intro μS _ _
  have := isMulRightInvariant_unitriangular μU
  have hψ := d.isOpenQuotientMap_auxBarProj
  have hSES : TopologicalGroup.IsSES d.auxBarProj.ker.subtype d.auxBarProj :=
    .ofIsOpenQuotientMap hψ _ (isClosed_singleton.preimage hψ.continuous) fun _ => Iff.rfl
  let ē := (CosetSpace.quotHomeomorphOfSES hSES (upperUnitriangularGroup (Fin d.r) F)).symm
  have hē : ∀ y, ē (CosetSpace.mk _ (d.auxBarProj y)) = CosetSpace.mk _ y := fun y =>
    (Homeomorph.symm_apply_eq _).2 rfl
  obtain ⟨c, hc0, hc, hw⟩ := d.isWeilMeasure_auxBar Measure.haar μS μU hm ē hē
  have hw' := hw
  rw [← Measure.inv_eq_withDensity_modularCharacter_of_regular] at hw'
  exact ⟨ē, c, hē, hc0, hc, hw'.sigmaFinite d.isClosed_auxBarH.isClosedEmbedding_subtypeVal, hw⟩

/-- **The subgroup `auxBarH` of `H_{Q̄}/F^×` is `H̃(F)/A_{G̃,H̃}(F)`**, through
`y ↦ (auxProj(y)₂, y)`.  Unified: every local field; for `F` non-archimedean the target is
`d.HmodAGH`. -/
theorem exists_auxBarH_equiv : ∃ e : ↥d.auxBarH ≃ₜ* (↥d.H ⧸ d.AGH.subgroupOf d.H),
    ∀ (y : ↥d.auxStab) (hy : QuotientGroup.mk y ∈ d.auxBarH) (h : ↥d.H),
      (h : ↥d.G) = d.pair ((d.auxProj y).2, (y : GSpin d.QV)) →
        e ⟨QuotientGroup.mk y, hy⟩ = QuotientGroup.mk h := by
  -- `f : S → auxBarH` and `k : S → H̃`, `S = auxH` as the preimage of `auxBarH`
  let S := d.auxBarH.comap (QuotientGroup.mk' d.auxCent)
  let k : ↥S →* ↥d.H := (d.auxToG.comp S.subtype).codRestrict _
    fun y => d.auxToG_mem_H_iff.2 (d.mk_mem_auxBarH_iff.1 y.2)
  have hS : IsClosed (S : Set ↥d.auxStab) := d.isClosed_auxBarH.preimage QuotientGroup.continuous_mk
  have hk : IsOpenQuotientMap k := by
    have hemb : IsClosedEmbedding (Subtype.val ∘ k : ↥S → ↥d.G) :=
      d.isClosedEmbedding_auxToG.comp hS.isClosedEmbedding_subtypeVal
    refine (IsInducing.subtypeVal.of_comp_iff.1 hemb.isInducing).isOpenQuotientMap_of_surjective
      fun h => ?_
    obtain ⟨y, hy, hyh⟩ := d.map_auxToG_auxH.ge h.2
    exact ⟨⟨y, d.mk_mem_auxBarH_iff.2 hy⟩, Subtype.ext hyh⟩
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_of_isOpenQuotientMap
    (g := (QuotientGroup.mk' (d.AGH.subgroupOf d.H)).comp k)
    ((QuotientGroup.isOpenQuotientMap_mk (N := d.auxCent)).subgroupComap
      (ψ := QuotientGroup.mk' d.auxCent) d.auxBarH)
    (QuotientGroup.isOpenQuotientMap_mk.comp hk) fun y => by
      rw [← Subtype.val_inj]
      exact (QuotientGroup.eq_one_iff _).trans (d.auxToG_mem_AGH_iff.symm.trans
        (QuotientGroup.eq_one_iff (N := d.AGH.subgroupOf d.H) (k y)).symm)
  exact ⟨e, fun y hy h hh => by rw [show h = k ⟨y, hy⟩ from Subtype.ext hh]; exact he ⟨y, hy⟩⟩

/-- The inverse of the isomorphism of `exists_auxBarH_equiv`, on representatives: `e⁻¹(q)` is the
class of the `y₀ ∈ H_{Q̄}` which `auxToG` maps to the representative of `q`.
Unified: every local field. -/
theorem exists_symm_eq_mk {e : ↥d.auxBarH ≃ₜ* (↥d.H ⧸ d.AGH.subgroupOf d.H)}
    (he : ∀ (y : ↥d.auxStab) (hy : QuotientGroup.mk y ∈ d.auxBarH) (h : ↥d.H),
      (h : ↥d.G) = d.pair ((d.auxProj y).2, (y : GSpin d.QV)) →
        e ⟨QuotientGroup.mk y, hy⟩ = QuotientGroup.mk h) (q : ↥d.H ⧸ d.AGH.subgroupOf d.H) :
    ∃ y₀ ∈ d.auxH, d.auxToG y₀ = (Quotient.out q : ↥d.H) ∧
      (e.symm q : ↥d.auxStab ⧸ d.auxCent) = QuotientGroup.mk y₀ := by
  obtain ⟨y₀, hy₀, hh⟩ : ((Quotient.out q : ↥d.H) : ↥d.G) ∈ d.auxH.map d.auxToG :=
    d.map_auxToG_auxH.symm ▸ (Quotient.out q : ↥d.H).property
  have hm : (QuotientGroup.mk y₀ : ↥d.auxStab ⧸ d.auxCent) ∈ d.auxBarH := d.mk_mem_auxBarH_iff.2 hy₀
  refine ⟨y₀, hy₀, hh, congrArg Subtype.val (?_ : e.symm q = ⟨QuotientGroup.mk y₀, hm⟩)⟩
  rw [ContinuousMulEquiv.symm_apply_eq, he y₀ hm (Quotient.out q) hh.symm]
  exact (Quotient.out_eq q).symm

end LocalField

end GGPData

end GSpinGGP
