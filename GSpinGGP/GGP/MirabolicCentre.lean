/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilUnfolding
import GSpinGGP.GGP.MirabolicTopology

/-!
# The stabilizer `H_{Q̄}` modulo the scalars

Notation of `GSpinGGP.GGP.MirabolicTopology`: `D = d.auxStab` is the group `H_{Q̄}` of
Thesis (9.3.14).  The scalars `F^× ⊆ GSpin(Ṽ)` lie in `D`; write `D̄ = D / F^×`.

* `GGPData.auxBarProj : D̄ → GL_r`, an open quotient map (`GGPData.isOpenQuotientMap_auxBarProj`),
  and the modular character `|det|^{m + r}` of `D̄` (`GGPData.modularCharacter_auxBar`).
* `GGPData.auxBarH`, the preimage of the unitriangular group `N_r`, is `H̃ / A_{G̃,H̃}`
  (`GGPData.exists_auxBarH_equiv`).
* `GGPData.isWeilMeasure_auxBar`: the invariant measure on `(H̃/A)\D̄` for a right Haar measure of
  `D̄` is, up to a positive constant, the invariant measure of `N_r\GL_r`.

Everything is stated for every local field, so for the non-archimedean, real and complex cases
alike, including `r = 0` and `W̃ = 0`.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap Topology MeasureTheory MeasureTheory.Measure TauCeti

namespace GSpinGGP

/-- Two open quotient homomorphisms with the same kernel have isomorphic targets.
(Stated for arbitrary topological groups.) -/
theorem exists_continuousMulEquiv_of_isOpenQuotientMap {A B C : Type*} [Group A] [Group B]
    [Group C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] {f : A →* B}
    {g : A →* C} (hf : IsOpenQuotientMap f) (hg : IsOpenQuotientMap g)
    (h : ∀ a, f a = 1 ↔ g a = 1) : ∃ e : B ≃ₜ* C, ∀ a, e (f a) = g a := by
  have hker : f.ker = g.ker := Subgroup.ext h
  let e : B ≃* C := (QuotientGroup.quotientKerEquivOfSurjective f hf.surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg.surjective))
  have he : ∀ a, e (f a) = g a := fun a => by
    have : (QuotientGroup.quotientKerEquivOfSurjective f hf.surjective).symm (f a) =
        QuotientGroup.mk a := (MulEquiv.symm_apply_eq _).2 rfl
    simp only [e, MulEquiv.trans_apply, this]
    rfl
  have he' : ∀ a, e.symm (g a) = f a := fun a => (MulEquiv.symm_apply_eq _).2 (he a).symm
  exact ⟨{ e with
    continuous_toFun := hf.continuous_comp_iff.1 (hg.continuous.congr fun a => (he a).symm)
    continuous_invFun := hg.continuous_comp_iff.1 (hf.continuous.congr fun a => (he' a).symm) },
    he⟩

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

theorem auxLeviProj_fst_of_mem_auxCent {z : ↥d.auxStab} (hz : z ∈ d.auxCent) :
    (d.auxLeviProj z).1 = 1 := by
  obtain ⟨c, -, h⟩ := d.auxProj_of_mem_auxCent hz
  have : (⟨(d.auxProj z).1, d.auxProj_fst_mem z⟩ : ↥(glMirabolic d.r K)) = 1 :=
    Subtype.ext (congrArg (fun x => x.1) h :)
  rw [auxLeviProj_fst, this, map_one]

/-- **The projection `H_{Q̄} / K^× → GL(Z' ∩ Ṽ)`.**  Unified: any field with `2` invertible. -/
def auxBarProj : ↥d.auxStab ⧸ d.auxCent →* GL (Fin d.r) K :=
  QuotientGroup.lift d.auxCent ((MonoidHom.fst _ _).comp d.auxLeviProj) fun _ hz =>
    d.auxLeviProj_fst_of_mem_auxCent hz

theorem auxBarProj_mk (y : ↥d.auxStab) : d.auxBarProj (QuotientGroup.mk y) =
    glMirabolicCorner d.r K ⟨(d.auxProj y).1, d.auxProj_fst_mem y⟩ := rfl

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

instance normal_AGH_subgroupOf_H : (d.AGH.subgroupOf d.H).Normal := by
  have h : d.AGH ≤ Subgroup.center ↥d.G := d.center_inf_H_eq_AGH ▸ inf_le_left
  exact Subgroup.normal_of_le_center fun a ha => Subgroup.mem_center_iff.2 fun g =>
    Subtype.ext (Subgroup.mem_center_iff.1 (h ha) g)

end Algebra

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

instance isClosed_auxCent : IsClosed (d.auxCent : Set ↥d.auxStab) :=
  (isClosed_range_scalarGSpin d.QV).preimage continuous_subtypeVal

instance locallyCompactSpace_auxBar : LocallyCompactSpace (↥d.auxStab ⧸ d.auxCent) :=
  inferInstance

/-- **`H_{Q̄} / F^× → GL_r` is an open quotient map.**  Unified: every local field. -/
theorem isOpenQuotientMap_auxBarProj : IsOpenQuotientMap d.auxBarProj := by
  have h : IsOpenQuotientMap (d.auxBarProj ∘ (QuotientGroup.mk : ↥d.auxStab → _)) :=
    (show IsOpenQuotientMap (Prod.fst : GL (Fin d.r) F × GSpin d.QW → _) from
      isOpenQuotientMap_fst).comp d.isOpenQuotientMap_auxLeviProj
  exact QuotientGroup.isOpenQuotientMap_mk.of_comp_iff.1 h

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

/-- **The invariant measure on `(H̃/A)\(H_{Q̄}/F^×)` is that of `N_r\GL_r`** up to a positive
constant, for the right Haar measure `δ · μD` of `H_{Q̄}/F^×`.  Unified: every local field. -/
theorem isWeilMeasure_auxBar
    [MeasurableSpace (↥d.auxStab ⧸ d.auxCent)] [BorelSpace (↥d.auxStab ⧸ d.auxCent)]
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

/-- **The subgroup `auxBarH` of `H_{Q̄}/F^×` is `H̃(F)/A_{G̃,H̃}(F)`**, through
`y ↦ (auxProj(y)₂, y)`.  Unified: every local field; for `F` non-archimedean the target is
`d.HmodAGH`. -/
theorem exists_auxBarH_equiv : ∃ e : ↥d.auxBarH ≃ₜ* (↥d.H ⧸ d.AGH.subgroupOf d.H),
    ∀ (y : ↥d.auxStab) (hy : QuotientGroup.mk y ∈ d.auxBarH) (h : ↥d.H),
      (h : ↥d.G) = d.pair ((d.auxProj y).2, (y : GSpin d.QV)) →
        e ⟨QuotientGroup.mk y, hy⟩ = QuotientGroup.mk h := by
  -- `f : H̃ ⊆ D → auxBarH` and `k : H̃ ⊆ D → H̃`
  let f : ↥d.auxH →* ↥d.auxBarH := ((QuotientGroup.mk' d.auxCent).comp d.auxH.subtype).codRestrict _
    fun y => d.mk_mem_auxBarH_iff.2 y.2
  let k : ↥d.auxH →* ↥d.H := (d.auxToG.comp d.auxH.subtype).codRestrict _
    fun y => d.auxToG_mem_H_iff.2 y.2
  have hpre : d.auxH = d.auxBarH.comap (QuotientGroup.mk' d.auxCent) :=
    Subgroup.ext fun _ => d.mk_mem_auxBarH_iff.symm
  have hf : IsOpenQuotientMap f := by
    refine ⟨?_, (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨⟨y, d.mk_mem_auxBarH_iff.1 hx⟩, rfl⟩
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨_, QuotientGroup.isOpenMap_coe V hV, ?_⟩
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, d.mk_mem_auxBarH_iff.1 hx⟩, hy, rfl⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, congrArg Subtype.val h⟩
  have hk : IsOpenQuotientMap k := by
    have hemb : IsClosedEmbedding (Subtype.val ∘ k : ↥d.auxH → ↥d.G) :=
      d.isClosedEmbedding_auxToG.comp (((isClosed_upperUnitriangularGroup _ _).preimage
        (_root_.continuous_fst.comp d.continuous_auxProj)).isClosedEmbedding_subtypeVal)
    have hsurj : Function.Surjective k := fun h => by
      obtain ⟨y, hy, hyh⟩ := d.map_auxToG_auxH.ge h.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyh⟩
    exact (IsInducing.subtypeVal.of_comp_iff.1 hemb.isInducing).isOpenQuotientMap_of_surjective
      hsurj
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_of_isOpenQuotientMap (f := f)
    (g := (QuotientGroup.mk' (d.AGH.subgroupOf d.H)).comp k) hf
    (QuotientGroup.isOpenQuotientMap_mk.comp hk) fun y => by
      rw [← Subtype.val_inj]
      exact (QuotientGroup.eq_one_iff _).trans
        (d.auxToG_mem_AGH_iff.symm.trans
          (QuotientGroup.eq_one_iff (N := d.AGH.subgroupOf d.H) (k y)).symm)
  refine ⟨e, fun y hy h hh => ?_⟩
  rw [show h = k ⟨y, d.mk_mem_auxBarH_iff.1 hy⟩ from Subtype.ext hh]
  exact he ⟨y, d.mk_mem_auxBarH_iff.1 hy⟩

end LocalField

end GGPData

end GSpinGGP
