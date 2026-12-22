/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GGPIsomAut
import GSpinGGP.TraceFormula.DiagNbhdH
import GSpinGGP.TraceFormula.TxConjMeasure
import GSpinGGP.TraceFormula.TxEllRegular
import GSpinGGP.TraceFormula.GxThetaRead

/-!
# The finite group `D_x = Z̃_G(diag x)/G_x`, coset representatives `dxReps`, and transport by `c_w`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate.  In the `A_G(F)`-equivariant
semisimple descent of Thesis Prop. 12.3.1 (cf. Beuzart-Plessis, Astérisque 418, Prop. 11.6.1,
pp. 250–252, where `Z_G(x) = G_x` because the centre is compact), the normalizer of `diag x`
modulo `A_G(F)` is `Z̃_G(diag x) = centralizerModAG (diag x)`, and every `w ∈ Z̃_G(diag x)` acts on
`diag x` by a sign pair `(ε₁, ε₂) ∈ {±1}²` (`exists_sign_of_mem_centralizerModAG_diag`).

This file provides:
* `dxQuot x`: the finite quotient group `D_x = Z̃_G(diag x)/G_x` (`Finite`, order `≤ 4`), with
  the sign homomorphism `dxSignHom x : Z̃_G(diag x) →* Fˣ × Fˣ` descending to an injective
  homomorphism `dxQuotSignHom x : D_x →* Fˣ × Fˣ`.
* `dxReps x : Finset ↥d.G`: a finite set of coset representatives of `D_x = Z̃_G(diag x)/G_x` in
  `Z̃_G(diag x)` (`card_dxReps_eq`, `card_dxReps_le_four`, `exists_unique_mem_dxReps`).
* `pmQuotToDxQuot x : C_x →* D_x`: the injective homomorphism embedding `C_x = pmQuot x` into
  `D_x` as the classes with diagonal sign `ε₁ = ε₂` (equivalently, those meeting `H(F)`).
* `fixConj hx w : ↥d'.G ≃ₜ* ↥d'.G`: conjugation by `w ∈ Z̃_G(diag x)` restricted to
  `d' = d.restrictFix x hx` (via `d'.isomAut`, in general an outer automorphism), preserving
  `ScuspTestFn d' χ'` and intertwining `thetaF d'` (`thetaF_comp_fixConj`).
* `txConjV x v hv : ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x)` and `txConjVQuot`: conjugation by
  `v ∈ GSpin(V)(F)` with `v incl(x) v⁻¹ = c incl(x)` on `T_x(F)` and `T_x(F)/F^×` (covering the
  `V`-component `d.snd w` of `w ∈ Z̃_G(diag x)`, which need not lie in `incl(GSpin(W)(F))`),
  preserving `txQuotMeasure x` (`map_txConjVQuot_txQuotMeasure`), `TxScuspTestFn`, `txEllRegSet`,
  and intertwining `txThetaEll` (`txThetaEll_comp_txConj`, `txThetaEll_comp_txConjV`).
* `centProd_conj_of_mem_centralizerModAG`: conjugation by `w ∈ Z̃_G(diag x)` acts factorwise on
  `centProd (g', (t₁, t₂))` via `(fixConj w, txConj w₁, txConjV w₂)` and preserves `IsReadPoint`.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-! ## 1. `D_x = Z̃_G(diag x)/G_x`, signs, `dxReps`, and `C_x ↪ D_x` -/

section DxGroup

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- **The finite group `D_x = Z̃_G(diag x) / G_x`** (Thesis Prop. 12.3.1 in the
`A_G(F)`-equivariant setting; cf. Beuzart-Plessis, Astérisque 418, §3.2, p. 63,
`Z_G(x)(F)/G_x(F)`). -/
abbrev dxQuot : Type :=
  ↥(d.centralizerModAG (d.diag x)) ⧸
    (Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x))

private theorem scalarPair_one_one : d.scalarPair 1 1 = 1 :=
  d.G_ext (by simp [scalarPair, fst_pair]) (by simp [scalarPair, snd_pair])

/-- Uniqueness of the scalar pair in `w · diag x · w⁻¹ = scalarPair ε₁ ε₂ · diag x`. -/
private theorem eq_of_conj_diag_eq_scalarPair {w : ↥d.G} {a₁ a₂ b₁ b₂ : Fˣ}
    (ha : w * d.diag x * w⁻¹ = d.scalarPair a₁ a₂ * d.diag x)
    (hb : w * d.diag x * w⁻¹ = d.scalarPair b₁ b₂ * d.diag x) :
    (a₁, a₂) = (b₁, b₂) := by
  have hsc : d.scalarPair a₁ a₂ = d.scalarPair b₁ b₂ := mul_right_cancel (ha.symm.trans hb)
  obtain ⟨h1, h2⟩ := scalarPair_injective hsc
  exact Prod.ext h1 h2

/-- **The sign pair `(ε₁, ε₂) ∈ {±1}²` of `w ∈ Z̃_G(diag x)`**, uniquely determined by
`w · diag x · w⁻¹ = scalarPair ε₁ ε₂ · diag x` (`exists_sign_of_mem_centralizerModAG_diag`,
`scalarPair_injective`). -/
def dxSignHom : ↥(d.centralizerModAG (d.diag x)) →* Fˣ × Fˣ where
  toFun w :=
    let h := d.exists_sign_of_mem_centralizerModAG_diag w.property
    (h.choose, h.choose_spec.choose)
  map_one' := by
    let h := d.exists_sign_of_mem_centralizerModAG_diag
      (1 : ↥(d.centralizerModAG (d.diag x))).property
    have hspec : (1 : ↥d.G) * d.diag x * (1 : ↥d.G)⁻¹ =
        d.scalarPair h.choose h.choose_spec.choose * d.diag x := h.choose_spec.choose_spec.2.2
    have h1 : (1 : ↥d.G) * d.diag x * (1 : ↥d.G)⁻¹ = d.scalarPair 1 1 * d.diag x := by
      rw [d.scalarPair_one_one]; group
    exact d.eq_of_conj_diag_eq_scalarPair x hspec h1
  map_mul' a b := by
    let ha := d.exists_sign_of_mem_centralizerModAG_diag a.property
    let hb := d.exists_sign_of_mem_centralizerModAG_diag b.property
    let hab := d.exists_sign_of_mem_centralizerModAG_diag (a * b).property
    set a₁ : Fˣ := ha.choose
    set a₂ : Fˣ := ha.choose_spec.choose
    set b₁ : Fˣ := hb.choose
    set b₂ : Fˣ := hb.choose_spec.choose
    have hspec_a : (a : ↥d.G) * d.diag x * (a : ↥d.G)⁻¹ = d.scalarPair a₁ a₂ * d.diag x :=
      ha.choose_spec.choose_spec.2.2
    have hspec_b : (b : ↥d.G) * d.diag x * (b : ↥d.G)⁻¹ = d.scalarPair b₁ b₂ * d.diag x :=
      hb.choose_spec.choose_spec.2.2
    have hspec_ab := hab.choose_spec.choose_spec.2.2
    have hcomm := Subgroup.mem_center_iff.mp
      (d.AG_le_center (d.scalarPair_mem_AG b₁ b₂)) (a : ↥d.G)
    have hmul : ((a * b : ↥(d.centralizerModAG (d.diag x))) : ↥d.G) * d.diag x *
        ((a * b : ↥(d.centralizerModAG (d.diag x))) : ↥d.G)⁻¹ =
        d.scalarPair (a₁ * b₁) (a₂ * b₂) * d.diag x := by
      calc ((a : ↥d.G) * (b : ↥d.G)) * d.diag x * ((a : ↥d.G) * (b : ↥d.G))⁻¹
          = (a : ↥d.G) * ((b : ↥d.G) * d.diag x * (b : ↥d.G)⁻¹) * (a : ↥d.G)⁻¹ := by group
        _ = (a : ↥d.G) * (d.scalarPair b₁ b₂ * d.diag x) * (a : ↥d.G)⁻¹ := by rw [hspec_b]
        _ = (a : ↥d.G) * d.scalarPair b₁ b₂ * (d.diag x * (a : ↥d.G)⁻¹) := by group
        _ = d.scalarPair b₁ b₂ * ((a : ↥d.G) * d.diag x * (a : ↥d.G)⁻¹) := by
            rw [hcomm]; group
        _ = d.scalarPair b₁ b₂ * (d.scalarPair a₁ a₂ * d.diag x) := by rw [hspec_a]
        _ = d.scalarPair (a₁ * b₁) (a₂ * b₂) * d.diag x := by
            rw [← mul_assoc, scalarPair_mul_scalarPair, mul_comm b₁ a₁, mul_comm b₂ a₂]
    exact d.eq_of_conj_diag_eq_scalarPair x hspec_ab hmul

/-- `w · diag x · w⁻¹ = scalarPair (dxSignHom w).1 (dxSignHom w).2 · diag x`. -/
theorem dxSignHom_spec (w : ↥(d.centralizerModAG (d.diag x))) :
    (w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹ =
      d.scalarPair (d.dxSignHom x w).1 (d.dxSignHom x w).2 * d.diag x :=
  (d.exists_sign_of_mem_centralizerModAG_diag w.property).choose_spec.choose_spec.2.2

/-- Each component of `dxSignHom w` is `1` or `-1`. -/
theorem dxSignHom_mem_pm (w : ↥(d.centralizerModAG (d.diag x))) :
    ((d.dxSignHom x w).1 = 1 ∨ (d.dxSignHom x w).1 = -1) ∧
      ((d.dxSignHom x w).2 = 1 ∨ (d.dxSignHom x w).2 = -1) :=
  let h := (d.exists_sign_of_mem_centralizerModAG_diag w.property).choose_spec.choose_spec
  ⟨h.1, h.2.1⟩

/-- The kernel of `dxSignHom` is `G_x` inside `Z̃_G(diag x)`. -/
theorem ker_dxSignHom :
    (d.dxSignHom x).ker =
      (Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x)) := by
  ext w
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hw
    have hsp := d.dxSignHom_spec x w
    rw [hw, Prod.fst_one, Prod.snd_one, d.scalarPair_one_one, one_mul] at hsp
    change (w : ↥d.G) * d.diag x = d.diag x * (w : ↥d.G)
    calc (w : ↥d.G) * d.diag x
        = ((w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹) * (w : ↥d.G) := by group
      _ = d.diag x * (w : ↥d.G) := by rw [hsp]
  · intro hw
    have hconj : (w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹ = d.scalarPair 1 1 * d.diag x := by
      rw [d.scalarPair_one_one, one_mul, hw.eq]; group
    exact d.eq_of_conj_diag_eq_scalarPair x (d.dxSignHom_spec x w) hconj

/-- `G_x` is normal in `Z̃_G(diag x)`. -/
instance centralizer_subgroupOf_centralizerModAG_normal :
    ((Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x))).Normal := by
  rw [← d.ker_dxSignHom x]
  exact MonoidHom.normal_ker _

/-- **`D_x →* Fˣ × Fˣ`**: the sign homomorphism descended to `D_x = Z̃_G(diag x)/G_x`
(injective, `injective_dxQuotSignHom`). -/
def dxQuotSignHom : d.dxQuot x →* Fˣ × Fˣ :=
  QuotientGroup.lift
    ((Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x)))
    (d.dxSignHom x) (by rw [← d.ker_dxSignHom x])

theorem injective_dxQuotSignHom : Function.Injective (d.dxQuotSignHom x) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H w =>
    rw [QuotientGroup.eq_one_iff, ← d.ker_dxSignHom x]
    exact hq

instance finite_dxQuot : Finite (d.dxQuot x) := by
  let S : Set (Fˣ × Fˣ) := ({1, -1} : Set Fˣ) ×ˢ ({1, -1} : Set Fˣ)
  have hS : S.Finite := (Set.toFinite ({1, -1} : Set Fˣ)).prod (Set.toFinite _)
  have : Finite S := hS.to_subtype
  refine Finite.of_injective
    (fun q : d.dxQuot x => (⟨d.dxQuotSignHom x q, by
      induction q using QuotientGroup.induction_on with
      | H w =>
        obtain ⟨h1, h2⟩ := d.dxSignHom_mem_pm x w
        exact ⟨h1, h2⟩⟩ : S)) ?_
  intro a b hab
  exact d.injective_dxQuotSignHom x (congrArg Subtype.val hab)

open scoped Classical in
/-- **A finite set of coset representatives of `D_x = Z̃_G(diag x)/G_x`** in `Z̃_G(diag x)`
(Thesis Prop. 12.3.1, `A_G(F)`-equivariant descent): one element `w ∈ Z̃_G(diag x)` per coset of
`G_x` in `Z̃_G(diag x)`. -/
def dxReps : Finset ↥d.G :=
  haveI : Fintype (d.dxQuot x) := Fintype.ofFinite (d.dxQuot x)
  Finset.univ.image fun q : d.dxQuot x =>
    ((Quotient.out q : ↥(d.centralizerModAG (d.diag x))) : ↥d.G)

theorem mem_centralizerModAG_of_mem_dxReps {w : ↥d.G} (hw : w ∈ d.dxReps x) :
    w ∈ d.centralizerModAG (d.diag x) := by
  classical
  simp only [dxReps, Finset.mem_image, Finset.mem_univ, true_and] at hw
  obtain ⟨q, rfl⟩ := hw
  exact (Quotient.out q).property

theorem card_dxReps_eq : (d.dxReps x).card = Nat.card (d.dxQuot x) := by
  classical
  let _ : Fintype (d.dxQuot x) := Fintype.ofFinite (d.dxQuot x)
  have hinj : Function.Injective (fun q : d.dxQuot x =>
      ((Quotient.out q : ↥(d.centralizerModAG (d.diag x))) : ↥d.G)) := by
    intro q₁ q₂ h
    have hout : Quotient.out q₁ = Quotient.out q₂ := Subtype.ext h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, hout]
  rw [dxReps, Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]

theorem card_dxReps_le_four : (d.dxReps x).card ≤ 4 := by
  classical
  rw [d.card_dxReps_eq x]
  let S : Finset (Fˣ × Fˣ) := ({1, -1} : Finset Fˣ) ×ˢ ({1, -1} : Finset Fˣ)
  let _ : Fintype (d.dxQuot x) := Fintype.ofFinite (d.dxQuot x)
  rw [Nat.card_eq_fintype_card]
  have hle : Fintype.card (d.dxQuot x) ≤ S.card := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ (d.injective_dxQuotSignHom x)]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    induction q using QuotientGroup.induction_on with
    | H w =>
      obtain ⟨h1, h2⟩ := d.dxSignHom_mem_pm x w
      change ((d.dxSignHom x w).1, (d.dxSignHom x w).2) ∈ S
      exact Finset.mem_product.2 ⟨by simpa using h1, by simpa using h2⟩
  have hS : S.card ≤ 4 := by
    rw [Finset.card_product]
    have h2 : ({1, -1} : Finset Fˣ).card ≤ 2 := Finset.card_le_two
    nlinarith
  exact hle.trans hS

theorem card_dxReps_pos : 0 < (d.dxReps x).card := by
  rw [d.card_dxReps_eq x]
  exact Nat.card_pos

/-- Every `g ∈ Z̃_G(diag x)` lies in the coset `w · G_x` of a unique `w ∈ dxReps x`. -/
theorem exists_unique_mem_dxReps {g : ↥d.G} (hg : g ∈ d.centralizerModAG (d.diag x)) :
    ∃! w ∈ d.dxReps x, w⁻¹ * g ∈ Subgroup.centralizer {d.diag x} := by
  classical
  let _ : Fintype (d.dxQuot x) := Fintype.ofFinite (d.dxQuot x)
  let q : d.dxQuot x := QuotientGroup.mk ⟨g, hg⟩
  refine ⟨((Quotient.out q : ↥(d.centralizerModAG (d.diag x))) : ↥d.G), ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_image.2 ⟨q, Finset.mem_univ q, rfl⟩
  · have hq : QuotientGroup.mk (Quotient.out q) = QuotientGroup.mk ⟨g, hg⟩ := Quotient.out_eq q
    exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hq)
  · rintro w ⟨hw, hwg⟩
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hw
    have hq' : QuotientGroup.mk (Quotient.out q') = q :=
      QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hwg)
    have hqq' : q' = q := (Quotient.out_eq q').symm.trans hq'
    rw [hqq']

/-- Helper: `diag g ∈ Z̃_G(diag x)` for `g ∈ pmNormalizer x`. -/
private theorem diag_mem_centralizerModAG_of_mem_pmNormalizer {g : ↥(GSpin d.QW)}
    (hg : g ∈ d.pmNormalizer x) : d.diag g ∈ d.centralizerModAG (d.diag x) := by
  rw [mem_centralizerModAG_iff]
  rcases hg with hg | hg
  · exact ⟨1, d.AG.one_mem, by rw [← map_inv, ← map_mul, ← map_mul, hg, one_mul]⟩
  · refine ⟨d.scalarPair (-1) (-1), d.scalarPair_mem_AG _ _, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hg, map_mul]
    have hsc : d.diag (scalarGSpin d.QW (-1)) = d.scalarPair (-1) (-1) :=
      d.G_ext rfl (by simp [diag, scalarPair, incl_scalarGSpin])
    rw [hsc]
    exact Subgroup.mem_center_iff.mp
      (d.AG_le_center (d.scalarPair_mem_AG (-1) (-1))) _

/-- **The embedding `C_x ↪ D_x`** (`pmQuot x →* dxQuot x`), sending `[g]` (`g ∈ N^±(x)`) to
`[diag g]` (`diag g ∈ Z̃_G(diag x) ∩ H(F)`). -/
def pmQuotToDxQuot : d.pmQuot x →* d.dxQuot x :=
  QuotientGroup.lift ((Subgroup.centralizer {x}).subgroupOf (d.pmNormalizer x))
    ((QuotientGroup.mk'
      ((Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x)))).comp
      { toFun := fun g : ↥(d.pmNormalizer x) =>
          ⟨d.diag g.val, d.diag_mem_centralizerModAG_of_mem_pmNormalizer x g.property⟩
        map_one' := Subtype.ext (map_one d.diag)
        map_mul' := fun a b => Subtype.ext (map_mul d.diag a.val b.val) })
    (by
      intro g hg
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff] at hg
      exact Commute.map hg d.diag)

theorem injective_pmQuotToDxQuot : Function.Injective (d.pmQuotToDxQuot x) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    rw [MonoidHom.mem_ker] at hq
    change QuotientGroup.mk _ = (1 : d.dxQuot x) at hq
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_singleton_iff] at hq
    change d.diag g.val * d.diag x = d.diag x * d.diag g.val at hq
    change (g : ↥(GSpin d.QW)) * x = x * (g : ↥(GSpin d.QW))
    have h1 := congrArg d.fst hq
    simpa [map_mul, diag, fst_pair] using h1

/-- A coset in `D_x` lies in the image of `C_x ↪ D_x` iff its sign is diagonal (`ε₁ = ε₂`). -/
theorem mem_range_pmQuotToDxQuot_iff_sign_eq (q : d.dxQuot x) :
    q ∈ (d.pmQuotToDxQuot x).range ↔ (d.dxQuotSignHom x q).1 = (d.dxQuotSignHom x q).2 := by
  constructor
  · rintro ⟨q', rfl⟩
    induction q' using QuotientGroup.induction_on with
    | H g =>
      let w : ↥(d.centralizerModAG (d.diag x)) :=
        ⟨d.diag g.val, d.diag_mem_centralizerModAG_of_mem_pmNormalizer x g.property⟩
      exact sign_eq_of_mem_H x (d.diag_mem_H g.val) (d.dxSignHom_spec x w)
  · intro heq
    induction q using QuotientGroup.induction_on with
    | H w =>
      change (d.dxSignHom x w).1 = (d.dxSignHom x w).2 at heq
      set ε := (d.dxSignHom x w).1 with hε_def
      have hconj : d.fst (w : ↥d.G) * x * (d.fst (w : ↥d.G))⁻¹ = scalarGSpin d.QW ε * x :=
        (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).1
      have hgpm : d.fst (w : ↥d.G) ∈ d.pmNormalizer x := by
        rcases (d.dxSignHom_mem_pm x w).1 with h1 | hm1
        · left; rw [hconj, hε_def, h1, map_one, one_mul]
        · right; rw [hconj, hε_def, hm1, (scalarGSpin_commute d.QW (-1) x).eq]
      refine ⟨QuotientGroup.mk ⟨d.fst (w : ↥d.G), hgpm⟩, ?_⟩
      apply d.injective_dxQuotSignHom x
      have hdiag : d.diag (d.fst (w : ↥d.G)) * d.diag x * (d.diag (d.fst (w : ↥d.G)))⁻¹ =
          d.scalarPair ε ε * d.diag x := by
        rw [← map_inv, ← map_mul, ← map_mul, hconj, map_mul]
        have hsc : d.diag (scalarGSpin d.QW ε) = d.scalarPair ε ε :=
          d.G_ext rfl (by simp [diag, scalarPair, incl_scalarGSpin])
        rw [hsc]
      let w' : ↥(d.centralizerModAG (d.diag x)) :=
        ⟨d.diag (d.fst (w : ↥d.G)), d.diag_mem_centralizerModAG_of_mem_pmNormalizer x hgpm⟩
      have hlhs : d.dxSignHom x w' = (ε, ε) :=
        d.eq_of_conj_diag_eq_scalarPair x (d.dxSignHom_spec x w') hdiag
      change d.dxSignHom x w' = d.dxSignHom x w
      rw [hlhs]
      exact Prod.ext rfl heq

/-- A coset in `D_x` lies in the image of `C_x ↪ D_x` iff it contains an element of `H(F)`. -/
theorem mem_range_pmQuotToDxQuot_iff_exists_mem_H (q : d.dxQuot x) :
    q ∈ (d.pmQuotToDxQuot x).range ↔
      ∃ h : ↥(d.centralizerModAG (d.diag x)),
        (h : ↥d.G) ∈ d.H ∧ QuotientGroup.mk h = q := by
  constructor
  · rintro ⟨q', rfl⟩
    induction q' using QuotientGroup.induction_on with
    | H g =>
      exact ⟨⟨d.diag g.val, d.diag_mem_centralizerModAG_of_mem_pmNormalizer x g.property⟩,
        d.diag_mem_H g.val, rfl⟩
  · rintro ⟨h, hH, rfl⟩
    rw [d.mem_range_pmQuotToDxQuot_iff_sign_eq x]
    exact sign_eq_of_mem_H x hH (d.dxSignHom_spec x h)

theorem natCard_range_pmQuotToDxQuot :
    Nat.card (d.pmQuotToDxQuot x).range = Nat.card (d.pmQuot x) :=
  Nat.card_congr (Equiv.ofInjective (d.pmQuotToDxQuot x) (d.injective_pmQuotToDxQuot x)).symm

end DxGroup

/-! ## 2. Transport on `G'_x` by `w ∈ Z̃_G(diag x)` -/

section FixConj

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `P(d.fst w)` preserves `W'_x = fixedSub x` for `w ∈ Z̃_G(diag x)`. -/
private theorem specP_fst_mem_fixedSub (w : ↥(d.centralizerModAG (d.diag x)))
    {v : Fin d.m → F} (hv : v ∈ fixedSub x) :
    specP d.QW (d.fst (w : ↥d.G)) v ∈ fixedSub x :=
  specP_mem_fixedSub_of_specP_conj
    (specP_conj_eq_of_eq_scalarGSpin_mul (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).1) hv

/-- `P(d.snd w)` preserves `V'_{incl x} = fixedSub (incl x)` for `w ∈ Z̃_G(diag x)`. -/
private theorem specP_snd_mem_fixedSub_incl (w : ↥(d.centralizerModAG (d.diag x)))
    {v : d.V} (hv : v ∈ fixedSub (d.incl x)) :
    specP d.QV (d.snd (w : ↥d.G)) v ∈ fixedSub (d.incl x) :=
  specP_mem_fixedSub_of_specP_conj
    (specP_conj_eq_of_eq_scalarGSpin_mul (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).2) hv

private theorem specP_inv_apply_specP {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (g : ↥(GSpin Q)) (v : V) :
    specP Q g⁻¹ (specP Q g v) = v := by
  rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl

/-- The isometry of `(W'_x, Q_{W'_x})` induced by `P(w₁)` for `w ∈ Z̃_G(diag x)`
(`P(w₁)` commutes with `P(x)` and hence preserves `W'_x = ker(P(x) − 1)`). -/
def fixIsoWEquiv (w : ↥(d.centralizerModAG (d.diag x))) :
    (d.restrictFix x hx).QW.IsometryEquiv (d.restrictFix x hx).QW where
  toFun u := (d.fixEquiv x).symm ⟨specP d.QW (d.fst (w : ↥d.G)) (d.fixIsoW x u),
    d.specP_fst_mem_fixedSub w (d.fixIsoW_mem x u)⟩
  invFun u := (d.fixEquiv x).symm ⟨specP d.QW (d.fst ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) :
      ↥d.G)) (d.fixIsoW x u), d.specP_fst_mem_fixedSub w⁻¹ (d.fixIsoW_mem x u)⟩
  map_add' u₁ u₂ := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    simp [map_add]
  map_smul' r u := by
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    simp [map_smul]
  left_inv u := by
    apply (d.fixEquiv x).injective
    apply Subtype.ext
    simp only [LinearEquiv.apply_symm_apply, fixIsoW_apply]
    change specP d.QW (d.fst (w : ↥d.G)⁻¹) (specP d.QW (d.fst (w : ↥d.G)) _) = _
    rw [map_inv, specP_inv_apply_specP]
  right_inv u := by
    apply (d.fixEquiv x).injective
    apply Subtype.ext
    simp only [LinearEquiv.apply_symm_apply, fixIsoW_apply]
    change specP d.QW (d.fst (w : ↥d.G)) (specP d.QW (d.fst (w : ↥d.G)⁻¹) _) = _
    rw [map_inv, specP_inv_apply_apply]
  map_app' u := by
    change (d.restrictFix x hx).QW _ = (d.restrictFix x hx).QW u
    rw [← (d.fixIsoW x).map_app, ← (d.fixIsoW x).map_app u]
    simp only [fixIsoW_apply, LinearEquiv.apply_symm_apply]
    exact (specPIso (d.fst (w : ↥d.G))).map_app (d.fixIsoW x u)

private theorem fixIsoW_fixIsoWEquiv (w : ↥(d.centralizerModAG (d.diag x)))
    (u : Fin (d.restrictFix x hx).m → F) :
    d.fixIsoW x (d.fixIsoWEquiv hx w u) = specP d.QW (d.fst (w : ↥d.G)) (d.fixIsoW x u) := by
  change (d.fixEquiv x ((d.fixEquiv x).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]

/-- Helper for `fixIsoVEquiv`: pull back `v ∈ fixedSub (incl x)` to `(d.restrictFix x hx).V`. -/
private def fixVToDomain (u : d.V) (hu : u ∈ fixedSub (d.incl x)) : (d.restrictFix x hx).V :=
  ((d.fixEquiv x).symm ⟨u.1, (d.mem_fixedSub_incl_iff x u.1 u.2).1 hu⟩, u.2)

private theorem fixIsoV_fixVToDomain (u : d.V) (hu : u ∈ fixedSub (d.incl x)) :
    d.fixIsoV hx (d.fixVToDomain hx u hu) = u :=
  Prod.ext (by simp [fixVToDomain, fixIsoW_apply]) rfl

private theorem fixIsoV_inj : Function.Injective (d.fixIsoV hx) := by
  rintro ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ h
  have h1 : d.fixIsoW x w₁ = d.fixIsoW x w₂ := congrArg Prod.fst h
  have h2 : z₁ = z₂ := congrArg Prod.snd h
  exact Prod.ext (d.fixIsoW_injective x h1) h2

/-- The isometry of `(V'_x, Q_{V'_x})` induced by `P(w₂)` for `w ∈ Z̃_G(diag x)`
(`P(w₂)` commutes with `P(incl x)` and hence preserves `V'_x = W'_x ⊕ Z`). -/
def fixIsoVEquiv (w : ↥(d.centralizerModAG (d.diag x))) :
    (d.restrictFix x hx).QV.IsometryEquiv (d.restrictFix x hx).QV where
  toFun u := d.fixVToDomain hx (specP d.QV (d.snd (w : ↥d.G)) (d.fixIsoV hx u))
    (d.specP_snd_mem_fixedSub_incl w ((mem_fixedSub_incl_iff_exists_fixIsoV hx).2 ⟨u, rfl⟩))
  invFun u := d.fixVToDomain hx
    (specP d.QV (d.snd ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G)) (d.fixIsoV hx u))
    (d.specP_snd_mem_fixedSub_incl w⁻¹ ((mem_fixedSub_incl_iff_exists_fixIsoV hx).2 ⟨u, rfl⟩))
  map_add' u₁ u₂ := by
    apply d.fixIsoV_inj hx
    simp only [map_add, d.fixIsoV_fixVToDomain]
  map_smul' r u := by
    apply d.fixIsoV_inj hx
    simp only [RingHom.id_apply, map_smul, d.fixIsoV_fixVToDomain]
  left_inv u := by
    apply d.fixIsoV_inj hx
    rw [d.fixIsoV_fixVToDomain, d.fixIsoV_fixVToDomain]
    change specP d.QV (d.snd (w : ↥d.G)⁻¹) (specP d.QV (d.snd (w : ↥d.G)) (d.fixIsoV hx u)) = _
    rw [map_inv, specP_inv_apply_specP]
  right_inv u := by
    apply d.fixIsoV_inj hx
    rw [d.fixIsoV_fixVToDomain, d.fixIsoV_fixVToDomain]
    change specP d.QV (d.snd (w : ↥d.G)) (specP d.QV (d.snd (w : ↥d.G)⁻¹) (d.fixIsoV hx u)) = _
    rw [map_inv, specP_inv_apply_apply]
  map_app' u := by
    rw [← (d.fixIsoV hx).map_app, ← (d.fixIsoV hx).map_app u, d.fixIsoV_fixVToDomain]
    exact (specPIso (d.snd (w : ↥d.G))).map_app (d.fixIsoV hx u)

private theorem fixIsoV_fixIsoVEquiv (w : ↥(d.centralizerModAG (d.diag x)))
    (u : (d.restrictFix x hx).V) :
    d.fixIsoV hx (d.fixIsoVEquiv hx w u) = specP d.QV (d.snd (w : ↥d.G)) (d.fixIsoV hx u) :=
  d.fixIsoV_fixVToDomain hx _
    (d.specP_snd_mem_fixedSub_incl w ((mem_fixedSub_incl_iff_exists_fixIsoV hx).2 ⟨u, rfl⟩))

/-- **Conjugation by `w ∈ Z̃_G(diag x)` restricted to `G'_x = (d.restrictFix x hx).G`** as a
topological group automorphism (`d'.isomAut`, in general outer), satisfying
`fixEmbed (fixConj w g') = w · fixEmbed g' · w⁻¹` (`fixEmbed_fixConj`). -/
def fixConj (w : ↥(d.centralizerModAG (d.diag x))) :
    ↥(d.restrictFix x hx).G ≃ₜ* ↥(d.restrictFix x hx).G :=
  (d.restrictFix x hx).isomAut (d.fixIsoWEquiv hx w) (d.fixIsoVEquiv hx w)

/-- Helper: `GSpin.map j (GSpin.isomAut φ g) = u · GSpin.map j g · u⁻¹` when `j ∘ φ = P(u) ∘ j`. -/
private theorem gspin_map_isomAut_eq_conj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [Module.Finite F V₁] [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂} (h₁ : IsNondeg Q₁)
    (j : Q₁ →qᵢ Q₂) (φ : Q₁.IsometryEquiv Q₁) (u : ↥(GSpin Q₂))
    (hcomm : ∀ v : V₁, j (φ v) = specP Q₂ u (j v)) (g : ↥(GSpin Q₁)) :
    GSpin.map j h₁ (GSpin.isomAut h₁ φ g) = u * GSpin.map j h₁ g * u⁻¹ := by
  let conjU : CliffordAlgebra Q₂ →ₐ[F] CliffordAlgebra Q₂ :=
    { toFun := fun a =>
        ((u : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂) * a *
          (((u : (CliffordAlgebra Q₂)ˣ)⁻¹ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, add_mul]
      commutes' := fun r => by simp [Algebra.commutes, mul_assoc] }
  have halg : (CliffordAlgebra.map j).comp (CliffordAlgebra.map φ.toIsometry) =
      conjU.comp (CliffordAlgebra.map j) := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change CliffordAlgebra.ι Q₂ (j (φ v)) =
      ((u : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂) * CliffordAlgebra.ι Q₂ (j v) *
        (((u : (CliffordAlgebra Q₂)ˣ)⁻¹ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)
    rw [hcomm v]
    exact ι_specP u (j v)
  apply Subtype.ext; apply Units.ext
  have hval := congrArg (fun f : CliffordAlgebra Q₁ →ₐ[F] CliffordAlgebra Q₂ =>
    f (((g : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁))) halg
  change CliffordAlgebra.map j (CliffordAlgebra.map φ.toIsometry
      (((g : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁))) =
    ((u : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂) *
      CliffordAlgebra.map j (((g : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁)) *
      (((u : (CliffordAlgebra Q₂)ˣ)⁻¹ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)
  exact hval

theorem fixEmbed_fixConj (w : ↥(d.centralizerModAG (d.diag x)))
    (g' : ↥(d.restrictFix x hx).G) :
    d.fixEmbed hx (d.fixConj hx w g') = (w : ↥d.G) * d.fixEmbed hx g' * (w : ↥d.G)⁻¹ := by
  refine d.G_ext ?_ ?_
  · rw [map_mul, map_mul, map_inv, fst_fixEmbed, fst_fixEmbed, fixConj, fst_isomAut]
    exact gspin_map_isomAut_eq_conj (d.restrictFix x hx).nondeg (d.fixIsoW x)
      (d.fixIsoWEquiv hx w) (d.fst (w : ↥d.G)) (d.fixIsoW_fixIsoWEquiv hx w) _
  · rw [map_mul, map_mul, map_inv, snd_fixEmbed, snd_fixEmbed, fixConj, snd_isomAut]
    exact gspin_map_isomAut_eq_conj (d.restrictFix x hx).nondeg_QV (d.fixIsoV hx)
      (d.fixIsoVEquiv hx w) (d.snd (w : ↥d.G)) (d.fixIsoV_fixIsoVEquiv hx w) _

theorem fixConj_mem_regularSet_iff (w : ↥(d.centralizerModAG (d.diag x)))
    (g' : ↥(d.restrictFix x hx).G) :
    d.fixConj hx w g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie ↔
      g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie :=
  (d.restrictFix x hx).isomAut_mem_regularSet_iff _ _ g'

end FixConj

section FixConjPAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `fixConj w` preserves `ScuspTestFn d' χ'` (when `W'_x`, `V'_x` are not hyperbolic planes). -/
theorem comp_fixConj_mem_scuspTestFn (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) (w : ↥(d.centralizerModAG (d.diag x)))
    {χ' : CentralCharOn (d.restrictFix x hx)} {f' : ↥(d.restrictFix x hx).G → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') :
    f' ∘ d.fixConj hx w ∈ ScuspTestFn (d.restrictFix x hx) χ' :=
  (d.restrictFix x hx).comp_isomAut_mem_scuspTestFn hW' hV' _ _ hf'

/-- **`thetaF d' (f' ∘ c_w) = thetaF d' f' ∘ c_w`** for strongly cuspidal `f' ∈ C_c^∞(G'_x(F))`. -/
theorem thetaF_comp_fixConj_of_cusp (w : ↥(d.centralizerModAG (d.diag x)))
    {f' : ↥(d.restrictFix x hx).G → ℂ} (hf' : f' ∈ testFunctions ↥(d.restrictFix x hx).G)
    (hcusp : IsStronglyCuspidalInline (d.restrictFix x hx) f') (g' : ↥(d.restrictFix x hx).G) :
    thetaF (d.restrictFix x hx) (f' ∘ d.fixConj hx w) g' =
      thetaF (d.restrictFix x hx) f' (d.fixConj hx w g') :=
  (d.restrictFix x hx).thetaF_comp_isomAut_of_cusp _ _ hf' hcusp g'

/-- **`thetaF d' (f' ∘ c_w) = thetaF d' f' ∘ c_w`** for `f' ∈ ScuspTestFn d' χ'` (off hyperbolic
planes). -/
theorem thetaF_comp_fixConj (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) (w : ↥(d.centralizerModAG (d.diag x)))
    {χ' : CentralCharOn (d.restrictFix x hx)} {f' : ↥(d.restrictFix x hx).G → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (g' : ↥(d.restrictFix x hx).G) :
    thetaF (d.restrictFix x hx) (f' ∘ d.fixConj hx w) g' =
      thetaF (d.restrictFix x hx) f' (d.fixConj hx w g') :=
  (d.restrictFix x hx).thetaF_comp_isomAut hW' hV' _ _ hf' g'

end FixConjPAdic

/-! ## 3. Transport on `T_x` by `v ∈ GSpin(V)` with `v incl(x) v⁻¹ = c incl(x)` -/

section TxConjV

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- Inverse conjugation relation: if `v incl(x) v⁻¹ = c incl(x)` then
`v⁻¹ incl(x) (v⁻¹)⁻¹ = c⁻¹ incl(x)`. -/
private theorem conj_inv_of_conj_incl {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    v⁻¹ * d.incl x * (v⁻¹)⁻¹ = scalarGSpin d.QV c⁻¹ * d.incl x := by
  have hcomm := Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QV c) v⁻¹
  have h1 : v⁻¹ * (scalarGSpin d.QV c * d.incl x) * v = d.incl x := by
    rw [← hv]; group
  have h2 : scalarGSpin d.QV c * (v⁻¹ * d.incl x * v) = d.incl x := by
    calc scalarGSpin d.QV c * (v⁻¹ * d.incl x * v)
        = (scalarGSpin d.QV c * v⁻¹) * d.incl x * v := by group
      _ = (v⁻¹ * scalarGSpin d.QV c) * d.incl x * v := by rw [← hcomm]
      _ = v⁻¹ * (scalarGSpin d.QV c * d.incl x) * v := by group
      _ = d.incl x := h1
  rw [inv_inv]
  calc v⁻¹ * d.incl x * v
      = scalarGSpin d.QV c⁻¹ * (scalarGSpin d.QV c * (v⁻¹ * d.incl x * v)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = scalarGSpin d.QV c⁻¹ * d.incl x := by rw [h2]

/-- **Conjugation on `T_x(F)` induced by `v ∈ GSpin(V)(F)` with `v incl(x) v⁻¹ = c incl(x)`**
(covering the `V`-component `d.snd w` of `w ∈ Z̃_G(diag x)`, which normalizes `incl(T_x)` by
`exists_incl_eq_conj`), as a topological group automorphism characterized by
`incl (txConjV v hv t) = v · incl(t) · v⁻¹` (`incl_txConjV`). -/
def txConjV {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x) where
  toFun t :=
    let h := exists_incl_eq_conj hv t.property
    ⟨h.choose, h.choose_spec.1⟩
  invFun t :=
    let h := exists_incl_eq_conj (d.conj_inv_of_conj_incl x hv) t.property
    ⟨h.choose, h.choose_spec.1⟩
  left_inv t := by
    apply Subtype.ext; apply d.incl_injective
    let h1 := exists_incl_eq_conj hv t.property
    let h2 := exists_incl_eq_conj (d.conj_inv_of_conj_incl x hv) h1.choose_spec.1
    change d.incl h2.choose = d.incl (t : ↥(GSpin d.QW))
    rw [← h2.choose_spec.2, ← h1.choose_spec.2]; group
  right_inv t := by
    apply Subtype.ext; apply d.incl_injective
    let h1 := exists_incl_eq_conj (d.conj_inv_of_conj_incl x hv) t.property
    let h2 := exists_incl_eq_conj hv h1.choose_spec.1
    change d.incl h2.choose = d.incl (t : ↥(GSpin d.QW))
    rw [← h2.choose_spec.2, ← h1.choose_spec.2]; group
  map_mul' s t := by
    apply Subtype.ext; apply d.incl_injective
    let hs := exists_incl_eq_conj hv s.property
    let ht := exists_incl_eq_conj hv t.property
    let hst := exists_incl_eq_conj hv (s * t).property
    change d.incl hst.choose = d.incl (hs.choose * ht.choose)
    rw [map_mul, ← hst.choose_spec.2, ← hs.choose_spec.2, ← ht.choose_spec.2, Subgroup.coe_mul,
      map_mul]
    group
  continuous_toFun := by
    rw [(d.isClosedEmbedding_incl_torusOf x).isEmbedding.continuous_iff]
    have heq : (fun t : ↥(d.torusOf x) =>
        d.incl ((exists_incl_eq_conj hv t.property).choose)) =
        fun t : ↥(d.torusOf x) => v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹ :=
      funext fun t => (exists_incl_eq_conj hv t.property).choose_spec.2.symm
    change Continuous (fun t : ↥(d.torusOf x) =>
      d.incl ((exists_incl_eq_conj hv t.property).choose))
    rw [heq]
    exact (continuous_const.mul (d.isClosedEmbedding_incl_torusOf x).continuous).mul
      continuous_const
  continuous_invFun := by
    rw [(d.isClosedEmbedding_incl_torusOf x).isEmbedding.continuous_iff]
    have hvi := d.conj_inv_of_conj_incl x hv
    have heq : (fun t : ↥(d.torusOf x) =>
        d.incl ((exists_incl_eq_conj hvi t.property).choose)) =
        fun t : ↥(d.torusOf x) => v⁻¹ * d.incl (t : ↥(GSpin d.QW)) * (v⁻¹)⁻¹ :=
      funext fun t => (exists_incl_eq_conj hvi t.property).choose_spec.2.symm
    change Continuous (fun t : ↥(d.torusOf x) =>
      d.incl ((exists_incl_eq_conj hvi t.property).choose))
    rw [heq]
    exact (continuous_const.mul (d.isClosedEmbedding_incl_torusOf x).continuous).mul
      continuous_const

theorem incl_txConjV {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    d.incl ((d.txConjV x hv t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) =
      v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹ :=
  (exists_incl_eq_conj hv t.property).choose_spec.2.symm

/-- `txConjV` fixes the scalars `F^× ⊆ T_x(F)` pointwise. -/
theorem txConjV_txScalar {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (a : Fˣ) :
    d.txConjV x hv (d.txScalar x a) = d.txScalar x a := by
  apply Subtype.ext; apply d.incl_injective
  rw [d.incl_txConjV x hv, coe_txScalar, incl_scalarGSpin]
  have hcomm := Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QV a) v
  rw [hcomm]; group

/-- `txConjV` descended to `T_x(F)/F^×`. -/
def txConjVQuot {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    d.TorusQuot (d.torusOf x) ≃ₜ* d.TorusQuot (d.torusOf x) :=
  (d.txConjV x hv).quotientCongr _ _ (by
    ext s
    constructor
    · rintro ⟨s', hs', rfl⟩
      obtain ⟨a, ha⟩ := Subgroup.mem_subgroupOf.1 hs'
      have hs'e : s' = d.txScalar x a := Subtype.ext ha.symm
      rw [hs'e]
      change d.txConjV x hv (d.txScalar x a) ∈ _
      rw [d.txConjV_txScalar x hv a]
      exact hs'e ▸ hs'
    · intro hs
      obtain ⟨a, ha⟩ := Subgroup.mem_subgroupOf.1 hs
      have hse : s = d.txScalar x a := Subtype.ext ha.symm
      exact ⟨s, hs, by rw [hse]; exact d.txConjV_txScalar x hv a⟩)

/-- The `W`-component of `w ∈ Z̃_G(diag x)` lies in `N^±(x)`. -/
theorem fst_mem_pmNormalizer_of_mem_centralizerModAG
    (w : ↥(d.centralizerModAG (d.diag x))) :
    d.fst (w : ↥d.G) ∈ d.pmNormalizer x := by
  have hconj := (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).1
  rcases (d.dxSignHom_mem_pm x w).1 with h1 | hm1
  · left; rw [hconj, h1, map_one, one_mul]
  · right; rw [hconj, hm1, (scalarGSpin_commute d.QW (-1) x).eq]

/-- The `V`-component of `w ∈ Z̃_G(diag x)` conjugates `incl x` by `(dxSignHom x w).2`. -/
theorem snd_conj_incl_eq (w : ↥(d.centralizerModAG (d.diag x))) :
    d.snd (w : ↥d.G) * d.incl x * (d.snd (w : ↥d.G))⁻¹ =
      scalarGSpin d.QV (d.dxSignHom x w).2 * d.incl x :=
  (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).2

/-- **Conjugation by `w ∈ Z̃_G(diag x)` acts factorwise on `centProd (g', t₁, t₂)`**:
`w · centProd (g', t₁, t₂) · w⁻¹ = centProd (fixConj w g', txConj w₁ t₁, txConjV w₂ t₂)`. -/
theorem centProd_conj_of_mem_centralizerModAG {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (w : ↥(d.centralizerModAG (d.diag x)))
    (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    (w : ↥d.G) * d.centProd hx (g', (t₁, t₂)) * (w : ↥d.G)⁻¹ =
      d.centProd hx (d.fixConj hx w g',
        (d.txConj ⟨d.fst (w : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⟩ t₁,
          d.txConjV x (d.snd_conj_incl_eq x w) t₂)) := by
  rw [centProd_apply, centProd_apply,
    show (w : ↥d.G) * (d.fixEmbed hx g' * _) * (w : ↥d.G)⁻¹ =
      ((w : ↥d.G) * d.fixEmbed hx g' * (w : ↥d.G)⁻¹) *
        ((w : ↥d.G) * d.pair ((t₁ : ↥(GSpin d.QW)), d.incl (t₂ : ↥(GSpin d.QW))) *
          (w : ↥d.G)⁻¹) by group,
    d.fixEmbed_fixConj hx w g']
  congr 1
  refine d.G_ext ?_ ?_
  · simp [map_mul, map_inv, fst_pair, coe_txConj]
  · simp [map_mul, map_inv, snd_pair, d.incl_txConjV x (d.snd_conj_incl_eq x w)]

/-! ### Preservation of `txEllRegSet` and `IsReadPoint` -/

/-- `(d.txAmbEquiv x).symm` is continuous (both carry the subspace topology from `C(W)^×`). -/
private theorem continuous_txAmbEquiv_symm : Continuous (d.txAmbEquiv x).symm := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  have h : (Subtype.val ∘ Subtype.val ∘ ⇑(d.txAmbEquiv x).symm :
      ↥(d.txAmb x) → (CliffordAlgebra d.QW)ˣ) = Subtype.val := by
    funext u
    have h1 := d.coe_txAmbEquiv x ((d.txAmbEquiv x).symm u)
    rw [MulEquiv.apply_symm_apply] at h1
    exact h1.symm
  rw [h]
  exact continuous_subtypeVal

/-- `T_x(F) ≃ₜ txAmb x` as a homeomorphism. -/
private def txAmbHomeomorph : ↥(d.torusOf x) ≃ₜ ↥(d.txAmb x) where
  toEquiv := (d.txAmbEquiv x).toEquiv
  continuous_toFun := d.continuous_txAmbEquiv
  continuous_invFun := d.continuous_txAmbEquiv_symm x

/-- Extracting the compact-mod-scalars witness from `t ∈ txEllRegSet x`. -/
private theorem exists_isCompact_of_mem_txEllRegSet {t : ↥(d.torusOf x)}
    (ht : t ∈ d.txEllRegSet x) :
    ∃ C : Set ↥(d.torusOf x), IsCompact C ∧ ∀ s : ↥(d.torusOf x), Commute s t →
      ∃ k ∈ C, ∃ c : Fˣ, s = k * d.txScalar x c := by
  have : LocallyCompactSpace ↥(d.txAmb x) :=
    (d.txAmbHomeomorph x).symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_subset_mul_of_isCompact_image_mk (d.txAmbScalars x) ht.2
  refine ⟨(d.txAmbEquiv x).symm '' K, hK.image (d.continuous_txAmbEquiv_symm x), fun s hs => ?_⟩
  have hmem : d.txAmbEquiv x s ∈ Subgroup.centralizer ({d.txAmbEquiv x t} : Set ↥(d.txAmb x)) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact hs.map (d.txAmbEquiv x)
  obtain ⟨k, hk, n, hn, heq⟩ := hKs _ hmem
  obtain ⟨a, ha, rfl⟩ := hn
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ha
  have hce : a = d.txScalar x c := Subtype.ext hc.symm
  refine ⟨(d.txAmbEquiv x).symm k, ⟨k, hk, rfl⟩, c, ?_⟩
  apply (d.txAmbEquiv x).injective
  rw [map_mul, MulEquiv.apply_symm_apply, ← hce]
  exact heq

/-- Conjugation by `g ∈ GSpin(Q)` on `C(Q)` as an `F`-algebra automorphism. -/
private def gspinConjAlgEquiv {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {Q : QuadraticForm F V} (g : ↥(GSpin Q)) :
    CliffordAlgebra Q ≃ₐ[F] CliffordAlgebra Q where
  toFun a := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * a *
    ((((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ)) : CliffordAlgebra Q)
  invFun a := ((((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ)) : CliffordAlgebra Q) * a *
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' r a := by simp [Algebra.smul_def, Algebra.commutes, mul_assoc]

private theorem txConj_mem_txEllRegSet_of (g : ↥(d.pmNormalizer x)) {t : ↥(d.torusOf x)}
    (ht : t ∈ d.txEllRegSet x) : d.txConj g t ∈ d.txEllRegSet x := by
  refine d.mem_txEllRegSet_of ?_ ?_ ?_
  · have hss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      ht.1.1
    exact isSS_algHom (gspinConjAlgEquiv (g : ↥(GSpin d.QW))).toAlgHom hss
  · -- Step 2: abelian centralizer in `lieTx x` via `exists_map_inl_eq_conj_of_mem_lieTx`.
    intro X₁ h₁ X₂ h₂ hc₁ hc₂
    let e := gspinConjAlgEquiv (g : ↥(GSpin d.QW))
    have hY₁ : e.symm X₁ ∈ d.lieTx x :=
      conj_mem_lieTx_of_mem_pmNormalizer (inv_mem g.property) h₁
    have hY₂ : e.symm X₂ ∈ d.lieTx x :=
      conj_mem_lieTx_of_mem_pmNormalizer (inv_mem g.property) h₂
    have hct : ∀ {X : CliffordAlgebra d.QW},
        (((d.txConj g t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X =
          X * (((d.txConj g t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * e.symm X =
          e.symm X * (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      intro X hX
      have h1 := congrArg e.symm hX
      rw [map_mul, map_mul] at h1
      have ht' : e.symm (((d.txConj g t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) =
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
        change e.symm (e (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
          _
        exact e.symm_apply_apply _
      rwa [ht'] at h1
    have hcomm := isLieAbelian_iff_forall_commute.1 ht.1.2
      (e.symm X₁) (mem_lieCentralizer.2 ⟨hY₁, hct hc₁⟩)
      (e.symm X₂) (mem_lieCentralizer.2 ⟨hY₂, hct hc₂⟩)
    have hcomm' := congrArg e hcomm
    simpa [map_mul, AlgEquiv.apply_symm_apply] using hcomm'
  · -- Step 3: compact centralizer modulo `F^×` via transport along `txConjV`.
    obtain ⟨C, hC, hCs⟩ := d.exists_isCompact_of_mem_txEllRegSet x ht
    refine ⟨Subtype.val '' (d.txConj g '' C),
      (hC.image (d.txConj g).continuous).image continuous_subtypeVal, fun s hs => ?_⟩
    have hs' : Commute ((d.txConj g).symm s) t := by
      have := hs.map (d.txConj g).symm
      rwa [(d.txConj g).symm_apply_apply] at this
    obtain ⟨k, hk, c, hkc⟩ := hCs _ hs'
    refine ⟨((d.txConj g k : ↥(d.torusOf x)) : ↥(GSpin d.QW)),
      ⟨d.txConj g k, ⟨k, hk, rfl⟩, rfl⟩, c, ?_⟩
    have hsc : d.txConj g (d.txScalar x c) = d.txScalar x c :=
      txConj_scalarsIn g ⟨c, rfl⟩
    have hs_eq : s = d.txConj g k * d.txScalar x c := by
      calc s = d.txConj g ((d.txConj g).symm s) := ((d.txConj g).apply_symm_apply s).symm
        _ = d.txConj g (k * d.txScalar x c) := by rw [hkc]
        _ = d.txConj g k * d.txScalar x c := by rw [map_mul, hsc]
    exact congrArg Subtype.val hs_eq

/-- `txConj g` preserves `txEllRegSet x`. -/
theorem txConj_mem_txEllRegSet_iff (g : ↥(d.pmNormalizer x)) (t : ↥(d.torusOf x)) :
    d.txConj g t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  refine ⟨fun h => ?_, d.txConj_mem_txEllRegSet_of x g⟩
  have h1 := d.txConj_mem_txEllRegSet_of x g⁻¹ h
  have hinv : d.txConj g⁻¹ (d.txConj g t) = t := Subtype.ext (by simp [coe_txConj, mul_assoc])
  rwa [hinv] at h1

private theorem adV_map_inl_local {X : CliffordAlgebra d.QW} (hX : X ∈ gspin d.QW)
    (w : Fin d.m → F) (z : d.Z) :
    adV d.QV (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X) (w, z) =
      (adV d.QW X w, 0) := by
  set j := QuadraticMap.Isometry.inl d.QW d.QZ
  have hXg : CliffordAlgebra.map j X ∈ gspin d.QV := map_mem_gspin_of_isNondeg j d.nondeg hX
  apply CliffordAlgebra.ι_injective d.QV
  rw [ι_adV hXg]
  have hsplit : (w, z) = (w, (0 : d.Z)) + (0, z) := by simp
  have hcommZ : Commute (CliffordAlgebra.map j X) (CliffordAlgebra.ι d.QV (0, z)) :=
    map_even_commute_ι j (by rw [← CliffordAlgebra.even_toSubmodule]; exact hX.1) fun _ => by
      simp [j]
  rw [hsplit, map_add, mul_add, add_mul, hcommZ.eq, add_sub_add_right_eq_sub]
  have h1 : CliffordAlgebra.ι d.QV (w, (0 : d.Z)) =
      CliffordAlgebra.map j (CliffordAlgebra.ι d.QW w) :=
    (CliffordAlgebra.map_apply_ι j w).symm
  have h2 : CliffordAlgebra.ι d.QV (adV d.QW X w, (0 : d.Z)) =
      CliffordAlgebra.map j (CliffordAlgebra.ι d.QW (adV d.QW X w)) :=
    (CliffordAlgebra.map_apply_ι j (adV d.QW X w)).symm
  rw [h1, h2, ← map_mul, ← map_mul, ← map_sub, ι_adV hX]

private theorem bform_QV_apply (w₁ w₂ : Fin d.m → F) (z₁ z₂ : d.Z) :
    bform d.QV (w₁, z₁) (w₂, z₂) = bform d.QW w₁ w₂ + bform d.QZ z₁ z₂ := by
  simp [GGPData.QV, bform, QuadraticMap.associated_prod]

private theorem eq_zero_of_bform_QZ_eq_zero {z₀ : d.Z} (hz : ∀ z : d.Z, bform d.QZ z₀ z = 0) :
    z₀ = 0 := by
  have h0 : ((0 : Fin d.m → F), z₀) = (0 : d.V) := by
    refine (isNondeg_iff d.QV).1 d.nondeg_QV (0, z₀) fun ⟨w, z⟩ => ?_
    rw [d.bform_QV_apply, map_zero, LinearMap.zero_apply, zero_add, hz z]
  exact congrArg Prod.snd h0

/-- Conjugation in `C(V)` by `v` with `v incl(x) v⁻¹ = c incl(x)` preserves `map inl (lieTx x)`
(unconditionally, without semisimplicity of `x`, since `Z ⊆ fixedSub (incl x)` and `V = W ⊕^⊥ Z`).
-/
private theorem exists_map_inl_eq_conj_of_mem_lieTx {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {X : CliffordAlgebra d.QW} (hX : X ∈ d.lieTx x) :
    ∃ X' ∈ d.lieTx x,
      CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X' =
        ((v : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
          CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X *
          (((v : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV) := by
  set j := QuadraticMap.Isometry.inl d.QW d.QZ
  -- Step 1: split `X = a · 1 + X₀` with `X₀ ∈ lieTxTraceless x = lieTx x ⊓ soSub W`.
  have hmem : X ∈ Submodule.span F {(1 : CliffordAlgebra d.QW)} ⊔
      (d.lieTxTraceless x).toSubmodule := by
    rw [← d.lieTx_eq_span_one_sup_lieTxTraceless x]; exact hX
  obtain ⟨s, hs, X₀, hX₀, rfl⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hs
  -- Step 2: `Y₀ := v · map j X₀ · v⁻¹ ∈ soSub V` has `adV Y₀ = 0` on `fixedSub (incl x) ⊇ Z`.
  let eV := gspinConjAlgEquiv v
  let Y₀ : CliffordAlgebra d.QV := eV (CliffordAlgebra.map j X₀)
  have hY₀_so : Y₀ ∈ soSub d.QV := conj_mem_soSub v (map_mem_soSub d.nondeg j hX₀.2)
  have hY₀_adV : ∀ u : d.V, adV d.QV Y₀ u =
      specP d.QV v (adV d.QV (CliffordAlgebra.map j X₀) (specP d.QV v⁻¹ u)) := fun u => by
    apply CliffordAlgebra.ι_injective d.QV
    rw [ι_adV hY₀_so.1, ι_specP, ι_adV (map_mem_gspin_of_isNondeg j d.nondeg hX₀.1.1), ι_specP]
    simp [Y₀, eV, gspinConjAlgEquiv, sub_mul, mul_sub, mul_assoc]
  have hY₀_fix : ∀ u ∈ fixedSub (d.incl x), adV d.QV Y₀ u = 0 := fun u hu => by
    have hP := specP_inv_conj_eq_of_specP_conj (specP_conj_eq_of_eq_scalarGSpin_mul hv)
    have hu' := specP_mem_fixedSub_of_specP_conj hP hu
    rw [hY₀_adV u]
    have h1 : adV d.QV (CliffordAlgebra.map j X₀) (specP d.QV v⁻¹ u) = 0 := by
      rcases hv_eq : specP d.QV v⁻¹ u with ⟨w', z'⟩
      rw [hv_eq] at hu'
      rw [d.adV_map_inl_local hX₀.1.1 w' z', hX₀.1.2.2 w' ((d.mem_fixedSub_incl_iff x w' z').1 hu')]
      rfl
    rw [h1, map_zero]
  have hY₀_Z : ∀ z : d.Z, adV d.QV Y₀ (0, z) = 0 := fun z =>
    hY₀_fix (0, z) ((d.mem_fixedSub_incl_iff x 0 z).2 (Submodule.zero_mem _))
  -- Step 3: skew-symmetry of `adV Y₀` forces `adV Y₀ (w, 0) ∈ W × {0}`.
  have hY₀_snd : ∀ w : Fin d.m → F, (adV d.QV Y₀ (w, 0)).2 = 0 := fun w => by
    refine d.eq_zero_of_bform_QZ_eq_zero fun z => ?_
    have hskew := bform_adV hY₀_so.1 (w, 0) (0, z)
    rw [hY₀_Z z, map_zero, neg_zero] at hskew
    have hb : bform d.QV (adV d.QV Y₀ (w, 0)) (0, z) = bform d.QZ (adV d.QV Y₀ (w, 0)).2 z := by
      rw [d.bform_QV_apply, map_zero, zero_add]
    rw [← hb, hskew]
  -- Step 4: lift the `W`-block `M` of `adV Y₀` to `X'₀ ∈ soSub W`; then `map j X'₀ = Y₀`.
  let M : Module.End F (Fin d.m → F) :=
    (LinearMap.fst F (Fin d.m → F) d.Z).comp
      ((adV d.QV Y₀).comp (LinearMap.inl F (Fin d.m → F) d.Z))
  have hMs : ∀ u w : Fin d.m → F, bform d.QW (M u) w = -bform d.QW u (M w) := fun u w => by
    have h1 : bform d.QV (adV d.QV Y₀ (u, 0)) (w, 0) = bform d.QW (M u) w := by
      rw [d.bform_QV_apply, map_zero, add_zero]; rfl
    have h2 : bform d.QV (u, 0) (adV d.QV Y₀ (w, 0)) = bform d.QW u (M w) := by
      rw [d.bform_QV_apply, map_zero, LinearMap.zero_apply, add_zero]; rfl
    rw [← h1, ← h2]
    exact bform_adV hY₀_so.1 (u, 0) (w, 0)
  obtain ⟨X'₀, hX'₀_so, hX'₀_adV⟩ := exists_mem_soSub_adV_eq d.nondeg M hMs
  have hmap_eq : CliffordAlgebra.map j X'₀ = Y₀ := by
    refine eq_of_mem_soSub_of_adV_eq d.nondeg_QV (map_mem_soSub d.nondeg j hX'₀_so) hY₀_so ?_
    apply LinearMap.ext
    rintro ⟨w, z⟩
    have hsplit : (w, z) = (w, (0 : d.Z)) + (0, z) := by simp
    rw [hsplit, map_add, map_add, d.adV_map_inl_local hX'₀_so.1 w 0,
      d.adV_map_inl_local hX'₀_so.1 0 z, map_zero, hY₀_Z z, add_zero, hX'₀_adV]
    exact Prod.ext (add_zero _) (by simp [hY₀_snd w])
  -- Step 5: check `X'₀ ∈ lieTx x` and reassemble `X' = a • 1 + X'₀`.
  have hX'₀_lieTx : X'₀ ∈ d.lieTx x := by
    refine ⟨hX'₀_so.1, ?_, fun w hw => ?_⟩
    · apply map_injective_of_injective j (injective_of_isNondeg j d.nondeg)
      rw [map_mul, map_mul, hmap_eq]
      have hxV : CliffordAlgebra.map j (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
          (((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) := rfl
      rw [hxV]
      have hcommX₀ : CliffordAlgebra.map j X₀ *
          (((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) =
          (((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) *
            CliffordAlgebra.map j X₀ := by
        rw [← hxV, ← map_mul, ← map_mul, hX₀.1.2.1]
      have hvx : eV (((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) =
          (c : F) • (((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) := by
        have h1 := congrArg (fun g : ↥(GSpin d.QV) =>
          ((g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) hv
        rw [coe_scalarGSpin_mul] at h1
        simpa [eV, gspinConjAlgEquiv] using h1
      have h2 := congrArg eV hcommX₀
      rw [map_mul, map_mul, hvx, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h2
      exact smul_right_injective (CliffordAlgebra d.QV) c.ne_zero h2
    · have h1 := hY₀_fix (w, 0) ((d.mem_fixedSub_incl_iff x w 0).2 hw)
      rw [hX'₀_adV]
      exact congrArg Prod.fst h1
  refine ⟨a • 1 + X'₀, (d.lieTx x).add_mem (by
    simpa [Algebra.algebraMap_eq_smul_one] using d.algebraMap_mem_lieTx (x := x) a) hX'₀_lieTx, ?_⟩
  rw [map_add, map_smul, map_one, hmap_eq]
  change a • 1 + eV (CliffordAlgebra.map j X₀) = eV (CliffordAlgebra.map j (a • 1 + X₀))
  rw [map_add, map_smul, map_one, map_add, map_smul, map_one]

private theorem txConjV_mem_txEllRegSet_of {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {t : ↥(d.torusOf x)} (ht : t ∈ d.txEllRegSet x) :
    d.txConjV x hv t ∈ d.txEllRegSet x := by
  set j := QuadraticMap.Isometry.inl d.QW d.QZ
  refine d.mem_txEllRegSet_of ?_ ?_ ?_
  · -- Step 1: semisimplicity via `isSS_map_iff` and conjugation in `C(V)`.
    have hss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      ht.1.1
    rw [← isSS_map_iff j d.nondeg]
    have h1 : CliffordAlgebra.map j
        (((d.txConjV x hv t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        gspinConjAlgEquiv v (CliffordAlgebra.map j
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
      have h := congrArg (fun g : ↥(GSpin d.QV) =>
        ((g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) (d.incl_txConjV x hv t)
      simpa [j, incl, GSpin.coe_map, gspinConjAlgEquiv] using h
    rw [h1]
    exact isSS_algHom (gspinConjAlgEquiv v).toAlgHom ((isSS_map_iff j d.nondeg _).2 hss)
  · -- Step 2: abelian centralizer in `lieTx x` via `exists_map_inl_eq_conj_of_mem_lieTx`.
    intro X₁ h₁ X₂ h₂ hc₁ hc₂
    have hvi := d.conj_inv_of_conj_incl x hv
    obtain ⟨Y₁, hY₁, eY₁⟩ := d.exists_map_inl_eq_conj_of_mem_lieTx x hvi h₁
    obtain ⟨Y₂, hY₂, eY₂⟩ := d.exists_map_inl_eq_conj_of_mem_lieTx x hvi h₂
    let eV := gspinConjAlgEquiv v
    have hct : ∀ {X Y : CliffordAlgebra d.QW},
        CliffordAlgebra.map j Y = eV.symm (CliffordAlgebra.map j X) →
        (((d.txConjV x hv t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            X =
          X * (((d.txConjV x hv t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) →
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y =
          Y * (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      intro X Y hXY hX
      apply map_injective_of_injective j (injective_of_isNondeg j d.nondeg)
      rw [map_mul, map_mul, hXY]
      have h1 := congrArg (fun a => eV.symm (CliffordAlgebra.map j a)) hX
      rw [map_mul, map_mul, map_mul, map_mul] at h1
      have ht' : eV.symm (CliffordAlgebra.map j
          (((d.txConjV x hv t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW)) =
          CliffordAlgebra.map j
            (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
        have h := congrArg (fun g : ↥(GSpin d.QV) =>
          ((g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) (d.incl_txConjV x hv t)
        have h' : CliffordAlgebra.map j
            (((d.txConjV x hv t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
              CliffordAlgebra d.QW) =
            eV (CliffordAlgebra.map j
              (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
          simpa [j, incl, GSpin.coe_map, eV, gspinConjAlgEquiv] using h
        rw [h', AlgEquiv.symm_apply_apply]
      rwa [ht'] at h1
    have hY₁' : CliffordAlgebra.map j Y₁ = eV.symm (CliffordAlgebra.map j X₁) := by
      simpa [eV, gspinConjAlgEquiv] using eY₁
    have hY₂' : CliffordAlgebra.map j Y₂ = eV.symm (CliffordAlgebra.map j X₂) := by
      simpa [eV, gspinConjAlgEquiv] using eY₂
    have hcomm := isLieAbelian_iff_forall_commute.1 ht.1.2
      Y₁ (mem_lieCentralizer.2 ⟨hY₁, hct hY₁' hc₁⟩)
      Y₂ (mem_lieCentralizer.2 ⟨hY₂, hct hY₂' hc₂⟩)
    apply map_injective_of_injective j (injective_of_isNondeg j d.nondeg)
    have hcomm' := congrArg (fun a => eV (CliffordAlgebra.map j a)) hcomm
    rw [map_mul, map_mul, map_mul, map_mul, hY₁', hY₂',
      eV.apply_symm_apply, eV.apply_symm_apply] at hcomm'
    simpa [map_mul] using hcomm'
  · -- Step 3: compact centralizer modulo `F^×` via transport along `txConjV`.
    obtain ⟨C, hC, hCs⟩ := d.exists_isCompact_of_mem_txEllRegSet x ht
    refine ⟨Subtype.val '' (d.txConjV x hv '' C),
      (hC.image (d.txConjV x hv).continuous).image continuous_subtypeVal, fun s hs => ?_⟩
    have hs' : Commute ((d.txConjV x hv).symm s) t := by
      have := hs.map (d.txConjV x hv).symm
      rwa [(d.txConjV x hv).symm_apply_apply] at this
    obtain ⟨k, hk, a, hka⟩ := hCs _ hs'
    refine ⟨((d.txConjV x hv k : ↥(d.torusOf x)) : ↥(GSpin d.QW)),
      ⟨d.txConjV x hv k, ⟨k, hk, rfl⟩, rfl⟩, a, ?_⟩
    have hs_eq : s = d.txConjV x hv k * d.txScalar x a := by
      calc s = d.txConjV x hv ((d.txConjV x hv).symm s) :=
            ((d.txConjV x hv).apply_symm_apply s).symm
        _ = d.txConjV x hv (k * d.txScalar x a) := by rw [hka]
        _ = d.txConjV x hv k * d.txScalar x a := by rw [map_mul, d.txConjV_txScalar x hv a]
    exact congrArg Subtype.val hs_eq

/-- `txConjV` preserves `txEllRegSet x`. -/
theorem txConjV_mem_txEllRegSet_iff {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    d.txConjV x hv t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  refine ⟨fun h => ?_, d.txConjV_mem_txEllRegSet_of x hv⟩
  have h1 := d.txConjV_mem_txEllRegSet_of x (d.conj_inv_of_conj_incl x hv) h
  have hinv : d.txConjV x (d.conj_inv_of_conj_incl x hv) (d.txConjV x hv t) = t := by
    apply Subtype.ext; apply d.incl_injective
    rw [d.incl_txConjV, d.incl_txConjV]; group
  rwa [hinv] at h1

private theorem txScalar_mul_mem_txEllRegSet_of (c : Fˣ) {t : ↥(d.torusOf x)}
    (ht : t ∈ d.txEllRegSet x) : d.txScalar x c * t ∈ d.txEllRegSet x := by
  refine d.mem_txEllRegSet_of ?_ ?_ ?_
  · have hss : IsSS F (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      ht.1.1
    have heq : (((((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) :
        (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
        (c : F) • (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [Subgroup.coe_mul, coe_txScalar, coe_scalarGSpin_mul]
    rw [heq]
    exact isSS_smul (c : F) hss
  · -- Step 2: abelian centralizer in `lieTx x` via `exists_map_inl_eq_conj_of_mem_lieTx`.
    intro X₁ h₁ X₂ h₂ hc₁ hc₂
    have hct : ∀ {X : CliffordAlgebra d.QW},
        ((((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW) * X =
          X * ((((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) :
            (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X =
          X * (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      intro X hX
      have hsc : ((((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) :
          (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          (c : F) • (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
        rw [Subgroup.coe_mul, coe_txScalar, coe_scalarGSpin_mul]
      rw [hsc, smul_mul_assoc, mul_smul_comm] at hX
      exact smul_right_injective (CliffordAlgebra d.QW) c.ne_zero hX
    exact isLieAbelian_iff_forall_commute.1 ht.1.2
      X₁ (mem_lieCentralizer.2 ⟨h₁, hct hc₁⟩)
      X₂ (mem_lieCentralizer.2 ⟨h₂, hct hc₂⟩)
  · -- Step 3: compact centralizer modulo `F^×` via transport along `txConjV`.
    obtain ⟨C, hC, hCs⟩ := d.exists_isCompact_of_mem_txEllRegSet x ht
    refine ⟨Subtype.val '' C, hC.image continuous_subtypeVal, fun s hs => ?_⟩
    have hcomm_c : Commute s (d.txScalar x c) :=
      Subtype.ext (scalarGSpin_commute d.QW c (s : ↥(GSpin d.QW))).symm.eq
    have hst : Commute s t := by
      change s * t = t * s
      have hmul : d.txScalar x c * (s * t) = d.txScalar x c * (t * s) := by
        calc d.txScalar x c * (s * t) = s * (d.txScalar x c * t) := by
              rw [← mul_assoc, ← hcomm_c.eq, mul_assoc]
          _ = (d.txScalar x c * t) * s := hs.eq
          _ = d.txScalar x c * (t * s) := by rw [mul_assoc]
      exact mul_left_cancel hmul
    obtain ⟨k, hk, a, hka⟩ := hCs s hst
    exact ⟨(k : ↥(GSpin d.QW)), ⟨k, hk, rfl⟩, a, congrArg Subtype.val hka⟩

private theorem txScalar_mul_mem_txEllRegSet_iff (c : Fˣ) (t : ↥(d.torusOf x)) :
    d.txScalar x c * t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  refine ⟨fun h => ?_, d.txScalar_mul_mem_txEllRegSet_of x c⟩
  have h1 := d.txScalar_mul_mem_txEllRegSet_of x c⁻¹ h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h1

private theorem conj_isReadPoint_of {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (w : ↥(d.centralizerModAG (d.diag x))) {y : ↥d.G} (hy : d.IsReadPoint hx y) :
    d.IsReadPoint hx ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) := by
  obtain ⟨⟨g', t₁, t₂⟩, rfl, hg', ht₁, ht₂⟩ := hy
  refine ⟨(d.fixConj hx w g',
      (d.txConj ⟨d.fst (w : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⟩ t₁,
        d.txConjV x (d.snd_conj_incl_eq x w) t₂)),
    (d.centProd_conj_of_mem_centralizerModAG hx w g' t₁ t₂).symm,
    (d.fixConj_mem_regularSet_iff hx w g').2 hg',
    (d.txConj_mem_txEllRegSet_iff x _ t₁).2 ht₁,
    (d.txConjV_mem_txEllRegSet_iff x _ t₂).2 ht₂⟩

/-- Conjugation by `w ∈ Z̃_G(diag x)` preserves `IsReadPoint`. -/
theorem conj_isReadPoint_iff {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (w : ↥(d.centralizerModAG (d.diag x))) (y : ↥d.G) :
    d.IsReadPoint hx ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) ↔ d.IsReadPoint hx y := by
  refine ⟨fun h => ?_, d.conj_isReadPoint_of hx w⟩
  have h1 := d.conj_isReadPoint_of hx w⁻¹ h
  rwa [show ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G) *
      ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) *
      ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G)⁻¹ = y by
    change (w : ↥d.G)⁻¹ * ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) * ((w : ↥d.G)⁻¹)⁻¹ = y
    group] at h1

private theorem scalarPair_mul_isReadPoint_of {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (c₁ c₂ : Fˣ) {y : ↥d.G}
    (hy : d.IsReadPoint hx y) : d.IsReadPoint hx (d.scalarPair c₁ c₂ * y) := by
  obtain ⟨⟨g', t₁, t₂⟩, rfl, hg', ht₁, ht₂⟩ := hy
  refine ⟨(g', (d.txScalar x c₁ * t₁, d.txScalar x c₂ * t₂)),
    (scalarPair_mul_centProd hx c₁ c₂ g' t₁ t₂).symm, hg',
    (d.txScalar_mul_mem_txEllRegSet_iff x c₁ t₁).2 ht₁,
    (d.txScalar_mul_mem_txEllRegSet_iff x c₂ t₂).2 ht₂⟩

/-- Multiplication by a scalar pair preserves `IsReadPoint`. -/
theorem scalarPair_mul_isReadPoint_iff {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (c₁ c₂ : Fˣ) (y : ↥d.G) :
    d.IsReadPoint hx (d.scalarPair c₁ c₂ * y) ↔ d.IsReadPoint hx y := by
  refine ⟨fun h => ?_, d.scalarPair_mul_isReadPoint_of hx c₁ c₂⟩
  have h1 := d.scalarPair_mul_isReadPoint_of hx c₁⁻¹ c₂⁻¹ h
  have hinv : d.scalarPair c₁⁻¹ c₂⁻¹ * (d.scalarPair c₁ c₂ * y) = y := by
    rw [← mul_assoc, scalarPair_mul_scalarPair, inv_mul_cancel, inv_mul_cancel,
      d.scalarPair_one_one, one_mul]
  rwa [hinv] at h1

/-! ### Realizing `txConjV` as `GSpin.isomAut Ψ` for semisimple `x` -/

/-- For semisimple `x` and `v ∈ GSpin(V)` with `v incl(x) v⁻¹ = c incl(x)`, `P(v)` sends
`(w'', 0)` (`w'' ∈ movedSub x`) into `movedSub x × {0}`. -/
private theorem specP_inl_movedSub_mem
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {w'' : Fin d.m → F} (hw'' : w'' ∈ movedSub x) :
    (specP d.QV v (w'', 0)).1 ∈ movedSub x ∧ (specP d.QV v (w'', 0)).2 = 0 := by
  have hPv_fix : ∀ u ∈ fixedSub (d.incl x), specP d.QV v⁻¹ u ∈ fixedSub (d.incl x) :=
    fun u hu => specP_mem_fixedSub_of_specP_conj
      (specP_inv_conj_eq_of_specP_conj (specP_conj_eq_of_eq_scalarGSpin_mul hv)) hu
  have horth : ∀ u ∈ fixedSub (d.incl x), bform d.QV u (specP d.QV v (w'', 0)) = 0 := by
    intro u hu
    rw [← specP_inv_apply_apply v u, bform_specP]
    have hu' := hPv_fix u hu
    rcases hv_eq : specP d.QV v⁻¹ u with ⟨w', z'⟩
    rw [hv_eq] at hu'
    have hw' : w' ∈ fixedSub x := (d.mem_fixedSub_incl_iff x w' z').1 hu'
    rw [d.bform_QV_apply, fixedSub_orthogonal_movedSub x w' hw' w'' hw'', map_zero, add_zero]
  have hsnd : (specP d.QV v (w'', 0)).2 = 0 := by
    refine d.eq_zero_of_bform_QZ_eq_zero fun z => ?_
    have h0 := horth (0, z) ((d.mem_fixedSub_incl_iff x 0 z).2 (Submodule.zero_mem _))
    rw [d.bform_QV_apply, map_zero, LinearMap.zero_apply, zero_add, bform_comm] at h0
    exact h0
  have hfst : (specP d.QV v (w'', 0)).1 ∈ movedSub x := by
    have hc := isCompl_fixedSub_movedSub_of_isSS x hss
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ :=
      Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
        (specP d.QV v (w'', 0)).1 ∈ fixedSub x ⊔ movedSub x)
    have hw₁_zero : w₁ = 0 := by
      refine (isNondeg_iff d.QW).1 d.nondeg w₁ fun u => ?_
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
        Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
          u ∈ fixedSub x ⊔ movedSub x)
      rw [map_add, fixedSub_orthogonal_movedSub x w₁ hw₁ u₂ hu₂, add_zero]
      have h0 := horth (u₁, 0) ((d.mem_fixedSub_incl_iff x u₁ 0).2 hu₁)
      rw [d.bform_QV_apply, map_zero, LinearMap.zero_apply, add_zero, ← hsum, map_add,
        fixedSub_orthogonal_movedSub x u₁ hu₁ w₂ hw₂, add_zero, bform_comm] at h0
      exact h0
    rw [← hsum, hw₁_zero, zero_add]
    exact hw₂
  exact ⟨hfst, hsnd⟩

/-- Linear equivalence `W'_x × W''_x ≃ₗ[F] W` for semisimple `x`. -/
private def splitFixMoved
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (↥(fixedSub x) × ↥(movedSub x)) ≃ₗ[F] (Fin d.m → F) :=
  Submodule.prodEquivOfIsCompl (fixedSub x) (movedSub x) (isCompl_fixedSub_movedSub_of_isSS x hss)

private theorem splitFixMoved_apply
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (p : ↥(fixedSub x) × ↥(movedSub x)) :
    d.splitFixMoved x hss p = p.1.val + p.2.val := rfl

private theorem splitFixMoved_symm_fixedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {w : Fin d.m → F} (hw : w ∈ fixedSub x) :
    (d.splitFixMoved x hss).symm w = (⟨w, hw⟩, 0) := by
  apply (d.splitFixMoved x hss).injective
  rw [LinearEquiv.apply_symm_apply, d.splitFixMoved_apply]
  exact (add_zero w).symm

private theorem splitFixMoved_symm_movedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {w : Fin d.m → F} (hw : w ∈ movedSub x) :
    (d.splitFixMoved x hss).symm w = (0, ⟨w, hw⟩) := by
  apply (d.splitFixMoved x hss).injective
  rw [LinearEquiv.apply_symm_apply, d.splitFixMoved_apply]
  exact (zero_add w).symm

/-- The isometry of `(W, Q_W)` acting as `id` on `W'_x = fixedSub x` and as `P(v)` on
`W''_x = movedSub x` (for semisimple `x` and `v incl(x) v⁻¹ = c incl(x)`). -/
private def txConjVIso
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    d.QW.IsometryEquiv d.QW := by
  -- Step 1: projections onto `W'_x = fixedSub x` and `W''_x = movedSub x`.
  let S := d.splitFixMoved x hss
  let p₁ : (Fin d.m → F) →ₗ[F] Fin d.m → F :=
    (fixedSub x).subtype.comp
      ((LinearMap.fst F ↥(fixedSub x) ↥(movedSub x)).comp S.symm.toLinearMap)
  let p₂ : (Fin d.m → F) →ₗ[F] Fin d.m → F :=
    (movedSub x).subtype.comp
      ((LinearMap.snd F ↥(fixedSub x) ↥(movedSub x)).comp S.symm.toLinearMap)
  -- Step 2: define `act u` (`id` on `W'_x`, `P(u)` on `W''_x`) and check `act u⁻¹ ∘ act u = id`.
  let act (u : ↥(GSpin d.QV)) : (Fin d.m → F) →ₗ[F] Fin d.m → F :=
    p₁ + ((LinearMap.fst F (Fin d.m → F) d.Z).comp
      ((specP d.QV u : d.V →ₗ[F] d.V).comp (LinearMap.inl F (Fin d.m → F) d.Z))).comp p₂
  have hp1_mem : ∀ w, p₁ w ∈ fixedSub x := fun w => (S.symm w).1.property
  have hp2_mem : ∀ w, p₂ w ∈ movedSub x := fun w => (S.symm w).2.property
  have hsum : ∀ w, p₁ w + p₂ w = w := fun w =>
    (d.splitFixMoved_apply x hss (S.symm w)).symm.trans (S.apply_symm_apply w)
  have hp1_fix : ∀ w ∈ fixedSub x, p₁ w = w := fun w hw => by
    change (S.symm w).1.val = w
    rw [d.splitFixMoved_symm_fixedSub x hss hw]
  have hp2_fix : ∀ w ∈ fixedSub x, p₂ w = 0 := fun w hw => by
    change (S.symm w).2.val = 0
    rw [d.splitFixMoved_symm_fixedSub x hss hw]; rfl
  have hp2_mov : ∀ w ∈ movedSub x, p₂ w = w := fun w hw => by
    change (S.symm w).2.val = w
    rw [d.splitFixMoved_symm_movedSub x hss hw]
  have hp1_mov : ∀ w ∈ movedSub x, p₁ w = 0 := fun w hw => by
    change (S.symm w).1.val = 0
    rw [d.splitFixMoved_symm_movedSub x hss hw]; rfl
  have hvi := d.conj_inv_of_conj_incl x hv
  have hact_comp : ∀ (u₁ u₂ : ↥(GSpin d.QV)) (c₁ : Fˣ)
      (_ : u₁ * d.incl x * u₁⁻¹ = scalarGSpin d.QV c₁ * d.incl x),
      u₂ = u₁⁻¹ → ∀ w, act u₂ (act u₁ w) = w := by
    intro u₁ u₂ c₁ hu₁ rfl w
    obtain ⟨hm, hz⟩ := d.specP_inl_movedSub_mem x hss hu₁ (hp2_mem w)
    have hspec : ((specP d.QV u₁ (p₂ w, 0)).1, (0 : d.Z)) = specP d.QV u₁ (p₂ w, 0) :=
      Prod.ext rfl hz.symm
    have h1 : act u₁ w = p₁ w + (specP d.QV u₁ (p₂ w, 0)).1 := rfl
    rw [h1, map_add]
    have ha1 : act u₁⁻¹ (p₁ w) = p₁ w := by
      change p₁ (p₁ w) + (specP d.QV u₁⁻¹ (p₂ (p₁ w), 0)).1 = p₁ w
      rw [hp1_fix _ (hp1_mem w), hp2_fix _ (hp1_mem w)]
      have h0 : specP d.QV u₁⁻¹ ((0 : Fin d.m → F), (0 : d.Z)) = 0 := map_zero _
      rw [h0]; exact add_zero _
    have ha2 : act u₁⁻¹ ((specP d.QV u₁ (p₂ w, 0)).1) = p₂ w := by
      change p₁ (specP d.QV u₁ (p₂ w, 0)).1 +
        (specP d.QV u₁⁻¹ (p₂ (specP d.QV u₁ (p₂ w, 0)).1, 0)).1 = p₂ w
      rw [hp1_mov _ hm, hp2_mov _ hm, zero_add, hspec, specP_inv_apply_specP]
    rw [ha1, ha2, hsum w]
  -- Step 3: assemble the isometry equivalence (`Q_W` is preserved since `W'_x ⊥ W''_x`).
  exact
    { toFun := act v
      invFun := act v⁻¹
      map_add' := map_add (act v)
      map_smul' := map_smul (act v)
      left_inv := hact_comp v v⁻¹ c hv rfl
      right_inv := hact_comp v⁻¹ v c⁻¹ hvi (inv_inv v).symm
      map_app' := fun w => by
        obtain ⟨hm, hz⟩ := d.specP_inl_movedSub_mem x hss hv (hp2_mem w)
        have hspec : ((specP d.QV v (p₂ w, 0)).1, (0 : d.Z)) = specP d.QV v (p₂ w, 0) :=
          Prod.ext rfl hz.symm
        have horth1 : QuadraticMap.polar d.QW (p₁ w) (p₂ w) = 0 :=
          polar_fixedSub_movedSub x (hp1_mem w) (hp2_mem w)
        have horth2 : QuadraticMap.polar d.QW (p₁ w) (specP d.QV v (p₂ w, 0)).1 = 0 :=
          polar_fixedSub_movedSub x (hp1_mem w) hm
        have hQ2 : d.QW (specP d.QV v (p₂ w, 0)).1 = d.QW (p₂ w) := by
          have hV := (specPIso v).map_app (p₂ w, (0 : d.Z))
          change d.QV (specP d.QV v (p₂ w, (0 : d.Z))) = d.QV (p₂ w, (0 : d.Z)) at hV
          rw [← hspec] at hV
          simpa [GGPData.QV] using hV
        conv_rhs => rw [← hsum w]
        have hadd : ∀ a b : Fin d.m → F,
            d.QW (a + b) = d.QW a + d.QW b + QuadraticMap.polar d.QW a b := fun a b => by
          simp [QuadraticMap.polar]
        change d.QW (p₁ w + (specP d.QV v (p₂ w, 0)).1) = d.QW (p₁ w + p₂ w)
        rw [hadd, hadd, horth2, horth1, hQ2] }

private theorem txConjVIso_apply_fixedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {w : Fin d.m → F} (hw : w ∈ fixedSub x) :
    d.txConjVIso x hss hv w = w := by
  change ((d.splitFixMoved x hss).symm w).1.val +
    (specP d.QV v (((d.splitFixMoved x hss).symm w).2.val, 0)).1 = w
  rw [d.splitFixMoved_symm_fixedSub x hss hw]
  have h0 : specP d.QV v ((0 : Fin d.m → F), (0 : d.Z)) = 0 := map_zero _
  change w + (specP d.QV v ((0 : Fin d.m → F), (0 : d.Z))).1 = w
  rw [h0]
  exact add_zero w

private theorem txConjVIso_inl_movedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {w : Fin d.m → F} (hw : w ∈ movedSub x) :
    (d.txConjVIso x hss hv w, (0 : d.Z)) = specP d.QV v (w, 0) := by
  have h1 : d.txConjVIso x hss hv w = (specP d.QV v (w, 0)).1 := by
    change ((d.splitFixMoved x hss).symm w).1.val +
      (specP d.QV v (((d.splitFixMoved x hss).symm w).2.val, 0)).1 = _
    rw [d.splitFixMoved_symm_movedSub x hss hw]
    simp
  rw [h1]
  exact Prod.ext rfl (d.specP_inl_movedSub_mem x hss hv hw).2.symm

/-- `txConjVIso` commutes with `P(x)`. -/
private theorem txConjVIso_comm_specP
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (w : Fin d.m → F) :
    d.txConjVIso x hss hv (specP d.QW x w) = specP d.QW x (d.txConjVIso x hss hv w) := by
  have hc := isCompl_fixedSub_movedSub_of_isSS x hss
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ :=
    Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
      w ∈ fixedSub x ⊔ movedSub x)
  rw [map_add, map_add, map_add, map_add]
  congr 1
  · have h1 : specP d.QW x w₁ = w₁ := (GSpinGGP.mem_fixedSub_iff x w₁).1 hw₁
    rw [h1, d.txConjVIso_apply_fixedSub x hss hv hw₁, h1]
  · have hw₂' : specP d.QW x w₂ ∈ movedSub x := d.specP_mem_movedSub (d.self_mem_torusOf x) hw₂
    have hcommV := specP_conj_eq_of_eq_scalarGSpin_mul hv
    have hV : (d.txConjVIso x hss hv (specP d.QW x w₂), (0 : d.Z)) =
        (specP d.QW x (d.txConjVIso x hss hv w₂), (0 : d.Z)) := by
      rw [d.txConjVIso_inl_movedSub x hss hv hw₂',
        show (specP d.QW x w₂, (0 : d.Z)) = specP d.QV (d.incl x) (w₂, 0) by
          simp [specP_incl_inl],
        show specP d.QV v (specP d.QV (d.incl x) (w₂, 0)) =
          specP d.QV (d.incl x) (specP d.QV v (w₂, 0)) by
          have hfun := LinearEquiv.congr_fun hcommV (specP d.QV v (w₂, 0))
          rw [specP_mul_apply, specP_mul_apply, specP_inv_apply_specP] at hfun
          exact hfun,
        ← d.txConjVIso_inl_movedSub x hss hv hw₂, specP_incl_inl]
    exact congrArg Prod.fst hV

/-- For semisimple `x`, the restriction of `d.QW` to `W''_x = movedSub x` is nondegenerate. -/
private theorem isNondeg_movedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    IsNondeg (d.QW.comp (movedSub x).subtype) := by
  have hc := isCompl_fixedSub_movedSub_of_isSS x hss
  rw [isNondeg_iff]
  intro a ha
  apply Subtype.ext
  refine (isNondeg_iff d.QW).1 d.nondeg a.val fun u => ?_
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
    Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
      u ∈ fixedSub x ⊔ movedSub x)
  rw [map_add, bform_comm d.QW a.val u₁, fixedSub_orthogonal_movedSub x u₁ hu₁ a.val a.property,
    zero_add]
  exact ha ⟨u₂, hu₂⟩

/-- **Exact identification**: for semisimple `x`, `txConjV x hv` is literally the restriction of
`GSpin.isomAut d.nondeg (txConjVIso x hss hv)` to `T_x(F)`! -/
private theorem coe_txConjV_eq_isomAut
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    ((d.txConjV x hv t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) =
      GSpin.isomAut d.nondeg (d.txConjVIso x hss hv) (t : ↥(GSpin d.QW)) := by
  -- Step 1: `t ∈ T_x` fixes `W'_x = (W''_x)^⊥`, so `t = GSpin.map j'' t''` for `t''`.
  let j'' : (d.QW.comp (movedSub x).subtype) →qᵢ d.QW :=
    { toLinearMap := (movedSub x).subtype, map_app' := fun _ => rfl }
  have hj'' : IsNondeg (d.QW.comp (movedSub x).subtype) := d.isNondeg_movedSub x hss
  have ht_orth : ∀ u, (∀ w : ↥(movedSub x), QuadraticMap.polar d.QW (j'' w) u = 0) →
      specP d.QW (t : ↥(GSpin d.QW)) u = u := by
    intro u hu
    have hc := isCompl_fixedSub_movedSub_of_isSS x hss
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
      Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
        u ∈ fixedSub x ⊔ movedSub x)
    have hu₂_zero : u₂ = 0 := by
      have h1 : (⟨u₂, hu₂⟩ : ↥(movedSub x)) = 0 := by
        refine (isNondeg_iff _).1 hj'' ⟨u₂, hu₂⟩ fun w => ?_
        have hpw := hu w
        rw [polar_eq_two_mul_bform, mul_eq_zero] at hpw
        have hbw : bform d.QW w.val (u₁ + u₂) = 0 :=
          hpw.resolve_left (by exact Invertible.ne_zero (2 : F))
        rw [map_add, bform_comm d.QW w.val u₁,
          fixedSub_orthogonal_movedSub x u₁ hu₁ w.val w.property, zero_add, bform_comm] at hbw
        exact hbw
      exact congrArg Subtype.val h1
    rw [hu₂_zero, add_zero]
    exact t.property.2 u₁ hu₁
  obtain ⟨t'', ht''⟩ := mem_range_map_of_fixes_orth d.nondeg j'' hj'' ht_orth
  -- Step 2: compare the two `F`-algebra homs `C(W''_x) → C(V)` on generators `ι(w'')`.
  set j := QuadraticMap.Isometry.inl d.QW d.QZ
  let Ψ := d.txConjVIso x hss hv
  have halg : (CliffordAlgebra.map j).comp
      ((CliffordAlgebra.map Ψ.toIsometry).comp (CliffordAlgebra.map j'')) =
      (gspinConjAlgEquiv v).toAlgHom.comp
        ((CliffordAlgebra.map j).comp (CliffordAlgebra.map j'')) := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro w''
    change CliffordAlgebra.ι d.QV (Ψ w''.val, 0) =
      ((v : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * CliffordAlgebra.ι d.QV (w''.val, 0) *
        (((v : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
    rw [d.txConjVIso_inl_movedSub x hss hv w''.property]
    exact ι_specP v (w''.val, 0)
  -- Step 3: evaluate at `t''` and cancel `d.incl`.
  apply d.incl_injective
  rw [d.incl_txConjV x hv t, ← ht'']
  apply Subtype.ext; apply Units.ext
  let Q'' := d.QW.comp (movedSub x).subtype
  have hval := congrArg (fun f => f (((t'' : (CliffordAlgebra Q'')ˣ) : CliffordAlgebra Q''))) halg
  change ((v : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
      CliffordAlgebra.map j (CliffordAlgebra.map j''
        (((t'' : (CliffordAlgebra Q'')ˣ) : CliffordAlgebra Q''))) *
      (((v : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
    CliffordAlgebra.map j (CliffordAlgebra.map Ψ.toIsometry (CliffordAlgebra.map j''
      (((t'' : (CliffordAlgebra Q'')ˣ) : CliffordAlgebra Q''))))
  exact hval.symm

/-! ### Strong cuspidality on `T_x` under `txConj` and `txConjV` -/

/-- Generic helper: if `e : T_x ≃ₜ* T_x` is the restriction of `GSpin.isomAut d.nondeg φ` for an
isometry `φ` commuting with `P(x)`, then `e` preserves `IsTxStronglyCuspidal`. -/
private theorem isTxStronglyCuspidal_comp_of_isomAut (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w))
    (e : ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x))
    (he : ∀ t : ↥(d.torusOf x), (e t : ↥(GSpin d.QW)) = GSpin.isomAut d.nondeg φ t.val)
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ e) := by
  intro Fl hFl p hp
  let Fl' := Fl.map φ
  have hspec_x : specP d.QW (GSpin.isomMulEquiv d.nondeg φ x) = specP d.QW x := by
    apply LinearEquiv.ext
    intro w
    have h1 := specP_isomMulEquiv d.nondeg φ x (φ.symm w)
    rw [φ.apply_symm_apply] at h1
    rw [h1, hφx (φ.symm w), φ.apply_symm_apply]
  have hFl'_x : d.IsXStableFlag x Fl' := by
    have h1 : GSpin.isomMulEquiv d.nondeg φ x ∈ flagStab Fl' :=
      (isomMulEquiv_mem_flagStab_map_iff d.nondeg φ Fl x).2 hFl.1
    intro i
    have hi := h1 i
    rwa [hspec_x] at hi
  have hFl'_prop : d.IsTxProperFlag x Fl' := by
    refine ⟨hFl'_x, fun hle => hFl.2 fun t ht => ?_⟩
    have h1 := hle (e ⟨t, ht⟩).property
    rw [he ⟨t, ht⟩] at h1
    exact (isomMulEquiv_mem_flagStab_map_iff d.nondeg φ Fl t).1 h1
  have hp' : e p ∈ d.txParabolic x Fl' := by
    rw [mem_txParabolic, he p]
    exact (isomMulEquiv_mem_flagStab_map_iff d.nondeg φ Fl p.val).2 (mem_txParabolic.1 hp)
  have hu_iff : ∀ u : ↥(d.torusOf x), e u ∈ d.txUnip x Fl' ↔ u ∈ d.txUnip x Fl := fun u => by
    rw [mem_txUnip, mem_txUnip, he u]
    exact isomMulEquiv_mem_flagUnip_map_iff d.nondeg φ Fl u.val
  let eU : ↥(d.txUnip x Fl) ≃ₜ* ↥(d.txUnip x Fl') :=
    { toFun := fun u => ⟨e u.val, (hu_iff u.val).2 u.property⟩
      invFun := fun u => ⟨e.symm u.val, (hu_iff (e.symm u.val)).1
        (by rw [e.apply_symm_apply]; exact u.property)⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.val)
      map_mul' := fun a b => Subtype.ext (map_mul e a.val b.val)
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtypeVal) _ }
  obtain ⟨hint, hzero⟩ := hf Fl' hFl'_prop (e p) hp'
  have hcomp : (fun u : ↥(d.txUnip x Fl) => (f ∘ e) (p * (u : ↥(d.torusOf x)))) =
      (fun u' : ↥(d.txUnip x Fl') => f (e p * (u' : ↥(d.torusOf x)))) ∘ eU :=
    funext fun u => by simp [eU, map_mul]
  rw [hcomp]
  refine ⟨(integrable_comp_cme_iff eU _).2 hint, ?_⟩
  exact (integral_comp_cme eU (fun u' : ↥(d.txUnip x Fl') =>
    f (e p * (u' : ↥(d.torusOf x))))).trans (by rw [hzero, smul_zero])

/-- `GSpin.isomAut d.nondeg (specPIso g) t = g * t * g⁻¹`. -/
private theorem isomAut_specPIso (g t : ↥(GSpin d.QW)) :
    GSpin.isomAut d.nondeg (specPIso g) t = g * t * g⁻¹ := by
  have halg : CliffordAlgebra.map (specPIso g).toIsometry = (gspinConjAlgEquiv g).toAlgHom := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change CliffordAlgebra.ι d.QW (specP d.QW g v) =
      ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * CliffordAlgebra.ι d.QW v *
        (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
    exact ι_specP g v
  apply Subtype.ext; apply Units.ext
  exact congrArg (fun f => f (((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))) halg

/-- `txConj g` preserves `IsTxStronglyCuspidal` on `T_x(F)`. -/
theorem isTxStronglyCuspidal_comp_txConj (g : ↥(d.pmNormalizer x))
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ d.txConj g) := by
  have hg_conj : ∀ w, specPIso (g : ↥(GSpin d.QW)) (specP d.QW x w) =
      specP d.QW x (specPIso (g : ↥(GSpin d.QW)) w) := by
    have hcomm : specP d.QW ((g : ↥(GSpin d.QW)) * x * (g : ↥(GSpin d.QW))⁻¹) = specP d.QW x := by
      rcases g.property with h | h
      · rw [h]
      · exact specP_conj_eq_of_eq_scalarGSpin_mul
          (h.trans (scalarGSpin_commute d.QW (-1) x).symm.eq)
    intro w
    have hfun := LinearEquiv.congr_fun hcomm (specP d.QW (g : ↥(GSpin d.QW)) w)
    rw [specP_mul_apply, specP_mul_apply, specP_inv_apply_specP] at hfun
    exact hfun
  exact d.isTxStronglyCuspidal_comp_of_isomAut x (specPIso (g : ↥(GSpin d.QW))) hg_conj
    (d.txConj g) (fun t => (d.isomAut_specPIso (g : ↥(GSpin d.QW)) t.val).symm) hf

/-- `txConjV` preserves `IsTxStronglyCuspidal` on `T_x(F)` (for semisimple `x`). -/
theorem isTxStronglyCuspidal_comp_txConjV
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ d.txConjV x hv) :=
  d.isTxStronglyCuspidal_comp_of_isomAut x (d.txConjVIso x hss hv)
    (d.txConjVIso_comm_specP x hss hv) (d.txConjV x hv) (d.coe_txConjV_eq_isomAut x hss hv) hf

section Ultrametric

variable [IsUltrametricDist F]

omit [LocalField F] [IsUltrametricDist F] in
/-- `cliffTrace` is invariant under any `F`-algebra automorphism of `CliffordAlgebra Q`. -/
private theorem cliffTrace_algEquiv {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {Q : QuadraticForm F V} (e : CliffordAlgebra Q ≃ₐ[F] CliffordAlgebra Q)
    (a : CliffordAlgebra Q) : cliffTrace Q (e a) = cliffTrace Q a := by
  have hmul : LinearMap.mulLeft F (e a) =
      e.toLinearMap ∘ₗ LinearMap.mulLeft F a ∘ₗ e.symm.toLinearMap := by
    ext y
    change e a * y = e (a * e.symm y)
    rw [map_mul, e.apply_symm_apply]
  change LinearMap.trace F (CliffordAlgebra Q) (LinearMap.mulLeft F (e a)) =
    LinearMap.trace F (CliffordAlgebra Q) (LinearMap.mulLeft F a)
  rw [hmul]
  exact LinearMap.trace_conj' (LinearMap.mulLeft F a) e.toLinearEquiv

omit [LocalField F] [IsUltrametricDist F] in
/-- `cliffTraceBilin` is invariant under any `F`-algebra automorphism of `CliffordAlgebra Q`. -/
private theorem cliffTraceBilin_algEquiv {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {Q : QuadraticForm F V} (e : CliffordAlgebra Q ≃ₐ[F] CliffordAlgebra Q)
    (X Y : CliffordAlgebra Q) : cliffTraceBilin Q (e X) (e Y) = cliffTraceBilin Q X Y := by
  rw [cliffTraceBilin_apply, cliffTraceBilin_apply, ← map_mul, cliffTrace_algEquiv]

/-- General `exp`-chart Haar preservation for an `F`-algebra automorphism `e : A ≃ₐ[F] A`
(parallel to `map_eq_of_expA_conj`). -/
private theorem map_eq_of_expA_algEquiv {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A]
    {𝓗 : Type*} [Group 𝓗] [TopologicalSpace 𝓗] [IsTopologicalGroup 𝓗]
    (j : 𝓗 →* Aˣ) (hj : Topology.IsEmbedding fun h => ((j h : Aˣ) : A))
    (Z : Subgroup 𝓗) [Z.Normal]
    (hZ : ∀ h, h ∈ Z ↔ ((j h : Aˣ) : A) ∈ Set.range (algebraMap F A))
    (hscal : ∀ c : F, c ≠ 0 → ∃ h, ((j h : Aˣ) : A) = algebraMap F A c)
    (𝔤 : Submodule F A) (h𝔤 : ∀ t : F, algebraMap F A t ∈ 𝔤 → t = 0)
    (hexp : ∀ᶠ X in 𝓝 (0 : A), X ∈ 𝔤 → ∃ h, ((j h : Aˣ) : A) = expA F X)
    (hlog : ∀ᶠ W in 𝓝 (0 : A), ∀ h, ((j h : Aˣ) : A) = expA F W →
      ∃ t : F, W - algebraMap F A t ∈ 𝔤)
    [T2Space (𝓗 ⧸ Z)] [LocallyCompactSpace (𝓗 ⧸ Z)] [SecondCountableTopology (𝓗 ⧸ Z)]
    [MeasurableSpace (𝓗 ⧸ Z)] [BorelSpace (𝓗 ⧸ Z)]
    (μK : Measure (𝓗 ⧸ Z)) [μK.IsHaarMeasure]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [SecondCountableTopology 𝔤] [LocallyCompactSpace 𝔤]
    (φ : 𝓗 ⧸ Z ≃ₜ* 𝓗 ⧸ Z) (e : A ≃ₐ[F] A)
    (hφ : ∀ h h' : 𝓗, ((j h' : Aˣ) : A) = e ((j h : Aˣ) : A) → φ (h : 𝓗 ⧸ Z) = h')
    (𝔸 : 𝔤 ≃ₗ[F] 𝔤) (h𝔸 : ∀ X : 𝔤, (𝔸 X : A) = e X)
    (h𝔸μ : ∀ μ : Measure 𝔤, μ.IsAddHaarMeasure → MeasurePreserving 𝔸 μ μ) :
    μK.map φ = μK := by
  let _ := isTopologicalRing_of_moduleTopology F A
  obtain ⟨μ, hμ, Φ, U, hUo, hU0, hΦc, hΦn, hΦU, hμS⟩ :=
    exists_expA_chart j hj Z hZ hscal 𝔤 h𝔤 hexp hlog μK
  have h𝔸m := h𝔸μ μ hμ
  have h𝔸symm : ∀ Y : 𝔤, (𝔸.symm Y : A) = e.symm Y := fun Y => by
    have h1 := h𝔸 (𝔸.symm Y)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [h1, AlgEquiv.symm_apply_apply]
  have hc𝔸 : Continuous 𝔸 := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ 𝔸 : 𝔤 → A) = e.toLinearMap ∘ Subtype.val := funext fun Y => h𝔸 Y
    rw [this]
    exact (IsModuleTopology.continuous_of_linearMap e.toLinearMap).comp continuous_subtypeVal
  have hc𝔸s : Continuous 𝔸.symm := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ 𝔸.symm : 𝔤 → A) = e.symm.toLinearMap ∘ Subtype.val :=
      funext fun Y => h𝔸symm Y
    rw [this]
    exact (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).comp continuous_subtypeVal
  let 𝔸' : 𝔤 ≃ₜ+ 𝔤 := ⟨𝔸.toAddEquiv, hc𝔸, hc𝔸s⟩
  refine Measure.map_eq_of_chart_conj μK μ φ Φ U hUo hU0 hΦc hΦn hμS 𝔸' h𝔸m ?_
  intro X hX hAX
  obtain ⟨h, hh, hΦh⟩ := hΦU X hX
  obtain ⟨h', hh', hΦh'⟩ := hΦU (𝔸 X) hAX
  rw [hΦh]
  change φ (h : 𝓗 ⧸ Z) = Φ (𝔸 X)
  rw [hΦh']
  refine hφ h h' ?_
  rw [hh', hh, h𝔸]
  exact (map_expA_of_leftInverse e.toLinearMap e.symm.toLinearMap
    (fun n => map_pow e (X : A) n) (fun n => e.symm_apply_apply _)).symm

/-- **`txConjVQuot` preserves `txQuotMeasure x` (`dt / d_c a` on `T_x(F)/F^×`)** for semisimple
`x` (via `CliffordAlgebra.equivOfIsometry (txConjVIso x hss hv)` and `map_eq_of_expA_algEquiv`,
parallel to `map_txConjQuot_txQuotMeasure`). -/
theorem map_txConjVQuot_txQuotMeasure
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    (d.txQuotMeasure x).map (d.txConjVQuot x hv) = d.txQuotMeasure x := by
  set T := d.torusOf x
  let Ψ := d.txConjVIso x hss hv
  let e : CliffordAlgebra d.QW ≃ₐ[F] CliffordAlgebra d.QW := CliffordAlgebra.equivOfIsometry Ψ
  -- Step 1: `e` preserves `lieTxTraceless x` (via `map_mem_soSub` and `txConjVIso_comm_specP`).
  have he_mem : ∀ (u : ↥(GSpin d.QV)) (cu : Fˣ)
      (hu : u * d.incl x * u⁻¹ = scalarGSpin d.QV cu * d.incl x) {X : CliffordAlgebra d.QW},
      X ∈ d.lieTxTraceless x →
      CliffordAlgebra.equivOfIsometry (d.txConjVIso x hss hu) X ∈ d.lieTxTraceless x := by
    intro u cu hu X hX
    let Ψu := d.txConjVIso x hss hu
    let eu := CliffordAlgebra.equivOfIsometry Ψu
    have hso : eu X ∈ soSub d.QW := map_mem_soSub d.nondeg Ψu.toIsometry hX.2
    refine ⟨⟨hso.1, ?_, fun w hw => ?_⟩, hso⟩
    · have hex : eu (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
          (((GSpin.isomAut d.nondeg Ψu x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := rfl
      have hcomm_x : GSpin.isomAut d.nondeg Ψu x = scalarGSpin d.QW cu * x := by
        have hspec : specP d.QW (GSpin.isomAut d.nondeg Ψu x) = specP d.QW x := by
          apply LinearEquiv.ext
          intro w
          have h1 := specP_isomMulEquiv d.nondeg Ψu x (Ψu.symm w)
          rw [Ψu.apply_symm_apply] at h1
          change specP d.QW (GSpin.isomMulEquiv d.nondeg Ψu x) w = specP d.QW x w
          rw [h1, d.txConjVIso_comm_specP x hss hu (Ψu.symm w), Ψu.apply_symm_apply]
        obtain ⟨a, ha⟩ := exists_eq_mul_scalarGSpin_of_specP_eq d.nondeg hspec
        have hx' : GSpin.isomAut d.nondeg Ψu x = scalarGSpin d.QW a * x :=
          ha.trans (scalarGSpin_commute d.QW a x).symm.eq
        have ha_eq : a = cu := by
          have h1 := d.coe_txConjV_eq_isomAut x hss hu ⟨x, d.self_mem_torusOf x⟩
          have h2 := d.incl_txConjV x hu ⟨x, d.self_mem_torusOf x⟩
          rw [h1, hx', map_mul, incl_scalarGSpin] at h2
          exact scalarGSpin_injective d.QV (mul_right_cancel (h2.trans hu))
        rwa [ha_eq] at hx'
      have h2 := congrArg eu hX.1.2.1
      rw [map_mul, map_mul, hex, hcomm_x, coe_scalarGSpin_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc] at h2
      exact smul_right_injective (CliffordAlgebra d.QW) cu.ne_zero h2
    · apply CliffordAlgebra.ι_injective d.QW
      rw [ι_adV hso.1, map_zero]
      have hw' : CliffordAlgebra.ι d.QW w = eu (CliffordAlgebra.ι d.QW w) := by
        change _ = CliffordAlgebra.ι d.QW (Ψu w)
        rw [d.txConjVIso_apply_fixedSub x hss hu hw]
      rw [hw', ← map_mul, ← map_mul, ← map_sub]
      have h0 : X * CliffordAlgebra.ι d.QW w - CliffordAlgebra.ι d.QW w * X = 0 := by
        rw [← ι_adV hX.1.1, hX.1.2.2 w hw, map_zero]
      rw [h0, map_zero]
  have hvi := d.conj_inv_of_conj_incl x hv
  have hΨinv : (d.txConjVIso x hss hvi).toIsometry = Ψ.symm.toIsometry := by
    apply QuadraticMap.Isometry.ext
    intro w
    rfl
  let 𝔸 : ↥(d.lieTxTraceless x) ≃ₗ[F] ↥(d.lieTxTraceless x) :=
    { toFun := fun X => ⟨e X.val, he_mem v c hv X.property⟩
      invFun := fun X => ⟨e.symm X.val, by
        have := he_mem v⁻¹ c⁻¹ hvi X.property
        have heq : CliffordAlgebra.equivOfIsometry (d.txConjVIso x hss hvi) X.val = e.symm X.val :=
          congrArg (fun j => CliffordAlgebra.map j X.val) hΨinv
        rwa [heq] at this⟩
      map_add' := fun X Y => Subtype.ext (map_add e X.val Y.val)
      map_smul' := fun r X => Subtype.ext (map_smul e r X.val)
      left_inv := fun X => Subtype.ext (e.symm_apply_apply X.val)
      right_inv := fun X => Subtype.ext (e.apply_symm_apply X.val) }
  -- Step 2: set up the `expA` chart data on `T_x(F)/F^×` and apply `map_eq_of_expA_algEquiv`.
  let 𝔤 : Submodule F (CliffordAlgebra d.QW) := (d.lieTxTraceless x).toSubmodule
  have := submodule_isTopologicalAddGroup 𝔤
  have := submodule_isModuleTopology 𝔤
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔤
  let _ : MeasurableSpace ↥𝔤 := borel _
  have : BorelSpace ↥𝔤 := ⟨rfl⟩
  let j : ↥T →* (CliffordAlgebra d.QW)ˣ := (GSpin d.QW).subtype.comp T.subtype
  have hj : Topology.IsEmbedding
      fun t : ↥T => ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    d.isEmbedding_coe_subgroup_gspin T
  have hZ : ∀ t : ↥T, t ∈ d.scalarsIn T ↔
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
        Set.range (algebraMap F (CliffordAlgebra d.QW)) :=
    d.mem_scalarsIn_iff T
  have hscal : ∀ a : F, a ≠ 0 → ∃ t : ↥T,
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        algebraMap F (CliffordAlgebra d.QW) a :=
    fun a ha => ⟨⟨scalarGSpin d.QW (Units.mk0 a ha), d.scalar_mem_torusOf x _⟩, rfl⟩
  have h𝔤 : ∀ a : F, algebraMap F (CliffordAlgebra d.QW) a ∈ 𝔤 → a = 0 :=
    fun a ha => eq_zero_of_algebraMap_mem_soSub ha.2
  have hexp : ∀ᶠ X in 𝓝 (0 : CliffordAlgebra d.QW), X ∈ 𝔤 →
      ∃ t : ↥T, ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X := by
    obtain ⟨U₁, hU₁, h₁⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) d.QW
    filter_upwards [hU₁] with X hX hXT
    obtain ⟨g, hg⟩ := h₁ X hX hXT.1.1
    exact ⟨⟨g, mem_torusOf_of_expA_of_mem_lieTx hXT.1 hg⟩, hg⟩
  have hlog : ∀ᶠ W in 𝓝 (0 : CliffordAlgebra d.QW), ∀ t : ↥T,
      ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F W →
      ∃ a : F, W - algebraMap F (CliffordAlgebra d.QW) a ∈ 𝔤 := by
    filter_upwards [d.eventually_exists_sub_algebraMap_mem_soSub] with W hW t ht
    obtain ⟨a, hS, ha⟩ := hW t ht
    refine ⟨a, ⟨hS.1, (ha _ ?_).eq.symm, fun w hw => ?_⟩, hS⟩
    · exact congrArg (fun g : GSpin d.QW => ((g : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW)) (Subgroup.mem_centralizer_singleton_iff.1 t.property.1).symm
    · have e2 := ι_adV hS.1 w
      rw [(ha _ (commute_ι_of_specP_eq _ (t.property.2 w hw)).symm).eq, sub_self] at e2
      exact CliffordAlgebra.ι_injective d.QW (by rw [e2, map_zero])
  have hφ : ∀ t t' : ↥T, ((j t' : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      e ((j t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      d.txConjVQuot x hv (t : d.TorusQuot T) = t' := by
    intro t t' h
    change (d.txConjV x hv t : d.TorusQuot T) = t'
    congr 1
    apply hj.injective
    change (((d.txConjV x hv t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) = ((j t' : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
    rw [d.coe_txConjV_eq_isomAut x hss hv t, h]
    rfl
  have h𝔸μ : ∀ μ : Measure ↥𝔤, μ.IsAddHaarMeasure → MeasurePreserving 𝔸 μ μ := fun μ _ => by
    have hB := restrictForm_cliffTraceBilin_lieTxTraceless_nondegenerate (d := d) hss
    have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    exact LinearMap.BilinForm.measurePreserving_isometryGroup _
      ⟨𝔸, fun X Y => cliffTraceBilin_algEquiv e X.val Y.val⟩ hB.1 μ
  exact map_eq_of_expA_algEquiv j hj (d.scalarsIn T) hZ hscal 𝔤 h𝔤 hexp hlog (d.txQuotMeasure x)
    (d.txConjVQuot x hv) e hφ 𝔸 (fun _ => rfl) h𝔸μ

/-- `txConj g` preserves `TxScuspTestFn x χW`. -/
theorem comp_txConj_mem_txScuspTestFn (g : ↥(d.pmNormalizer x)) {χW : Fˣ →* Circle}
    {f : ↥(d.torusOf x) → ℂ} (hf : f ∈ d.TxScuspTestFn x χW) :
    f ∘ d.txConj g ∈ d.TxScuspTestFn x χW := by
  obtain ⟨hlc, hchi, ⟨C, hC, hsupp⟩, hsc⟩ := hf
  refine ⟨hlc.comp_continuous (d.txConj g).continuous, fun a t => ?_,
    ⟨(d.txConj g).symm '' C, hC.image (d.txConj g).symm.continuous, fun t ht => ?_⟩,
    d.isTxStronglyCuspidal_comp_txConj x g hsc⟩
  · change f (d.txConj g (d.txScalar x a * t)) = ↑(χW a)⁻¹ * f (d.txConj g t)
    rw [map_mul, txConj_scalarsIn g ⟨a, rfl⟩, hchi a]
  · obtain ⟨s, hs, k, hk, hsk⟩ := hsupp ht
    obtain ⟨a, rfl⟩ := hs
    refine ⟨d.txScalar x a, ⟨a, rfl⟩, (d.txConj g).symm k, ⟨k, hk, rfl⟩, ?_⟩
    apply (d.txConj g).injective
    rw [map_mul, txConj_scalarsIn g ⟨a, rfl⟩, (d.txConj g).apply_symm_apply]
    exact hsk

/-- `txConjV` preserves `TxScuspTestFn x χV` (for semisimple `x`). -/
theorem comp_txConjV_mem_txScuspTestFn
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {χV : Fˣ →* Circle} {f : ↥(d.torusOf x) → ℂ} (hf : f ∈ d.TxScuspTestFn x χV) :
    f ∘ d.txConjV x hv ∈ d.TxScuspTestFn x χV := by
  obtain ⟨hlc, hchi, ⟨C, hC, hsupp⟩, hsc⟩ := hf
  refine ⟨hlc.comp_continuous (d.txConjV x hv).continuous, fun a t => ?_,
    ⟨(d.txConjV x hv).symm '' C, hC.image (d.txConjV x hv).symm.continuous, fun t ht => ?_⟩,
    d.isTxStronglyCuspidal_comp_txConjV x hss hv hsc⟩
  · change f (d.txConjV x hv (d.txScalar x a * t)) = ↑(χV a)⁻¹ * f (d.txConjV x hv t)
    rw [map_mul, d.txConjV_txScalar x hv a, hchi a]
  · obtain ⟨s, hs, k, hk, hsk⟩ := hsupp ht
    obtain ⟨a, rfl⟩ := hs
    refine ⟨d.txScalar x a, ⟨a, rfl⟩, (d.txConjV x hv).symm k, ⟨k, hk, rfl⟩, ?_⟩
    apply (d.txConjV x hv).injective
    rw [map_mul, d.txConjV_txScalar x hv a, (d.txConjV x hv).apply_symm_apply]
    exact hsk

/-- **`txThetaEll x (f ∘ txConj g) = txThetaEll x f ∘ txConj g`** for semisimple `x`
(`integral_txConjQuot`). -/
theorem txThetaEll_comp_txConj
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (g : ↥(d.pmNormalizer x)) (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (f ∘ d.txConj g) t = d.txThetaEll x f (d.txConj g t) := by
  unfold txThetaEll
  have hfun : d.txOrbitFn x (f ∘ d.txConj g) t =
      fun q => d.txOrbitFn x f (d.txConj g t) (d.txConjQuot g q) := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H y =>
      rw [txConjQuot_mk, txOrbitFn_mk, txOrbitFn_mk]
      simp [map_mul, map_inv]
  rw [hfun]
  exact integral_txConjQuot hss g (d.txOrbitFn x f (d.txConj g t))

/-- **`txThetaEll x (f ∘ txConjV hv) = txThetaEll x f ∘ txConjV hv`** for semisimple `x`
(`map_txConjVQuot_txQuotMeasure`). -/
theorem txThetaEll_comp_txConjV
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (f ∘ d.txConjV x hv) t = d.txThetaEll x f (d.txConjV x hv t) := by
  unfold txThetaEll
  have hfun : d.txOrbitFn x (f ∘ d.txConjV x hv) t =
      fun q => d.txOrbitFn x f (d.txConjV x hv t) (d.txConjVQuot x hv q) := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H y =>
      change (f ∘ d.txConjV x hv) (y⁻¹ * t * y) = _
      have hmk : d.txConjVQuot x hv (y : d.TorusQuot (d.torusOf x)) =
          (d.txConjV x hv y : d.TorusQuot (d.torusOf x)) :=
        ContinuousMulEquiv.quotientCongr_mk _ _ _ _ y
      rw [hmk, txOrbitFn_mk]
      simp [map_mul, map_inv]
  rw [hfun]
  exact MeasurePreserving.integral_comp'
    (f := (d.txConjVQuot x hv).toHomeomorph.toMeasurableEquiv)
    ⟨(d.txConjVQuot x hv).continuous.measurable, d.map_txConjVQuot_txQuotMeasure x hss hv⟩
    (d.txOrbitFn x f (d.txConjV x hv t))

end Ultrametric

end TxConjV

end GGPData

end GSpinGGP
