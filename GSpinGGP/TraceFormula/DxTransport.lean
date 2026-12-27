/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GGPIsomAut
import GSpinGGP.TraceFormula.DiagNbhdH
import GSpinGGP.TraceFormula.TxConjMeasure
import GSpinGGP.TraceFormula.TxEllRegular
import GSpinGGP.TraceFormula.GxThetaRead
import GSpinGGP.GGP.LeviDiagConj
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The finite group `D_x = Z̃_G(diag x)/G_x`, coset representatives `dxReps`, and transport by `c_w`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate.  In the `A_G(F)`-equivariant
semisimple descent of Thesis Prop. 12.3.1 (cf. Beuzart-Plessis, Astérisque 418, Prop. 11.6.1,
pp. 250–252, where `Z_G(x) = G_x` since `G_der` is simply connected, BP p. 250 / Thesis p. 253,
and the centre is compact, so there is no quotient by `A_G(F)`; here `Z_G(diag x) = G_x` too, and
`D_x` appears only because we work modulo `A_G(F)`), the normalizer of `diag x` modulo `A_G(F)` is
`Z̃_G(diag x) = centralizerModAG (diag x)`, and every `w ∈ Z̃_G(diag x)` acts on `diag x` by a sign
pair `(ε₁, ε₂) ∈ {±1}²` (`exists_sign_of_mem_centralizerModAG_diag`).

The public declarations in this file are used in the sum over `D_x` in the comparison near an
elliptic semisimple point (Thesis Prop. 12.3.1 / Beuzart-Plessis Prop. 11.6.1):
* `dxQuot x`: the finite quotient group `D_x = Z̃_G(diag x)/G_x` (`Finite`, order `≤ 4`), with
  the sign homomorphism `dxSignHom x : Z̃_G(diag x) →* rootsOfUnity 2 F × rootsOfUnity 2 F`
  descending to an injective homomorphism `dxQuotSignHom x`.
* `dxReps x : Finset ↥d.G`: a finite set of coset representatives of `D_x = Z̃_G(diag x)/G_x` in
  `Z̃_G(diag x)` (`card_dxReps_eq`, `card_dxReps_le_four`, `exists_unique_mem_dxReps`).
* `pmQuotToDxQuot x : C_x →* D_x`: the injective homomorphism embedding `C_x = pmQuot x` into
  `D_x` as the classes with diagonal sign `ε₁ = ε₂` (equivalently, those meeting `H(F)`).
* `fixConj hx w : ↥d'.G ≃ₜ* ↥d'.G`: conjugation by `w ∈ Z̃_G(diag x)` restricted to
  `d' = d.restrictFix x hx` (via `d'.isomAut`, in general an outer automorphism), preserving
  `ScuspTestFn d' χ'` and intertwining `thetaF d'` (`thetaF_comp_fixConj`).
* `txIsomAut x φ hφx : ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x)`: unified transport on `T_x(F)` induced
  by any isometry `φ : O(W)` commuting with `P(x)`, preserving `txEllRegSet`,
  `IsTxStronglyCuspidal`, `TxScuspTestFn`, `txQuotMeasure`, and intertwining `txThetaEll`.  Both
  `txConj g` (on the `W` factor) and `txConjV x hss hv` (on the `V` factor) are instances of
  `txIsomAut`.
* `centProd_conj_of_mem_centralizerModAG`: for semisimple `x`, conjugation by `w ∈ Z̃_G(diag x)`
  acts factorwise on `centProd (g', (t₁, t₂))` via `(fixConj w, txConj w₁, txConjV w₂)` and
  preserves `IsReadPoint` (`conj_isReadPoint_iff`).
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-! ## 1. `D_x = Z̃_G(diag x)/G_x`, signs, `dxReps`, and `C_x ↪ D_x` -/

private theorem mem_rootsOfUnity_two {F : Type} [Field F] {ε : Fˣ} (h : ε = 1 ∨ ε = -1) :
    ε ∈ rootsOfUnity 2 F := by
  rw [mem_rootsOfUnity]; rcases h with rfl | rfl <;> simp

private theorem eq_one_or_neg_one_of_mem_rootsOfUnity_two {F : Type} [Field F]
    (ε : rootsOfUnity 2 F) : (ε : Fˣ) = 1 ∨ (ε : Fˣ) = -1 := by
  have h : ((ε : Fˣ) : F) ^ 2 = 1 := (mem_rootsOfUnity' 2 (ε : Fˣ)).1 ε.property
  rcases sq_eq_one_iff.1 h with h1 | hm1
  · left; exact Units.ext h1
  · right; exact Units.ext hm1

section DxGroup

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- **The finite group `D_x = Z̃_G(diag x) / G_x`**.  Auxiliary, not in print: it measures the
difference between the centralizer of `diag x` in `G(F)` and in `G(F)/A_G(F)`.  The group
`Z_G(x)(F)/G_x(F)` of Beuzart-Plessis, Astérisque 418, §3.2, p. 63, is trivial for `diag x`. -/
abbrev dxQuot : Type :=
  ↥(d.centralizerModAG (d.diag x)) ⧸
    (Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x))

/-- Uniqueness of the scalar pair in `w · diag x · w⁻¹ = scalarPair ε₁ ε₂ · diag x`. -/
private theorem eq_of_conj_diag_eq_scalarPair {w : ↥d.G} {a₁ a₂ b₁ b₂ : Fˣ}
    (ha : w * d.diag x * w⁻¹ = d.scalarPair a₁ a₂ * d.diag x)
    (hb : w * d.diag x * w⁻¹ = d.scalarPair b₁ b₂ * d.diag x) :
    (a₁, a₂) = (b₁, b₂) := by
  have hsc : d.scalarPair a₁ a₂ = d.scalarPair b₁ b₂ := mul_right_cancel (ha.symm.trans hb)
  obtain ⟨h1, h2⟩ := scalarPair_injective hsc
  exact Prod.ext h1 h2

private def dxSignFun (w : ↥(d.centralizerModAG (d.diag x))) :
    rootsOfUnity 2 F × rootsOfUnity 2 F :=
  let h := d.exists_sign_of_mem_centralizerModAG_diag w.property
  (⟨h.choose, mem_rootsOfUnity_two h.choose_spec.choose_spec.1⟩,
    ⟨h.choose_spec.choose, mem_rootsOfUnity_two h.choose_spec.choose_spec.2.1⟩)

private theorem dxSignFun_spec (w : ↥(d.centralizerModAG (d.diag x))) :
    (w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹ =
      d.scalarPair (d.dxSignFun x w).1 (d.dxSignFun x w).2 * d.diag x :=
  (d.exists_sign_of_mem_centralizerModAG_diag w.property).choose_spec.choose_spec.2.2

private theorem dxSignFun_eq {w : ↥(d.centralizerModAG (d.diag x))}
    {p : rootsOfUnity 2 F × rootsOfUnity 2 F}
    (hp : (w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹ = d.scalarPair p.1 p.2 * d.diag x) :
    d.dxSignFun x w = p := by
  have heq := d.eq_of_conj_diag_eq_scalarPair x (d.dxSignFun_spec x w) hp
  exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))

/-- **The sign pair `(ε₁, ε₂) ∈ {±1}²` of `w ∈ Z̃_G(diag x)`**, uniquely determined by
`w · diag x · w⁻¹ = scalarPair ε₁ ε₂ · diag x` (`exists_sign_of_mem_centralizerModAG_diag`,
`scalarPair_injective`). -/
def dxSignHom : ↥(d.centralizerModAG (d.diag x)) →* rootsOfUnity 2 F × rootsOfUnity 2 F where
  toFun := d.dxSignFun x
  map_one' := d.dxSignFun_eq x (by simp)
  map_mul' a b := by
    refine d.dxSignFun_eq x ?_
    set pa := d.dxSignFun x a
    set pb := d.dxSignFun x b
    have hcomm := Subgroup.mem_center_iff.mp
      (d.AG_le_center (d.scalarPair_mem_AG (pb.1 : Fˣ) (pb.2 : Fˣ))) (a : ↥d.G)
    calc ((a * b : ↥(d.centralizerModAG (d.diag x))) : ↥d.G) * d.diag x *
          ((a * b : ↥(d.centralizerModAG (d.diag x))) : ↥d.G)⁻¹
        = (a : ↥d.G) * ((b : ↥d.G) * d.diag x * (b : ↥d.G)⁻¹) * (a : ↥d.G)⁻¹ := by
          rw [Subgroup.coe_mul, mul_inv_rev]; group
      _ = (a : ↥d.G) * (d.scalarPair pb.1 pb.2 * d.diag x) * (a : ↥d.G)⁻¹ := by
          rw [d.dxSignFun_spec x b]
      _ = d.scalarPair pb.1 pb.2 * ((a : ↥d.G) * d.diag x * (a : ↥d.G)⁻¹) := by
          rw [← mul_assoc, ← mul_assoc, hcomm]; group
      _ = d.scalarPair pb.1 pb.2 * (d.scalarPair pa.1 pa.2 * d.diag x) := by
          rw [d.dxSignFun_spec x a]
      _ = d.scalarPair (pa * pb).1 (pa * pb).2 * d.diag x := by
          rw [← mul_assoc, scalarPair_mul_scalarPair, mul_comm (pb.1 : Fˣ), mul_comm (pb.2 : Fˣ)]
          rfl

/-- `w · diag x · w⁻¹ = scalarPair (dxSignHom w).1 (dxSignHom w).2 · diag x`. -/
theorem dxSignHom_spec (w : ↥(d.centralizerModAG (d.diag x))) :
    (w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹ =
      d.scalarPair (d.dxSignHom x w).1 (d.dxSignHom x w).2 * d.diag x :=
  d.dxSignFun_spec x w

/-- Each component of `dxSignHom w` is `1` or `-1`. -/
theorem dxSignHom_mem_pm (w : ↥(d.centralizerModAG (d.diag x))) :
    (((d.dxSignHom x w).1 : Fˣ) = 1 ∨ ((d.dxSignHom x w).1 : Fˣ) = -1) ∧
      (((d.dxSignHom x w).2 : Fˣ) = 1 ∨ ((d.dxSignHom x w).2 : Fˣ) = -1) :=
  ⟨eq_one_or_neg_one_of_mem_rootsOfUnity_two _, eq_one_or_neg_one_of_mem_rootsOfUnity_two _⟩

/-- The kernel of `dxSignHom` is `G_x` inside `Z̃_G(diag x)`. -/
theorem ker_dxSignHom :
    (d.dxSignHom x).ker =
      (Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x)) := by
  ext w
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hw
    have hsp := d.dxSignHom_spec x w
    rw [hw, Prod.fst_one, Prod.snd_one, Subgroup.coe_one, d.scalarPair_one_one, one_mul] at hsp
    change (w : ↥d.G) * d.diag x = d.diag x * (w : ↥d.G)
    calc (w : ↥d.G) * d.diag x
        = ((w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹) * (w : ↥d.G) := by group
      _ = d.diag x * (w : ↥d.G) := by rw [hsp]
  · intro hw
    exact d.dxSignFun_eq x (by rw [Prod.fst_one, Prod.snd_one, Subgroup.coe_one,
      d.scalarPair_one_one, one_mul, hw.eq]; group)

/-- `G_x` is normal in `Z̃_G(diag x)`. -/
instance centralizer_subgroupOf_centralizerModAG_normal :
    ((Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x))).Normal := by
  rw [← d.ker_dxSignHom x]
  exact MonoidHom.normal_ker _

/-- **`D_x →* rootsOfUnity 2 F × rootsOfUnity 2 F`**: the sign homomorphism descended to
`D_x = Z̃_G(diag x)/G_x` (injective, `injective_dxQuotSignHom`). -/
def dxQuotSignHom : d.dxQuot x →* rootsOfUnity 2 F × rootsOfUnity 2 F :=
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

instance finite_dxQuot : Finite (d.dxQuot x) :=
  Finite.of_injective (d.dxQuotSignHom x) (d.injective_dxQuotSignHom x)

open scoped Classical in
/-- **A finite set of coset representatives of `D_x = Z̃_G(diag x)/G_x`** in `Z̃_G(diag x)`: one
element `w ∈ Z̃_G(diag x)` per coset of `G_x` in `Z̃_G(diag x)`.  Auxiliary, not in print: it
measures the difference between the centralizer of `diag x` in `G(F)` and in `G(F)/A_G(F)`.  The
group `Z_G(x)(F)/G_x(F)` of Beuzart-Plessis, Astérisque 418, §3.2, p. 63, is trivial for
`diag x`. -/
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
  rw [d.card_dxReps_eq x]
  calc Nat.card (d.dxQuot x)
      ≤ Nat.card (rootsOfUnity 2 F × rootsOfUnity 2 F) :=
        Nat.card_le_card_of_injective _ (d.injective_dxQuotSignHom x)
    _ = Nat.card (rootsOfUnity 2 F) * Nat.card (rootsOfUnity 2 F) := Nat.card_prod _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul (card_rootsOfUnity F 2) (card_rootsOfUnity F 2)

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
    rw [(Quotient.out_eq q').symm.trans hq']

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
    exact Subgroup.mem_center_iff.mp (d.AG_le_center (d.scalarPair_mem_AG (-1) (-1))) _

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
    simpa [map_mul, diag, fst_pair] using congrArg d.fst hq

/-- A coset in `D_x` lies in the image of `C_x ↪ D_x` iff its sign is diagonal (`ε₁ = ε₂`). -/
theorem mem_range_pmQuotToDxQuot_iff_sign_eq (q : d.dxQuot x) :
    q ∈ (d.pmQuotToDxQuot x).range ↔ (d.dxQuotSignHom x q).1 = (d.dxQuotSignHom x q).2 := by
  constructor
  · rintro ⟨q', rfl⟩
    induction q' using QuotientGroup.induction_on with
    | H g =>
      let w : ↥(d.centralizerModAG (d.diag x)) :=
        ⟨d.diag g.val, d.diag_mem_centralizerModAG_of_mem_pmNormalizer x g.property⟩
      exact Subtype.ext (sign_eq_of_mem_H x (d.diag_mem_H g.val) (d.dxSignHom_spec x w))
  · intro heq
    induction q using QuotientGroup.induction_on with
    | H w =>
      change (d.dxSignHom x w).1 = (d.dxSignHom x w).2 at heq
      set ε : rootsOfUnity 2 F := (d.dxSignHom x w).1 with hε_def
      have hconj : d.fst (w : ↥d.G) * x * (d.fst (w : ↥d.G))⁻¹ = scalarGSpin d.QW (ε : Fˣ) * x :=
        (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).1
      have hgpm : d.fst (w : ↥d.G) ∈ d.pmNormalizer x := by
        rcases (d.dxSignHom_mem_pm x w).1 with h1 | hm1
        · left; rw [hconj, hε_def, h1, map_one, one_mul]
        · right; rw [hconj, hε_def, hm1, (scalarGSpin_commute d.QW (-1) x).eq]
      refine ⟨QuotientGroup.mk ⟨d.fst (w : ↥d.G), hgpm⟩, ?_⟩
      apply d.injective_dxQuotSignHom x
      have hdiag : d.diag (d.fst (w : ↥d.G)) * d.diag x * (d.diag (d.fst (w : ↥d.G)))⁻¹ =
          d.scalarPair (ε : Fˣ) (ε : Fˣ) * d.diag x := by
        rw [← map_inv, ← map_mul, ← map_mul, hconj, map_mul]
        have hsc : d.diag (scalarGSpin d.QW (ε : Fˣ)) = d.scalarPair (ε : Fˣ) (ε : Fˣ) :=
          d.G_ext rfl (by simp [diag, scalarPair, incl_scalarGSpin])
        rw [hsc]
      let w' : ↥(d.centralizerModAG (d.diag x)) :=
        ⟨d.diag (d.fst (w : ↥d.G)), d.diag_mem_centralizerModAG_of_mem_pmNormalizer x hgpm⟩
      change d.dxSignFun x w' = d.dxSignHom x w
      rw [d.dxSignFun_eq x (p := (ε, ε)) hdiag]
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
    exact Subtype.ext (sign_eq_of_mem_H x hH (d.dxSignHom_spec x h))

theorem natCard_range_pmQuotToDxQuot :
    Nat.card (d.pmQuotToDxQuot x).range = Nat.card (d.pmQuot x) :=
  Nat.card_congr (Equiv.ofInjective (d.pmQuotToDxQuot x) (d.injective_pmQuotToDxQuot x)).symm

end DxGroup

/-! ## 2. Transport on `G'_x` by `w ∈ Z̃_G(diag x)` -/

section FixConj

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

private theorem specP_fst_mem_fixedSub (w : ↥(d.centralizerModAG (d.diag x)))
    {v : Fin d.m → F} (hv : v ∈ fixedSub x) :
    specP d.QW (d.fst (w : ↥d.G)) v ∈ fixedSub x :=
  specP_mem_fixedSub_of_specP_conj
    (specP_conj_eq_of_eq_scalarGSpin_mul (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).1) hv

private theorem specP_snd_mem_fixedSub_incl (w : ↥(d.centralizerModAG (d.diag x)))
    {v : d.V} (hv : v ∈ fixedSub (d.incl x)) :
    specP d.QV (d.snd (w : ↥d.G)) v ∈ fixedSub (d.incl x) :=
  specP_mem_fixedSub_of_specP_conj
    (specP_conj_eq_of_eq_scalarGSpin_mul (conj_eq_of_conj_diag (d.dxSignHom_spec x w)).2) hv

private theorem specP_inv_apply_specP {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (g : ↥(GSpin Q)) (v : V) :
    specP Q g⁻¹ (specP Q g v) = v := by
  rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl

private theorem fixIsoV_inj : Function.Injective (d.fixIsoV hx) := by
  rintro ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ h
  change (d.fixIsoW x w₁, z₁) = (d.fixIsoW x w₂, z₂) at h
  exact Prod.ext (d.fixIsoW_injective x (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- The isometry of `(W'_x, Q_{W'_x})` induced by `P(w₁)` for `w ∈ Z̃_G(diag x)`
(`P(w₁)` commutes with `P(x)` and hence preserves `W'_x = ker(P(x) − 1)`). -/
def fixIsoWEquiv (w : ↥(d.centralizerModAG (d.diag x))) :
    (d.restrictFix x hx).QW.IsometryEquiv (d.restrictFix x hx).QW :=
  QuadraticMap.IsometryEquiv.ofInjectiveIsometry (d.fixIsoW x) (d.fixIsoW_injective x)
    (specPIso (d.fst (w : ↥d.G)))
    (fun u => mem_fixedSub_iff_exists_fixIsoW.1 (d.specP_fst_mem_fixedSub w (d.fixIsoW_mem x u)))
    (fun u => mem_fixedSub_iff_exists_fixIsoW.1 (by
      have h := d.specP_fst_mem_fixedSub w⁻¹ (d.fixIsoW_mem x u)
      change (specP d.QW (d.fst (w : ↥d.G))).symm (d.fixIsoW x u) ∈ fixedSub x
      rwa [Subgroup.coe_inv, map_inv, map_inv] at h))

private theorem fixIsoW_fixIsoWEquiv (w : ↥(d.centralizerModAG (d.diag x)))
    (u : Fin (d.restrictFix x hx).m → F) :
    d.fixIsoW x (d.fixIsoWEquiv hx w u) = specP d.QW (d.fst (w : ↥d.G)) (d.fixIsoW x u) :=
  QuadraticMap.IsometryEquiv.apply_ofInjectiveIsometry _ _ _ _ _ u

/-- The isometry of `(V'_x, Q_{V'_x})` induced by `P(w₂)` for `w ∈ Z̃_G(diag x)`
(`P(w₂)` commutes with `P(incl x)` and hence preserves `V'_x = W'_x ⊕ Z`). -/
def fixIsoVEquiv (w : ↥(d.centralizerModAG (d.diag x))) :
    (d.restrictFix x hx).QV.IsometryEquiv (d.restrictFix x hx).QV :=
  QuadraticMap.IsometryEquiv.ofInjectiveIsometry (d.fixIsoV hx) (d.fixIsoV_inj hx)
    (specPIso (d.snd (w : ↥d.G)))
    (fun u => (mem_fixedSub_incl_iff_exists_fixIsoV hx).1
      (d.specP_snd_mem_fixedSub_incl w ((mem_fixedSub_incl_iff_exists_fixIsoV hx).2 ⟨u, rfl⟩)))
    (fun u => (mem_fixedSub_incl_iff_exists_fixIsoV hx).1 (by
      have h := d.specP_snd_mem_fixedSub_incl w⁻¹
        ((mem_fixedSub_incl_iff_exists_fixIsoV hx).2 ⟨u, rfl⟩)
      change (specP d.QV (d.snd (w : ↥d.G))).symm (d.fixIsoV hx u) ∈ fixedSub (d.incl x)
      rwa [Subgroup.coe_inv, map_inv, map_inv] at h))

private theorem fixIsoV_fixIsoVEquiv (w : ↥(d.centralizerModAG (d.diag x)))
    (u : (d.restrictFix x hx).V) :
    d.fixIsoV hx (d.fixIsoVEquiv hx w u) = specP d.QV (d.snd (w : ↥d.G)) (d.fixIsoV hx u) :=
  QuadraticMap.IsometryEquiv.apply_ofInjectiveIsometry _ _ _ _ _ u

/-- **Conjugation by `w ∈ Z̃_G(diag x)` restricted to `G'_x = (d.restrictFix x hx).G`** as a
topological group automorphism (`d'.isomAut`, in general outer), satisfying
`fixEmbed (fixConj w g') = w · fixEmbed g' · w⁻¹` (`fixEmbed_fixConj`). -/
def fixConj (w : ↥(d.centralizerModAG (d.diag x))) :
    ↥(d.restrictFix x hx).G ≃ₜ* ↥(d.restrictFix x hx).G :=
  (d.restrictFix x hx).isomAut (d.fixIsoWEquiv hx w) (d.fixIsoVEquiv hx w)

private theorem gspin_map_isomAut_eq_conj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [Module.Finite F V₁] [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂} (h₁ : IsNondeg Q₁)
    (j : Q₁ →qᵢ Q₂) (φ : Q₁.IsometryEquiv Q₁) (u : ↥(GSpin Q₂))
    (hcomm : ∀ v : V₁, j (φ v) = specP Q₂ u (j v)) (g : ↥(GSpin Q₁)) :
    GSpin.map j h₁ (GSpin.isomAut h₁ φ g) = u * GSpin.map j h₁ g * u⁻¹ := by
  have e : j.comp φ.toIsometry = (specPIso u).toIsometry.comp j :=
    QuadraticMap.Isometry.ext hcomm
  change GSpin.map j h₁ (GSpin.map φ.toIsometry h₁ g) = _
  rw [← GSpin.map_comp j φ.toIsometry h₁ h₁, e, GSpin.map_specPIso_comp]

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

/-! ## 3. Unified transport on `T_x` via `txIsomAut`, and instances `txConj`, `txConjV` -/

section TxIsomAut

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

private theorem comm_specP_symm {φ : d.QW.IsometryEquiv d.QW}
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) (w : Fin d.m → F) :
    φ.symm (specP d.QW x w) = specP d.QW x (φ.symm w) :=
  φ.injective (by
    change φ (φ.symm (specP d.QW x w)) = φ (specP d.QW x (φ.symm w))
    rw [φ.apply_symm_apply, hφx, φ.apply_symm_apply])

private theorem specP_isomAut_x_eq {φ : d.QW.IsometryEquiv d.QW}
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) :
    specP d.QW (GSpin.isomAut d.nondeg φ x) = specP d.QW x := by
  apply LinearEquiv.ext
  intro w
  have h1 := specP_isomMulEquiv d.nondeg φ x (φ.symm w)
  rw [φ.apply_symm_apply] at h1
  change specP d.QW (GSpin.isomMulEquiv d.nondeg φ x) w = specP d.QW x w
  rw [h1, hφx (φ.symm w), φ.apply_symm_apply]

private theorem isomAut_x_eq_mul_scalar {φ : d.QW.IsometryEquiv d.QW}
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) :
    ∃ a : Fˣ, GSpin.isomAut d.nondeg φ x = x * scalarGSpin d.QW a :=
  exists_eq_mul_scalarGSpin_of_specP_eq d.nondeg (d.specP_isomAut_x_eq x hφx)

private theorem isomAut_mem_torusOf_iff (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) (t : ↥(GSpin d.QW)) :
    GSpin.isomAut d.nondeg φ t ∈ d.torusOf x ↔ t ∈ d.torusOf x := by
  have hfwd : ∀ (ψ : d.QW.IsometryEquiv d.QW),
      (∀ w, ψ (specP d.QW x w) = specP d.QW x (ψ w)) →
      ∀ u ∈ d.torusOf x, GSpin.isomAut d.nondeg ψ u ∈ d.torusOf x := by
    intro ψ hψx u hu
    obtain ⟨a, ha⟩ := d.isomAut_x_eq_mul_scalar x hψx
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, fun w hw => ?_⟩
    · have hcomm : Commute (GSpin.isomAut d.nondeg ψ u) (GSpin.isomAut d.nondeg ψ x) :=
        (Subgroup.mem_centralizer_singleton_iff.1 hu.1).map (GSpin.isomAut d.nondeg ψ)
      rw [ha] at hcomm
      have hsc := (scalarGSpin_commute d.QW a (GSpin.isomAut d.nondeg ψ u)).symm
      change GSpin.isomAut d.nondeg ψ u * x = x * GSpin.isomAut d.nondeg ψ u
      exact mul_right_cancel (b := scalarGSpin d.QW a) (by
        calc GSpin.isomAut d.nondeg ψ u * x * scalarGSpin d.QW a
            = GSpin.isomAut d.nondeg ψ u * (x * scalarGSpin d.QW a) := by rw [mul_assoc]
          _ = (x * scalarGSpin d.QW a) * GSpin.isomAut d.nondeg ψ u := hcomm.eq
          _ = x * GSpin.isomAut d.nondeg ψ u * scalarGSpin d.QW a := by
              rw [mul_assoc, hsc.symm.eq, ← mul_assoc])
    · have hw' : ψ.symm w ∈ fixedSub x := by
        rw [GSpinGGP.mem_fixedSub_iff] at hw ⊢
        change specP d.QW x w = w at hw
        change specP d.QW x (ψ.symm w) = ψ.symm w
        rw [← d.comm_specP_symm x hψx w, hw]
      have h1 := specP_isomMulEquiv d.nondeg ψ u (ψ.symm w)
      rw [ψ.apply_symm_apply] at h1
      change specP d.QW (GSpin.isomMulEquiv d.nondeg ψ u) w = w
      rw [h1, hu.2 _ hw', ψ.apply_symm_apply]
  refine ⟨fun h => ?_, hfwd φ hφx t⟩
  have hback := hfwd φ.symm (d.comm_specP_symm x hφx) _ h
  rwa [show GSpin.isomAut d.nondeg φ.symm (GSpin.isomAut d.nondeg φ t) = t from
    GSpin.map_symm_map φ d.nondeg d.nondeg t] at hback

/-- **Topological group automorphism of `T_x(F)` induced by an isometry `φ : O(W)` commuting with
`P(x)`** (the restriction of `GSpin.isomAut d.nondeg φ` to `T_x(F)`). -/
def txIsomAut (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) :
    ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x) :=
  (GSpin.isomAut d.nondeg φ).ofSubgroups (d.torusOf x) (d.torusOf x) (Subgroup.ext fun t => by
    rw [Subgroup.mem_map_equiv]
    have h := (d.isomAut_mem_torusOf_iff x φ hφx ((GSpin.isomAut d.nondeg φ).symm t)).symm
    rwa [(GSpin.isomAut d.nondeg φ).apply_symm_apply] at h)

@[simp] theorem coe_txIsomAut (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) (t : ↥(d.torusOf x)) :
    ((d.txIsomAut x φ hφx t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) =
      GSpin.isomAut d.nondeg φ t.val :=
  ContinuousMulEquiv.coe_ofSubgroups_apply _ _ t

/-- `txIsomAut` fixes the scalars `F^× ⊆ T_x(F)` pointwise. -/
theorem txIsomAut_txScalar (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) (a : Fˣ) :
    d.txIsomAut x φ hφx (d.txScalar x a) = d.txScalar x a :=
  Subtype.ext (by rw [d.coe_txIsomAut]; exact isomMulEquiv_scalarGSpin d.nondeg φ a)

/-- `txIsomAut` descended to `T_x(F)/F^×`. -/
def txIsomAutQuot (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) :
    d.TorusQuot (d.torusOf x) ≃ₜ* d.TorusQuot (d.torusOf x) :=
  (d.txIsomAut x φ hφx).quotientCongr _ _ (by
    ext s
    constructor
    · rintro ⟨s', hs', rfl⟩
      obtain ⟨a, ha⟩ := Subgroup.mem_subgroupOf.1 hs'
      have hs'e : s' = d.txScalar x a := Subtype.ext ha.symm
      rw [hs'e]
      change d.txIsomAut x φ hφx (d.txScalar x a) ∈ _
      rw [d.txIsomAut_txScalar x φ hφx a]
      exact hs'e ▸ hs'
    · intro hs
      obtain ⟨a, ha⟩ := Subgroup.mem_subgroupOf.1 hs
      have hse : s = d.txScalar x a := Subtype.ext ha.symm
      exact ⟨s, hs, by rw [hse]; exact d.txIsomAut_txScalar x φ hφx a⟩)

private theorem equivOfIsometry_mem_lieTx_iff (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) (X : CliffordAlgebra d.QW) :
    CliffordAlgebra.equivOfIsometry φ X ∈ d.lieTx x ↔ X ∈ d.lieTx x := by
  have hfwd : ∀ (ψ : d.QW.IsometryEquiv d.QW),
      (∀ w, ψ (specP d.QW x w) = specP d.QW x (ψ w)) →
      ∀ Y ∈ d.lieTx x, CliffordAlgebra.equivOfIsometry ψ Y ∈ d.lieTx x := by
    intro ψ hψx Y hY
    let e := CliffordAlgebra.equivOfIsometry ψ
    have hYg : e Y ∈ gspin d.QW := (equivOfIsometry_mem_gspin_iff ψ Y).2 hY.1
    refine ⟨hYg, ?_, fun w hw => ?_⟩
    · obtain ⟨a, ha⟩ := d.isomAut_x_eq_mul_scalar x hψx
      have hex : e (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
          (a : F) • (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
        have h1 : e (((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
            (((GSpin.isomAut d.nondeg ψ x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := rfl
        rw [h1, ha, (scalarGSpin_commute d.QW a x).symm.eq, coe_scalarGSpin_mul]
      have h2 := congrArg e hY.2.1
      rw [map_mul, map_mul, hex, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h2
      exact smul_right_injective (CliffordAlgebra d.QW) a.ne_zero h2
    · have hw' : ψ.symm w ∈ fixedSub x := by
        rw [GSpinGGP.mem_fixedSub_iff] at hw ⊢
        change specP d.QW x w = w at hw
        change specP d.QW x (ψ.symm w) = ψ.symm w
        rw [← d.comm_specP_symm x hψx w, hw]
      apply CliffordAlgebra.ι_injective d.QW
      rw [ι_adV hYg, map_zero]
      have hι : CliffordAlgebra.ι d.QW w = e (CliffordAlgebra.ι d.QW (ψ.symm w)) := by
        change _ = CliffordAlgebra.ι d.QW (ψ (ψ.symm w))
        rw [ψ.apply_symm_apply]
      rw [hι, ← map_mul, ← map_mul, ← map_sub]
      have h0 : Y * CliffordAlgebra.ι d.QW (ψ.symm w) -
          CliffordAlgebra.ι d.QW (ψ.symm w) * Y = 0 := by
        rw [← ι_adV hY.1, hY.2.2 _ hw', map_zero]
      rw [h0, map_zero]
  refine ⟨fun h => ?_, hfwd φ hφx X⟩
  have hback := hfwd φ.symm (d.comm_specP_symm x hφx) _ h
  rwa [show CliffordAlgebra.equivOfIsometry φ.symm (CliffordAlgebra.equivOfIsometry φ X) = X from
    (CliffordAlgebra.equivOfIsometry φ).symm_apply_apply X] at hback

private theorem txIsomAut_mem_txEllRegSet_of (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) {t : ↥(d.torusOf x)}
    (ht : t ∈ d.txEllRegSet x) : d.txIsomAut x φ hφx t ∈ d.txEllRegSet x := by
  let e := CliffordAlgebra.equivOfIsometry φ
  let α := d.txIsomAut x φ hφx
  refine d.mem_txEllRegSet_of ?_ ?_ ?_
  · have he : (((α t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        e (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [d.coe_txIsomAut]; rfl
    rw [he]
    exact isSS_algHom e.toAlgHom ht.1.1
  · intro X₁ h₁ X₂ h₂ hc₁ hc₂
    have hY₁ : e.symm X₁ ∈ d.lieTx x :=
      (d.equivOfIsometry_mem_lieTx_iff x φ.symm (d.comm_specP_symm x hφx) X₁).2 h₁
    have hY₂ : e.symm X₂ ∈ d.lieTx x :=
      (d.equivOfIsometry_mem_lieTx_iff x φ.symm (d.comm_specP_symm x hφx) X₂).2 h₂
    have hct : ∀ {X : CliffordAlgebra d.QW},
        (((α t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X =
          X * (((α t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * e.symm X =
          e.symm X * (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      intro X hX
      have h1 := congrArg e.symm hX
      rw [map_mul, map_mul] at h1
      have ht' : e.symm (((α t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW) =
          (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
        rw [d.coe_txIsomAut]; exact e.symm_apply_apply _
      rwa [ht'] at h1
    have hcomm := isLieAbelian_iff_forall_commute.1 ht.1.2
      (e.symm X₁) (mem_lieCentralizer.2 ⟨hY₁, hct hc₁⟩)
      (e.symm X₂) (mem_lieCentralizer.2 ⟨hY₂, hct hc₂⟩)
    simpa [map_mul, AlgEquiv.apply_symm_apply] using congrArg e hcomm
  · obtain ⟨C, hC, hCs⟩ := exists_isCompact_of_mem_txEllRegSet ht
    refine ⟨Subtype.val '' (α '' C), (hC.image α.continuous).image continuous_subtypeVal,
      fun s hs => ?_⟩
    have hs' : Commute (α.symm s) t := by
      have := hs.map α.symm
      rwa [α.symm_apply_apply] at this
    obtain ⟨k, hk, c, hkc⟩ := hCs _ hs'
    refine ⟨((α k : ↥(d.torusOf x)) : ↥(GSpin d.QW)), ⟨α k, ⟨k, hk, rfl⟩, rfl⟩, c, ?_⟩
    have hkc' : α.symm s = k * d.txScalar x c := Subtype.ext hkc
    have hs_eq : s = α k * d.txScalar x c := by
      calc s = α (α.symm s) := (α.apply_symm_apply s).symm
        _ = α (k * d.txScalar x c) := by rw [hkc']
        _ = α k * d.txScalar x c := by rw [map_mul, d.txIsomAut_txScalar x φ hφx c]
    exact congrArg Subtype.val hs_eq

/-- `txIsomAut` preserves `txEllRegSet x`. -/
theorem txIsomAut_mem_txEllRegSet_iff (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) (t : ↥(d.torusOf x)) :
    d.txIsomAut x φ hφx t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  refine ⟨fun h => ?_, d.txIsomAut_mem_txEllRegSet_of x φ hφx⟩
  have h1 := d.txIsomAut_mem_txEllRegSet_of x φ.symm (d.comm_specP_symm x hφx) h
  have hinv : d.txIsomAut x φ.symm (d.comm_specP_symm x hφx) (d.txIsomAut x φ hφx t) = t :=
    Subtype.ext (by
      rw [d.coe_txIsomAut, d.coe_txIsomAut]
      exact GSpin.map_symm_map φ d.nondeg d.nondeg t.val)
  rwa [hinv] at h1

/-- `txIsomAut` preserves `IsTxStronglyCuspidal` on `T_x(F)`. -/
theorem isTxStronglyCuspidal_comp_txIsomAut (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w))
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ d.txIsomAut x φ hφx) := by
  let e := d.txIsomAut x φ hφx
  intro Fl hFl p hp
  let Fl' := Fl.map φ
  have hFl'_x : d.IsXStableFlag x Fl' := by
    have h1 : GSpin.isomMulEquiv d.nondeg φ x ∈ flagStab Fl' :=
      (isomMulEquiv_mem_flagStab_map_iff d.nondeg φ Fl x).2 hFl.1
    intro i
    have hi := h1 i
    change Submodule.map
      ((specP d.QW (GSpin.isomAut d.nondeg φ x) : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)).toLinearMap)
      (Fl'.sub i) = Fl'.sub i at hi
    rwa [d.specP_isomAut_x_eq x hφx] at hi
  have hFl'_prop : d.IsTxProperFlag x Fl' := by
    refine ⟨hFl'_x, fun hle => hFl.2 fun t ht => ?_⟩
    have h1 := hle (e ⟨t, ht⟩).property
    rw [d.coe_txIsomAut] at h1
    exact (isomMulEquiv_mem_flagStab_map_iff d.nondeg φ Fl t).1 h1
  have hp' : e p ∈ d.txParabolic x Fl' := by
    rw [mem_txParabolic, d.coe_txIsomAut]
    exact (isomMulEquiv_mem_flagStab_map_iff d.nondeg φ Fl p.val).2 (mem_txParabolic.1 hp)
  have hu_iff : ∀ u : ↥(d.torusOf x), e u ∈ d.txUnip x Fl' ↔ u ∈ d.txUnip x Fl := fun u => by
    rw [mem_txUnip, mem_txUnip, d.coe_txIsomAut]
    exact isomMulEquiv_mem_flagUnip_map_iff d.nondeg φ Fl u.val
  let eU : ↥(d.txUnip x Fl) ≃ₜ* ↥(d.txUnip x Fl') :=
    e.ofSubgroups _ _ (Subgroup.ext fun u => by
      rw [Subgroup.mem_map_equiv]
      have h := (hu_iff (e.symm u)).symm
      rwa [e.apply_symm_apply] at h)
  obtain ⟨hint, hzero⟩ := hf Fl' hFl'_prop (e p) hp'
  have hcomp : (fun u : ↥(d.txUnip x Fl) => (f ∘ e) (p * (u : ↥(d.torusOf x)))) =
      (fun u' : ↥(d.txUnip x Fl') => f (e p * (u' : ↥(d.torusOf x)))) ∘ eU :=
    funext fun u => by simp [eU, map_mul]
  rw [hcomp]
  refine ⟨(integrable_comp_cme_iff eU _).2 hint, ?_⟩
  exact (integral_comp_cme eU (fun u' : ↥(d.txUnip x Fl') =>
    f (e p * (u' : ↥(d.torusOf x))))).trans (by rw [hzero, smul_zero])

section Ultrametric

variable [IsUltrametricDist F]

/-- `txIsomAut` preserves `TxScuspTestFn x χ`. -/
theorem comp_txIsomAut_mem_txScuspTestFn (φ : d.QW.IsometryEquiv d.QW)
    (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) {χ : Fˣ →* Circle}
    {f : ↥(d.torusOf x) → ℂ} (hf : f ∈ d.TxScuspTestFn x χ) :
    f ∘ d.txIsomAut x φ hφx ∈ d.TxScuspTestFn x χ := by
  let α := d.txIsomAut x φ hφx
  obtain ⟨hlc, hchi, ⟨C, hC, hsupp⟩, hsc⟩ := hf
  refine ⟨hlc.comp_continuous α.continuous, fun a t => ?_,
    ⟨α.symm '' C, hC.image α.symm.continuous, fun t ht => ?_⟩,
    d.isTxStronglyCuspidal_comp_txIsomAut x φ hφx hsc⟩
  · change f (α (d.txScalar x a * t)) = ↑(χ a)⁻¹ * f (α t)
    rw [map_mul, d.txIsomAut_txScalar x φ hφx a, hchi a]
  · obtain ⟨s, hs, k, hk, hsk⟩ := hsupp ht
    obtain ⟨a, rfl⟩ := hs
    refine ⟨d.txScalar x a, ⟨a, rfl⟩, α.symm k, ⟨k, hk, rfl⟩, ?_⟩
    apply α.injective
    rw [map_mul, d.txIsomAut_txScalar x φ hφx a, α.apply_symm_apply]
    exact hsk

/-- **`txIsomAutQuot` preserves `txQuotMeasure x` (`dt / d_c a` on `T_x(F)/F^×`)** for semisimple
`x` (`map_eq_txQuotMeasure_of_algEquiv`, `TraceFormula/TxConjMeasure.lean`). -/
theorem map_txIsomAutQuot_txQuotMeasure
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (φ : d.QW.IsometryEquiv d.QW) (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w)) :
    (d.txQuotMeasure x).map (d.txIsomAutQuot x φ hφx) = d.txQuotMeasure x := by
  refine map_eq_txQuotMeasure_of_algEquiv hss (d.txIsomAutQuot x φ hφx)
    (CliffordAlgebra.equivOfIsometry φ) (fun t t' h => ?_)
    (fun X hX => ⟨(d.equivOfIsometry_mem_lieTx_iff x φ hφx X).2 hX.1,
      map_mem_soSub d.nondeg φ.toIsometry hX.2⟩)
    (fun X hX => ⟨(d.equivOfIsometry_mem_lieTx_iff x φ.symm (d.comm_specP_symm x hφx) X).2 hX.1,
      map_mem_soSub d.nondeg φ.symm.toIsometry hX.2⟩)
  rw [txIsomAutQuot, ContinuousMulEquiv.quotientCongr_mk]
  congr 1
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  rw [d.coe_txIsomAut, h]
  rfl

/-- **`txThetaEll x (f ∘ txIsomAut) = txThetaEll x f ∘ txIsomAut`** for semisimple `x`. -/
theorem txThetaEll_comp_txIsomAut
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (φ : d.QW.IsometryEquiv d.QW) (hφx : ∀ w, φ (specP d.QW x w) = specP d.QW x (φ w))
    (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (f ∘ d.txIsomAut x φ hφx) t = d.txThetaEll x f (d.txIsomAut x φ hφx t) := by
  unfold txThetaEll
  have hfun : d.txOrbitFn x (f ∘ d.txIsomAut x φ hφx) t =
      fun q => d.txOrbitFn x f (d.txIsomAut x φ hφx t) (d.txIsomAutQuot x φ hφx q) := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H y =>
      have hmk : d.txIsomAutQuot x φ hφx (y : d.TorusQuot (d.torusOf x)) =
          (d.txIsomAut x φ hφx y : d.TorusQuot (d.torusOf x)) :=
        ContinuousMulEquiv.quotientCongr_mk _ _ _ _ y
      rw [hmk, txOrbitFn_mk, txOrbitFn_mk]
      simp [map_mul, map_inv]
  rw [hfun]
  exact MeasurePreserving.integral_comp'
    (f := (d.txIsomAutQuot x φ hφx).toHomeomorph.toMeasurableEquiv)
    ⟨(d.txIsomAutQuot x φ hφx).continuous.measurable, d.map_txIsomAutQuot_txQuotMeasure x hss φ hφx⟩
    (d.txOrbitFn x f (d.txIsomAut x φ hφx t))

end Ultrametric

/-! ### Instance 1: `txConj g` on the `W` factor -/

private theorem specPIso_comm_specP_of_mem_pmNormalizer (g : ↥(d.pmNormalizer x))
    (w : Fin d.m → F) :
    specPIso (g : ↥(GSpin d.QW)) (specP d.QW x w) =
      specP d.QW x (specPIso (g : ↥(GSpin d.QW)) w) :=
  LinearEquiv.congr_fun (d.commute_specP_of_mem_pmNormalizer g.property).eq w

private theorem txConj_eq_txIsomAut (g : ↥(d.pmNormalizer x)) :
    d.txConj g = d.txIsomAut x (specPIso (g : ↥(GSpin d.QW)))
      (d.specPIso_comm_specP_of_mem_pmNormalizer x g) :=
  ContinuousMulEquiv.ext fun t => Subtype.ext (by
    rw [d.coe_txIsomAut, coe_txConj]
    exact (Subtype.ext (Units.ext (map_specPIso_apply (g : ↥(GSpin d.QW)) _))).symm)

/-- `txConj g` preserves `txEllRegSet x`. -/
theorem txConj_mem_txEllRegSet_iff (g : ↥(d.pmNormalizer x)) (t : ↥(d.torusOf x)) :
    d.txConj g t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  rw [d.txConj_eq_txIsomAut x g]; exact d.txIsomAut_mem_txEllRegSet_iff x _ _ t

/-- `txConj g` preserves `IsTxStronglyCuspidal` on `T_x(F)`. -/
theorem isTxStronglyCuspidal_comp_txConj (g : ↥(d.pmNormalizer x))
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ d.txConj g) := by
  rw [d.txConj_eq_txIsomAut x g]; exact d.isTxStronglyCuspidal_comp_txIsomAut x _ _ hf

/-- `txConj g` preserves `TxScuspTestFn x χW`. -/
theorem comp_txConj_mem_txScuspTestFn [IsUltrametricDist F] (g : ↥(d.pmNormalizer x))
    {χW : Fˣ →* Circle} {f : ↥(d.torusOf x) → ℂ} (hf : f ∈ d.TxScuspTestFn x χW) :
    f ∘ d.txConj g ∈ d.TxScuspTestFn x χW := by
  rw [d.txConj_eq_txIsomAut x g]; exact d.comp_txIsomAut_mem_txScuspTestFn x _ _ hf

/-- **`txThetaEll x (f ∘ txConj g) = txThetaEll x f ∘ txConj g`** for semisimple `x`. -/
theorem txThetaEll_comp_txConj [IsUltrametricDist F]
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (g : ↥(d.pmNormalizer x)) (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (f ∘ d.txConj g) t = d.txThetaEll x f (d.txConj g t) := by
  rw [d.txConj_eq_txIsomAut x g]; exact d.txThetaEll_comp_txIsomAut x hss _ _ f t

/-! ### Instance 2: `txConjV` on the `V` factor (for semisimple `x`) -/

private theorem conj_inv_of_conj_incl {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    v⁻¹ * d.incl x * (v⁻¹)⁻¹ = scalarGSpin d.QV c⁻¹ * d.incl x := by
  have hcomm := Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QV c) v⁻¹
  have h1 : v⁻¹ * (scalarGSpin d.QV c * d.incl x) * v = d.incl x := by rw [← hv]; group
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

private theorem specP_inl_movedSub_mem
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {w'' : Fin d.m → F} (hw'' : w'' ∈ movedSub x) :
    (specP d.QV v (w'', 0)).1 ∈ movedSub x ∧ (specP d.QV v (w'', 0)).2 = 0 := by
  have hbQV : ∀ w₁ w₂ z₁ z₂, bform d.QV (w₁, z₁) (w₂, z₂) = bform d.QW w₁ w₂ + bform d.QZ z₁ z₂ :=
    fun _ _ _ _ => by simp [GGPData.QV, bform, QuadraticMap.associated_prod]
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
    rw [hbQV, fixedSub_orthogonal_movedSub x w' hw' w'' hw'', map_zero, add_zero]
  have hsnd : (specP d.QV v (w'', 0)).2 = 0 := by
    have h0 : ((0 : Fin d.m → F), (specP d.QV v (w'', 0)).2) = (0 : d.V) :=
      (isNondeg_iff d.QV).1 d.nondeg_QV _ fun ⟨w, z⟩ => by
        rw [hbQV, map_zero, LinearMap.zero_apply, zero_add]
        have h := horth (0, z) ((d.mem_fixedSub_incl_iff x 0 z).2 (Submodule.zero_mem _))
        rwa [hbQV, map_zero, LinearMap.zero_apply, zero_add, bform_comm] at h
    exact congrArg Prod.snd h0
  have hfst : (specP d.QV v (w'', 0)).1 ∈ movedSub x := by
    have hc := isCompl_fixedSub_movedSub_of_isSS x hss
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ :=
      Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
        (specP d.QV v (w'', 0)).1 ∈ fixedSub x ⊔ movedSub x)
    have hw₁_zero : w₁ = 0 := (isNondeg_iff d.QW).1 d.nondeg w₁ fun u => by
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
        Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
          u ∈ fixedSub x ⊔ movedSub x)
      rw [map_add, fixedSub_orthogonal_movedSub x w₁ hw₁ u₂ hu₂, add_zero]
      have h0 := horth (u₁, 0) ((d.mem_fixedSub_incl_iff x u₁ 0).2 hu₁)
      rwa [hbQV, map_zero, LinearMap.zero_apply, add_zero, ← hsum, map_add,
        fixedSub_orthogonal_movedSub x u₁ hu₁ w₂ hw₂, add_zero, bform_comm] at h0
    rw [← hsum, hw₁_zero, zero_add]
    exact hw₂
  exact ⟨hfst, hsnd⟩

/-- The isometry of `(W, Q_W)` acting as `id` on `W'_x = fixedSub x` and as `P(v)` on
`W''_x = movedSub x` (for semisimple `x` and `v incl(x) v⁻¹ = c incl(x)`). -/
private def txConjVIso
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    d.QW.IsometryEquiv d.QW := by
  have hc := isCompl_fixedSub_movedSub_of_isSS x hss
  let act (u : ↥(GSpin d.QV)) : (Fin d.m → F) →ₗ[F] (Fin d.m → F) :=
    LinearMap.ofIsCompl hc (fixedSub x).subtype
      (((LinearMap.fst F (Fin d.m → F) d.Z).comp
        ((specP d.QV u : d.V →ₗ[F] d.V).comp (LinearMap.inl F (Fin d.m → F) d.Z))).comp
        (movedSub x).subtype)
  have hact_comp : ∀ (u : ↥(GSpin d.QV)) (cu : Fˣ)
      (_ : u * d.incl x * u⁻¹ = scalarGSpin d.QV cu * d.incl x) (u' : ↥(GSpin d.QV)),
      u' = u⁻¹ → ∀ w, act u' (act u w) = w := by
    intro u cu hu u' rfl w
    obtain ⟨w₁, w₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc w
    obtain ⟨hm, hz⟩ := d.specP_inl_movedSub_mem x hss hu w₂.property
    have hspec : ((specP d.QV u (w₂.val, 0)).1, (0 : d.Z)) = specP d.QV u (w₂.val, 0) :=
      Prod.ext rfl hz.symm
    rw [map_add, LinearMap.ofIsCompl_apply_left hc w₁, LinearMap.ofIsCompl_apply_right hc w₂,
      map_add]
    change act u⁻¹ w₁ + act u⁻¹ (⟨(specP d.QV u (w₂.val, 0)).1, hm⟩ : ↥(movedSub x)) = _
    rw [LinearMap.ofIsCompl_apply_left hc w₁, LinearMap.ofIsCompl_apply_right hc]
    change (w₁ : Fin d.m → F) + (specP d.QV u⁻¹ ((specP d.QV u (w₂.val, 0)).1, 0)).1 = _
    rw [hspec, specP_inv_apply_specP]
  exact
    { toFun := act v
      invFun := act v⁻¹
      map_add' := map_add (act v)
      map_smul' := map_smul (act v)
      left_inv := hact_comp v c hv v⁻¹ rfl
      right_inv := hact_comp v⁻¹ c⁻¹ (d.conj_inv_of_conj_incl x hv) v (inv_inv v).symm
      map_app' := fun w => by
        obtain ⟨w₁, w₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc w
        obtain ⟨hm, hz⟩ := d.specP_inl_movedSub_mem x hss hv w₂.property
        have hspec : ((specP d.QV v (w₂.val, 0)).1, (0 : d.Z)) = specP d.QV v (w₂.val, 0) :=
          Prod.ext rfl hz.symm
        have hQ2 : d.QW (specP d.QV v (w₂.val, 0)).1 = d.QW w₂.val := by
          have hV := (specPIso v).map_app (w₂.val, (0 : d.Z))
          change d.QV (specP d.QV v (w₂.val, (0 : d.Z))) = d.QV (w₂.val, (0 : d.Z)) at hV
          rw [← hspec] at hV; simpa [GGPData.QV] using hV
        have hadd : ∀ a b : Fin d.m → F,
            d.QW (a + b) = d.QW a + d.QW b + QuadraticMap.polar d.QW a b := fun a b => by
          simp [QuadraticMap.polar]
        change d.QW (act v (w₁.val + w₂.val)) = d.QW (w₁.val + w₂.val)
        rw [map_add, LinearMap.ofIsCompl_apply_left hc w₁, LinearMap.ofIsCompl_apply_right hc w₂]
        change d.QW (w₁.val + (specP d.QV v (w₂.val, 0)).1) = d.QW (w₁.val + w₂.val)
        rw [hadd, hadd, polar_fixedSub_movedSub x w₁.property hm,
          polar_fixedSub_movedSub x w₁.property w₂.property, hQ2] }

private theorem txConjVIso_apply_fixedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {w : Fin d.m → F} (hw : w ∈ fixedSub x) :
    d.txConjVIso x hss hv w = w :=
  LinearMap.ofIsCompl_apply_left (isCompl_fixedSub_movedSub_of_isSS x hss) ⟨w, hw⟩

private theorem txConjVIso_inl_movedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {w : Fin d.m → F} (hw : w ∈ movedSub x) :
    (d.txConjVIso x hss hv w, (0 : d.Z)) = specP d.QV v (w, 0) := by
  have h1 : d.txConjVIso x hss hv w = (specP d.QV v (w, 0)).1 :=
    LinearMap.ofIsCompl_apply_right (isCompl_fixedSub_movedSub_of_isSS x hss) ⟨w, hw⟩
  rw [h1]
  exact Prod.ext rfl (d.specP_inl_movedSub_mem x hss hv hw).2.symm

private theorem txConjVIso_comm_specP
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (w : Fin d.m → F) :
    d.txConjVIso x hss hv (specP d.QW x w) = specP d.QW x (d.txConjVIso x hss hv w) := by
  obtain ⟨w₁, w₂, rfl, -⟩ :=
    Submodule.existsUnique_add_of_isCompl (isCompl_fixedSub_movedSub_of_isSS x hss) w
  rw [map_add, map_add, map_add, map_add]
  congr 1
  · have h1 : specP d.QW x w₁.val = w₁.val := (GSpinGGP.mem_fixedSub_iff x w₁.val).1 w₁.property
    rw [h1, d.txConjVIso_apply_fixedSub x hss hv w₁.property, h1]
  · have hw₂' : specP d.QW x w₂.val ∈ movedSub x :=
      d.specP_mem_movedSub (d.self_mem_torusOf x) w₂.property
    have hcommV := specP_conj_eq_of_eq_scalarGSpin_mul hv
    have hV : (d.txConjVIso x hss hv (specP d.QW x w₂.val), (0 : d.Z)) =
        (specP d.QW x (d.txConjVIso x hss hv w₂.val), (0 : d.Z)) := by
      rw [d.txConjVIso_inl_movedSub x hss hv hw₂',
        show (specP d.QW x w₂.val, (0 : d.Z)) = specP d.QV (d.incl x) (w₂.val, 0) by
          simp [specP_incl_inl],
        show specP d.QV v (specP d.QV (d.incl x) (w₂.val, 0)) =
          specP d.QV (d.incl x) (specP d.QV v (w₂.val, 0)) by
          have hfun := LinearEquiv.congr_fun hcommV (specP d.QV v (w₂.val, 0))
          rw [specP_mul_apply, specP_mul_apply, specP_inv_apply_specP] at hfun
          exact hfun,
        ← d.txConjVIso_inl_movedSub x hss hv w₂.property, specP_incl_inl]
    exact congrArg Prod.fst hV

private theorem isNondeg_movedSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    IsNondeg (d.QW.comp (movedSub x).subtype) := by
  have hc := isCompl_fixedSub_movedSub_of_isSS x hss
  rw [isNondeg_iff]
  intro a ha
  apply Subtype.ext
  refine (isNondeg_iff d.QW).1 d.nondeg a.val fun u => ?_
  obtain ⟨u₁, u₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc u
  rw [map_add, bform_comm d.QW a.val u₁.val,
    fixedSub_orthogonal_movedSub x u₁.val u₁.property a.val a.property, zero_add]
  exact ha u₂

/-- **Conjugation on `T_x(F)` induced by `v ∈ GSpin(V)(F)` with `v incl(x) v⁻¹ = c incl(x)`**
(for semisimple `x`), defined as the restriction of `GSpin.isomAut d.nondeg (txConjVIso x hss hv)`
to `T_x(F)` and characterized by `incl (txConjV x hss hv t) = v · incl(t) · v⁻¹` (`incl_txConjV`).
-/
def txConjV (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x) :=
  d.txIsomAut x (d.txConjVIso x hss hv) (d.txConjVIso_comm_specP x hss hv)

/-- `txConjV` realizes conjugation by `v` under `d.incl`:
`d.incl (d.txConjV x hss hv t) = v · d.incl t · v⁻¹`. -/
theorem incl_txConjV (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    d.incl ((d.txConjV x hss hv t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) =
      v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹ := by
  let j'' : (d.QW.comp (movedSub x).subtype) →qᵢ d.QW :=
    { toLinearMap := (movedSub x).subtype, map_app' := fun _ => rfl }
  have hj'' : IsNondeg (d.QW.comp (movedSub x).subtype) := d.isNondeg_movedSub x hss
  have ht_orth : ∀ u, (∀ w : ↥(movedSub x), QuadraticMap.polar d.QW (j'' w) u = 0) →
      specP d.QW (t : ↥(GSpin d.QW)) u = u := by
    intro u hu
    obtain ⟨u₁, u₂, rfl, -⟩ :=
      Submodule.existsUnique_add_of_isCompl (isCompl_fixedSub_movedSub_of_isSS x hss) u
    have hu₂_zero : u₂ = 0 := (isNondeg_iff _).1 hj'' u₂ fun w => by
      have hpw := hu w
      rw [polar_eq_two_mul_bform, mul_eq_zero] at hpw
      have hbw : bform d.QW w.val (u₁.val + u₂.val) = 0 :=
        hpw.resolve_left (Invertible.ne_zero (2 : F))
      rwa [map_add, bform_comm d.QW w.val u₁.val,
        fixedSub_orthogonal_movedSub x u₁.val u₁.property w.val w.property, zero_add,
        bform_comm] at hbw
    rw [hu₂_zero, ZeroMemClass.coe_zero, add_zero]
    exact t.property.2 u₁.val u₁.property
  obtain ⟨t'', ht''⟩ := mem_range_map_of_fixes_orth d.nondeg j'' hj'' ht_orth
  set j := QuadraticMap.Isometry.inl d.QW d.QZ
  let Ψ := d.txConjVIso x hss hv
  have heq : (j.comp Ψ.toIsometry).comp j'' = (specPIso v).toIsometry.comp (j.comp j'') :=
    QuadraticMap.Isometry.ext fun w'' => d.txConjVIso_inl_movedSub x hss hv w''.property
  rw [txConjV, d.coe_txIsomAut, ← ht'']
  change GSpin.map j d.nondeg (GSpin.map Ψ.toIsometry d.nondeg (GSpin.map j'' hj'' t'')) =
    v * GSpin.map j d.nondeg (GSpin.map j'' hj'' t'') * v⁻¹
  rw [← GSpin.map_comp j Ψ.toIsometry d.nondeg d.nondeg,
    ← GSpin.map_comp (j.comp Ψ.toIsometry) j'' hj'' d.nondeg, heq,
    GSpin.map_specPIso_comp, GSpin.map_comp j j'' hj'' d.nondeg]

/-- `txConjV` fixes the scalars `F^× ⊆ T_x(F)` pointwise. -/
theorem txConjV_txScalar (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (a : Fˣ) :
    d.txConjV x hss hv (d.txScalar x a) = d.txScalar x a :=
  d.txIsomAut_txScalar x _ _ a

/-- `txConjV` descended to `T_x(F)/F^×`. -/
def txConjVQuot (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    d.TorusQuot (d.torusOf x) ≃ₜ* d.TorusQuot (d.torusOf x) :=
  d.txIsomAutQuot x (d.txConjVIso x hss hv) (d.txConjVIso_comm_specP x hss hv)

/-- `txConjV` preserves `txEllRegSet x`. -/
theorem txConjV_mem_txEllRegSet_iff
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    d.txConjV x hss hv t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x :=
  d.txIsomAut_mem_txEllRegSet_iff x _ _ t

/-- `txConjV` preserves `IsTxStronglyCuspidal` on `T_x(F)`. -/
theorem isTxStronglyCuspidal_comp_txConjV
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ d.txConjV x hss hv) :=
  d.isTxStronglyCuspidal_comp_txIsomAut x _ _ hf

/-- **`txConjVQuot` preserves `txQuotMeasure x` (`dt / d_c a` on `T_x(F)/F^×`)** for semisimple
`x`. -/
theorem map_txConjVQuot_txQuotMeasure [IsUltrametricDist F]
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    (d.txQuotMeasure x).map (d.txConjVQuot x hss hv) = d.txQuotMeasure x :=
  d.map_txIsomAutQuot_txQuotMeasure x hss _ _

/-- `txConjV` preserves `TxScuspTestFn x χV`. -/
theorem comp_txConjV_mem_txScuspTestFn [IsUltrametricDist F]
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {χV : Fˣ →* Circle} {f : ↥(d.torusOf x) → ℂ} (hf : f ∈ d.TxScuspTestFn x χV) :
    f ∘ d.txConjV x hss hv ∈ d.TxScuspTestFn x χV :=
  d.comp_txIsomAut_mem_txScuspTestFn x _ _ hf

/-- **`txThetaEll x (f ∘ txConjV hss hv) = txThetaEll x f ∘ txConjV hss hv`** for semisimple `x`. -/
theorem txThetaEll_comp_txConjV [IsUltrametricDist F]
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (f ∘ d.txConjV x hss hv) t = d.txThetaEll x f (d.txConjV x hss hv t) :=
  d.txThetaEll_comp_txIsomAut x hss _ _ f t

/-! ## 4. Factorwise action on `centProd` and invariance of `IsReadPoint` -/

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

/-- **Conjugation by `w ∈ Z̃_G(diag x)` acts factorwise on `centProd (g', t₁, t₂)`** (for
semisimple `x`):
`w · centProd (g', t₁, t₂) · w⁻¹ = centProd (fixConj w g', txConj w₁ t₁, txConjV w₂ t₂)`. -/
theorem centProd_conj_of_mem_centralizerModAG {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (w : ↥(d.centralizerModAG (d.diag x)))
    (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    (w : ↥d.G) * d.centProd hx (g', (t₁, t₂)) * (w : ↥d.G)⁻¹ =
      d.centProd hx (d.fixConj hx w g',
        (d.txConj ⟨d.fst (w : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⟩ t₁,
          d.txConjV x hss (d.snd_conj_incl_eq x w) t₂)) := by
  rw [centProd_apply, centProd_apply,
    show (w : ↥d.G) * (d.fixEmbed hx g' * _) * (w : ↥d.G)⁻¹ =
      ((w : ↥d.G) * d.fixEmbed hx g' * (w : ↥d.G)⁻¹) *
        ((w : ↥d.G) * d.pair ((t₁ : ↥(GSpin d.QW)), d.incl (t₂ : ↥(GSpin d.QW))) *
          (w : ↥d.G)⁻¹) by group,
    d.fixEmbed_fixConj hx w g']
  congr 1
  refine d.G_ext ?_ ?_
  · simp [map_mul, map_inv, fst_pair, coe_txConj]
  · simp [map_mul, map_inv, snd_pair, d.incl_txConjV x hss (d.snd_conj_incl_eq x w)]

private theorem conj_isReadPoint_of {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (w : ↥(d.centralizerModAG (d.diag x))) {y : ↥d.G} (hy : d.IsReadPoint hx y) :
    d.IsReadPoint hx ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) := by
  obtain ⟨⟨g', t₁, t₂⟩, rfl, hg', ht₁, ht₂⟩ := hy
  refine ⟨(d.fixConj hx w g',
      (d.txConj ⟨d.fst (w : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⟩ t₁,
        d.txConjV x hss (d.snd_conj_incl_eq x w) t₂)),
    (d.centProd_conj_of_mem_centralizerModAG hx hss w g' t₁ t₂).symm,
    (d.fixConj_mem_regularSet_iff hx w g').2 hg',
    (d.txConj_mem_txEllRegSet_iff x _ t₁).2 ht₁,
    (d.txConjV_mem_txEllRegSet_iff x hss _ t₂).2 ht₂⟩

/-- Conjugation by `w ∈ Z̃_G(diag x)` preserves `IsReadPoint` (for semisimple `x`). -/
theorem conj_isReadPoint_iff {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (w : ↥(d.centralizerModAG (d.diag x))) (y : ↥d.G) :
    d.IsReadPoint hx ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) ↔ d.IsReadPoint hx y := by
  refine ⟨fun h => ?_, d.conj_isReadPoint_of hx hss w⟩
  have h1 := d.conj_isReadPoint_of hx hss w⁻¹ h
  rwa [show ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G) *
      ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) *
      ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G)⁻¹ = y by
    change (w : ↥d.G)⁻¹ * ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) * ((w : ↥d.G)⁻¹)⁻¹ = y
    group] at h1

private theorem txScalar_mul_mem_txEllRegSet_of (c : Fˣ) {t : ↥(d.torusOf x)}
    (ht : t ∈ d.txEllRegSet x) : d.txScalar x c * t ∈ d.txEllRegSet x := by
  refine d.mem_txEllRegSet_of ?_ ?_ ?_
  · have heq : (((((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) :
        (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
        (c : F) • (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [Subgroup.coe_mul, coe_txScalar, coe_scalarGSpin_mul]
    rw [heq]; exact isSS_smul (c : F) ht.1.1
  · -- Scaling by `c` does not change the Lie centralizer in `lieTx x`.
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
  · -- Scaling by `c` does not change the group centralizer in `T_x(F)`.
    obtain ⟨C, hC, hCs⟩ := exists_isCompact_of_mem_txEllRegSet ht
    refine ⟨Subtype.val '' C, hC.image continuous_subtypeVal, fun s hs => ?_⟩
    have hcomm_c : Commute s (d.txScalar x c) :=
      Subtype.ext (scalarGSpin_commute d.QW c (s : ↥(GSpin d.QW))).symm.eq
    have hst : Commute s t := by
      change s * t = t * s
      exact mul_left_cancel (a := d.txScalar x c) (by
        calc d.txScalar x c * (s * t) = s * (d.txScalar x c * t) := by
              rw [← mul_assoc, ← hcomm_c.eq, mul_assoc]
          _ = (d.txScalar x c * t) * s := hs.eq
          _ = d.txScalar x c * (t * s) := by rw [mul_assoc])
    obtain ⟨k, hk, a, hka⟩ := hCs s hst
    exact ⟨(k : ↥(GSpin d.QW)), ⟨k, hk, rfl⟩, a, hka⟩

/-- Multiplication by a central scalar preserves the elliptic regular set of `T_x(F)`. -/
theorem txScalar_mul_mem_txEllRegSet_iff (c : Fˣ) (t : ↥(d.torusOf x)) :
    d.txScalar x c * t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  refine ⟨fun h => ?_, d.txScalar_mul_mem_txEllRegSet_of x c⟩
  have h1 := d.txScalar_mul_mem_txEllRegSet_of x c⁻¹ h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h1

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
  rwa [← mul_assoc, scalarPair_mul_scalarPair, inv_mul_cancel, inv_mul_cancel,
    d.scalarPair_one_one, one_mul] at h1

end TxIsomAut

end GGPData

end GSpinGGP
