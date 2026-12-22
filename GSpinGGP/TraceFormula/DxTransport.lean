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

open MeasureTheory Topology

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

/-- **The sign pair `(ε₁, ε₂) ∈ {±1}²` of `w ∈ Z̃_G(diag x)`**, uniquely determined by
`w · diag x · w⁻¹ = scalarPair ε₁ ε₂ · diag x` (`exists_sign_of_mem_centralizerModAG_diag`,
`scalarPair_injective`). -/
def dxSignHom : ↥(d.centralizerModAG (d.diag x)) →* Fˣ × Fˣ where
  toFun w :=
    let h := d.exists_sign_of_mem_centralizerModAG_diag w.property
    (h.choose, h.choose_spec.choose)
  map_one' := by sorry
  map_mul' a b := by sorry

/-- `w · diag x · w⁻¹ = scalarPair (dxSignHom w).1 (dxSignHom w).2 · diag x`. -/
theorem dxSignHom_spec (w : ↥(d.centralizerModAG (d.diag x))) :
    (w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹ =
      d.scalarPair (d.dxSignHom x w).1 (d.dxSignHom x w).2 * d.diag x := by
  sorry

/-- Each component of `dxSignHom w` is `1` or `-1`. -/
theorem dxSignHom_mem_pm (w : ↥(d.centralizerModAG (d.diag x))) :
    ((d.dxSignHom x w).1 = 1 ∨ (d.dxSignHom x w).1 = -1) ∧
      ((d.dxSignHom x w).2 = 1 ∨ (d.dxSignHom x w).2 = -1) := by
  sorry

/-- The kernel of `dxSignHom` is `G_x` inside `Z̃_G(diag x)`. -/
theorem ker_dxSignHom :
    (d.dxSignHom x).ker =
      (Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x)) := by
  sorry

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
  sorry

instance finite_dxQuot : Finite (d.dxQuot x) := by
  sorry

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
  sorry

theorem card_dxReps_eq : (d.dxReps x).card = Nat.card (d.dxQuot x) := by
  sorry

theorem card_dxReps_le_four : (d.dxReps x).card ≤ 4 := by
  sorry

theorem card_dxReps_pos : 0 < (d.dxReps x).card := by
  sorry

/-- Every `g ∈ Z̃_G(diag x)` lies in the coset `w · G_x` of a unique `w ∈ dxReps x`. -/
theorem exists_unique_mem_dxReps {g : ↥d.G} (hg : g ∈ d.centralizerModAG (d.diag x)) :
    ∃! w ∈ d.dxReps x, w⁻¹ * g ∈ Subgroup.centralizer {d.diag x} := by
  sorry

/-- **The embedding `C_x ↪ D_x`** (`pmQuot x →* dxQuot x`), sending `[g]` (`g ∈ N^±(x)`) to
`[diag g]` (`diag g ∈ Z̃_G(diag x) ∩ H(F)`). -/
def pmQuotToDxQuot : d.pmQuot x →* d.dxQuot x :=
  QuotientGroup.lift ((Subgroup.centralizer {x}).subgroupOf (d.pmNormalizer x))
    ((QuotientGroup.mk'
      ((Subgroup.centralizer {d.diag x}).subgroupOf (d.centralizerModAG (d.diag x)))).comp
      { toFun := fun g : ↥(d.pmNormalizer x) => ⟨d.diag g.val, by
          rw [mem_centralizerModAG_iff]
          rcases g.property with hg | hg
          · exact ⟨1, d.AG.one_mem, by rw [← map_inv, ← map_mul, ← map_mul, hg, one_mul]⟩
          · refine ⟨d.scalarPair (-1) (-1), d.scalarPair_mem_AG _ _, ?_⟩
            rw [← map_inv, ← map_mul, ← map_mul, hg, map_mul]
            have hsc : d.diag (scalarGSpin d.QW (-1)) = d.scalarPair (-1) (-1) :=
              d.G_ext rfl (by simp [diag, scalarPair, incl_scalarGSpin])
            rw [hsc]
            exact Subgroup.mem_center_iff.mp
              (d.AG_le_center (d.scalarPair_mem_AG (-1) (-1))) _⟩
        map_one' := Subtype.ext (map_one d.diag)
        map_mul' := fun a b => Subtype.ext (map_mul d.diag a.val b.val) })
    (by
      intro g hg
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff] at hg
      exact Commute.map hg d.diag)

theorem injective_pmQuotToDxQuot : Function.Injective (d.pmQuotToDxQuot x) := by
  sorry

/-- A coset in `D_x` lies in the image of `C_x ↪ D_x` iff its sign is diagonal (`ε₁ = ε₂`). -/
theorem mem_range_pmQuotToDxQuot_iff_sign_eq (q : d.dxQuot x) :
    q ∈ (d.pmQuotToDxQuot x).range ↔ (d.dxQuotSignHom x q).1 = (d.dxQuotSignHom x q).2 := by
  sorry

/-- A coset in `D_x` lies in the image of `C_x ↪ D_x` iff it contains an element of `H(F)`. -/
theorem mem_range_pmQuotToDxQuot_iff_exists_mem_H (q : d.dxQuot x) :
    q ∈ (d.pmQuotToDxQuot x).range ↔
      ∃ h : ↥(d.centralizerModAG (d.diag x)),
        (h : ↥d.G) ∈ d.H ∧ QuotientGroup.mk h = q := by
  sorry

theorem natCard_range_pmQuotToDxQuot :
    Nat.card (d.pmQuotToDxQuot x).range = Nat.card (d.pmQuot x) := by
  sorry

end DxGroup

/-! ## 2. Transport on `G'_x` by `w ∈ Z̃_G(diag x)` -/

section FixConj

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- The isometry of `(W'_x, Q_{W'_x})` induced by `P(w₁)` for `w ∈ Z̃_G(diag x)`
(`P(w₁)` commutes with `P(x)` and hence preserves `W'_x = ker(P(x) − 1)`). -/
def fixIsoWEquiv (w : ↥(d.centralizerModAG (d.diag x))) :
    (d.restrictFix x hx).QW.IsometryEquiv (d.restrictFix x hx).QW := by
  sorry

/-- The isometry of `(V'_x, Q_{V'_x})` induced by `P(w₂)` for `w ∈ Z̃_G(diag x)`
(`P(w₂)` commutes with `P(incl x)` and hence preserves `V'_x = W'_x ⊕ Z`). -/
def fixIsoVEquiv (w : ↥(d.centralizerModAG (d.diag x))) :
    (d.restrictFix x hx).QV.IsometryEquiv (d.restrictFix x hx).QV := by
  sorry

/-- **Conjugation by `w ∈ Z̃_G(diag x)` restricted to `G'_x = (d.restrictFix x hx).G`** as a
topological group automorphism (`d'.isomAut`, in general outer), satisfying
`fixEmbed (fixConj w g') = w · fixEmbed g' · w⁻¹` (`fixEmbed_fixConj`). -/
def fixConj (w : ↥(d.centralizerModAG (d.diag x))) :
    ↥(d.restrictFix x hx).G ≃ₜ* ↥(d.restrictFix x hx).G :=
  (d.restrictFix x hx).isomAut (d.fixIsoWEquiv hx w) (d.fixIsoVEquiv hx w)

theorem fixEmbed_fixConj (w : ↥(d.centralizerModAG (d.diag x)))
    (g' : ↥(d.restrictFix x hx).G) :
    d.fixEmbed hx (d.fixConj hx w g') = (w : ↥d.G) * d.fixEmbed hx g' * (w : ↥d.G)⁻¹ := by
  sorry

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

/-- **Conjugation on `T_x(F)` induced by `v ∈ GSpin(V)(F)` with `v incl(x) v⁻¹ = c incl(x)`**
(covering the `V`-component `d.snd w` of `w ∈ Z̃_G(diag x)`, which normalizes `incl(T_x)` by
`exists_incl_eq_conj`), as a topological group automorphism characterized by
`incl (txConjV v hv t) = v · incl(t) · v⁻¹` (`incl_txConjV`). -/
def txConjV {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    ↥(d.torusOf x) ≃ₜ* ↥(d.torusOf x) := by
  sorry

theorem incl_txConjV {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    d.incl ((d.txConjV x hv t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) =
      v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹ := by
  sorry

/-- `txConjV` fixes the scalars `F^× ⊆ T_x(F)` pointwise. -/
theorem txConjV_txScalar {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (a : Fˣ) :
    d.txConjV x hv (d.txScalar x a) = d.txScalar x a := by
  sorry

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
  sorry

/-- The `V`-component of `w ∈ Z̃_G(diag x)` conjugates `incl x` by `(dxSignHom x w).2`. -/
theorem snd_conj_incl_eq (w : ↥(d.centralizerModAG (d.diag x))) :
    d.snd (w : ↥d.G) * d.incl x * (d.snd (w : ↥d.G))⁻¹ =
      scalarGSpin d.QV (d.dxSignHom x w).2 * d.incl x := by
  sorry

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
  sorry

/-- `txConj g` preserves `txEllRegSet x`. -/
theorem txConj_mem_txEllRegSet_iff (g : ↥(d.pmNormalizer x)) (t : ↥(d.torusOf x)) :
    d.txConj g t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  sorry

/-- `txConjV` preserves `txEllRegSet x`. -/
theorem txConjV_mem_txEllRegSet_iff {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    d.txConjV x hv t ∈ d.txEllRegSet x ↔ t ∈ d.txEllRegSet x := by
  sorry

/-- Conjugation by `w ∈ Z̃_G(diag x)` preserves `IsReadPoint`. -/
theorem conj_isReadPoint_iff {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (w : ↥(d.centralizerModAG (d.diag x))) (y : ↥d.G) :
    d.IsReadPoint hx ((w : ↥d.G) * y * (w : ↥d.G)⁻¹) ↔ d.IsReadPoint hx y := by
  sorry

/-- Multiplication by a scalar pair preserves `IsReadPoint`. -/
theorem scalarPair_mul_isReadPoint_iff {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (c₁ c₂ : Fˣ) (y : ↥d.G) :
    d.IsReadPoint hx (d.scalarPair c₁ c₂ * y) ↔ d.IsReadPoint hx y := by
  sorry

/-- `txConj g` preserves `IsTxStronglyCuspidal` on `T_x(F)`. -/
theorem isTxStronglyCuspidal_comp_txConj (g : ↥(d.pmNormalizer x))
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ d.txConj g) := by
  sorry

/-- `txConjV` preserves `IsTxStronglyCuspidal` on `T_x(F)` (for semisimple `x`). -/
theorem isTxStronglyCuspidal_comp_txConjV
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {f : ↥(d.torusOf x) → ℂ} (hf : d.IsTxStronglyCuspidal x f) :
    d.IsTxStronglyCuspidal x (f ∘ d.txConjV x hv) := by
  sorry

section Ultrametric

variable [IsUltrametricDist F]

/-- **`txConjVQuot` preserves `txQuotMeasure x` (`dt / d_c a` on `T_x(F)/F^×`)** for semisimple
`x` (via `map_eq_of_expA_conj` in `C(V)`, parallel to `map_txConjQuot_txQuotMeasure`). -/
theorem map_txConjVQuot_txQuotMeasure
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    (d.txQuotMeasure x).map (d.txConjVQuot x hv) = d.txQuotMeasure x := by
  sorry

/-- `txConj g` preserves `TxScuspTestFn x χW`. -/
theorem comp_txConj_mem_txScuspTestFn (g : ↥(d.pmNormalizer x)) {χW : Fˣ →* Circle}
    {f : ↥(d.torusOf x) → ℂ} (hf : f ∈ d.TxScuspTestFn x χW) :
    f ∘ d.txConj g ∈ d.TxScuspTestFn x χW := by
  sorry

/-- `txConjV` preserves `TxScuspTestFn x χV` (for semisimple `x`). -/
theorem comp_txConjV_mem_txScuspTestFn
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    {χV : Fˣ →* Circle} {f : ↥(d.torusOf x) → ℂ} (hf : f ∈ d.TxScuspTestFn x χV) :
    f ∘ d.txConjV x hv ∈ d.TxScuspTestFn x χV := by
  sorry

/-- **`txThetaEll x (f ∘ txConj g) = txThetaEll x f ∘ txConj g`** for semisimple `x`
(`integral_txConjQuot`). -/
theorem txThetaEll_comp_txConj
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (g : ↥(d.pmNormalizer x)) (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (f ∘ d.txConj g) t = d.txThetaEll x f (d.txConj g t) := by
  sorry

/-- **`txThetaEll x (f ∘ txConjV hv) = txThetaEll x f ∘ txConjV hv`** for semisimple `x`
(`map_txConjVQuot_txQuotMeasure`). -/
theorem txThetaEll_comp_txConjV
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {v : ↥(GSpin d.QV)} {c : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x)
    (f : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txThetaEll x (f ∘ d.txConjV x hv) t = d.txThetaEll x f (d.txConjV x hv t) := by
  sorry

end Ultrametric

end TxConjV

end GGPData

end GSpinGGP
