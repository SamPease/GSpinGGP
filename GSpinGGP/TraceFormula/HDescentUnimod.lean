/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescentQuot
import GSpinGGP.TraceFormula.TxMeasure
import GSpinGGP.TraceFormula.GxFactorMeasure
import GSpinGGP.GGP.DiagCentralizer
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.Literature.TxUnimodular
import TauCeti.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Unimodularity of `H̄_x̄(F)`, `T_x(F)/F^×` and `G_x(F)`

For `x ∈ GSpin(W)(F)` semisimple, `H̄_x̄(F)` (`HxbSub`) is the image in `H̄(F) = H(F)/A_{G,H}(F)`
of `H_x(F) = Z_H(diag x)(F)`.  By `centralizer_diag_inf_H`,
`H_x(F) = ι(H'_x(F)) · diag(T_x(F))` (Thesis Prop 12.3.1; Beuzart-Plessis, Astérisque 418,
(11.1.1)), and `H'_x = GSpin(W'_x) ⋉ N'_x`.  The modular character `Δ` of `H̄_x̄(F)` is a
continuous homomorphism to `ℝ_{>0}`, so it suffices that it is trivial on the image of each factor:

* `ι(diag' GSpin(W'_x))`: conjugation by an anisotropic `w ∈ W'_x` commutes with `x`, so it is a
  continuous involutive automorphism of `H̄_x̄(F)`; it maps the image of `(uw, uw)`, `u, w ∈ W'_x`
  anisotropic, to its inverse, and these elements generate `GSpin(W'_x)` with the scalars
  (`closure_scalarGSpin_gspinPair`).  This is the argument of `modularCharacter_mk_diagToH`
  inside `H̄_x̄(F)`.
* `ι(N'_x)`: the powers of a unipotent element stay in a compact set, and `Δ` is trivial on
  compact subgroups.
* `diag(T_x)`: the product map `hxbProd : H'_x(F) × T_x(F) → H̄_x̄(F)` is a continuous open
  surjective homomorphism (`isSES_hxbProd`) with central kernel (`ker_hxbProd_le_center`), so
  `TopologicalGroup.IsSES.modularCharacter_eq_of_commute` and `Measure.modularCharacter_prod`
  give `Δ_{H̄_x̄}(diag t) = Δ_{T_x}(t)` for every `t ∈ T_x(F)` (`modularCharacter_torusToHxb_eq`).
  Since `T_x(F)` is unimodular (`renard_isMulRightInvariant_haar_torusOf`), `Δ` is trivial on
  the image of `diag(T_x(F))`.  When `T_x(F)/A_{G,H}(F)` is compact (in particular for
  `x ∈ Γ(G,H)`), triviality on `diag(T_x(F))` also follows directly without the literature axiom
  (`modularCharacter_torusToHxb`, `isMulRightInvariant_haar_HxbSub_of_compact`,
  `isMulRightInvariant_haar_HxbSub_of_isGammaElt`).

Main results:

* `modularCharacter_torusToHxb_eq`: `Δ_{H̄_x̄}(diag t) = Δ_{T_x}(t)` for every semisimple `x` and
  `t ∈ T_x(F)` (axiom-free);
* `isMulRightInvariant_haar_HxbSub_of_torus`, `isMulRightInvariant_haar_HxbSub_of_torusOf`,
  `isMulRightInvariant_haar_HxbSub_of_compact`, `isMulRightInvariant_haar_HxbSub_of_isGammaElt`:
  axiom-free reductions and the compact-quotient / `Γ(G,H)` cases;
* `isMulRightInvariant_haar_HxbSub`, `exists_isWeilMeasure_HxbSub_haar`: `H̄_x̄(F)` is unimodular
  and the quotient measure on `H̄_x̄(F)\H̄(F)` exists for every semisimple `x` (via
  `renard_isMulRightInvariant_haar_torusOf`);
* `isMulRightInvariant_haar_torusQuot_torusOf`, `isMulRightInvariant_txQuotMeasure`:
  unimodularity of `T_x(F)/F^×` and right invariance of `txQuotMeasure` for every semisimple `x`;
* `isMulRightInvariant_haar_centralizer_diag`, `isMulRightInvariant_gxFactorMeasure`:
  unimodularity of `G_x(F) = Z_G(diag x)(F)` and right invariance of `gxFactorMeasure` for every
  semisimple `x`.
-/

noncomputable section

open MeasureTheory Topology Filter Set

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- `H_x(F) → H̄_x̄(F)`, the restriction of `H(F) → H(F)/A_{G,H}(F)`. -/
def toHxb (d : GGPData F) (x : ↥(GSpin d.QW)) : ↥(d.HxSub x) →* ↥(d.HxbSub x) :=
  (QuotientGroup.mk' d.AGHinH).subgroupMap (d.HxSub x)

theorem coe_toHxb (h : ↥(d.HxSub x)) :
    ((d.toHxb x h : ↥(d.HxbSub x)) : d.HmodAGH) = QuotientGroup.mk (h : ↥d.H) := rfl

theorem toHxb_surjective : Function.Surjective (d.toHxb x) :=
  (QuotientGroup.mk' d.AGHinH).subgroupMap_surjective _

theorem continuous_toHxb : Continuous (d.toHxb x) :=
  continuous_induced_rng.2 (QuotientGroup.continuous_mk.comp continuous_subtypeVal)

/-- `diag : T_x(F) → H_x(F)`. -/
def torusToHx (d : GGPData F) (x : ↥(GSpin d.QW)) : ↥(d.torusOf x) →* ↥(d.HxSub x) :=
  (d.diagToH.comp (d.torusOf x).subtype).codRestrict (d.HxSub x) fun t =>
    mem_HxSub_iff.mpr ((Subgroup.mem_centralizer_singleton_iff.mp t.property.1).map d.diag).eq

/-- `diag : T_x(F) → H̄_x̄(F)`. -/
def torusToHxb (d : GGPData F) (x : ↥(GSpin d.QW)) : ↥(d.torusOf x) →* ↥(d.HxbSub x) :=
  (d.toHxb x).comp (d.torusToHx x)

theorem continuous_torusToHxb : Continuous (d.torusToHxb x) := by
  refine continuous_toHxb.comp (continuous_induced_rng.2 (continuous_induced_rng.2 ?_))
  exact (continuous_diag d).comp continuous_subtypeVal

/-! ### Compact factors -/

/-- The modular character of a locally compact Hausdorff group is trivial at `q` when all powers
`q^k`, `k ∈ ℤ`, lie in a compact set (the closure of `⟨q⟩` is then a compact subgroup). -/
theorem _root_.GSpinGGP.modularCharacter_eq_one_of_zpow_mem_compact {Q : Type*} [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] {q : Q}
    {C : Set Q} (hC : IsCompact C) (hq : ∀ k : ℤ, q ^ k ∈ C) :
    Measure.modularCharacter q = 1 :=
  TauCeti.modularCharacter_eq_one_of_mem_of_isCompact
    (K := (Subgroup.zpowers q).topologicalClosure)
    (hC.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨k, rfl⟩; exact hq k) hC.isClosed))
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers q))

/-- `Δ(h̄) = 1` for `h ∈ H_x(F)` whose powers lie in a compact subset of `H(F)` (`H_x(F)` is
closed in `H(F)`). -/
theorem modularCharacter_toHxb_of_zpow {h : ↥(d.HxSub x)} {C : Set ↥d.H} (hC : IsCompact C)
    (hk : ∀ k : ℤ, (h : ↥d.H) ^ k ∈ C) : Measure.modularCharacter (d.toHxb x h) = 1 := by
  have hcl : IsClosedEmbedding (Subtype.val : ↥(d.HxSub x) → ↥d.H) :=
    (Set.isClosed_centralizer {d.diagH x}).isClosedEmbedding_subtypeVal
  refine modularCharacter_eq_one_of_zpow_mem_compact
    ((hcl.isCompact_preimage hC).image continuous_toHxb) fun k => ⟨h ^ k, ?_, map_zpow _ _ _⟩
  show ((h ^ k : ↥(d.HxSub x)) : ↥d.H) ∈ C
  rw [Subgroup.coe_zpow]
  exact hk k

/-- The powers of `(1, n)`, `n ∈ N`, lie in a compact subset of `H(F)` (`n − 1` is nilpotent,
`exists_isCompact_zpow_of_isNilpotent`). -/
theorem exists_isCompact_zpow_inr {n : GSpin d.QV} (hn : n ∈ d.N) :
    ∃ C : Set ↥d.H, IsCompact C ∧ ∀ k : ℤ, (⟨d.inr n, d.inr_mem_H hn⟩ : ↥d.H) ^ k ∈ C := by
  obtain ⟨C, hC, hCn⟩ : ∃ C : Set (CliffordAlgebra d.QV)ˣ, IsCompact C ∧
      ∀ k : ℤ, ((n : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) ^ k ∈ C := by
    have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    have : T2Space (CliffordAlgebra d.QV) := IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
      (by simp)
    exact exists_isCompact_zpow_of_isNilpotent (K := F) _ hn.2.2.2
  have hCV : IsCompact (Subtype.val ⁻¹' C : Set (GSpin d.QV)) :=
    (isClosed_GSpin d.QV).isClosedEmbedding_subtypeVal.isCompact_preimage hC
  refine ⟨_, d.isClosed_H_in_G.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hCV.image d.continuous_inr), fun k => ⟨n ^ k, ?_, ?_⟩⟩
  · show ((n ^ k : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) ∈ C
    rw [Subgroup.coe_zpow]; exact hCn k
  · exact (map_zpow d.inr n k).trans (Subgroup.coe_zpow d.H ⟨d.inr n, d.inr_mem_H hn⟩ k).symm

/-- **`Δ = 1` on `(1, n)`**, `n ∈ N`, in `H̄_x̄(F)`. -/
theorem modularCharacter_toHxb_of_eq_inr {h : ↥(d.HxSub x)} {n : GSpin d.QV} (hn : n ∈ d.N)
    (he : ((h : ↥d.H) : ↥d.G) = d.inr n) : Measure.modularCharacter (d.toHxb x h) = 1 := by
  obtain ⟨C, hC, hk⟩ := exists_isCompact_zpow_inr hn
  have e : (h : ↥d.H) = ⟨d.inr n, d.inr_mem_H hn⟩ := Subtype.ext he
  exact modularCharacter_toHxb_of_zpow hC (by rw [e]; exact hk)

/-- `Δ = 1` on the image of the scalars `A_{G,H}(F)` (they map to `1`). -/
theorem toHxb_eq_one_of_eq_diag_scalar {h : ↥(d.HxSub x)} {c : Fˣ}
    (he : ((h : ↥d.H) : ↥d.G) = d.diag (scalarGSpin d.QW c)) : d.toHxb x h = 1 := by
  apply Subtype.ext
  rw [coe_toHxb, show (h : ↥d.H) = d.diagToH (scalarGSpin d.QW c) from Subtype.ext he,
    mk_diagToH_scalarGSpin]
  rfl

/-- **`Δ = 1` on `diag(T_x(F))` when `T_x(F)/A_{G,H}(F)` is compact**: the image of
`T_x(F)` in `H̄_x̄(F)` is the image of the compact group `T_x(F)/A_{G,H}(F)`. -/
theorem modularCharacter_torusToHxb [CompactSpace (d.TorusQuot (d.torusOf x))]
    (t : ↥(d.torusOf x)) : Measure.modularCharacter (d.torusToHxb x t) = 1 := by
  have hker : d.scalarsIn (d.torusOf x) ≤ (d.torusToHxb x).ker := by
    intro s hs
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hs
    rw [MonoidHom.mem_ker]
    exact toHxb_eq_one_of_eq_diag_scalar (c := c) (by
      show d.diag ((s : ↥(GSpin d.QW))) = _
      rw [← hc])
  set φ := QuotientGroup.lift (d.scalarsIn (d.torusOf x)) (d.torusToHxb x) hker
  have hφ : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk (d.scalarsIn (d.torusOf x))).continuous_iff.mpr
      continuous_torusToHxb
  exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := φ.range)
    (isCompact_range hφ) ⟨QuotientGroup.mk t, rfl⟩

/-! ### The factor `GSpin(W'_x)`: the involution of `H̄_x̄(F)` given by `w ∈ W'_x` -/

/-- Conjugation by an anisotropic `w` with `P(x) w = w` fixes `x` (`x` commutes with `ι(w)`). -/
theorem conjιGSpin_eq_self {w : Fin d.m → F} (hw : d.QW w ≠ 0) (hwx : specP d.QW x w = w) :
    conjιGSpin d.QW hw x = x := by
  apply Subtype.ext; apply Units.ext
  rw [coe_conjιGSpin, ← (commute_ι_of_specP_eq x hwx).eq, mul_assoc, mul_smul_comm,
    CliffordAlgebra.ι_sq_scalar, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hw, map_one,
    mul_one]

/-- Conjugation by such a `w` preserves `H_x(F)`. -/
theorem conjιH_mem_HxSub {w : Fin d.m → F} (hw : d.QW w ≠ 0) (hwx : specP d.QW x w = w)
    {h : ↥d.H} (hh : h ∈ d.HxSub x) : conjιH hw h ∈ d.HxSub x := by
  rw [mem_HxSub_iff] at hh ⊢
  have e : conjιG hw (d.diag x) = d.diag x := by rw [conjιG_diag, conjιGSpin_eq_self hw hwx]
  show conjιG hw (h : ↥d.G) * d.diag x = d.diag x * conjιG hw (h : ↥d.G)
  calc conjιG hw (h : ↥d.G) * d.diag x = conjιG hw ((h : ↥d.G) * d.diag x) := by
        rw [map_mul, e]
    _ = conjιG hw (d.diag x * h) := by rw [hh]
    _ = _ := by rw [map_mul, e]

/-- The involution of `H̄_x̄(F)` induced by conjugation by `w` (`P(x) w = w`). -/
def conjιHxb {w : Fin d.m → F} (hw : d.QW w ≠ 0) (hwx : specP d.QW x w = w) :
    ↥(d.HxbSub x) →* ↥(d.HxbSub x) :=
  ((conjιHmod hw).comp (d.HxbSub x).subtype).codRestrict (d.HxbSub x) fun q => by
    obtain ⟨h, hh, e⟩ := q.property
    refine ⟨conjιH hw h, conjιH_mem_HxSub hw hwx hh, ?_⟩
    show _ = conjιHmod hw q
    rw [← e]
    rfl

theorem continuous_conjιHxb {w : Fin d.m → F} (hw : d.QW w ≠ 0) (hwx : specP d.QW x w = w) :
    Continuous (conjιHxb hw hwx) :=
  continuous_induced_rng.2 ((continuous_conjιHmod hw).comp continuous_subtypeVal)

theorem conjιHxb_conjιHxb {w : Fin d.m → F} (hw : d.QW w ≠ 0) (hwx : specP d.QW x w = w)
    (q : ↥(d.HxbSub x)) : conjιHxb hw hwx (conjιHxb hw hwx q) = q :=
  Subtype.ext (conjιHmod_conjιHmod hw q)

/-- **`Δ(u w) = 1` in `H̄_x̄(F)`** for anisotropic `u, w` with `P(x) w = w` and `(uw, uw) ∈ H_x`:
the involution `conjιHxb` maps the image of `(uw, uw)` to its inverse
(`conjιGSpin_gspinPair`). -/
theorem modularCharacter_toHxb_of_eq_diag_gspinPair {u w : Fin d.m → F} (hu : d.QW u ≠ 0)
    (hw : d.QW w ≠ 0) (hwx : specP d.QW x w = w) {h : ↥(d.HxSub x)}
    (he : ((h : ↥d.H) : ↥d.G) = d.diag (gspinPair d.QW hu hw)) :
    Measure.modularCharacter (d.toHxb x h) = 1 := by
  refine modularCharacter_eq_one_of_involutive_inv (conjιHxb hw hwx) (continuous_conjιHxb hw hwx)
    (conjιHxb_conjιHxb hw hwx) ?_
  set c := Units.mk0 (d.QW u * d.QW w) (mul_ne_zero hu hw)
  have e : conjιH hw (h : ↥d.H) = d.diagToH (scalarGSpin d.QW c) * (h : ↥d.H)⁻¹ := by
    apply Subtype.ext
    show conjιG hw ((h : ↥d.H) : ↥d.G) = d.diag (scalarGSpin d.QW c) * ((h : ↥d.H) : ↥d.G)⁻¹
    rw [he, conjιG_diag, conjιGSpin_gspinPair, map_mul, map_inv]
  apply Subtype.ext
  show conjιHmod hw (QuotientGroup.mk (h : ↥d.H)) = ((QuotientGroup.mk (h : ↥d.H))⁻¹ : d.HmodAGH)
  rw [conjιHmod_mk, e, QuotientGroup.mk_mul, mk_diagToH_scalarGSpin, one_mul, QuotientGroup.mk_inv]

end GGPData

/-- `GSpin.map` of an isometric embedding `f` maps `u w` to `f(u) f(w)`. -/
theorem GSpin.map_gspinPair {K : Type*} [Field K] [Invertible (2 : K)] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (f : Q₁ →qᵢ Q₂) (hf : IsNondeg Q₁)
    {u w : V₁} (hu : Q₁ u ≠ 0) (hw : Q₁ w ≠ 0) :
    GSpin.map f hf (gspinPair Q₁ hu hw) =
      gspinPair Q₂ (u := f u) (w := f w) (by rwa [f.map_app]) (by rwa [f.map_app]) := by
  apply Subtype.ext; apply Units.ext
  rw [GSpin.coe_map, coe_gspinPair, coe_gspinPair, map_mul, CliffordAlgebra.map_apply_ι,
    CliffordAlgebra.map_apply_ι]

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- **`Δ = 1` on `ι(diag' GSpin(W'_x))`** in `H̄_x̄(F)`: the homomorphism `a' ↦ Δ(ι(a', a'))` is
trivial on the scalars and on the products `u w` of anisotropic `u, w ∈ W'_x`
(`modularCharacter_toHxb_of_eq_diag_gspinPair`), which generate `GSpin(W'_x)`
(`closure_scalarGSpin_gspinPair`). -/
theorem modularCharacter_toHxb_of_eq_fixEmbed_diag
    (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype)) (a' : ↥(GSpin (d.restrictFix x hxn).QW))
    {h : ↥(d.HxSub x)}
    (he : ((h : ↥d.H) : ↥d.G) = d.fixEmbed hxn ((d.restrictFix x hxn).diag a')) :
    Measure.modularCharacter (d.toHxb x h) = 1 := by
  have he' := he.trans (d.fixEmbed_diag_eq hxn a')
  let d' := d.restrictFix x hxn
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  have hmem : ∀ b : ↥(GSpin d'.QW), d.diagToH (μ b) ∈ d.HxSub x := fun b => by
    rw [mem_HxSub_iff]
    have := (d.fixEmbed_commute_diag hxn (d'.diag b)).eq
    rwa [d.fixEmbed_diag_eq hxn] at this
  let φ : ↥(GSpin d'.QW) →* ↥(d.HxSub x) := (d.diagToH.comp μ).codRestrict _ hmem
  let χ : ↥(GSpin d'.QW) →* NNReal := Measure.modularCharacter.comp ((d.toHxb x).comp φ)
  have hχ : χ = 1 := by
    refine MonoidHom.eq_of_eqOn_dense (closure_scalarGSpin_gspinPair d'.nondeg) ?_
    rintro b (⟨c, rfl⟩ | ⟨u, w, hu, hw, rfl⟩)
    · show Measure.modularCharacter (d.toHxb x (φ (scalarGSpin d'.QW c))) = 1
      rw [toHxb_eq_one_of_eq_diag_scalar (c := c) (by
        show d.diag (μ (scalarGSpin d'.QW c)) = _
        rw [map_scalarGSpin]), map_one]
    · show Measure.modularCharacter (d.toHxb x (φ (gspinPair d'.QW hu hw))) = 1
      have hu' : d.QW (d.fixIsoW x u) ≠ 0 := by rwa [(d.fixIsoW x).map_app]
      have hw' : d.QW (d.fixIsoW x w) ≠ 0 := by rwa [(d.fixIsoW x).map_app]
      exact modularCharacter_toHxb_of_eq_diag_gspinPair hu' hw' (d.specP_fixIsoW w) (by
        show d.diag (μ (gspinPair d'.QW hu hw)) = _
        rw [GSpin.map_gspinPair])
  have e : h = φ a' := Subtype.ext (Subtype.ext he')
  rw [e]
  exact congr($hχ a')

/-! ### Unimodularity -/

/-- **`Δ = 1` on `H̄_x̄(F)`** for `x` semisimple, given `Δ = 1` on the image of `diag(T_x(F))`:
`H_x(F) = ι(H'_x(F)) · diag(T_x(F))` (`centralizer_diag_inf_H`), `H'_x(F)` is
`diag' GSpin(W'_x) · N'_x`, and `Δ` is trivial on the image of each factor. -/
theorem modularCharacter_toHxb_eq_one
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hT : ∀ t, Measure.modularCharacter (d.torusToHxb x t) = 1) (h : ↥(d.HxSub x)) :
    Measure.modularCharacter (d.toHxb x h) = 1 := by
  set hxn := isNondeg_fixedSub_of_isSS d.nondeg x hss
  set d' := d.restrictFix x hxn
  set χ : ↥(d.HxSub x) →* NNReal := Measure.modularCharacter.comp (d.toHxb x)
  set K : Subgroup ↥d.G := (χ.ker.map (d.HxSub x).subtype).map d.H.subtype
  have memK : ∀ h₁ : ↥(d.HxSub x), Measure.modularCharacter (d.toHxb x h₁) = 1 →
      ((h₁ : ↥d.H) : ↥d.G) ∈ K := fun h₁ h1 => ⟨h₁, ⟨h₁, h1, rfl⟩, rfl⟩
  have hHx : ∀ {g : ↥d.G} (hgH : g ∈ d.H), Commute g (d.diag x) →
      (⟨g, hgH⟩ : ↥d.H) ∈ d.HxSub x := fun _ hc => mem_HxSub_iff.mpr hc.eq
  have hle : Subgroup.centralizer {d.diag x} ⊓ d.H ≤ K := by
    rw [d.centralizer_diag_inf_H hxn hss]
    refine sup_le ?_ ?_
    · rintro _ ⟨h', hh', rfl⟩
      have hn : d'.nPart h' ∈ d'.N := hh'
      have e : h' = d'.diag (d'.fst h') * d'.inr (d'.nPart h') :=
        d'.G_ext ((map_mul d'.fst _ _).trans (mul_one _)).symm
          ((map_mul d'.snd _ _).trans (mul_inv_cancel_left _ _)).symm
      rw [e, map_mul]
      refine K.mul_mem ?_ ?_
      · exact memK ⟨_, hHx (d.fixEmbed_H hxn (d'.diag_mem_H _)) (d.fixEmbed_commute_diag hxn _)⟩
          (modularCharacter_toHxb_of_eq_fixEmbed_diag hxn _ rfl)
      · exact memK ⟨_, hHx (d.fixEmbed_H hxn (d'.inr_mem_H hn)) (d.fixEmbed_commute_diag hxn _)⟩
          (modularCharacter_toHxb_of_eq_inr (d.map_mem_N hxn hn) (d.G_ext rfl rfl))
    · rintro _ ⟨t, ht, rfl⟩
      exact memK (d.torusToHx x ⟨t, ht⟩) (hT ⟨t, ht⟩)
  have hg : ((h : ↥d.H) : ↥d.G) ∈ Subgroup.centralizer {d.diag x} ⊓ d.H :=
    ⟨Subgroup.mem_centralizer_singleton_iff.mpr (mem_HxSub_iff.mp h.property), (h : ↥d.H).property⟩
  obtain ⟨_, ⟨h₁, hh₁, rfl⟩, e⟩ := hle hg
  have : h₁ = h := Subtype.ext (Subtype.ext e)
  rw [← this]
  exact hh₁

/-- **`H̄_x̄(F)` is unimodular** for `x` semisimple, provided the modular character of `H̄_x̄(F)` is
trivial on the image of `diag(T_x(F))` (`modularCharacter_toHxb_eq_one`). -/
theorem isMulRightInvariant_haar_HxbSub_of_torus
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hT : ∀ t, Measure.modularCharacter (d.torusToHxb x t) = 1) :
    (Measure.haar : Measure ↥(d.HxbSub x)).IsMulRightInvariant :=
  ⟨fun q => by
    obtain ⟨h, rfl⟩ := toHxb_surjective q
    exact map_mul_right_haar_eq_self_of_modularCharacter_eq_one
      (modularCharacter_toHxb_eq_one hss hT h)⟩

/-- **`H̄_x̄(F)` is unimodular** for `x` semisimple with `T_x(F)/A_{G,H}(F)` compact (axiom-free:
the image of `diag(T_x(F))` in `H̄_x̄(F)` is then compact, `modularCharacter_torusToHxb`). -/
theorem isMulRightInvariant_haar_HxbSub_of_compact
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    [CompactSpace (d.TorusQuot (d.torusOf x))] :
    (Measure.haar : Measure ↥(d.HxbSub x)).IsMulRightInvariant :=
  isMulRightInvariant_haar_HxbSub_of_torus hss modularCharacter_torusToHxb

/-- **`H̄_x̄(F)` is unimodular for `x ∈ Γ(G,H)`** (axiom-free, via `IsGammaElt`: `x` semisimple
and `T_x(F)/A_{G,H}(F)` compact). -/
theorem isMulRightInvariant_haar_HxbSub_of_isGammaElt (hx : d.IsGammaElt x) :
    (Measure.haar : Measure ↥(d.HxbSub x)).IsMulRightInvariant :=
  have := hx.2.2
  isMulRightInvariant_haar_HxbSub_of_compact hx.1

/-! ### Modular character on `diag(T_x(F))` via the product map (axiom-free) -/

/-- `ι : H'_x(F) → H_x(F)`. -/
def fixHToHx (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype)) :
    ↥(d.restrictFix x hxn).H →* ↥(d.HxSub x) where
  toFun h' := ⟨⟨d.fixEmbed hxn h', d.fixEmbed_H hxn h'.property⟩,
    mem_HxSub_iff.mpr (d.fixEmbed_commute_diag hxn h').eq⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

theorem commute_fixHToHx_torusToHx (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (h' : ↥(d.restrictFix x hxn).H) (t : ↥(d.torusOf x)) :
    Commute (d.fixHToHx hxn h') (d.torusToHx x t) :=
  Subtype.ext (Subtype.ext (d.commute_fixEmbed_pair_incl hxn h' t.property t.property).eq)

/-- The product homomorphism `H'_x(F) × T_x(F) → H_x(F)`, `(h', t) ↦ ι(h') · diag(t)`. -/
def hxProd (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype)) :
    ↥(d.restrictFix x hxn).H × ↥(d.torusOf x) →* ↥(d.HxSub x) :=
  (d.fixHToHx hxn).noncommCoprod (d.torusToHx x) (d.commute_fixHToHx_torusToHx hxn)

/-- The product homomorphism `H'_x(F) × T_x(F) → H̄_x̄(F)`, `(h', t) ↦ [ι(h') · diag(t)]`. -/
def hxbProd (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype)) :
    ↥(d.restrictFix x hxn).H × ↥(d.torusOf x) →* ↥(d.HxbSub x) :=
  (d.toHxb x).comp (d.hxProd hxn)

@[simp] theorem hxbProd_one_left (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (t : ↥(d.torusOf x)) : d.hxbProd hxn (1, t) = d.torusToHxb x t := by
  simp [hxbProd, hxProd, MonoidHom.noncommCoprod_apply, torusToHxb]

theorem continuous_hxbProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype)) :
    Continuous (d.hxbProd hxn) := by
  refine continuous_toHxb.comp (Continuous.mul ?_ ?_)
  · exact ((d.continuous_fixEmbed hxn).comp (continuous_subtypeVal.comp _root_.continuous_fst)
      |>.subtype_mk _).subtype_mk _
  · exact (((continuous_diag d).comp (continuous_subtypeVal.comp _root_.continuous_snd)).subtype_mk
      _).subtype_mk _

theorem surjective_hxProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Function.Surjective (d.hxProd hxn) := by
  intro h
  have hg : ((h : ↥d.H) : ↥d.G) ∈ Subgroup.centralizer {d.diag x} ⊓ d.H :=
    ⟨Subgroup.mem_centralizer_singleton_iff.mpr (mem_HxSub_iff.mp h.property), (h : ↥d.H).property⟩
  rw [d.centralizer_diag_inf_H hxn hss] at hg
  have hle : (d.restrictFix x hxn).H.map (d.fixEmbed hxn) ⊔ (d.torusOf x).map d.diag ≤
      ((d.hxProd hxn).range.map (d.HxSub x).subtype).map d.H.subtype := by
    refine sup_le ?_ ?_
    · rintro _ ⟨h', hh', rfl⟩
      exact ⟨d.fixHToHx hxn ⟨h', hh'⟩, ⟨d.fixHToHx hxn ⟨h', hh'⟩,
        ⟨(⟨h', hh'⟩, 1), by simp [hxProd]⟩, rfl⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨d.torusToHx x ⟨t, ht⟩, ⟨d.torusToHx x ⟨t, ht⟩,
        ⟨(1, ⟨t, ht⟩), by simp [hxProd]⟩, rfl⟩, rfl⟩
  obtain ⟨_, ⟨h₁, ⟨p, hp⟩, rfl⟩, he⟩ := hle hg
  exact ⟨p, hp.trans (Subtype.ext (Subtype.ext he))⟩

theorem surjective_hxbProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Function.Surjective (d.hxbProd hxn) :=
  toHxb_surjective.comp (surjective_hxProd hxn hss)

theorem isOpenMap_hxbProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    IsOpenMap (d.hxbProd hxn) := by
  have : LocallyCompactSpace ↥(d.restrictFix x hxn).H :=
    (d.restrictFix x hxn).isClosed_H_in_G.locallyCompactSpace
  have : SecondCountableTopology ↥(d.restrictFix x hxn).H :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact (d.hxbProd hxn).isOpenMap_of_sigmaCompact (surjective_hxbProd hxn hss)
    (continuous_hxbProd hxn)

/-- `hxbProd` exhibits `H̄_x̄(F)` as a topological group quotient of `H'_x(F) × T_x(F)`. -/
theorem isSES_hxbProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    TopologicalGroup.IsSES (d.hxbProd hxn).ker.subtype (d.hxbProd hxn) :=
  TopologicalGroup.IsSES.ofIsOpenQuotientMap
    ⟨surjective_hxbProd hxn hss, continuous_hxbProd hxn, isOpenMap_hxbProd hxn hss⟩
    _ (by
      have h := (isClosed_singleton (x := (1 : ↥(d.HxbSub x)))).preimage (continuous_hxbProd hxn)
      simpa [MonoidHom.coe_ker] using h)
    fun _ => Iff.rfl

/-- The kernel of `hxbProd` is central in `H'_x(F) × T_x(F)` (every element has `H'_x`-coordinate
a scalar pair and `T_x`-coordinate a scalar, via `centProd_eq_one_iff`). -/
theorem ker_hxbProd_le_center (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype)) :
    (d.hxbProd hxn).ker ≤ Subgroup.center (↥(d.restrictFix x hxn).H × ↥(d.torusOf x)) := by
  rintro ⟨h', t⟩ hk
  rw [MonoidHom.mem_ker] at hk
  have hmk : QuotientGroup.mk (d.hxProd hxn (h', t) : ↥d.H) = (1 : d.HmodAGH) :=
    congrArg Subtype.val hk
  have hmem : (d.hxProd hxn (h', t) : ↥d.H) ∈ d.AGHinH :=
    (QuotientGroup.eq_one_iff _).mp hmk
  obtain ⟨c, hc⟩ := exists_eq_diag_scalar_of_mem_AGH (Subgroup.mem_subgroupOf.mp hmem)
  have hcp : d.centProd hxn ((h' : ↥(d.restrictFix x hxn).G),
      (t * d.txScalar x c⁻¹, t * d.txScalar x c⁻¹)) = 1 := by
    have hmul : d.fixEmbed hxn (h' : ↥(d.restrictFix x hxn).G) *
        d.diag (t : ↥(GSpin d.QW)) = d.diag (scalarGSpin d.QW c) := hc
    rw [centProd_apply]
    change d.fixEmbed hxn (h' : ↥(d.restrictFix x hxn).G) *
        d.diag ((t : ↥(GSpin d.QW)) * scalarGSpin d.QW c⁻¹) = 1
    rw [map_mul, ← mul_assoc, hmul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  obtain ⟨c₁, c₂, hh', ht, -⟩ := (d.centProd_eq_one_iff hxn _ _).mp hcp
  have ht' : (t : ↥(GSpin d.QW)) = scalarGSpin d.QW (c₁⁻¹ * c) := by
    change (t : ↥(GSpin d.QW)) * scalarGSpin d.QW c⁻¹ = scalarGSpin d.QW c₁⁻¹ at ht
    calc (t : ↥(GSpin d.QW))
        = (t : ↥(GSpin d.QW)) * scalarGSpin d.QW c⁻¹ * scalarGSpin d.QW c := by
            rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = scalarGSpin d.QW (c₁⁻¹ * c) := by rw [ht, map_mul]
  rw [Subgroup.mem_center_iff]
  rintro ⟨a', s⟩
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (a' : ↥(d.restrictFix x hxn).G) * (h' : ↥(d.restrictFix x hxn).G) =
      (h' : ↥(d.restrictFix x hxn).G) * (a' : ↥(d.restrictFix x hxn).G)
    rw [hh']
    exact Subtype.ext (Units.ext ((d.restrictFix x hxn).scalarPair_commute c₁ c₂ _).symm)
  · change (s : ↥(GSpin d.QW)) * (t : ↥(GSpin d.QW)) =
      (t : ↥(GSpin d.QW)) * (s : ↥(GSpin d.QW))
    rw [ht']
    exact (scalarGSpin_commute d.QW (c₁⁻¹ * c) (s : ↥(GSpin d.QW))).symm.eq

/-- **`Δ_{H̄_x̄}(diag t) = Δ_{T_x}(t)` for every semisimple `x` and `t ∈ T_x(F)`** (axiom-free):
`hxbProd : H'_x(F) × T_x(F) → H̄_x̄(F)` is a short exact sequence with central kernel
(`isSES_hxbProd`, `ker_hxbProd_le_center`), so `modularCharacter_eq_of_commute` and
`modularCharacter_prod` identify the modular character on `(1, t)` with that of `T_x(F)`. -/
theorem modularCharacter_torusToHxb_eq
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (t : ↥(d.torusOf x)) :
    Measure.modularCharacter (d.torusToHxb x t) = Measure.modularCharacter t := by
  set hxn := isNondeg_fixedSub_of_isSS d.nondeg x hss
  have hLC : LocallyCompactSpace ↥(d.restrictFix x hxn).H :=
    (d.restrictFix x hxn).isClosed_H_in_G.locallyCompactSpace
  have hT2 : T2Space ↥(d.restrictFix x hxn).H := inferInstance
  have heq := (d.isSES_hxbProd hxn hss).modularCharacter_eq_of_commute (b := (1, t)) fun k =>
    (Subgroup.mem_center_iff.mp (d.ker_hxbProd_le_center hxn k.property) (1, t)).symm
  rw [hxbProd_one_left] at heq
  rw [← heq, Measure.modularCharacter_prod, map_one, one_mul]

/-- **`H̄_x̄(F)` is unimodular** for `x` semisimple as soon as `T_x(F)` is unimodular
(axiom-free, combining `isMulRightInvariant_haar_HxbSub_of_torus` and
`modularCharacter_torusToHxb_eq`). -/
theorem isMulRightInvariant_haar_HxbSub_of_torusOf
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    [(Measure.haar : Measure ↥(d.torusOf x)).IsMulRightInvariant] :
    (Measure.haar : Measure ↥(d.HxbSub x)).IsMulRightInvariant :=
  isMulRightInvariant_haar_HxbSub_of_torus hss fun t => by
    rw [modularCharacter_torusToHxb_eq hss t]
    exact Measure.modularCharacter_eq_one_of_isMulRightInvariant
      (Measure.haar : Measure ↥(d.torusOf x)) t

/-! ### Unconditional unimodularity for every semisimple `x` -/

/-- **`Δ_{H̄_x̄}(diag t) = 1` for every semisimple `x` and `t ∈ T_x(F)`** (via
`renard_isMulRightInvariant_haar_torusOf` and `modularCharacter_torusToHxb_eq`). -/
theorem modularCharacter_torusToHxb_of_isSS
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (t : ↥(d.torusOf x)) :
    Measure.modularCharacter (d.torusToHxb x t) = 1 := by
  have := renard_isMulRightInvariant_haar_torusOf d x hss
  rw [modularCharacter_torusToHxb_eq hss t]
  exact Measure.modularCharacter_eq_one_of_isMulRightInvariant
    (Measure.haar : Measure ↥(d.torusOf x)) t

/-- **`H̄_x̄(F)` is unimodular** for every semisimple `x`
(via `isMulRightInvariant_haar_HxbSub_of_torusOf` and `renard_isMulRightInvariant_haar_torusOf`). -/
theorem isMulRightInvariant_haar_HxbSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (Measure.haar : Measure ↥(d.HxbSub x)).IsMulRightInvariant :=
  have := renard_isMulRightInvariant_haar_torusOf d x hss
  isMulRightInvariant_haar_HxbSub_of_torusOf hss

/-- **The quotient measure on `H̄_x̄(F)\H̄(F)`** for the Haar measures of `H̄(F)` and `H̄_x̄(F)`,
for every semisimple `x`. -/
theorem exists_isWeilMeasure_HxbSub_haar
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ m : Measure (CosetSpace (d.HxbSub x).subtype),
      IsWeilMeasure (d.HxbSub x).subtype (Measure.haar : Measure d.HmodAGH)
        (Measure.haar : Measure ↥(d.HxbSub x)) m := by
  have := isMulRightInvariant_haar_HxbSub hss
  exact exists_isWeilMeasure_HxbSub Measure.haar

/-- **`T_x(F)/F^×` is unimodular** for every semisimple `x`: quotient of the unimodular group
`T_x(F)` (`renard_isMulRightInvariant_haar_torusOf`) by the closed central subgroup `F^×`
(`isMulRightInvariant_haar_quotient_of_le_center`). -/
theorem isMulRightInvariant_haar_torusQuot_torusOf
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (Measure.haar : Measure (d.TorusQuot (d.torusOf x))).IsMulRightInvariant := by
  have := renard_isMulRightInvariant_haar_torusOf d x hss
  refine isMulRightInvariant_haar_quotient_of_le_center (d.scalarsIn (d.torusOf x))
    (d.isClosed_scalarsIn_torusOf x) ?_
  intro s hs
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hs
  rw [Subgroup.mem_center_iff]
  intro t
  refine Subtype.ext ?_
  change (t : ↥(GSpin d.QW)) * (s : ↥(GSpin d.QW)) = (s : ↥(GSpin d.QW)) * (t : ↥(GSpin d.QW))
  rw [← hc]
  exact (scalarGSpin_commute d.QW c (t : ↥(GSpin d.QW))).symm.eq

/-- **`txQuotMeasure` on `T_x(F)/F^×` is right invariant** for every semisimple `x`. -/
theorem isMulRightInvariant_txQuotMeasure
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (d.txQuotMeasure x).IsMulRightInvariant := by
  have := isMulRightInvariant_haar_torusQuot_torusOf hss
  exact isMulRightInvariant_of_haar (d.txQuotMeasure x)

/-- The kernel of `centProd` is central in `G'_x(F) × T_x(F) × T_x(F)`. -/
theorem kerCentProd_le_center (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) :
    d.kerCentProd hx ≤ Subgroup.center (d.CentProdDom hx) := by
  intro k hk
  obtain ⟨c, rfl⟩ := exists_eq_centProdKer hx hk
  rw [Subgroup.mem_center_iff]
  rintro ⟨g', t₁, t₂⟩
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · exact Subtype.ext (Units.ext ((d.restrictFix x hx).scalarPair_commute c.1 c.2 _).symm)
  · exact (scalarGSpin_commute d.QW c.1⁻¹ (t₁ : ↥(GSpin d.QW))).symm.eq
  · exact (scalarGSpin_commute d.QW c.2⁻¹ (t₂ : ↥(GSpin d.QW))).symm.eq

/-- **`G_x(F) = Z_G(diag x)(F)` is unimodular** for every semisimple `x`: `centProdCent` exhibits
`G_x(F)` as the quotient of the unimodular group `G'_x(F) × T_x(F) × T_x(F)` by a closed central
subgroup (`isSES_centProdCent`, `kerCentProd_le_center`). -/
theorem isMulRightInvariant_haar_centralizer_diag
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (Measure.haar : Measure ↥(Subgroup.centralizer {d.diag x})).IsMulRightInvariant := by
  set hx := isNondeg_fixedSub_of_isSS d.nondeg x hss
  have := renard_isMulRightInvariant_haar_torusOf d x hss
  refine Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one fun z => ?_
  obtain ⟨p, rfl⟩ := d.surjective_centProdCent hx hss z
  have heq := (d.isSES_centProdCent hx hss).modularCharacter_eq_of_commute (b := p) fun k =>
    (Subgroup.mem_center_iff.mp (d.kerCentProd_le_center hx k.property) p).symm
  rw [← heq, Measure.modularCharacter_prod, Measure.modularCharacter_prod,
    (d.restrictFix x hx).modularCharacter_G p.1,
    Measure.modularCharacter_eq_one_of_isMulRightInvariant
      (Measure.haar : Measure ↥(d.torusOf x)) p.2.1,
    Measure.modularCharacter_eq_one_of_isMulRightInvariant
      (Measure.haar : Measure ↥(d.torusOf x)) p.2.2,
    one_mul, one_mul]

/-- **`gxFactorMeasure` on `G_x(F)` is right invariant** for every semisimple `x`. -/
theorem isMulRightInvariant_gxFactorMeasure (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (d.gxFactorMeasure hx hss).IsMulRightInvariant := by
  have := isMulRightInvariant_haar_centralizer_diag hss
  exact isMulRightInvariant_of_haar (d.gxFactorMeasure hx hss)

end GGPData

end GSpinGGP
