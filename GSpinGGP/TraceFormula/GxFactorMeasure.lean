/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdProduct
import GSpinGGP.Foundations.HaarNormalQuotient
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# The Haar measure on `G_x(F)` corresponding to the product measure

For semisimple `x`, `centProdCent : G'_x(F) × (T_x(F) × T_x(F)) → G_x(F) = Z_G(diag x)(F)` is a
continuous open surjective homomorphism (`surjective_centProdCent`, `isOpenMap_centProdCent`)
whose kernel is the antidiagonal `{((c₁, c₂), c₁⁻¹, c₂⁻¹)} ≅ F^× × F^×` (`centProd_eq_one_iff`,
`centProdKer`).  So `G_x(F)` is the quotient of `G'_x(F) × T_x(F) × T_x(F)` by this kernel, and a
Haar measure on `G_x(F)` is obtained from the product of the Haar measures of the three factors
by dividing by a Haar measure on the kernel.  This file fixes that measure.

Conventions.  The measure on the kernel is the one Beuzart-Plessis uses for the split part `A_T`
of a torus (Astérisque 418, §1.6, p. 30, `p`-adic case: "the unique Haar measure such that the
maximal compact subgroup of `A_T(F)` is of measure 1"), applied here to the split torus
`F^× × F^×` forming the kernel; that this kernel measure is the one to divide by, and that the
factors carry `Measure.haar` (BP fixes the measures on `G(F)` and its subgroups through the
exponential map, §1.6, p. 30), are choices made here.

## Main definitions and results

* `kerCentProd`: the kernel of `centProd`, a closed subgroup of `G'_x(F) × T_x(F) × T_x(F)`.
* `kerUnits`: its subgroup of pairs of units `{((c₁, c₂), c₁⁻¹, c₂⁻¹) : ‖c₁‖ = ‖c₂‖ = 1}`
  (`mem_kerUnits_iff`), compact and open, containing every compact subgroup
  (`le_kerUnits_of_isCompact`): the maximal compact subgroup.
* `IsKerDcMeasure`, `kerDc`, `isKerDcMeasure_kerDc`, `IsKerDcMeasure.unique`: the Haar measure on
  the kernel giving `kerUnits` measure `1` exists and is unique.
* `IsGxFactorMeasure hss μ`: `μ` is a Haar measure on `G_x(F)` and Weil's formula
  `∫ φ d(dg' ⊗ dt₁ ⊗ dt₂) = ∫_{G_x(F)} ∫_{ker} φ(s(z) k) d_c k dμ(z)` holds for every
  `φ ∈ C_c(G'_x(F) × T_x(F) × T_x(F))` and every section `s` of `centProdCent`.
* `exists_isGxFactorMeasure`, `IsGxFactorMeasure.unique`: such a `μ` exists, as a positive finite
  multiple of `Measure.haar`, and is unique.  `gxFactorMeasure` is that measure
  (`isGxFactorMeasure_gxFactorMeasure`, `gxFactorMeasure_eq_of_isGxFactorMeasure`).
* `IsGxFactorMeasure.integral_eq`, `IsGxFactorMeasure.integral_tensor`: Weil's formula with
  `kerDc`, and its form for a tensor `f' ⊗ f₁ ⊗ f₂` of compactly supported functions,
  `(∫ f')(∫ f₁)(∫ f₂) = ∫_{G_x(F)} ∫_{ker} (f' ⊗ f₁ ⊗ f₂)(s(z) k) d_c k dμ(z)`.
-/

noncomputable section

open MeasureTheory Topology
open scoped ENNReal NNReal

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- `G(F)` is second countable (`subgroup_secondCountableTopology`), over any local field (the
copies in `GGP/Levi.lean` and `TraceFormula/Basic.lean` are stated for `p`-adic fields). -/
instance secondCountableTopology_G_localField (d : GGPData F) : SecondCountableTopology ↥d.G :=
  subgroup_secondCountableTopology F d.ambient d.G

/-- Centralizers in `G(F)` are closed, hence locally compact. -/
instance locallyCompactSpace_centralizer (d : GGPData F) (s : Set ↥d.G) :
    LocallyCompactSpace ↥(Subgroup.centralizer s) :=
  (Set.isClosed_centralizer s).locallyCompactSpace

/-- Centralizers in `G(F)` are second countable. -/
instance secondCountableTopology_centralizer (d : GGPData F) (s : Set ↥d.G) :
    SecondCountableTopology ↥(Subgroup.centralizer s) :=
  TopologicalSpace.Subtype.secondCountableTopology _

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- Instance search does not find the instances on `↥d.G` for `d.restrictFix x hx` (an `abbrev`
whose structure-literal unfolding changes the discrimination-tree key), so we restate them. -/
instance instT2SpaceRestrictFixG : T2Space ↥(d.restrictFix x hx).G :=
  instT2SpaceG (d.restrictFix x hx)

/-- `G'_x(F)` is locally compact. -/
instance instLocallyCompactSpaceRestrictFixG : LocallyCompactSpace ↥(d.restrictFix x hx).G :=
  instLocallyCompactSpaceG (d.restrictFix x hx)

/-- `G'_x(F)` is second countable. -/
instance instSecondCountableTopologyRestrictFixG :
    SecondCountableTopology ↥(d.restrictFix x hx).G :=
  subgroup_secondCountableTopology F (d.restrictFix x hx).ambient (d.restrictFix x hx).G

/-- The source `G'_x(F) × T_x(F) × T_x(F)` of `centProd`. -/
abbrev CentProdDom : Type :=
  ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))

/-- **The kernel of `centProd`**: the antidiagonal `{((c₁, c₂), c₁⁻¹, c₂⁻¹)}`
(`exists_eq_centProdKer`, `centProd_centProdKer`). -/
abbrev kerCentProd : Subgroup (d.CentProdDom hx) := (d.centProd hx).ker

/-- The kernel of `centProd` is closed (`centProd` is continuous). -/
theorem isClosed_kerCentProd : IsClosed (d.kerCentProd hx : Set (d.CentProdDom hx)) := by
  have h := (isClosed_singleton (x := (1 : ↥d.G))).preimage (d.continuous_centProd hx)
  simpa [MonoidHom.coe_ker] using h

/-- The kernel of `centProd` is locally compact (closed). -/
instance locallyCompactSpace_kerCentProd : LocallyCompactSpace ↥(d.kerCentProd hx) :=
  (d.isClosed_kerCentProd hx).locallyCompactSpace

/-- The kernel of `centProd` is second countable. -/
instance secondCountableTopology_kerCentProd : SecondCountableTopology ↥(d.kerCentProd hx) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The product `dg' ⊗ dt₁ ⊗ dt₂` of the Haar measures `Measure.haar` of the three factors. -/
def centProdDomMeasure : Measure (d.CentProdDom hx) :=
  (Measure.haar : Measure ↥(d.restrictFix x hx).G).prod
    ((Measure.haar : Measure ↥(d.torusOf x)).prod (Measure.haar : Measure ↥(d.torusOf x)))

/-- The product `dg' ⊗ dt₁ ⊗ dt₂` is a Haar measure on `G'_x(F) × T_x(F) × T_x(F)`. -/
instance isHaarMeasure_centProdDomMeasure : (d.centProdDomMeasure hx).IsHaarMeasure := by
  unfold centProdDomMeasure
  have : ((Measure.haar : Measure ↥(d.torusOf x)).prod
    (Measure.haar : Measure ↥(d.torusOf x))).IsHaarMeasure := inferInstance
  exact Measure.prod.instIsHaarMeasure _ _

/-- `centProd` exhibits `G_x(F)` as the quotient of `G'_x(F) × T_x(F) × T_x(F)` by `kerCentProd`
(semisimple `x`): a short exact sequence of topological groups. -/
theorem isSES_centProdCent
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    TopologicalGroup.IsSES (d.kerCentProd hx).subtype (d.centProdCent hx hss) :=
  TopologicalGroup.IsSES.ofIsOpenQuotientMap
    ⟨d.surjective_centProdCent hx hss, (d.continuous_centProd hx).subtype_mk _,
      d.isOpenMap_centProdCent hx hss⟩
    _ (d.isClosed_kerCentProd hx) fun p => by
      rw [MonoidHom.mem_ker, ← Subtype.coe_inj, coe_centProdCent]; rfl

/-! ## The maximal compact subgroup of the kernel and `d_c k` -/

section Ultrametric

variable [IsUltrametricDist F]

/-- `(c₁, c₂) ↦ ((c₁, c₂), c₁⁻¹, c₂⁻¹)` as a map onto `kerCentProd` (`exists_eq_centProdKer`). -/
def kerMk (c : Fˣ × Fˣ) : ↥(d.kerCentProd hx) := ⟨d.centProdKer hx c, centProd_centProdKer hx c⟩

/-- `(c₁, c₂) ↦ ((c₁, c₂), c₁⁻¹, c₂⁻¹)` is continuous. -/
theorem continuous_kerMk : Continuous (d.kerMk hx) :=
  (continuous_centProdKer hx).subtype_mk _

omit [IsUltrametricDist F] in
/-- Every element of the kernel is `((c₁, c₂), c₁⁻¹, c₂⁻¹)` (`exists_eq_centProdKer`). -/
theorem surjective_kerMk : Function.Surjective (d.kerMk hx) := by
  rintro ⟨k, hk⟩
  obtain ⟨c, rfl⟩ := exists_eq_centProdKer hx hk
  exact ⟨c, rfl⟩

/-- The norm character `N(t₁)` of the first `T_x` coordinate, on the kernel (`detChar`). -/
def kerNorm₁ : ↥(d.kerCentProd hx) →* Fˣ :=
  (detChar d.QW).comp ((d.torusOf x).subtype.comp ((MonoidHom.fst _ _).comp
    ((MonoidHom.snd _ _).comp (d.kerCentProd hx).subtype)))

/-- The norm character `N(t₂)` of the second `T_x` coordinate, on the kernel (`detChar`). -/
def kerNorm₂ : ↥(d.kerCentProd hx) →* Fˣ :=
  (detChar d.QW).comp ((d.torusOf x).subtype.comp ((MonoidHom.snd _ _).comp
    ((MonoidHom.snd _ _).comp (d.kerCentProd hx).subtype)))

/-- `N(t₁)` is continuous on the kernel. -/
theorem continuous_kerNorm₁ :
    Continuous fun k : ↥(d.kerCentProd hx) => ((d.kerNorm₁ hx k : Fˣ) : F) :=
  (continuous_detChar d.QW).comp (continuous_subtypeVal.comp
    (_root_.continuous_fst.comp (_root_.continuous_snd.comp continuous_subtypeVal)))

/-- `N(t₂)` is continuous on the kernel. -/
theorem continuous_kerNorm₂ :
    Continuous fun k : ↥(d.kerCentProd hx) => ((d.kerNorm₂ hx k : Fˣ) : F) :=
  (continuous_detChar d.QW).comp (continuous_subtypeVal.comp
    (_root_.continuous_snd.comp (_root_.continuous_snd.comp continuous_subtypeVal)))

/-- `N(t₁)` at `((c₁, c₂), c₁⁻¹, c₂⁻¹)` is `c₁⁻ⁿ`, `n = dim C(W)` (`detChar_scalarGSpin`). -/
theorem kerNorm₁_kerMk (c : Fˣ × Fˣ) :
    ((d.kerNorm₁ hx (d.kerMk hx c) : Fˣ) : F) =
      ((c.1⁻¹ : Fˣ) : F) ^ Module.finrank F (CliffordAlgebra d.QW) := by
  change ((detChar d.QW ((d.txScalar x c.1⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) : Fˣ) : F) = _
  rw [coe_txScalar, detChar_scalarGSpin]

/-- `N(t₂)` at `((c₁, c₂), c₁⁻¹, c₂⁻¹)` is `c₂⁻ⁿ`, `n = dim C(W)` (`detChar_scalarGSpin`). -/
theorem kerNorm₂_kerMk (c : Fˣ × Fˣ) :
    ((d.kerNorm₂ hx (d.kerMk hx c) : Fˣ) : F) =
      ((c.2⁻¹ : Fˣ) : F) ^ Module.finrank F (CliffordAlgebra d.QW) := by
  change ((detChar d.QW ((d.txScalar x c.2⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) : Fˣ) : F) = _
  rw [coe_txScalar, detChar_scalarGSpin]

omit [IsUltrametricDist F] in
/-- `‖c⁻¹‖ⁿ = 1 ↔ ‖c‖ = 1` for `n = dim C(W) ≠ 0`. -/
theorem norm_inv_pow_finrank_eq_one_iff (c : Fˣ) :
    ‖((c⁻¹ : Fˣ) : F) ^ Module.finrank F (CliffordAlgebra d.QW)‖ = 1 ↔ ‖(c : F)‖ = 1 := by
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (finrank_cliffordAlgebra_ne_zero d.QW),
    Units.val_inv_eq_inv_val, norm_inv, inv_eq_one]

/-- **The pairs of units in the kernel**, `{k : ‖N(t₁)‖ = ‖N(t₂)‖ = 1}`, which is
`{((c₁, c₂), c₁⁻¹, c₂⁻¹) : ‖c₁‖ = ‖c₂‖ = 1}` (`mem_kerUnits_iff`).  It is the maximal compact
subgroup of the kernel (`isCompact_kerUnits`, `le_kerUnits_of_isCompact`). -/
def kerUnits : Subgroup ↥(d.kerCentProd hx) where
  carrier := {k | ‖((d.kerNorm₁ hx k : Fˣ) : F)‖ = 1 ∧ ‖((d.kerNorm₂ hx k : Fˣ) : F)‖ = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul, norm_mul] at ha hb ⊢
    rw [ha.1, hb.1, ha.2, hb.2, one_mul]; exact ⟨rfl, rfl⟩
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_inv, Units.val_inv_eq_inv_val, norm_inv] at ha ⊢
    rw [ha.1, ha.2, inv_one]; exact ⟨rfl, rfl⟩

/-- `kerUnits` is the set of `((c₁, c₂), c₁⁻¹, c₂⁻¹)` with `‖c₁‖ = ‖c₂‖ = 1`. -/
theorem mem_kerUnits_iff (k : ↥(d.kerCentProd hx)) :
    k ∈ d.kerUnits hx ↔ ∃ c : Fˣ × Fˣ, ‖(c.1 : F)‖ = 1 ∧ ‖(c.2 : F)‖ = 1 ∧ d.kerMk hx c = k := by
  have key : ∀ c : Fˣ × Fˣ, d.kerMk hx c ∈ d.kerUnits hx ↔ ‖(c.1 : F)‖ = 1 ∧ ‖(c.2 : F)‖ = 1 :=
    fun c => by
      change ‖((d.kerNorm₁ hx (d.kerMk hx c) : Fˣ) : F)‖ = 1 ∧
        ‖((d.kerNorm₂ hx (d.kerMk hx c) : Fˣ) : F)‖ = 1 ↔ _
      rw [kerNorm₁_kerMk, kerNorm₂_kerMk, norm_inv_pow_finrank_eq_one_iff,
        norm_inv_pow_finrank_eq_one_iff]
  refine ⟨fun hk => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := d.surjective_kerMk hx k
    exact ⟨c, ((key c).1 hk).1, ((key c).1 hk).2, rfl⟩
  · rintro ⟨c, h1, h2, rfl⟩
    exact (key c).2 ⟨h1, h2⟩

/-- `kerUnits` is open (spheres are open in an ultrametric field). -/
theorem isOpen_kerUnits : IsOpen (d.kerUnits hx : Set ↥(d.kerCentProd hx)) := by
  have h1 := (IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage
    (d.continuous_kerNorm₁ hx)
  have h2 := (IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage
    (d.continuous_kerNorm₂ hx)
  convert h1.inter h2 using 1
  ext k
  simp [kerUnits, mem_sphere_iff_norm]

/-- `kerUnits` is compact: the image of `{‖c₁‖ = 1} × {‖c₂‖ = 1}` under `kerMk`. -/
theorem isCompact_kerUnits : IsCompact (d.kerUnits hx : Set ↥(d.kerCentProd hx)) := by
  have e : (d.kerUnits hx : Set ↥(d.kerCentProd hx)) =
      d.kerMk hx '' ({c : Fˣ | ‖(c : F)‖ = 1} ×ˢ {c : Fˣ | ‖(c : F)‖ = 1}) := by
    ext k
    rw [SetLike.mem_coe, mem_kerUnits_iff]
    constructor
    · rintro ⟨c, h1, h2, rfl⟩; exact ⟨c, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; exact ⟨c, h1, h2, rfl⟩
  rw [e]
  exact (isCompact_unitSphere.prod isCompact_unitSphere).image (d.continuous_kerMk hx)

/-- **`kerUnits` contains every compact subgroup of the kernel**: on a compact subgroup the norm
characters `N(t₁)`, `N(t₂)` have norm one (`norm_char_eq_one_of_zpow_mem_compact`). -/
theorem le_kerUnits_of_isCompact (K' : Subgroup ↥(d.kerCentProd hx))
    (hK' : IsCompact (K' : Set ↥(d.kerCentProd hx))) : K' ≤ d.kerUnits hx :=
  fun _ hk => ⟨norm_char_eq_one_of_zpow_mem_compact _ (d.continuous_kerNorm₁ hx) hK'
      fun n => K'.zpow_mem hk n,
    norm_char_eq_one_of_zpow_mem_compact _ (d.continuous_kerNorm₂ hx) hK'
      fun n => K'.zpow_mem hk n⟩

/-- `kerUnits` as a positive compact set (compact and open). -/
def kerUnitsPC : TopologicalSpace.PositiveCompacts ↥(d.kerCentProd hx) :=
  ⟨⟨(d.kerUnits hx : Set ↥(d.kerCentProd hx)), d.isCompact_kerUnits hx⟩,
    ⟨1, mem_interior_iff_mem_nhds.2 ((d.isOpen_kerUnits hx).mem_nhds (one_mem _))⟩⟩

/-- **`d_c k` on the kernel is a Haar measure giving the maximal compact subgroup measure `1`**
(the convention of Beuzart-Plessis, Astérisque 418, §1.6, p. 30, for the split torus `A_T(F)`,
applied to the split torus `F^× × F^×` forming the kernel). -/
def IsKerDcMeasure [IsUltrametricDist F] (μK : Measure ↥(d.kerCentProd hx)) : Prop :=
  μK.IsHaarMeasure ∧ ∃ K : Subgroup ↥(d.kerCentProd hx),
    IsCompact (K : Set ↥(d.kerCentProd hx)) ∧
    (∀ K' : Subgroup ↥(d.kerCentProd hx), IsCompact (K' : Set ↥(d.kerCentProd hx)) → K' ≤ K) ∧
    μK K = 1

/-- **`d_c k`**: the Haar measure on the kernel giving `kerUnits` measure `1`. -/
def kerDc : Measure ↥(d.kerCentProd hx) := Measure.haarMeasure (d.kerUnitsPC hx)

/-- `d_c k` is a Haar measure. -/
instance isHaarMeasure_kerDc : (d.kerDc hx).IsHaarMeasure := by unfold kerDc; infer_instance

/-- `d_c k` gives `kerUnits` measure `1`. -/
theorem kerDc_kerUnits : d.kerDc hx (d.kerUnits hx : Set ↥(d.kerCentProd hx)) = 1 :=
  Measure.haarMeasure_self

/-- **Existence of `d_c k`**: `kerDc` satisfies `IsKerDcMeasure`. -/
theorem isKerDcMeasure_kerDc : d.IsKerDcMeasure hx (d.kerDc hx) :=
  ⟨inferInstance, d.kerUnits hx, d.isCompact_kerUnits hx, d.le_kerUnits_of_isCompact hx,
    d.kerDc_kerUnits hx⟩

variable {d hx}

/-- **`d_c k` is unique**: the maximal compact subgroup is unique, and two Haar measures giving it
measure `1` are equal (`MeasureTheory.Measure.isMulLeftInvariant_eq_of_apply_eq`). -/
theorem IsKerDcMeasure.unique {μ μ' : Measure ↥(d.kerCentProd hx)}
    (h : d.IsKerDcMeasure hx μ) (h' : d.IsKerDcMeasure hx μ') : μ = μ' := by
  obtain ⟨hμ, K, hK, hKmax, hK1⟩ := h
  obtain ⟨hμ', K', hK', hKmax', hK1'⟩ := h'
  obtain rfl : K = K' := le_antisymm (hKmax' K hK) (hKmax K' hK')
  exact Measure.isMulLeftInvariant_eq_of_apply_eq μ μ' (by rw [hK1']; exact one_ne_zero)
    (by rw [hK1']; exact ENNReal.one_ne_top) (hK1.trans hK1'.symm)

/-- Every `d_c k` is `kerDc`. -/
theorem IsKerDcMeasure.eq_kerDc {μ : Measure ↥(d.kerCentProd hx)} (h : d.IsKerDcMeasure hx μ) :
    μ = d.kerDc hx :=
  h.unique (d.isKerDcMeasure_kerDc hx)

/-! ## The measure on `G_x(F)`: definition, existence, uniqueness -/

variable (d hx)

/-- **`μ` is the Haar measure on `G_x(F)` corresponding to the product measure**: `μ` is a Haar
measure on `G_x(F) = Z_G(diag x)(F)` and is the quotient of `dg' ⊗ dt₁ ⊗ dt₂`
(`centProdDomMeasure`) by `d_c k` on the kernel of `centProd` (`IsKerDcMeasure`), i.e. Weil's
formula
`∫ φ d(dg' ⊗ dt₁ ⊗ dt₂) = ∫_{G_x(F)} ∫_{ker} φ(s(z) k) d_c k dμ(z)`
holds for every continuous compactly supported `φ` on `G'_x(F) × T_x(F) × T_x(F)` and every
section `s` of `centProdCent` (the inner integral does not depend on `s`, `d_c k` being
invariant).  `G'_x(F) × T_x(F) × T_x(F)` is the total space and `G_x(F)` the quotient.  Such a `μ`
exists (`exists_isGxFactorMeasure`) and is unique (`IsGxFactorMeasure.unique`). -/
def IsGxFactorMeasure [IsUltrametricDist F]
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) : Prop :=
  μ.IsHaarMeasure ∧ ∃ μK : Measure ↥(d.kerCentProd hx), d.IsKerDcMeasure hx μK ∧
    ∀ s : ↥(Subgroup.centralizer {d.diag x}) → d.CentProdDom hx,
      (∀ z, d.centProdCent hx hss (s z) = z) →
      ∀ φ : d.CentProdDom hx → ℝ, Continuous φ → HasCompactSupport φ →
        ∫ p, φ p ∂(d.centProdDomMeasure hx) = ∫ z, ∫ k, φ (s z * (k : d.CentProdDom hx)) ∂μK ∂μ

variable (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

/-- **Existence**: some positive finite multiple of `Measure.haar` on `G_x(F)` is the quotient of
`dg' ⊗ dt₁ ⊗ dt₂` by `d_c k` (Weil's formula for the short exact sequence `isSES_centProdCent`,
`TopologicalGroup.IsSES.exists_integral_eq_integral_smul_haar`). -/
theorem exists_isGxFactorMeasure :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ d.IsGxFactorMeasure hx hss (c • Measure.haar) := by
  obtain ⟨c, h0, htop, h⟩ := (d.isSES_centProdCent hx hss).exists_integral_eq_integral_smul_haar
    (d.kerDc hx) (d.centProdDomMeasure hx)
  exact ⟨c, h0, htop, Measure.IsHaarMeasure.smul _ h0 htop, d.kerDc hx,
    d.isKerDcMeasure_kerDc hx, h⟩

/-- The constant `c ∈ (0, ∞)` with `c • Measure.haar` the measure of `IsGxFactorMeasure`, chosen
from `exists_isGxFactorMeasure`. -/
def gxFactorScale : ℝ≥0∞ := (d.exists_isGxFactorMeasure hx hss).choose

/-- **The Haar measure on `G_x(F)` corresponding to the product measure** `dg' ⊗ dt₁ ⊗ dt₂`
(`isGxFactorMeasure_gxFactorMeasure`); it is the only one
(`gxFactorMeasure_eq_of_isGxFactorMeasure`). -/
def gxFactorMeasure : Measure ↥(Subgroup.centralizer {d.diag x}) :=
  d.gxFactorScale hx hss • Measure.haar

/-- `gxFactorScale ≠ 0`. -/
theorem gxFactorScale_ne_zero : d.gxFactorScale hx hss ≠ 0 :=
  (d.exists_isGxFactorMeasure hx hss).choose_spec.1

/-- `gxFactorScale ≠ ∞`. -/
theorem gxFactorScale_ne_top : d.gxFactorScale hx hss ≠ ⊤ :=
  (d.exists_isGxFactorMeasure hx hss).choose_spec.2.1

/-- **`gxFactorMeasure` is the quotient of `dg' ⊗ dt₁ ⊗ dt₂` by `d_c k`** (`IsGxFactorMeasure`). -/
theorem isGxFactorMeasure_gxFactorMeasure : d.IsGxFactorMeasure hx hss (d.gxFactorMeasure hx hss) :=
  (d.exists_isGxFactorMeasure hx hss).choose_spec.2.2

/-- `gxFactorMeasure` is a Haar measure on `G_x(F)`. -/
instance isHaarMeasure_gxFactorMeasure : (d.gxFactorMeasure hx hss).IsHaarMeasure :=
  (d.isGxFactorMeasure_gxFactorMeasure hx hss).1

variable {d hx hss}

/-- **Uniqueness**: two measures on `G_x(F)` satisfying `IsGxFactorMeasure` are equal.  The kernel
measures agree (`IsKerDcMeasure.unique`); the two Haar measures are proportional, and Weil's
formula for a `φ ≥ 0` with `∫ φ > 0` forces the constant to be `1`. -/
theorem IsGxFactorMeasure.unique {μ μ' : Measure ↥(Subgroup.centralizer {d.diag x})}
    (h : d.IsGxFactorMeasure hx hss μ) (h' : d.IsGxFactorMeasure hx hss μ') : μ = μ' := by
  obtain ⟨hμ, μK, hμK, hW⟩ := h
  obtain ⟨hμ', μK', hμK', hW'⟩ := h'
  obtain rfl := hμK.unique hμK'
  have hs : ∀ z,
      d.centProdCent hx hss (Function.surjInv (d.surjective_centProdCent hx hss) z) = z :=
    Function.surjInv_eq _
  obtain ⟨φ, hφ, hφc, hpos⟩ := exists_integral_pos_of_isOpenPosMeasure (d.centProdDomMeasure hx)
  have h1 := hW _ hs φ hφ hφc
  have h2 := hW' _ hs φ hφ hφc
  generalize (fun z => ∫ k, φ (Function.surjInv (d.surjective_centProdCent hx hss) z *
    (k : d.CentProdDom hx)) ∂μK) = Φ at h1 h2
  have e := Measure.isMulLeftInvariant_eq_smul μ' μ
  rw [e, integral_smul_nnreal_measure] at h2
  have hI : ∫ z, Φ z ∂μ ≠ 0 := fun hI => by rw [hI] at h1; exact hpos.ne' h1
  have ha : Measure.haarScalarFactor μ' μ = 1 := by
    have h3 := h1.symm.trans h2
    rw [NNReal.smul_def, smul_eq_mul] at h3
    exact NNReal.coe_eq_one.1 ((mul_eq_right₀ hI).1 h3.symm)
  rw [e, ha, one_smul]

/-- **`gxFactorMeasure` is the only measure satisfying `IsGxFactorMeasure`**. -/
theorem gxFactorMeasure_eq_of_isGxFactorMeasure {μ : Measure ↥(Subgroup.centralizer {d.diag x})}
    (h : d.IsGxFactorMeasure hx hss μ) : μ = d.gxFactorMeasure hx hss :=
  h.unique (d.isGxFactorMeasure_gxFactorMeasure hx hss)

/-- **Weil's formula with `d_c k`**: for `μ` satisfying `IsGxFactorMeasure`, the kernel measure is
`kerDc`. -/
theorem IsGxFactorMeasure.integral_eq {μ : Measure ↥(Subgroup.centralizer {d.diag x})}
    (h : d.IsGxFactorMeasure hx hss μ) (s : ↥(Subgroup.centralizer {d.diag x}) → d.CentProdDom hx)
    (hs : ∀ z, d.centProdCent hx hss (s z) = z) (φ : d.CentProdDom hx → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ∫ p, φ p ∂(d.centProdDomMeasure hx) =
      ∫ z, ∫ k, φ (s z * (k : d.CentProdDom hx)) ∂(d.kerDc hx) ∂μ := by
  obtain ⟨-, μK, hμK, hW⟩ := h
  rw [← hμK.eq_kerDc]
  exact hW s hs φ hφ hφc

omit [LocalField F] [IsUltrametricDist F] in
/-- The tensor `f ⊗ g` of compactly supported functions is compactly supported. -/
private theorem hasCompactSupport_mul_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β]
    {f : α → ℝ} {g : β → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport fun p : α × β => f p.1 * g p.2 := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact) ?_
  intro p hp
  rw [Function.mem_support] at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

/-- **Weil's formula for a tensor** `f' ⊗ f₁ ⊗ f₂` of continuous compactly supported functions:
`(∫ f' dg') (∫ f₁ dt₁) (∫ f₂ dt₂) = ∫_{G_x(F)} ∫_{ker} (f' ⊗ f₁ ⊗ f₂)(s(z) k) d_c k dμ(z)`
(Fubini for the product measure, `integral_prod_mul`, and `IsGxFactorMeasure.integral_eq`). -/
theorem IsGxFactorMeasure.integral_tensor {μ : Measure ↥(Subgroup.centralizer {d.diag x})}
    (h : d.IsGxFactorMeasure hx hss μ) (s : ↥(Subgroup.centralizer {d.diag x}) → d.CentProdDom hx)
    (hs : ∀ z, d.centProdCent hx hss (s z) = z) {f' : ↥(d.restrictFix x hx).G → ℝ}
    {f₁ f₂ : ↥(d.torusOf x) → ℝ} (hf' : Continuous f') (hf'c : HasCompactSupport f')
    (hf₁ : Continuous f₁) (hf₁c : HasCompactSupport f₁) (hf₂ : Continuous f₂)
    (hf₂c : HasCompactSupport f₂) :
    (∫ g, f' g ∂Measure.haar) * ((∫ t, f₁ t ∂Measure.haar) * ∫ t, f₂ t ∂Measure.haar) =
      ∫ z, ∫ k, (fun p : d.CentProdDom hx => f' p.1 * (f₁ p.2.1 * f₂ p.2.2))
        (s z * (k : d.CentProdDom hx)) ∂(d.kerDc hx) ∂μ := by
  have hc : Continuous fun p : d.CentProdDom hx => f' p.1 * (f₁ p.2.1 * f₂ p.2.2) :=
    (hf'.comp _root_.continuous_fst).mul
      (((hf₁.comp _root_.continuous_fst).mul (hf₂.comp _root_.continuous_snd)).comp
        _root_.continuous_snd)
  rw [← h.integral_eq s hs _ hc (hasCompactSupport_mul_prod hf'c
      (hasCompactSupport_mul_prod (f := f₁) (g := f₂) hf₁c hf₂c)), centProdDomMeasure,
    integral_prod_mul (f := f') (g := fun q : ↥(d.torusOf x) × ↥(d.torusOf x) => f₁ q.1 * f₂ q.2),
    integral_prod_mul]

end Ultrametric

end GGPData

end GSpinGGP
