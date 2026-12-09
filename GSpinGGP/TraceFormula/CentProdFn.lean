/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxHarmonic
import GSpinGGP.TraceFormula.Basic
import GSpinGGP.Foundations.LocallyConstantQuotient

/-!
# Functions of product type on the centralizer of `diag x`

`centProd : G'_x(F) × (T_x(F) × T_x(F)) → G(F)`, `(g', t₁, t₂) ↦ ι(g') (t₁, incl t₂)`, is onto
`G_x(F) = Z_G(diag x)(F)` for semisimple `x` (`range_centProd`), with kernel the antidiagonal
`{(scalarPair c₁ c₂, c₁⁻¹, c₂⁻¹)}` (`centProd_eq_one_iff`).  A tensor `f' ⊗ f₁ ⊗ f₂` therefore
defines a function on `G_x(F)` only when it is constant on the fibres of `centProd`; for `f'`
`χ'`-equivariant under `A_{G'_x}(F)` (`IsChiEquivariant`) and `f₁`, `f₂` equivariant under `F^×`
for characters `χ_W`, `χ_V` (`IsTxChiEquivariant`), this holds when
`χ'(scalarPair c₁ c₂) = χ_W(c₁) χ_V(c₂)` (the matching condition `hχ` below).  This is the
decomposition `G_x = G'_x × G''_x` of Thesis Prop 12.3.1 and Beuzart-Plessis, Astérisque 418,
(11.1.1), for `GSpin`, where the factors share the centre.

## Main definitions and results

* `prodFn f' f₁ f₂`: the function `centProd (g', t₁, t₂) ↦ f'(g') f₁(t₁) f₂(t₂)` on `G(F)`, `0` off
  the image of `centProd`.
* `prodFn_centProd`: its values on the image, under the matching condition.
* `prodFn_add_left`, `prodFn_smul_left`, … : linearity in each factor.
* `support_prodFn_subset`: the support lies in `centProd '' (supp f' × supp f₁ × supp f₂)`.
* `continuous_centProd`, `isOpenMap_centProdCent`: `centProd` is continuous and open onto
  `G_x(F)` (semisimple `x`).
* `isLocallyConstant_prodFn_centralizer`: `prodFn f' f₁ f₂` is locally constant on `G_x(F)` for
  locally constant `f'`, `f₁`, `f₂`.
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

open Classical in
/-- **Functions of product type on `G_x(F)`**: `centProd (g', t₁, t₂) ↦ f'(g') f₁(t₁) f₂(t₂)`,
evaluated at a chosen preimage, and `0` off the image of `centProd`.  Under the matching of
central characters the value does not depend on the preimage (`prodFn_centProd`). -/
def prodFn (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ : ↥(d.torusOf x) → ℂ) (g : ↥d.G) : ℂ :=
  if h : ∃ p, d.centProd hx p = g then f' h.choose.1 * f₁ h.choose.2.1 * f₂ h.choose.2.2 else 0

variable {d hx}

/-- The tensor `f' ⊗ f₁ ⊗ f₂` on `G'_x(F) × T_x(F) × T_x(F)`. -/
def tensorFn (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ : ↥(d.torusOf x) → ℂ)
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) : ℂ :=
  f' p.1 * f₁ p.2.1 * f₂ p.2.2

/-- **The tensor is constant on the fibres of `centProd`** under the matching
`χ'(scalarPair c₁ c₂) = χ_W(c₁) χ_V(c₂)`: two preimages differ by
`(scalarPair c₁ c₂, c₁⁻¹, c₂⁻¹)` (`centProd_eq_one_iff`), which multiplies the tensor by
`χ'(scalarPair c₁ c₂)⁻¹ χ_W(c₁) χ_V(c₂)`. -/
theorem tensorFn_eq_of_centProd_eq [IsUltrametricDist F] {χ' : CentralCharOn (d.restrictFix x hx)}
    {χW χV : Fˣ →* Circle} {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {p q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))}
    (hpq : d.centProd hx p = d.centProd hx q) : tensorFn f' f₁ f₂ q = tensorFn f' f₁ f₂ p := by
  have h1 : d.centProd hx (p⁻¹ * q) = 1 := by rw [map_mul, map_inv, hpq, inv_mul_cancel]
  obtain ⟨c₁, c₂, e0, e1, e2⟩ := (d.centProd_eq_one_iff hx _ _).1 h1
  have hq0 : q.1 = (⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ : ↥(d.restrictFix x hx).AG) * p.1 := by
    have hc : (d.restrictFix x hx).scalarPair c₁ c₂ ∈ Subgroup.center (d.restrictFix x hx).G :=
      (d.restrictFix x hx).AG_le_center ((d.restrictFix x hx).scalarPair_mem_AG c₁ c₂)
    have : q.1 = p.1 * (p⁻¹.1 * q.1) := by rw [Prod.fst_inv, mul_inv_cancel_left]
    rw [this, e0]
    exact Subgroup.mem_center_iff.1 hc p.1
  have hq1 : q.2.1 = d.txScalar x c₁⁻¹ * p.2.1 := by
    have : q.2.1 = p.2.1 * (p⁻¹.2 * q.2).1 := by
      rw [Prod.fst_mul, Prod.snd_inv, Prod.fst_inv, mul_inv_cancel_left]
    rw [this]
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, e1, coe_txScalar]
    exact (scalarGSpin_commute d.QW c₁⁻¹ _).eq.symm
  have hq2 : q.2.2 = d.txScalar x c₂⁻¹ * p.2.2 := by
    have : q.2.2 = p.2.2 * (p⁻¹.2 * q.2).2 := by
      rw [Prod.snd_mul, Prod.snd_inv, Prod.snd_inv, mul_inv_cancel_left]
    rw [this]
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, e2, coe_txScalar]
    exact (scalarGSpin_commute d.QW c₂⁻¹ _).eq.symm
  unfold tensorFn
  rw [hq0, hq1, hq2, hf', h₁, h₂, hχ, map_inv, map_inv, inv_inv, inv_inv]
  have e : ∀ a b c : ℂ, (((χW c₁ * χV c₂)⁻¹ : Circle) : ℂ) * a * ((χW c₁ : ℂ) * b) *
      ((χV c₂ : ℂ) * c) = a * b * c := fun a b c => by
    rw [Circle.coe_inv, Circle.coe_mul]
    have hW : (χW c₁ : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hV : (χV c₂ : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp
  exact e _ _ _

/-- **`prodFn` on the image of `centProd`**: `prodFn f' f₁ f₂ (centProd (g', t₁, t₂)) =
f'(g') f₁(t₁) f₂(t₂)` under the matching of central characters (well-defined by
`tensorFn_eq_of_centProd_eq`). -/
theorem prodFn_centProd [IsUltrametricDist F] {χ' : CentralCharOn (d.restrictFix x hx)}
    {χW χV : Fˣ →* Circle}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.prodFn hx f' f₁ f₂ (d.centProd hx p) = f' p.1 * f₁ p.2.1 * f₂ p.2.2 := by
  classical
  have h : ∃ q, d.centProd hx q = d.centProd hx p := ⟨p, rfl⟩
  rw [prodFn, dite_eq_left_of_eq_true (eq_true h)]
  exact tensorFn_eq_of_centProd_eq hf' h₁ h₂ hχ h.choose_spec.symm

/-- `prodFn` vanishes off the image of `centProd`. -/
theorem prodFn_of_not_mem_range (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ : ↥(d.torusOf x) → ℂ)
    {g : ↥d.G} (hg : g ∉ (d.centProd hx).range) : d.prodFn hx f' f₁ f₂ g = 0 := by
  classical
  rw [prodFn, dite_eq_right_of_eq_false (eq_false fun ⟨p, hp⟩ => hg ⟨p, hp⟩)]

/-- **Support of `prodFn`**: inside `centProd '' (supp f' × supp f₁ × supp f₂)`. -/
theorem support_prodFn_subset (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ : ↥(d.torusOf x) → ℂ) :
    Function.support (d.prodFn hx f' f₁ f₂) ⊆
      d.centProd hx '' (Function.support f' ×ˢ (Function.support f₁ ×ˢ Function.support f₂)) := by
  classical
  intro g hg
  rw [Function.mem_support, prodFn] at hg
  split_ifs at hg with h
  · refine ⟨h.choose, ⟨?_, ?_, ?_⟩, h.choose_spec⟩ <;>
    · intro h0
      simp [h0] at hg
  · exact absurd rfl hg

/-! ### Linearity -/

theorem prodFn_add_left (f' g' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ : ↥(d.torusOf x) → ℂ) :
    d.prodFn hx (f' + g') f₁ f₂ = d.prodFn hx f' f₁ f₂ + d.prodFn hx g' f₁ f₂ := by
  classical
  funext g
  simp only [prodFn, Pi.add_apply]
  split_ifs <;> ring

theorem prodFn_add_mid (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ g₁ f₂ : ↥(d.torusOf x) → ℂ) :
    d.prodFn hx f' (f₁ + g₁) f₂ = d.prodFn hx f' f₁ f₂ + d.prodFn hx f' g₁ f₂ := by
  classical
  funext g
  simp only [prodFn, Pi.add_apply]
  split_ifs <;> ring

theorem prodFn_add_right (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ g₂ : ↥(d.torusOf x) → ℂ) :
    d.prodFn hx f' f₁ (f₂ + g₂) = d.prodFn hx f' f₁ f₂ + d.prodFn hx f' f₁ g₂ := by
  classical
  funext g
  simp only [prodFn, Pi.add_apply]
  split_ifs <;> ring

theorem prodFn_smul_left (c : ℂ) (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ : ↥(d.torusOf x) → ℂ) :
    d.prodFn hx (c • f') f₁ f₂ = c • d.prodFn hx f' f₁ f₂ := by
  classical
  funext g
  simp only [prodFn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem prodFn_smul_mid (c : ℂ) (f' : ↥(d.restrictFix x hx).G → ℂ) (f₁ f₂ : ↥(d.torusOf x) → ℂ) :
    d.prodFn hx f' (c • f₁) f₂ = c • d.prodFn hx f' f₁ f₂ := by
  classical
  funext g
  simp only [prodFn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem prodFn_smul_right (c : ℂ) (f' : ↥(d.restrictFix x hx).G → ℂ)
    (f₁ f₂ : ↥(d.torusOf x) → ℂ) :
    d.prodFn hx f' f₁ (c • f₂) = c • d.prodFn hx f' f₁ f₂ := by
  classical
  funext g
  simp only [prodFn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-! ### `centProd` is continuous and open onto `G_x(F)`; local constancy -/

variable (d hx) [IsUltrametricDist F]

omit [IsUltrametricDist F] in
/-- `centProd` is continuous. -/
theorem continuous_centProd : Continuous (d.centProd hx) := by
  have h1 : Continuous fun p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) =>
      d.fixEmbed hx p.1 := (d.continuous_fixEmbed hx).comp _root_.continuous_fst
  have h2 : Continuous fun p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) =>
      d.pair ((p.2.1 : ↥(GSpin d.QW)), d.incl (p.2.2 : ↥(GSpin d.QW))) :=
    d.continuous_pair.comp
      ((continuous_subtypeVal.comp (_root_.continuous_fst.comp _root_.continuous_snd)).prodMk
        ((GSpin.continuous_map _ _).comp
          (continuous_subtypeVal.comp (_root_.continuous_snd.comp _root_.continuous_snd))))
  exact h1.mul h2

/-- `centProd` with values in the centralizer `G_x(F)` of `diag x` (`range_centProd`). -/
def centProdCent (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) →*
      ↥(Subgroup.centralizer {d.diag x}) :=
  (d.centProd hx).codRestrict _ fun p => by
    rw [← d.range_centProd hx hss]; exact ⟨p, rfl⟩

omit [IsUltrametricDist F] in
theorem coe_centProdCent (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    (d.centProdCent hx hss p : ↥d.G) = d.centProd hx p := rfl

omit [IsUltrametricDist F] in
theorem surjective_centProdCent
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Function.Surjective (d.centProdCent hx hss) := by
  rintro ⟨g, hg⟩
  rw [← d.range_centProd hx hss] at hg
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, Subtype.ext hp⟩

omit [IsUltrametricDist F] in
/-- **`centProd` is open onto `G_x(F)`** (open mapping theorem for σ-compact groups,
`MonoidHom.isOpenMap_of_sigmaCompact`): `G'_x(F) × T_x(F) × T_x(F)` is σ-compact and `G_x(F)` is
locally compact (closed in `G(F)`). -/
theorem isOpenMap_centProdCent
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    IsOpenMap (d.centProdCent hx hss) := by
  have : SigmaCompactSpace ↥(d.restrictFix x hx).G :=
    subgroup_sigmaCompactSpace_of_isClosed F _ _ (d.restrictFix x hx).isClosed_G
  have : SigmaCompactSpace ↥(d.torusOf x) := sigmaCompactSpace_torusOf x
  have hcl : IsClosed ((Subgroup.centralizer {d.diag x} : Subgroup ↥d.G) : Set ↥d.G) :=
    Set.isClosed_centralizer _
  have : LocallyCompactSpace ↥(Subgroup.centralizer {d.diag x}) := hcl.locallyCompactSpace
  exact (d.centProdCent hx hss).isOpenMap_of_sigmaCompact (d.surjective_centProdCent hx hss)
    ((d.continuous_centProd hx).subtype_mk _)

variable {d hx}

/-- **`prodFn` is locally constant on `G_x(F)`** for locally constant `f'`, `f₁`, `f₂` (under the
matching of central characters): `centProd` is a quotient map onto `G_x(F)`
(`isOpenMap_centProdCent`), and `prodFn ∘ centProd` is the tensor (`prodFn_centProd`). -/
theorem isLocallyConstant_prodFn_centralizer
        (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    (hlc' : IsLocallyConstant f') (hlc₁ : IsLocallyConstant f₁) (hlc₂ : IsLocallyConstant f₂) :
    IsLocallyConstant fun g : ↥(Subgroup.centralizer {d.diag x}) =>
      d.prodFn hx f' f₁ f₂ (g : ↥d.G) := by
  have hq : Topology.IsQuotientMap (d.centProdCent hx hss) :=
    (d.isOpenMap_centProdCent hx hss).isQuotientMap ((d.continuous_centProd hx).subtype_mk _)
      (d.surjective_centProdCent hx hss)
  refine hq.isLocallyConstant_of_comp ?_
  have e : ((fun g : ↥(Subgroup.centralizer {d.diag x}) => d.prodFn hx f' f₁ f₂ (g : ↥d.G)) ∘
      d.centProdCent hx hss) = tensorFn f' f₁ f₂ := by
    funext p
    exact prodFn_centProd hf' h₁ h₂ hχ p
  rw [e]
  exact ((hlc'.comp_continuous _root_.continuous_fst).mul
    (hlc₁.comp_continuous (_root_.continuous_fst.comp _root_.continuous_snd))).mul
    (hlc₂.comp_continuous (_root_.continuous_snd.comp _root_.continuous_snd))

end GGPData

end GSpinGGP
