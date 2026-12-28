/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.CentProdEllRegular
import GSpinGGP.TraceFormula.CentralizerSymmetry
import GSpinGGP.TraceFormula.DescentLift
import GSpinGGP.TraceFormula.TxSlices

/-!
# The character of the averaged lift

Let `Ω_x = centProdSet Ω' Ω''` be a product good domain at `diag x`, stable under the finite group
`D_x = Z̃_G(diag x)/G_x` and rigid for a compact open `C ≤ F^×` (`IsDiagProductDomain`,
`IsDiagSignDomain`, `IsDiagScalarDomain`).  In Beuzart-Plessis, Astérisque 418, proof of
Prop. 11.6.1, pp. 250–252, the centre is compact and `f̃` is the lift of a function on `Ω_x`.  Here
(Thesis Prop. 12.3.1) the lift is made `χ`-equivariant by `P_χ = chiProj d χ`.  Write
`v = vol(C × C)` for the Haar measure of `A_G(F)` (`agVol`).

* `chiProj_indicator`: `P_χ(1_{Ω_x} φ) = v φ` on `A_G(F) Ω_x` for `χ`-equivariant `φ`;
  `chiProj_indicator_prodFn`: `P_χ(1_{Ω_x} (f' ⊗ f₁ ⊗ f₂)) = v f' ⊗ f₁ ⊗ f₂` on `G(F)`, if the
  factors are supported in `A_{G'_x}(F) Ω'` and `F^× Ω''`.
* `dxConj w`: `Ad(w)` on `G'_x × T_x × T_x`, for `w ∈ Z̃_G(diag x)`.
* `sqrt_descentJac_mul_thetaF_chiProj`: if `η^{1/2} θ_{f̃} = θ_{f'} ⊗ θ_{f₁} ⊗ θ_{f₂}` on `Ω_x`,
  then on `A_G(F) Ω_x`
  `η^{1/2} θ_{P_χ f̃} = v ∑_{w ∈ D_x} (θ_{f'} ⊗ θ_{f₁} ⊗ θ_{f₂}) ∘ Ad(w⁻¹)`.
  No value of `χ` occurs: the tensor on the right is the `χ`-equivariant function on `G_x(F)`, and
  `w⁻¹ y w ∈ A_G(F) Ω_x`.  For `y ∈ Ω_x` and `w (diag x) w⁻¹ = (ε₁, ε₂) diag x`, the point
  `z = (ε₁, ε₂) w⁻¹ y w` lies in `Ω_x` (`IsDiagSignStable.mul_inv_conj_mem`), and the term of `w` is
  `χ(ε₁, ε₂)` times the tensor at `z` (`IsChiEquivariant.inv_conj_eq`).
  `thetaTensor_inv_conj_centProd` writes the term of `w` with `f' ∘ Ad(w⁻¹)`, `f₁ ∘ Ad(w₁⁻¹)`,
  `f₂ ∘ Ad(w₂⁻¹)`.
* `thetaF_average_eqOn_ellRegSet`: if `η^{1/2} θ_{f₀}` is a finite sum of such tensors on `Ω_x`,
  then `f = v⁻¹ |D_x|⁻¹ ∑_i P_χ(f̃_i)` has `θ_f = θ_{f₀}` on `G_ell,reg(F)`.
-/

noncomputable section

open MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-! ## The volume of `C × C` in `A_G(F)` -/

section Volume

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- **`vol(C × C)`**: the volume of the scalar pairs `(c₁, c₂)`, `cᵢ ∈ C`, for the Haar measure
`Measure.haar` of `A_G(F)`, the measure of `chiProj`.

Non-archimedean by nature: it is used for `C` compact and open (`agVol_pos`).  Real counterpart: the
integral over `A_G(F)` of a smooth cutoff function. -/
def agVol [IsUltrametricDist F] (d : GGPData F) (C : Subgroup Fˣ) : ℝ :=
  (Measure.haar : Measure ↥d.AG).real (d.scalarPairHom '' ((C : Set Fˣ) ×ˢ (C : Set Fˣ)))

variable {d : GGPData F}

theorem continuous_scalarPairHom : Continuous d.scalarPairHom :=
  d.continuous_scalarPair.subtype_mk _

/-- `F^× × F^× → A_G(F)` is open if `W` and `V` are not hyperbolic planes: it is then onto.
The statement and the argument are the same over every local field; `[IsUltrametricDist F]` is here
only because the instance used for the local compactness of `A_G(F)` requires it. -/
theorem isOpenMap_scalarPairHom [IsUltrametricDist F] (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) : IsOpenMap d.scalarPairHom := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology Fˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  refine d.scalarPairHom.isOpenMap_of_sigmaCompact (fun a => ?_) continuous_scalarPairHom
  obtain ⟨c₁, c₂, h⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV a.2
  exact ⟨(c₁, c₂), Subtype.ext h.symm⟩

/-- `0 < vol(C × C)` for `C` compact and open. -/
theorem agVol_pos [IsUltrametricDist F] (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {C : Subgroup Fˣ}
    (ho : IsOpen (C : Set Fˣ)) (hc : IsCompact (C : Set Fˣ)) : 0 < d.agVol C :=
  ENNReal.toReal_pos ((isOpenMap_scalarPairHom hW hV _ (ho.prod ho)).measure_pos _
      ⟨_, (1, 1), ⟨C.one_mem, C.one_mem⟩, rfl⟩).ne'
    ((hc.prod hc).image continuous_scalarPairHom).measure_lt_top.ne

end Volume

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-! ## `P_χ (1_{Ω_x} φ) = v φ` -/

section Indicator

variable {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

/-- For `y = b z`, `b ∈ A_G(F)`, `z ∈ Ω_x`: `{a ∈ A_G(F) : a y ∈ Ω_x} = b⁻¹ (C × C)`. -/
private theorem setOf_mul_mem_eq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') (b : ↥d.AG) {z : ↥d.G}
    (hz : z ∈ d.centProdSet hx Ω' Ω'') :
    {a : ↥d.AG | (a : ↥d.G) * (b * z) ∈ d.centProdSet hx Ω' Ω''} =
      (fun a => b * a) ⁻¹' (d.scalarPairHom '' ((C : Set Fˣ) ×ˢ (C : Set Fˣ))) := by
  ext a
  have hba : (a : ↥d.G) * (b * z) = ((b * a : ↥d.AG) : ↥d.G) * z := by
    rw [← mul_assoc, Subgroup.coe_mul, Subgroup.mem_center_iff.1 (d.AG_le_center b.2) a]
  rw [Set.mem_ofPred_eq, hba, Set.mem_preimage]
  constructor
  · intro h
    obtain ⟨c₁, c₂, e⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV (b * a).2
    rw [e] at h
    exact ⟨(c₁, c₂), hc.mem_of_scalarPair_mul_mem hz h, Subtype.ext e.symm⟩
  · rintro ⟨c, hcC, e⟩
    rw [← e]
    exact hc.scalarPair_mul_mem hcC.1 hcC.2 hz

/-- **The support of `f' ⊗ f₁ ⊗ f₂` lies in `A_G(F) Ω_x`** for `f'` supported in `A_{G'_x}(F) Ω'`
and `f₁`, `f₂` in `F^× Ω''`: `(a₁, a₂) z · (c₁⁻¹ t₁, c₂⁻¹ t₂)`, `z ∈ Ω'`, `tᵢ ∈ Ω''`, is
`(a₁ c₁⁻¹, a₂ c₂⁻¹) centProd (z, t₁, t₂)`.  Unified: the same over every local field. -/
theorem support_prodFn_subset_AG_mul (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (hs₁ : ∀ t, f₁ t ≠ 0 → ∃ c : Fˣ, d.txScalar x c * t ∈ Ω'')
    (hs₂ : ∀ t, f₂ t ≠ 0 → ∃ c : Fˣ, d.txScalar x c * t ∈ Ω'') :
    Function.support (d.prodFn hx f' f₁ f₂) ⊆ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'' := by
  intro y hy
  obtain ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩ := support_prodFn_subset f' f₁ f₂ hy
  obtain ⟨a, ha, z, hz, rfl⟩ := hs' g' hg'
  obtain ⟨a₁, a₂, rfl⟩ := (d.restrictFix x hx).exists_eq_scalarPair_of_mem_AG hW' hV' ha
  obtain ⟨c₁, hc₁⟩ := hs₁ t₁ ht₁
  obtain ⟨c₂, hc₂⟩ := hs₂ t₂ ht₂
  refine ⟨_, d.scalarPair_mem_AG (a₁ * c₁⁻¹) (a₂ * c₂⁻¹), _,
    ⟨(z, (d.txScalar x c₁ * t₁, d.txScalar x c₂ * t₂)), ⟨hz, hc₁, hc₂⟩, rfl⟩, ?_⟩
  change d.scalarPair _ _ * d.centProd hx (z, _) = d.centProd hx (_ * z, _)
  rw [← scalarPair_mul_centProd, ← mul_assoc, scalarPair_mul_scalarPair, inv_mul_cancel_right,
    inv_mul_cancel_right, centProd_apply, centProd_apply, map_mul, fixEmbed_scalarPair, mul_assoc]

variable [IsUltrametricDist F]

/-- `P_χ f` is supported in `A_G(F) S` if `f` is supported in `S`.  Ultrametric `F` only through
`chiProj`. -/
theorem support_chiProj_subset {χ : CentralCharOn d} {f : ↥d.G → ℂ} {S : Set ↥d.G}
    (hf : Function.support f ⊆ S) :
    Function.support (chiProj d χ f) ⊆ (d.AG : Set ↥d.G) * S := by
  intro g hg
  obtain ⟨a, ha⟩ : ∃ a : ↥d.AG, f (a * g) ≠ 0 := by
    by_contra! h
    exact hg (by simp only [GSpinGGP.chiProj, h, mul_zero, integral_zero])
  exact ⟨_, inv_mem a.2, _, hf ha, inv_mul_cancel_left _ _⟩

/-- The integrand of `P_χ (1_{Ω_x} φ)(y)` is the constant `φ(y)` on `{a : a y ∈ Ω_x}`. -/
private theorem chi_mul_indicator {χ : CentralCharOn d} {φ : ↥d.G → ℂ}
    (hφ : IsChiEquivariant d χ φ) (S : Set ↥d.G) (y : ↥d.G) (a : ↥d.AG) :
    ((χ.toHom a : Circle) : ℂ) * S.indicator φ ((a : ↥d.G) * y) =
      {a : ↥d.AG | (a : ↥d.G) * y ∈ S}.indicator (fun _ => φ y) a := by
  by_cases h : (a : ↥d.G) * y ∈ S
  · rw [Set.indicator_of_mem h, hφ, Circle.coe_inv, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
    exact (Set.indicator_of_mem (s := {a : ↥d.AG | (a : ↥d.G) * y ∈ S}) h fun _ => φ y).symm
  · rw [Set.indicator_of_notMem h, mul_zero]
    exact (Set.indicator_of_notMem (s := {a : ↥d.AG | (a : ↥d.G) * y ∈ S}) h fun _ => φ y).symm

/-- The integrand of `P_χ (1_{Ω_x} φ)(y)` is integrable and its integral is `v φ(y)`, for
`y ∈ A_G(F) Ω_x`. -/
private theorem integrable_and_integral_chi_mul_indicator (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {χ : CentralCharOn d}
    {φ : ↥d.G → ℂ} (hφ : IsChiEquivariant d χ φ) {y : ↥d.G}
    (hy : y ∈ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'') :
    Integrable (fun a : ↥d.AG => ((χ.toHom a : Circle) : ℂ) *
        (d.centProdSet hx Ω' Ω'').indicator φ ((a : ↥d.G) * y)) Measure.haar ∧
      ∫ a : ↥d.AG, ((χ.toHom a : Circle) : ℂ) *
        (d.centProdSet hx Ω' Ω'').indicator φ ((a : ↥d.G) * y) ∂Measure.haar =
          (d.agVol C : ℂ) * φ y := by
  obtain ⟨b, hb, z, hz, rfl⟩ := hy
  simp only [chi_mul_indicator hφ]
  have e := setOf_mul_mem_eq hW hV hc ⟨b, hb⟩ hz
  have ho : IsOpen (d.scalarPairHom '' ((C : Set Fˣ) ×ˢ (C : Set Fˣ))) :=
    isOpenMap_scalarPairHom hW hV _ (hc.isOpen_scalars.prod hc.isOpen_scalars)
  have hm : MeasurableSet {a : ↥d.AG | (a : ↥d.G) * (b * z) ∈ d.centProdSet hx Ω' Ω''} := by
    rw [e]; exact (ho.preimage (continuous_const.mul continuous_id)).measurableSet
  have hv : (Measure.haar : Measure ↥d.AG)
      {a : ↥d.AG | (a : ↥d.G) * (b * z) ∈ d.centProdSet hx Ω' Ω''} =
        Measure.haar (d.scalarPairHom '' ((C : Set Fˣ) ×ˢ (C : Set Fˣ))) := by
    rw [e]; exact measure_preimage_mul _ _ _
  have hfin : (Measure.haar : Measure ↥d.AG)
      (d.scalarPairHom '' ((C : Set Fˣ) ×ˢ (C : Set Fˣ))) ≠ ⊤ :=
    ((hc.isCompact_scalars.prod hc.isCompact_scalars).image
      continuous_scalarPairHom).measure_lt_top.ne
  refine ⟨(integrable_indicator_iff hm).2 (integrableOn_const (hv ▸ hfin)), ?_⟩
  rw [integral_indicator_const _ hm, Measure.real, hv, Complex.real_smul]
  rfl

/-- **`P_χ (1_{Ω_x} φ) = vol(C × C) φ` on `A_G(F) Ω_x`** for `χ`-equivariant `φ`: `a y ∈ Ω_x`
exactly for `a` in a coset of `C × C`, where `χ(a) φ(a y) = φ(y)`.

Non-archimedean by nature (compact open `C`, indicator of `Ω_x`).  Real counterpart: a smooth
cutoff `κ` in place of `1_{Ω_x}`, with `∫_{A_G(F)} κ(a y) da = 1` for `y` in the support of `φ`. -/
theorem chiProj_indicator (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {χ : CentralCharOn d} {φ : ↥d.G → ℂ}
    (hφ : IsChiEquivariant d χ φ) {y : ↥d.G}
    (hy : y ∈ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'') :
    chiProj d χ ((d.centProdSet hx Ω' Ω'').indicator φ) y = (d.agVol C : ℂ) * φ y :=
  (integrable_and_integral_chi_mul_indicator hW hV hc hφ hy).2

/-- `prodFn` is `χ`-equivariant for factors with the central characters `χ' = χ|_{A_{G'_x}(F)}`,
`χ_W`, `χ_V` (`isChiEquivariant_prodFn`). -/
theorem isChiEquivariant_prodFn_restrictFix (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    {χ : CentralCharOn d} {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') f')
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂) :
    IsChiEquivariant d χ (d.prodFn hx f' f₁ f₂) :=
  isChiEquivariant_prodFn hx hW hV hf' h₁ h₂ (χ.restrictFix_scalarPair hx hW' hV') fun c₁ c₂ => by
    change χ.toHom (d.scalarPairHom (c₁, c₂)) =
      χ.toHom (d.scalarPairHom (c₁, 1)) * χ.toHom (d.scalarPairHom (1, c₂))
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- **`P_χ (1_{Ω_x} (f' ⊗ f₁ ⊗ f₂)) = vol(C × C) f' ⊗ f₁ ⊗ f₂` on `G(F)`**, for factors with
central characters `χ'`, `χ_W`, `χ_V`, supported in `A_{G'_x}(F) Ω'` and `F^× Ω''`.

Non-archimedean by nature; real counterpart as for `chiProj_indicator`. -/
theorem chiProj_indicator_prodFn (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') (χ : CentralCharOn d)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') f')
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂)
    (hs' : ∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω')
    (hs₁ : ∀ t, f₁ t ≠ 0 → ∃ c : Fˣ, d.txScalar x c * t ∈ Ω'')
    (hs₂ : ∀ t, f₂ t ≠ 0 → ∃ c : Fˣ, d.txScalar x c * t ∈ Ω'') :
    chiProj d χ ((d.centProdSet hx Ω' Ω'').indicator (d.prodFn hx f' f₁ f₂)) =
      (d.agVol C : ℂ) • d.prodFn hx f' f₁ f₂ := by
  have hφ := isChiEquivariant_prodFn_restrictFix hW hV hW' hV' hf' h₁ h₂
  funext y
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hy : d.prodFn hx f' f₁ f₂ y = 0
  · rw [hy, mul_zero]
    simp only [GSpinGGP.chiProj, chi_mul_indicator hφ, hy, Set.indicator_zero, integral_zero]
  · exact chiProj_indicator hW hV hc hφ (support_prodFn_subset_AG_mul hW' hV' hs' hs₁ hs₂ hy)

end Indicator

/-! ## `Ad(w)` on the factors of `G_x`, for `w ∈ Z̃_G(diag x)` -/

section DxConj

/-- **`Ad(w)` on `G'_x(F) × T_x(F) × T_x(F)`** for `w = (w₁, w₂) ∈ Z̃_G(diag x)`: the product of
`fixConj w`, `Ad(w₁)` and `Ad(w₂)`.  `centProd` intertwines it with `Ad(w)` on `G_x(F)`
(`centProd_dxConj`).  Unified: the same over every local field. -/
def dxConj (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (w : ↥(d.centralizerModAG (d.diag x))) :
    ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) ≃ₜ*
      ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) :=
  (d.fixConj hx w).prodCongr
    ((d.txConj ⟨d.fst (w : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⟩).prodCongr
      (d.txConjV x hxss (d.snd_conj_incl_eq x w)))

theorem dxConj_apply (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (w : ↥(d.centralizerModAG (d.diag x)))
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.dxConj hx hxss w p = (d.fixConj hx w p.1,
      (d.txConj ⟨d.fst (w : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⟩ p.2.1,
        d.txConjV x hxss (d.snd_conj_incl_eq x w) p.2.2)) := rfl

/-- `centProd (Ad(w) p) = w · centProd p · w⁻¹`. -/
theorem centProd_dxConj
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (w : ↥(d.centralizerModAG (d.diag x)))
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.centProd hx (d.dxConj hx hxss w p) = (w : ↥d.G) * d.centProd hx p * (w : ↥d.G)⁻¹ :=
  (d.centProd_conj_of_mem_centralizerModAG hx hxss w p.1 p.2.1 p.2.2).symm

/-- **`(a ⊗ b ⊗ c)(w⁻¹ y w)` at `y = centProd p`** is the value of `a ∘ Ad(w⁻¹)`, `b ∘ Ad(w₁⁻¹)`,
`c ∘ Ad(w₂⁻¹)` at `p`, for `a`, `b`, `c` with matching central characters.  Same statement and proof
over `ℝ` and `ℂ`; ultrametric `F` only through `prodFn_centProd`. -/
theorem prodFn_inv_conj_centProd [IsUltrametricDist F]
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {hW' : ¬ IsHypPlane (d.restrictFix x hx).QW} {hV' : ¬ IsHypPlane (d.restrictFix x hx).QV}
    {χ : CentralCharOn d} {a : ↥(d.restrictFix x hx).G → ℂ} {b c : ↥(d.torusOf x) → ℂ}
    (ha : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') a)
    (hb : d.IsTxChiEquivariant x χ.chiW b) (hc : d.IsTxChiEquivariant x χ.chiV c)
    (w : ↥(d.centralizerModAG (d.diag x)))
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.prodFn hx a b c ((w : ↥d.G)⁻¹ * d.centProd hx p * w) =
      (a ∘ d.fixConj hx w⁻¹) p.1 *
        (b ∘ d.txConj ⟨d.fst ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G),
          d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⁻¹⟩) p.2.1 *
        (c ∘ d.txConjV x hxss (d.snd_conj_incl_eq x w⁻¹)) p.2.2 := by
  have h := centProd_dxConj hxss w⁻¹ p
  rw [Subgroup.coe_inv, inv_inv] at h
  rw [← h, prodFn_centProd ha hb hc (χ.restrictFix_scalarPair hx hW' hV'), dxConj_apply]
  rfl

/-- **`(a ⊗ b ⊗ c) ∘ Ad(w⁻¹) = (a ∘ Ad(w⁻¹)) ⊗ (b ∘ Ad(w₁⁻¹)) ⊗ (c ∘ Ad(w₂⁻¹))`** on `G(F)`, for
`w ∈ Z̃_G(diag x)` and `a`, `b`, `c` with matching central characters; off `G_x(F)`, which `w`
normalizes, both sides vanish.  Same statement and proof over `ℝ` and `ℂ`, as for
`prodFn_inv_conj_centProd`. -/
theorem prodFn_inv_conj [IsUltrametricDist F]
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {hW' : ¬ IsHypPlane (d.restrictFix x hx).QW} {hV' : ¬ IsHypPlane (d.restrictFix x hx).QV}
    {χ : CentralCharOn d} {a : ↥(d.restrictFix x hx).G → ℂ} {b c : ↥(d.torusOf x) → ℂ}
    (ha : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') a)
    (hb : d.IsTxChiEquivariant x χ.chiW b) (hc : d.IsTxChiEquivariant x χ.chiV c)
    (w : ↥(d.centralizerModAG (d.diag x))) (y : ↥d.G) :
    d.prodFn hx a b c ((w : ↥d.G)⁻¹ * y * w) =
      d.prodFn hx (a ∘ d.fixConj hx w⁻¹)
        (b ∘ d.txConj ⟨d.fst ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G),
          d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⁻¹⟩)
        (c ∘ d.txConjV x hxss (d.snd_conj_incl_eq x w⁻¹)) y := by
  classical
  by_cases hy : ∃ p, d.centProd hx p = y
  · conv_lhs => rw [← hy.choose_spec, prodFn_inv_conj_centProd hxss ha hb hc]
    rw [prodFn, dite_eq_left_of_eq_true (eq_true hy)]
  · rw [prodFn_of_not_mem_range _ _ _ fun ⟨p, hp⟩ => hy ⟨p, hp⟩, prodFn_of_not_mem_range]
    rintro ⟨p, hp⟩
    refine hy ⟨d.dxConj hx hxss w p, ?_⟩
    rw [centProd_dxConj, show d.centProd hx p = _ from hp]
    group

/-- For `S` stable under `Z̃_G(diag x)` up to signs and `w (diag x) w⁻¹ = a diag x`:
`a w⁻¹ y w ∈ S` for `y ∈ S`. -/
theorem IsDiagSignStable.mul_inv_conj_mem {S : Set ↥d.G} (hS : d.IsDiagSignStable x S)
    {w a : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x)) (ha : a ∈ d.AG)
    (h : w * d.diag x * w⁻¹ = a * d.diag x) {y : ↥d.G} (hy : y ∈ S) :
    a * (w⁻¹ * y * w) ∈ S := by
  have hc : ∀ g : ↥d.G, g * a = a * g := Subgroup.mem_center_iff.1 (d.AG_le_center ha)
  have e : w⁻¹ * d.diag x * w⁻¹⁻¹ = a⁻¹ * d.diag x := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← hc w⁻¹, mul_assoc w⁻¹, ← h]
    group
  simpa using hS w⁻¹ (inv_mem hw) a⁻¹ e y hy

/-- `A_G(F) S` is stable under `Ad(w⁻¹)`, for `S` stable under `Z̃_G(diag x)` up to signs. -/
theorem IsDiagSignStable.inv_conj_mem_AG_mul {S : Set ↥d.G} (hS : d.IsDiagSignStable x S)
    {w : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x)) {y : ↥d.G}
    (hy : y ∈ (d.AG : Set ↥d.G) * S) : w⁻¹ * y * w ∈ (d.AG : Set ↥d.G) * S := by
  obtain ⟨b, hb, z, hz, rfl⟩ := hy
  obtain ⟨a, ha, h⟩ := d.mem_centralizerModAG_iff.1 hw
  refine ⟨b * a⁻¹, mul_mem hb (inv_mem ha), _, hS.mul_inv_conj_mem hw ha h hz, ?_⟩
  change b * a⁻¹ * (a * (w⁻¹ * z * w)) = w⁻¹ * (b * z) * w
  rw [← mul_assoc w⁻¹, Subgroup.mem_center_iff.1 (d.AG_le_center hb) w⁻¹]
  group

/-- **The value `χ(ε_w)`**: for `φ` `χ`-equivariant and `w (diag x) w⁻¹ = a diag x` (so
`a = (ε₁, ε₂)` is a pair of signs), `φ(w⁻¹ y w) = χ(a) φ(a w⁻¹ y w)`; for `y` in a set stable under
`Z̃_G(diag x)` up to signs, `a w⁻¹ y w` is again in this set
(`IsDiagSignStable.mul_inv_conj_mem`). -/
theorem _root_.GSpinGGP.IsChiEquivariant.inv_conj_eq [IsUltrametricDist F] {χ : CentralCharOn d}
    {φ : ↥d.G → ℂ}
    (hφ : IsChiEquivariant d χ φ) (a : ↥d.AG) (w y : ↥d.G) :
    φ (w⁻¹ * y * w) = ((χ.toHom a : Circle) : ℂ) * φ (a * (w⁻¹ * y * w)) := by
  rw [hφ, Circle.coe_inv, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

/-- The read points are stable under `A_G(F)` and `Ad(w⁻¹)`, `w ∈ Z̃_G(diag x)`. -/
theorem IsReadPoint.mul_inv_conj (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) {y : ↥d.G}
    (hy : d.IsReadPoint hx y) (a : ↥d.AG) {w : ↥d.G}
    (hw : w ∈ d.centralizerModAG (d.diag x)) : d.IsReadPoint hx (a * (w⁻¹ * y * w)) := by
  obtain ⟨c₁, c₂, h⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV a.2
  rw [h, d.scalarPair_mul_isReadPoint_iff hx]
  simpa using (d.conj_isReadPoint_iff hx hxss ⟨w⁻¹, inv_mem hw⟩ y).2 hy

end DxConj

/-! ## The character of `P_χ f̃` -/

/-- `θ^{G'_x}_{f'} ⊗ θ^{T_x}_{f₁} ⊗ θ^{T_x}_{f₂}` as a function on `G_x(F)`, extended by `0` to
`G(F)`.  It is `χ`-equivariant if the factors have the central characters `χ'`, `χ_W`, `χ_V`
(`isChiEquivariant_thetaTensor`).  Defined over ultrametric `F` because `thetaF` and `txThetaEll`
are; real and complex counterpart: the same formula with the functions `θ_f` of strongly cuspidal
`f` (Beuzart-Plessis, Astérisque 418, §5.2). -/
def thetaTensor [IsUltrametricDist F] (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (f' : ↥(d.restrictFix x hx).G → ℂ)
    (f₁ f₂ : ↥(d.torusOf x) → ℂ) : ↥d.G → ℂ :=
  d.prodFn hx (thetaF (d.restrictFix x hx) f') (d.txThetaEll x f₁) (d.txThetaEll x f₂)

section Character

variable [IsUltrametricDist F]

/-- `θ_f` is invariant under conjugation at every point, for `f ∈ C_c^∞(G(F))` strongly cuspidal:
`thetaF` is `0` off `G_reg(F)`. -/
private theorem thetaF_conj_of_cusp' {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G)
    (hcusp : IsStronglyCuspidalInline d f) (g y : ↥d.G) :
    thetaF d f (g * y * g⁻¹) = thetaF d f y := by
  by_cases hy : y ∈ regularSet d.G d.lie
  · exact thetaF_conj_of_cusp hf hcusp g y hy
  · rw [thetaF_of_not_mem hy, thetaF_of_not_mem fun h => hy ?_]
    simpa [mul_assoc] using conj_mem_regularSet d g⁻¹ _ h

variable {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
  {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

/-- **Averaging over `A_G(F)` a function read through `Ω_x`**: let `θ` be conjugation invariant,
zero off `Ω_x^G`, and `P` be `χ`-equivariant.  At `y ∈ A_G(F) Ω_x`, if `η^{1/2} θ = P` at the points
`a w⁻¹ y w` of `Ω_x` (`a ∈ A_G(F)`, `w ∈ Z̃_G(diag x)`), then
`η(y)^{1/2} ∫_{A_G(F)} χ(a) θ(a y) da = vol(C × C) ∑_{w ∈ D_x} P(w⁻¹ y w)`. -/
private theorem sqrt_mul_integral_eq_sum (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hP : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') {χ : CentralCharOn d} {θ P : ↥d.G → ℂ}
    (hθ : ∀ g y : ↥d.G, θ (g * y * g⁻¹) = θ y)
    (hθs : Function.support θ ⊆ d.conjSat (d.centProdSet hx Ω' Ω''))
    (hPχ : IsChiEquivariant d χ P) {y : ↥d.G}
    (hy : y ∈ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'')
    (hθP : ∀ (a : ↥d.AG), ∀ w ∈ d.centralizerModAG (d.diag x),
      (a : ↥d.G) * (w⁻¹ * y * w) ∈ d.centProdSet hx Ω' Ω'' →
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          (((a : ↥d.G) * (w⁻¹ * y * w) : ↥d.G) : d.ambientˣ)) : ℂ) * θ (a * (w⁻¹ * y * w)) =
            P (a * (w⁻¹ * y * w))) :
    (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        ∫ a : ↥d.AG, ((χ.toHom a : Circle) : ℂ) * θ ((a : ↥d.G) * y) ∂Measure.haar =
      (d.agVol C : ℂ) * ∑ w : ↥(d.dxReps x), P ((w : ↥d.G)⁻¹ * y * w) := by
  classical
  set Ωx := d.centProdSet hx Ω' Ω'' with hΩx
  have hN : ∀ w : ↥(d.dxReps x), (w : ↥d.G) ∈ d.centralizerModAG (d.diag x) := fun w =>
    d.mem_centralizerModAG_of_mem_dxReps x w.2
  let Q : ↥d.G → ℂ := Ωx.indicator fun z =>
    (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (z : d.ambientˣ)) : ℂ) * θ z
  have hQ : ∀ u ∈ Ωx, Q u = (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      (u : d.ambientˣ)) : ℂ) * θ u := fun u hu => Set.indicator_of_mem hu _
  -- Step 1: `η(y)^{1/2} θ(a y) = ∑_w (1_{Ω_x} P)(a w⁻¹ y w)`
  have hpt : ∀ a : ↥d.AG,
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        θ ((a : ↥d.G) * y) =
      ∑ w : ↥(d.dxReps x), Ωx.indicator P ((a : ↥d.G) * ((w : ↥d.G)⁻¹ * y * w)) := by
    intro a
    obtain ⟨b, hb, z, hz, hbz⟩ := id hy
    have hbz' : b * z = y := hbz
    have h := sqrt_mul_eq_sum_dxReps hP.isGoodDomain hP.mem_centralizerModAG (f := θ) (φ := Q)
      (α := fun _ => 1) (g := 1) (z := fun _ => 1) hθs
      (Set.support_indicator_subset (M := ℂ))
      (fun _ => one_mem _) (fun w u hu => by
        rw [one_mul, one_mul, mul_one, inv_inv, hθ, hQ u hu]) (one_mem _)
      (mul_mem a.2 hb) hz
    rw [mul_assoc, hbz', descentJac_lie_mul_of_mem_AG hW hV a.2] at h
    simp only [mul_one, inv_one, one_mul, mul_inv_cancel] at h
    rw [h]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hmove : (w : ↥d.G)⁻¹ * (a * y) * w = a * ((w : ↥d.G)⁻¹ * y * w) := by
      rw [← mul_assoc (w : ↥d.G)⁻¹, Subgroup.mem_center_iff.1 (d.AG_le_center a.2)]
      simp only [mul_assoc]
    rw [hmove]
    by_cases hw : (a : ↥d.G) * ((w : ↥d.G)⁻¹ * y * w) ∈ Ωx
    · rw [Set.indicator_of_mem hw, ← hθP a w (hN w) hw, hQ _ hw]
    · rw [Set.indicator_of_notMem hw]
      exact Set.indicator_of_notMem (M := ℂ) hw _
  -- Step 2: each term is `P_χ (1_{Ω_x} P)(w⁻¹ y w) = v P(w⁻¹ y w)`
  have hI := fun w : ↥(d.dxReps x) => integrable_and_integral_chi_mul_indicator hW hV hc hPχ
    (hs.isDiagSignStable.inv_conj_mem_AG_mul (hN w) hy)
  rw [← integral_const_mul, Finset.mul_sum]
  simp_rw [mul_left_comm _ ((χ.toHom _ : Circle) : ℂ), hpt, Finset.mul_sum]
  rw [integral_finsetSum _ fun w _ => (hI w).1]
  exact Finset.sum_congr rfl fun w _ => (hI w).2

section Tensor

variable {hW' : ¬ IsHypPlane (d.restrictFix x hx).QW}
  {hV' : ¬ IsHypPlane (d.restrictFix x hx).QV} {χ : CentralCharOn d}
  {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}

theorem thetaTensor_centProd
    (hf' : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') f')
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂)
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.thetaTensor hx f' f₁ f₂ (d.centProd hx p) =
      thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 * d.txThetaEll x f₂ p.2.2 :=
  prodFn_centProd (thetaF_mul_AG_of_isChiEquivariant _ hf') (txThetaEll_txScalar_mul h₁)
    (txThetaEll_txScalar_mul h₂) (χ.restrictFix_scalarPair hx hW' hV') p

theorem isChiEquivariant_thetaTensor (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hf' : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') f')
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂) :
    IsChiEquivariant d χ (d.thetaTensor hx f' f₁ f₂) :=
  isChiEquivariant_prodFn_restrictFix hW hV hW' hV' (thetaF_mul_AG_of_isChiEquivariant _ hf')
    (txThetaEll_txScalar_mul h₁) (txThetaEll_txScalar_mul h₂)

end Tensor

/-- **The character of `P_χ f̃`** (Thesis Prop. 12.3.1; no counterpart in Beuzart-Plessis,
Astérisque 418, pp. 250–252, where the centre is compact and `Z_G(x) = G_x`).  Let
`f̃ ∈ C_c^∞(G(F))` be strongly cuspidal, supported in `Ω_x^G`, with
`η^{1/2} θ_{f̃} = θ_{f'} ⊗ θ_{f₁} ⊗ θ_{f₂}` at the regular read points of `Ω_x`
(`exists_lift_indicator_prodFn`), where `f'`, `f₁`, `f₂` have the central characters
`χ|_{A_{G'_x}(F)}`, `χ_W`, `χ_V`.  Then at the regular read points `y ∈ A_G(F) Ω_x`
`η(y)^{1/2} θ_{P_χ f̃}(y) = vol(C × C) ∑_{w ∈ D_x} (θ_{f'} ⊗ θ_{f₁} ⊗ θ_{f₂})(w⁻¹ y w)`.

Proof: `θ_{P_χ f̃}(y) = ∫_{A_G(F)} χ(a) θ_{f̃}(a y) da` (`isThetaF_chiProj_avg`), and `a y ∈ Ω_x^G`
exactly if `a w⁻¹ y w ∈ Ω_x` for some `w ∈ D_x`, which is then unique; each `w` contributes
`P_χ (1_{Ω_x} (θ_{f'} ⊗ θ_{f₁} ⊗ θ_{f₂}))(w⁻¹ y w)`.

Non-archimedean by nature (`Ω_x` closed and open, `C` compact and open).  Real counterpart: the same
formula with `v = 1`, for `P_χ` of `f̃` cut by a smooth function on `A_G(F)` of integral `1`. -/
theorem sqrt_descentJac_mul_thetaF_chiProj (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (hP : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') (χ : CentralCharOn d)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') f')
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂)
    {ft : ↥d.G → ℂ} (hft : ft ∈ testFunctions ↥d.G) (hcusp : IsStronglyCuspidal d ft)
    (hsupp : ∀ g, ft g ≠ 0 → g ∈ d.conjSat (d.centProdSet hx Ω' Ω''))
    (hlift : ∀ p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
      d.centProd hx p ∈ d.centProdSet hx Ω' Ω'' → d.centProd hx p ∈ regularSet d.G d.lie →
      d.IsReadPoint hx (d.centProd hx p) →
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx p : ↥d.G) : d.ambientˣ)) : ℂ) * thetaF d ft (d.centProd hx p) =
          thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 * d.txThetaEll x f₂ p.2.2)
    {y : ↥d.G} (hy : y ∈ (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'')
    (hreg : y ∈ regularSet d.G d.lie) (hr : d.IsReadPoint hx y) :
    (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        thetaF d (chiProj d χ ft) y =
      (d.agVol C : ℂ) * ∑ w : ↥(d.dxReps x), d.thetaTensor hx f' f₁ f₂ ((w : ↥d.G)⁻¹ * y * w) := by
  have hinl := hcusp.inline
  have hav := eqOn_thetaF d χ (chiProj_mem_scusp d χ hft hinl)
    (isThetaF_chiProj_avg d χ hft hinl (isThetaF_thetaF_of_cusp hft hinl).1) hreg
  rw [hav]
  refine sqrt_mul_integral_eq_sum hW hV hP hs hc (thetaF_conj_of_cusp' hft hinl) ?_
    (isChiEquivariant_thetaTensor hW hV hf' h₁ h₂) hy fun a w hw hmem => ?_
  · intro g hg
    by_contra h
    exact hg (thetaF_eq_zero_of_support_subset_invariant d
      (fun k z hz => conj_mem_conjSat hz k) hsupp h)
  · have hreg' : (a : ↥d.G) * (w⁻¹ * y * w) ∈ regularSet d.G d.lie :=
      mul_mem_regularSet_of_mem_AG d a (by simpa using conj_mem_regularSet d w⁻¹ y hreg)
    have hr' := hr.mul_inv_conj hW hV hxss a hw
    obtain ⟨p, -, hp⟩ := id hmem
    rw [← hp] at hmem hreg' hr' ⊢
    rw [hlift p hmem hreg' hr', thetaTensor_centProd hf' h₁ h₂]

/-- **The term of `w` in coordinates**: `(θ_{f'} ⊗ θ_{f₁} ⊗ θ_{f₂})(w⁻¹ y w)` at
`y = centProd (g', t₁, t₂)` is the tensor of the characters of `f' ∘ Ad(w⁻¹)`, `f₁ ∘ Ad(w₁⁻¹)`,
`f₂ ∘ Ad(w₂⁻¹)` at `(g', t₁, t₂)`.  The formula is the same over every local field; the proof is
non-archimedean. -/
theorem thetaTensor_inv_conj_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {hW' : ¬ IsHypPlane (d.restrictFix x hx).QW} {hV' : ¬ IsHypPlane (d.restrictFix x hx).QV}
    {χ : CentralCharOn d} {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV'))
    (h₁ : d.IsTxChiEquivariant x χ.chiW f₁) (h₂ : d.IsTxChiEquivariant x χ.chiV f₂)
    (w : ↥(d.centralizerModAG (d.diag x)))
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) :
    d.thetaTensor hx f' f₁ f₂ ((w : ↥d.G)⁻¹ * d.centProd hx p * w) =
      thetaF (d.restrictFix x hx) (f' ∘ d.fixConj hx w⁻¹) p.1 *
        d.txThetaEll x (f₁ ∘ d.txConj ⟨d.fst ((w⁻¹ : ↥(d.centralizerModAG (d.diag x))) : ↥d.G),
          d.fst_mem_pmNormalizer_of_mem_centralizerModAG x w⁻¹⟩) p.2.1 *
        d.txThetaEll x (f₂ ∘ d.txConjV x hxss (d.snd_conj_incl_eq x w⁻¹)) p.2.2 := by
  rw [thetaTensor, prodFn_inv_conj_centProd hxss (thetaF_mul_AG_of_isChiEquivariant _ hf'.2.1)
      (txThetaEll_txScalar_mul h₁) (txThetaEll_txScalar_mul h₂),
    Function.comp_apply, Function.comp_apply, Function.comp_apply,
    d.thetaF_comp_fixConj hx hW' hV' _ hf', d.txThetaEll_comp_txConj x hxss,
    d.txThetaEll_comp_txConjV x hxss]

end Character

/-! ## Matching the character of a given function on the elliptic set -/

section Average

variable [IsUltrametricDist F]
variable {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
  {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

/-- `η^{1/2} θ_f` is invariant under `Ad(w⁻¹)`, `w ∈ Z̃_G(diag x)`, on `G_reg(F)`. -/
theorem sqrt_descentJac_mul_thetaF_inv_conj {χ : CentralCharOn d} {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) {w : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x)) {y : ↥d.G}
    (hy : y ∈ regularSet d.G d.lie) :
    (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((w⁻¹ * y * w : ↥d.G) : d.ambientˣ)) : ℂ) * thetaF d f (w⁻¹ * y * w) =
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        thetaF d f y := by
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  have h1 := descentJac_lie_conj_of_mem_centralizerModAG (x := x) (inv_mem hw) y
  have h2 := thetaF_conj d χ ψ hf w⁻¹ y hy
  rw [inv_inv] at h1 h2
  rw [h1, h2]

/-- **The averaged lift has the character of `f₀` on `G_ell,reg(F)`** (Thesis Prop. 12.3.1; the
reduction to lifted functions in Beuzart-Plessis, Astérisque 418, (11.6.1), pp. 250–251).  Let
`f₀ ∈ 𝒞_scusp(G, χ⁻¹)` be supported in `A_G(F) Ω_x^G`, with
`η^{1/2} θ_{f₀} = ∑_i θ_{f'_i} ⊗ θ_{f₁,i} ⊗ θ_{f₂,i}` on `Ω_x ∩ G_ell,reg(F)`, and let `f̃_i` be a
lift of the `i`-th tensor as in `sqrt_descentJac_mul_thetaF_chiProj`.  Then
`f = (vol(C × C) |D_x|)⁻¹ ∑_i P_χ(f̃_i)` lies in `𝒞_scusp(G, χ⁻¹)` and `θ_f = θ_{f₀}` on
`G_ell,reg(F)`: `η^{1/2} θ_{f₀}` is invariant under `D_x`, so each `w ∈ D_x` contributes the same.

Non-archimedean by nature, as `sqrt_descentJac_mul_thetaF_chiProj`.  Over `ℝ` and `ℂ` the sum
over `i` is replaced by a limit of finite sums (Beuzart-Plessis, Prop. 4.4.1(v)). -/
theorem thetaF_average_eqOn_ellRegSet (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (hP : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') (χ : CentralCharOn d) {f₀ : ↥d.G → ℂ}
    (hf₀ : f₀ ∈ ScuspTestFn d χ)
    (hf₀s : ∀ g, f₀ g ≠ 0 → g ∈ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω''))
    {ι : Type*} [Fintype ι] {f' : ι → ↥(d.restrictFix x hx).G → ℂ}
    {f₁ f₂ : ι → ↥(d.torusOf x) → ℂ}
    (hf' : ∀ i, IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') (f' i))
    (h₁ : ∀ i, d.IsTxChiEquivariant x χ.chiW (f₁ i))
    (h₂ : ∀ i, d.IsTxChiEquivariant x χ.chiV (f₂ i))
    (hsplit : ∀ z ∈ d.centProdSet hx Ω' Ω'', z ∈ d.ellRegSet →
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (z : d.ambientˣ)) : ℂ) *
        thetaF d f₀ z = ∑ i, d.thetaTensor hx (f' i) (f₁ i) (f₂ i) z)
    {ft : ι → ↥d.G → ℂ} (hft : ∀ i, ft i ∈ testFunctions ↥d.G)
    (hcusp : ∀ i, IsStronglyCuspidal d (ft i))
    (hsupp : ∀ i g, ft i g ≠ 0 → g ∈ d.conjSat (d.centProdSet hx Ω' Ω''))
    (hlift : ∀ i, ∀ p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
      d.centProd hx p ∈ d.centProdSet hx Ω' Ω'' → d.centProd hx p ∈ regularSet d.G d.lie →
      d.IsReadPoint hx (d.centProd hx p) →
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx p : ↥d.G) : d.ambientˣ)) : ℂ) * thetaF d (ft i) (d.centProd hx p) =
          thetaF (d.restrictFix x hx) (f' i) p.1 * d.txThetaEll x (f₁ i) p.2.1 *
            d.txThetaEll x (f₂ i) p.2.2) :
    ((d.agVol C : ℂ) * (d.dxReps x).card)⁻¹ • ∑ i, chiProj d χ (ft i) ∈ ScuspTestFn d χ ∧
      Set.EqOn (thetaF d (((d.agVol C : ℂ) * (d.dxReps x).card)⁻¹ • ∑ i, chiProj d χ (ft i)))
        (thetaF d f₀) d.ellRegSet := by
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  set Ωx := d.centProdSet hx Ω' Ω'' with hΩx
  set m : ℂ := (d.agVol C : ℂ) * (d.dxReps x).card with hm
  have hm0 : m ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.2 (agVol_pos hW hV hc.isOpen_scalars hc.isCompact_scalars).ne')
    (Nat.cast_ne_zero.2 (d.card_dxReps_pos x).ne')
  obtain ⟨hsum, hθsum⟩ := sum_mem_scuspTestFn_and_thetaF_sum d χ Finset.univ
    fun i _ => chiProj_mem_scusp d χ (hft i) (hcusp i).inline
  have hf := smul_mem_scuspTestFn d χ m⁻¹ hsum
  refine ⟨hf, fun y hy => ?_⟩
  have hSinv : ∀ g z : ↥d.G, z ∈ (d.AG : Set ↥d.G) * d.conjSat Ωx →
      g * z * g⁻¹ ∈ (d.AG : Set ↥d.G) * d.conjSat Ωx := hP.isInvariantClopen.2.2.1
  by_cases hyΩ : y ∈ (d.AG : Set ↥d.G) * d.conjSat Ωx
  swap
  · -- off `A_G(F) Ω_x^G` both sides vanish
    rw [thetaF_eq_zero_of_support_subset_invariant d hSinv hf₀s hyΩ, thetaF_const_smul,
      hθsum (d.ellRegSet_subset_regularSet hy), Finset.sum_apply, Finset.sum_eq_zero, mul_zero]
    exact fun i _ => thetaF_eq_zero_of_support_subset_invariant d hSinv
      (support_chiProj_subset (hsupp i)) hyΩ
  -- Step 1: conjugate `y` into `A_G(F) Ω_x`
  obtain ⟨a, ha, _, ⟨h, z, hz, rfl⟩, rfl⟩ := hyΩ
  have hey : a * (h * z * h⁻¹) = h * (a * z) * h⁻¹ := by
    rw [← mul_assoc h a, Subgroup.mem_center_iff.1 (d.AG_le_center ha) h]
    group
  change thetaF d _ (a * (h * z * h⁻¹)) = thetaF d f₀ (a * (h * z * h⁻¹))
  change a * (h * z * h⁻¹) ∈ d.ellRegSet at hy
  rw [hey] at hy ⊢
  have hell : a * z ∈ d.ellRegSet := by
    simpa [mul_assoc] using conj_mem_ellRegSet d h⁻¹ hy
  have hreg := d.ellRegSet_subset_regularSet hell
  rw [thetaF_conj d χ ψ hf h _ hreg, thetaF_conj d χ ψ hf₀ h _ hreg]
  have hmem : a * z ∈ (d.AG : Set ↥d.G) * Ωx := ⟨a, ha, z, hz, rfl⟩
  -- Step 2: elliptic regular points of `A_G(F) Ω_x` are read points
  have hread : d.IsReadPoint hx (a * z) := by
    obtain ⟨c₁, c₂, rfl⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV ha
    obtain ⟨⟨g', t₁, t₂⟩, -, rfl⟩ := hz
    rw [scalarPair_mul_centProd] at hell ⊢
    obtain ⟨h1, h2, h3⟩ := d.mem_ellRegSet_of_centProd_mem_ellRegSet hx hW hV hxss hell
    exact ⟨_, rfl, h1.1, h2, h3⟩
  have hη : (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((a * z : ↥d.G) : d.ambientˣ)) : ℂ) ≠ 0 := by
    rw [descentJac_lie_mul_of_mem_AG hW hV ha]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2
      ((descentJac_nonneg _ _ _).lt_of_ne' (hP.isGoodDomain.descentJac_ne_zero z hz)))
  -- Step 3: the splitting holds on `A_G(F) Ω_x`, by equivariance
  have hsplit' : ∀ u ∈ (d.AG : Set ↥d.G) * Ωx, u ∈ d.ellRegSet →
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (u : d.ambientˣ)) : ℂ) *
        thetaF d f₀ u = ∑ i, d.thetaTensor hx (f' i) (f₁ i) (f₂ i) u := by
    rintro _ ⟨b, hb, u, hu, rfl⟩ hbu
    change b * u ∈ d.ellRegSet at hbu
    have hu' : u ∈ d.ellRegSet := by
      simpa using mul_mem_ellRegSet_of_mem_AG d (⟨b, hb⟩⁻¹ : ↥d.AG) hbu
    change (Real.sqrt (descentJac d.lie _ ((b * u : ↥d.G) : d.ambientˣ)) : ℂ) *
      thetaF d f₀ (b * u) = ∑ i, d.thetaTensor hx (f' i) (f₁ i) (f₂ i) (b * u)
    rw [descentJac_lie_mul_of_mem_AG hW hV hb,
      thetaF_mul_AG_of_isChiEquivariant χ hf₀.2.1 ⟨b, hb⟩ u, mul_left_comm, hsplit u hu hu',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (isChiEquivariant_thetaTensor hW hV (hf' i) (h₁ i) (h₂ i) ⟨b, hb⟩ u).symm
  -- Step 4: sum the formula for `P_χ f̃_i` over `i`, and use the invariance under `D_x`
  refine mul_left_cancel₀ hη ?_
  rw [thetaF_const_smul, hθsum hreg, Finset.sum_apply, mul_left_comm, Finset.mul_sum]
  simp_rw [fun i => sqrt_descentJac_mul_thetaF_chiProj hW hV hxss hW' hV' hP hs hc χ (hf' i) (h₁ i)
    (h₂ i) (hft i) (hcusp i) (hsupp i) (hlift i) hmem hreg hread]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ w : ↥(d.dxReps x),
      ∑ i, d.thetaTensor hx (f' i) (f₁ i) (f₂ i) ((w : ↥d.G)⁻¹ * (a * z) * w) =
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((a * z : ↥d.G) : d.ambientˣ)) : ℂ) * thetaF d f₀ (a * z) := fun w => by
    have hw := d.mem_centralizerModAG_of_mem_dxReps x w.2
    rw [← hsplit' _ (hs.isDiagSignStable.inv_conj_mem_AG_mul hw hmem)
        (by simpa using conj_mem_ellRegSet d (w : ↥d.G)⁻¹ hell),
      sqrt_descentJac_mul_thetaF_inv_conj hf₀ hw hreg]
  rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, ← mul_assoc _ ((d.dxReps x).card : ℂ), ← hm,
    inv_mul_cancel_left₀ hm0]

end Average

end GGPData

end GSpinGGP
