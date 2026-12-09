/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.CentProdFn
import GSpinGGP.TraceFormula.DescentConjugation
import GSpinGGP.GGP.SplitCartanOdd

/-!
# Symmetries of `𝔱_x`, its trace form, and functions of product type

Let `x ∈ GSpin(W)(F)`, `T_x = torusOf x`, `𝔱_x = lieTx x` and `N^±(x) = pmNormalizer x` (the
`g` with `g x g⁻¹ = ±x`; it contains `T_x`).

* `conj_mem_lieTx_of_mem_pmNormalizer`, `conj_mem_lieTx`: conjugation by `N^±(x)`, in particular
  by `T_x(F)`, preserves `𝔱_x`.  Indeed `g⁻¹ x g = ±x` and `P(g)` preserves `W'_x`
  (`commute_specP_of_mem_pmNormalizer`), so `g X g⁻¹` commutes with `x` and with `W'_x` when `X`
  does.
* `restrictForm_lieTx_conj`: the trace form `(X, Y) ↦ tr(XY)` on `𝔱_x` (`cliffTraceBilin`) is
  invariant under this conjugation (`cliffTraceBilin_conj`: it is invariant under every unit of
  `C(W)`).  It plays, for the group `T_x`, the role of the form fixed in Beuzart-Plessis,
  Astérisque 418, §1.6, p. 29 ("a `G(F)`-invariant nondegenerate bilinear form `B` on `g(F)`");
  nondegeneracy on `𝔱_x` is `restrictForm_cliffTraceBilin_lieTx_nondegenerate`.
* `isChiEquivariant_prodFn`: for `W`, `V` not hyperbolic planes, `prodFn f' f₁ f₂` is
  `χ`-equivariant under `A_G(F)` when `f₁`, `f₂` are equivariant under `F^×` for `χ_W`, `χ_V`,
  `f'` is `χ'`-equivariant with `χ'(scalarPair c₁ c₂) = χ_W(c₁) χ_V(c₂)`, and
  `χ(scalarPair c₁ c₂) = χ_W(c₁) χ_V(c₂)`.  Then `A_G(F)` is the scalar pairs, and
  `scalarPair c₁ c₂ = centProd (1, c₁, c₂)`.  Without these hypotheses the statement fails: if
  `W` is a hyperbolic plane, `A_G(F) ⊇ GSpin(W)(F) × 1` does not preserve `G_x(F)`, off which
  `prodFn` vanishes.
-/

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-! ## Conjugation on `𝔱_x` -/

/-- `T_x ⊆ N^±(x)`: elements of `T_x` commute with `x`. -/
theorem torusOf_le_pmNormalizer : d.torusOf x ≤ d.pmNormalizer x := fun t ht =>
  Or.inl (by rw [Subgroup.mem_centralizer_singleton_iff.1 ht.1, mul_inv_cancel_right])

variable {d}

/-- Conjugation by a unit preserves commuting pairs. -/
private theorem commute_conj {A : Type*} [Monoid A] (u : Aˣ) {a b : A} (h : Commute a b) :
    Commute ((u : A) * a * ((u⁻¹ : Aˣ) : A)) ((u : A) * b * ((u⁻¹ : Aˣ) : A)) := by
  change (u : A) * a * ((u⁻¹ : Aˣ) : A) * ((u : A) * b * ((u⁻¹ : Aˣ) : A)) =
    (u : A) * b * ((u⁻¹ : Aˣ) : A) * ((u : A) * a * ((u⁻¹ : Aˣ) : A))
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc a, h.eq, mul_assoc]

/-- **`N^±(x)` preserves `𝔱_x`**: for `g x g⁻¹ = ±x` and `X ∈ 𝔱_x`, `g X g⁻¹ ∈ 𝔱_x`. -/
theorem conj_mem_lieTx_of_mem_pmNormalizer {g : ↥(GSpin d.QW)} (hg : g ∈ d.pmNormalizer x)
    {X : CliffordAlgebra d.QW} (hX : X ∈ d.lieTx x) :
    ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X *
      (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∈
      d.lieTx x := by
  obtain ⟨h0, h1, h2⟩ := hX
  set u : (CliffordAlgebra d.QW)ˣ := (g : (CliffordAlgebra d.QW)ˣ) with hu
  set xa : CliffordAlgebra d.QW := ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
  -- `u (u⁻¹ c u) u⁻¹ = c`
  have hback : ∀ c : CliffordAlgebra d.QW,
      (u : CliffordAlgebra d.QW) * (((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * c *
        (u : CliffordAlgebra d.QW)) * ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        c := fun c => by
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  refine ⟨conj_mem_gspin d.QW g h0, ?_, fun w hw => ?_⟩
  · -- `X` commutes with `u⁻¹ x u = ±x`
    have hc : Commute X (((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * xa *
        (u : CliffordAlgebra d.QW)) := by
      have hcoe : ((((g⁻¹ * x * g⁻¹⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
          CliffordAlgebra d.QW)) = ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
            xa * (u : CliffordAlgebra d.QW) := by
        simp [hu, xa]
      rw [← hcoe]
      rcases inv_mem hg with h | h <;> rw [h]
      · exact h1
      · rw [Subgroup.coe_mul, Units.val_mul]
        refine (show Commute X xa from h1).mul_right ?_
        simp only [scalarGSpin, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
        exact (Algebra.commutes _ X).symm
    have := commute_conj u hc
    rw [hback] at this
    exact this.eq
  · -- `X` commutes with `u⁻¹ ι(w) u = ι(P(g⁻¹) w)`, and `P(g⁻¹) w ∈ W'_x`
    set w' := (specP d.QW g⁻¹ : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) w
    have hw' : w' ∈ fixedSub x := by
      have hcP := d.commute_specP_of_mem_pmNormalizer (inv_mem hg)
      have hwx : (specP d.QW x : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) w = w := by
        simpa [sub_eq_zero] using LinearMap.mem_ker.mp hw
      have e : (specP d.QW g⁻¹ * specP d.QW x) w = (specP d.QW x * specP d.QW g⁻¹) w := by
        rw [hcP.eq]
      refine LinearMap.mem_ker.mpr ?_
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      change (specP d.QW x) ((specP d.QW g⁻¹) w) = (specP d.QW g⁻¹) w
      change (specP d.QW g⁻¹) ((specP d.QW x) w) = (specP d.QW x) ((specP d.QW g⁻¹) w) at e
      rw [← e]
      exact congrArg _ hwx
    have hι : CliffordAlgebra.ι d.QW w' = ((u⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) * CliffordAlgebra.ι d.QW w * (u : CliffordAlgebra d.QW) := by
      have := mul_ι_eq_ι_specP_mul g⁻¹ w
      simp only [InvMemClass.coe_inv] at this
      rw [this, ← hu, mul_assoc, Units.inv_mul, mul_one]
    have hXw : Commute X (CliffordAlgebra.ι d.QW w') := by
      have := ι_adV h0 w'
      rw [h2 w' hw', map_zero] at this
      exact sub_eq_zero.1 this.symm
    have := commute_conj u hXw
    rw [hι, hback] at this
    rw [adV_apply, this.eq, sub_self, map_zero]

/-- **`T_x(F)` preserves `𝔱_x`** under conjugation. -/
theorem conj_mem_lieTx (t : ↥(d.torusOf x)) {X : CliffordAlgebra d.QW} (hX : X ∈ d.lieTx x) :
    (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X *
      ((((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) ∈ d.lieTx x :=
  conj_mem_lieTx_of_mem_pmNormalizer (d.torusOf_le_pmNormalizer t.property) hX

/-- **The trace form on `𝔱_x` is invariant under conjugation by `N^±(x)`**, in particular by
`T_x(F)`: `tr(g X g⁻¹ · g Y g⁻¹) = tr(X Y)` (`cliffTraceBilin_conj`). -/
theorem restrictForm_lieTx_conj {g : ↥(GSpin d.QW)} (hg : g ∈ d.pmNormalizer x)
    (X Y : ↥(d.lieTx x)) :
    restrictForm (d.lieTx x) (cliffTraceBilin d.QW)
        ⟨_, conj_mem_lieTx_of_mem_pmNormalizer hg X.property⟩
        ⟨_, conj_mem_lieTx_of_mem_pmNormalizer hg Y.property⟩ =
      restrictForm (d.lieTx x) (cliffTraceBilin d.QW) X Y :=
  cliffTraceBilin_conj d.QW _ X Y

/-! ## `χ`-equivariance of `prodFn` -/

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `scalarPair c₁ c₂ = centProd (1, c₁, c₂)`. -/
theorem centProd_one_txScalar (c₁ c₂ : Fˣ) :
    d.centProd hx (1, (d.txScalar x c₁, d.txScalar x c₂)) = d.scalarPair c₁ c₂ := by
  rw [centProd_apply, map_one, one_mul, coe_txScalar, coe_txScalar, incl_scalarGSpin]
  rfl

/-- **`prodFn f' f₁ f₂` is `χ`-equivariant under `A_G(F)`** when `W`, `V` are not hyperbolic
planes, `f'`, `f₁`, `f₂` are equivariant for `χ'`, `χ_W`, `χ_V` with the matching
`χ'(scalarPair c₁ c₂) = χ_W(c₁) χ_V(c₂)` of `prodFn_centProd`, and
`χ(scalarPair c₁ c₂) = χ_W(c₁) χ_V(c₂)`: `A_G(F)` is the scalar pairs and
`scalarPair c₁ c₂ = centProd (1, c₁, c₂)`. -/
theorem isChiEquivariant_prodFn [IsUltrametricDist F] (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {χ : CentralCharOn d} {χ' : CentralCharOn (d.restrictFix x hx)}
    {χW χV : Fˣ →* Circle}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ' : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ.toHom ⟨d.scalarPair c₁ c₂, d.scalarPair_mem_AG c₁ c₂⟩ =
      χW c₁ * χV c₂) :
    IsChiEquivariant d χ (d.prodFn hx f' f₁ f₂) := by
  rintro ⟨a, ha⟩ g
  obtain ⟨c₁, c₂, rfl⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV ha
  have hχa : χ.toHom ⟨d.scalarPair c₁ c₂, ha⟩ = χW c₁ * χV c₂ := hχ c₁ c₂
  rw [hχa]
  by_cases hg : g ∈ (d.centProd hx).range
  · obtain ⟨p, rfl⟩ := hg
    have e : d.scalarPair c₁ c₂ * d.centProd hx p =
        d.centProd hx (p.1, (d.txScalar x c₁ * p.2.1, d.txScalar x c₂ * p.2.2)) := by
      rw [← centProd_one_txScalar hx, ← map_mul]
      congr 1
      ext <;> simp
    rw [e, prodFn_centProd hf' h₁ h₂ hχ', prodFn_centProd hf' h₁ h₂ hχ', h₁, h₂]
    simp only [Circle.coe_inv, Circle.coe_mul, mul_inv]
    ring
  · have hag : d.scalarPair c₁ c₂ * g ∉ (d.centProd hx).range := by
      rintro ⟨q, hq⟩
      refine hg ⟨(1, (d.txScalar x c₁, d.txScalar x c₂))⁻¹ * q, ?_⟩
      rw [map_mul, hq, map_inv, centProd_one_txScalar hx, inv_mul_cancel_left]
    rw [prodFn_of_not_mem_range _ _ _ hg, prodFn_of_not_mem_range _ _ _ hag, mul_zero]

end GGPData

end GSpinGGP
