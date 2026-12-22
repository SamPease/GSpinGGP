/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.GGP.LeviOpp
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.TraceFormula.UnipotentExp
import GSpinGGP.TraceFormula.W1InputMeasures
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# Unimodularity of Levi subgroups and modular characters of parabolic subgroups

For a flag Levi datum `L : d.FlagLeviDatum` of `G = GSpin(W) × GSpin(V)` with parabolic `P = L.P`,
Levi `M = L.M`, unipotent radical `U = L.U`, and opposite datum `L.opp` (`P̄ = M Ū`):

* `IsFlagSplitting.oppFlag_oppFlag`, `GGPData.FlagLeviDatum.opp_opp_P`,
  `GGPData.FlagLeviDatum.opp_opp_U`: taking the opposite flag twice returns the original flag,
  parabolic, and unipotent radical.
* `GGPData.FlagLeviDatum.modularCharacter_M_eq_one`,
  `GGPData.FlagLeviDatum.isMulRightInvariant_haar_levi`: `L.M` is unimodular (Thesis §2.1, §5.1.2).
* `GGPData.FlagLeviDatum.mulEquivHaarChar_conjU`,
  `GGPData.FlagLeviDatum.modularCharacter_flagStab_apply`: on `L.M`, the modular character of
  `L.P` equals the Haar-measure modulus of conjugation on `L.U` and equals
  `|det Ad(m)|_𝔲|_F` (Waldspurger 2003, §II.2, p. 253; Beuzart-Plessis, Astérisque 418, §1.1,
  p. 11).
* `GGPData.FlagLeviDatum.modularCharacter_flagStab_eq_prod_wtDet`: explicit formula for
  `δ_{L.P}(m)` in terms of the determinant characters `wtDet` on the positive weight spaces.
* `GGPData.FlagLeviDatum.modularCharacter_oppP_eq_inv`: `δ_{L.opp.P}(m) = δ_{L.P}(m)⁻¹` on `L.M`.
* `GGPData.FlagLeviDatum.modularCharacter_le_eq_mul`,
  `GGPData.FlagLeviDatum.modularCharacter_P_eq_one_of_mem_U`: for any closed subgroup `P₀` with
  `L.U ≤ P₀ ≤ L.P`, `δ_{P₀}(p) = δ_{P₀ ∩ L.M}(p) · δ_{L.P}(p)` on `P₀ ∩ L.M` and `δ_{P₀} = 1` on
  `L.U`.
-/

noncomputable section

open MeasureTheory Topology Module CliffordAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-! ## 1. Double opposite flag and explicit adjoint determinant -/

section Algebra

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V} {Fl : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}

/-- Taking the opposite flag twice recovers the original isotropic flag. -/
theorem IsFlagSplitting.oppFlag_oppFlag (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) :
    (hs.isFlagSplitting_oppFlag hQ).oppFlag hQ = Fl := by
  sorry

/-- Conjugation by `m ∈ flagLevi b wt` on `flagUnipLie Q Fl`, as a `K`-linear automorphism. -/
def adFlagUnipEquiv (hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt)) :
    ↥(flagUnipLie Q Fl) ≃ₗ[K] ↥(flagUnipLie Q Fl) where
  toFun X :=
    ⟨(((m : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (X : CliffordAlgebra Q) *
        ((((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
      conj_mem_flagUnipLie (hs.flagLevi_le_flagStab m.property) X.property⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
  invFun X :=
    ⟨((((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (X : CliffordAlgebra Q) *
        (((m : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
      by
        have h := conj_mem_flagUnipLie
          (hs.flagLevi_le_flagStab ((flagLevi b wt).inv_mem m.property)) X.property
        simpa using h⟩
  left_inv X := Subtype.ext (by
    change ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ *
      (((m : GSpin Q) : (CliffordAlgebra Q)ˣ) * (X : CliffordAlgebra Q) *
        ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹) *
      ((m : GSpin Q) : (CliffordAlgebra Q)ˣ) = X
    simp [mul_assoc])
  right_inv X := Subtype.ext (by
    change ((m : GSpin Q) : (CliffordAlgebra Q)ˣ) *
      (((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ * (X : CliffordAlgebra Q) *
        ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)) *
      ((m : GSpin Q) : (CliffordAlgebra Q)ˣ)⁻¹ = X
    simp [mul_assoc])

/-- The exponent of `det(m|_{V_u})` in `det(Ad(m)|_{𝔲_F})`:
`dim V_0 + (dim V_u - 1) + 2 ∑_{0 < w < u} dim V_w`. -/
def wtModExp (wt : ι → ℤ) (u : ℤ) : ℕ :=
  Fintype.card {i // wt i = 0} + (Fintype.card {i // wt i = u} - 1) +
    2 * Fintype.card {i // 0 < wt i ∧ wt i < u}

/-- **Explicit formula for `det(Ad(m)|_{𝔲_F})`** on one factor:
`det(Ad(m)|_{𝔲_F}) = ∏_{u=1}^{len} det(m|_{V_u})^{wtModExp wt u}`. -/
theorem det_adFlagUnipEquiv (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    (m : ↥(flagLevi (Q := Q) b wt)) :
    LinearMap.det (adFlagUnipEquiv hs m : ↥(flagUnipLie Q Fl) →ₗ[K] ↥(flagUnipLie Q Fl)) =
      ∏ i : Fin Fl.len,
        ((wtDet (Q := Q) b wt ((i : ℤ) + 1) m : Kˣ) : K) ^ wtModExp wt ((i : ℤ) + 1) := by
  sorry

end Algebra

/-! ## 2. Unimodularity of `flagLevi` on one factor -/

section FactorUnimodular

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {Q : QuadraticForm F V} {Fl : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}

/-- **`flagLevi b wt` is unimodular** for every flag splitting of a nondegenerate quadratic space
over a local field. -/
theorem modularCharacter_flagLevi_eq_one [LocallyCompactSpace ↥(flagLevi (Q := Q) b wt)]
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (m : ↥(flagLevi (Q := Q) b wt)) :
    Measure.modularCharacter m = 1 := by
  sorry

end FactorUnimodular

/-! ## 3. Levi unimodularity and parabolic modular characters in `G = GSpin(W) × GSpin(V)` -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- `L.opp.opp.P = L.P`. -/
theorem opp_opp_P : L.opp.opp.P = L.P := by
  sorry

/-- `L.opp.opp.U = L.U`. -/
theorem opp_opp_U : L.opp.opp.U = L.U := by
  sorry

/-- **The Levi subgroup `L.M` is unimodular**: `Δ_{L.M} ≡ 1`. -/
theorem modularCharacter_M_eq_one (m : ↥L.M) : Measure.modularCharacter m = 1 := by
  sorry

/-- **The Haar measure of a Levi subgroup `L.M` is right invariant** (Thesis §2.1, §5.1.2). -/
instance isMulRightInvariant_haar_levi : (Measure.haar : Measure ↥L.M).IsMulRightInvariant :=
  Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one L.modularCharacter_M_eq_one

/-- `L.M` normalizes `L.U`. -/
theorem conj_mem_U (m : ↥L.M) {u : ↥d.G} (hu : u ∈ L.U) :
    (m : ↥d.G) * u * (m : ↥d.G)⁻¹ ∈ L.U :=
  (Subgroup.normal_subgroupOf_iff (d.whittU_le_whittB L.FW L.FV)).1
    (d.whittU_normal L.FW L.FV) u (m : ↥d.G) hu (L.isLevi.le m.property)

/-- Inverse conjugation by `m ∈ L.M` preserves `L.U`. -/
theorem inv_conj_mem_U (m : ↥L.M) {u : ↥d.G} (hu : u ∈ L.U) :
    (m : ↥d.G)⁻¹ * u * (m : ↥d.G) ∈ L.U := by
  simpa [inv_inv] using L.conj_mem_U m⁻¹ hu

/-- Conjugation `u ↦ m u m⁻¹` on `L.U` by `m ∈ L.M`, as a topological group automorphism. -/
def conjU (m : ↥L.M) : ↥L.U ≃ₜ* ↥L.U :=
  { toFun := fun u => ⟨(m : ↥d.G) * (u : ↥d.G) * (m : ↥d.G)⁻¹, L.conj_mem_U m u.property⟩
    invFun := fun u => ⟨(m : ↥d.G)⁻¹ * (u : ↥d.G) * (m : ↥d.G), L.inv_conj_mem_U m u.property⟩
    left_inv := fun u => Subtype.ext (by simp [mul_assoc])
    right_inv := fun u => Subtype.ext (by simp [mul_assoc])
    map_mul' := fun u v => Subtype.ext (by
      change (m : ↥d.G) * ((u : ↥d.G) * (v : ↥d.G)) * (m : ↥d.G)⁻¹ =
        ((m : ↥d.G) * (u : ↥d.G) * (m : ↥d.G)⁻¹) * ((m : ↥d.G) * (v : ↥d.G) * (m : ↥d.G)⁻¹)
      simp [mul_assoc])
    continuous_toFun := by
      exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
    continuous_invFun := by
      exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _ }

/-- Adjoint action `X ↦ m X m⁻¹` of `m ∈ L.M` on `𝔲 = d.lieUnip L.FW L.FV`, as an `F`-linear
automorphism. -/
def adUnipEquiv (m : ↥L.M) : ↥(d.lieUnip L.FW L.FV) ≃ₗ[F] ↥(d.lieUnip L.FW L.FV) where
  toFun X :=
    ⟨(((m : ↥d.G) : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient),
      by
        have hiff := SetLike.ext_iff.mp (d.unipLie_toSubmodule L.FW L.FV)
        exact (hiff _).1 (d.conj_mem_unipLie (L.isLevi.le m.property) ((hiff _).2 X.property))⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
  invFun X :=
    ⟨((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        (((m : ↥d.G) : d.ambientˣ) : d.ambient),
      by
        have hiff := SetLike.ext_iff.mp (d.unipLie_toSubmodule L.FW L.FV)
        have h := d.conj_mem_unipLie (L.P.inv_mem (L.isLevi.le m.property)) ((hiff _).2 X.property)
        exact (hiff _).1 (by simpa using h)⟩
  left_inv X := Subtype.ext (by
    change ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
      ((((m : ↥d.G) : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) *
      (((m : ↥d.G) : d.ambientˣ) : d.ambient) = (X : d.ambient)
    simp [mul_assoc])
  right_inv X := Subtype.ext (by
    change (((m : ↥d.G) : d.ambientˣ) : d.ambient) *
      (((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * (X : d.ambient) *
        (((m : ↥d.G) : d.ambientˣ) : d.ambient)) *
      ((((m : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) = (X : d.ambient)
    simp [mul_assoc])

/-- **The modulus of conjugation on `L.U` equals `δ_{L.P}(m)`** (since `L.P = L.M ⋉ L.U` and
`L.M` is unimodular). -/
theorem mulEquivHaarChar_conjU (m : ↥L.M) :
    mulEquivHaarChar (L.conjU m) =
      Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) := by
  sorry

/-- **Lie-algebra determinant formula for the parabolic modular character** (Waldspurger 2003,
§II.2, p. 253: `δ_P(m) = |det Ad(m)|_𝔲|_F`; Beuzart-Plessis, Astérisque 418, §1.1, p. 11). -/
theorem modularCharacter_flagStab_apply (m : ↥L.M) :
    (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ) =
      absF (LinearMap.det
        (L.adUnipEquiv m : ↥(d.lieUnip L.FW L.FV) →ₗ[F] ↥(d.lieUnip L.FW L.FV))) := by
  sorry

/-- **Explicit formula for `δ_{L.P}(m)` in terms of `wtDet`**: product over the positive weights of
both flags of `|det(m|_{V_u})|_F^{wtModExp u}`. -/
theorem modularCharacter_flagStab_eq_prod_wtDet (m : ↥L.M) :
    (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) : ℝ) =
      (∏ i : Fin L.FW.len,
        absF ((wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1) ⟨d.fst m.val, m.property.1⟩ : Fˣ) : F) ^
          wtModExp L.wtW ((i : ℤ) + 1)) *
      (∏ i : Fin L.FV.len,
        absF ((wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1) ⟨d.snd m.val, m.property.2⟩ : Fˣ) : F) ^
          wtModExp L.wtV ((i : ℤ) + 1)) := by
  sorry

/-- **`δ_{L.P}(m) = 1` when `m` acts trivially on all nonzero weight spaces** (in particular on
the `GSpin`-factor `G₀ ⊆ L.M`). -/
theorem modularCharacter_flagStab_eq_one_of_wt_ne_zero (m : ↥L.M)
    (hW : ∀ i, L.wtW i ≠ 0 → specP d.QW (d.fst m.val) (L.bW i) = L.bW i)
    (hV : ∀ i, L.wtV i ≠ 0 → specP d.QV (d.snd m.val) (L.bV i) = L.bV i) :
    Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P) = 1 := by
  sorry

/-- **Opposite parabolic modular character**: `δ_{P̄}(m) = δ_P(m)⁻¹` on `L.M` (Waldspurger 2003,
§II.2; Beuzart-Plessis, Prop. 1.5.1(iv), Prop. 6.7.1(vii)). -/
theorem modularCharacter_oppP_eq_inv (m : ↥L.M) :
    Measure.modularCharacter
        (⟨(m : ↥d.G), L.opp.isLevi.le (L.opp_M.symm ▸ m.property)⟩ : ↥L.opp.P) =
      (Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.property⟩ : ↥L.P))⁻¹ := by
  sorry

/-- **Two-step modular character formula**: for any closed subgroup `P₀` with `L.U ≤ P₀ ≤ L.P`
(in particular any minimal parabolic `P₀ ≤ L.P`), `δ_{P₀}(p) = δ_{P₀ ∩ L.M}(p) · δ_{L.P}(p)` on
`P₀ ∩ L.M`. -/
theorem modularCharacter_le_eq_mul {P0 : Subgroup ↥d.G} (hP0c : IsClosed (P0 : Set ↥d.G))
    (hU : L.U ≤ P0) (hP0 : P0 ≤ L.P) (p : ↥(P0.subgroupOf L.M)) :
    letI : LocallyCompactSpace ↥P0 := hP0c.locallyCompactSpace
    letI : LocallyCompactSpace ↥(P0.subgroupOf L.M) :=
      (hP0c.preimage continuous_subtypeVal).locallyCompactSpace
    Measure.modularCharacter (⟨(p : ↥d.G), p.property⟩ : ↥P0) =
      Measure.modularCharacter p *
        Measure.modularCharacter (⟨(p : ↥d.G), L.isLevi.le p.val.property⟩ : ↥L.P) := by
  sorry

/-- **`δ_{P₀} = 1` on `L.U`** for any closed subgroup `P₀` with `L.U ≤ P₀ ≤ L.P`. -/
theorem modularCharacter_P_eq_one_of_mem_U {P0 : Subgroup ↥d.G} (hP0c : IsClosed (P0 : Set ↥d.G))
    (hU : L.U ≤ P0) (hP0 : P0 ≤ L.P) {u : ↥d.G} (hu : u ∈ L.U) :
    letI : LocallyCompactSpace ↥P0 := hP0c.locallyCompactSpace
    Measure.modularCharacter (⟨u, hU hu⟩ : ↥P0) = 1 := by
  sorry

end FlagLeviDatum

end GGPData

end GSpinGGP
