/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FixWeylDisc
import GSpinGGP.TraceFormula.OrbitChoiceDescent
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic

/-!
# Lie centralizers at `μ(y') u` near a semisimple `x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx` the
descended datum, `Φ : C(W'_x) × C(V'_x) → C(W) × C(V)` the algebra map induced by `W'_x ↪ W`,
`V'_x ↪ V`, and `u ∈ T_x`.  For `h' ∈ G'_x(F)` write `g = Φ(h') · diag u`.

* `exists_lieCentralizer_fixAmb_mul_sub`: an element `X ∈ 𝔤_g ∩ 𝔤_x` is `Φ(Y') + C` with
  `Y' ∈ 𝔤'_{h'}` and `C` commuting with `diag u` and with the image of `Φ`: the decomposition
  `𝔤_x = Φ(𝔤'_x) + 𝔠` (`exists_commute_fixAmb_sub`) is compatible with the centralizer of `g`,
  because a `Φ`-image commuting with the image of `Φ` is a scalar pair
  (`eq_algebraMap_of_commute_fixAmb`) and scalars have nonzero scalar trace.

These are ingredients for the comparison of germs at `μ(y') u` with germs at `y'` in the descent
near `x` (Thesis §6.5, Prop 12.1.1(i); BP Astérisque 418, §11.2).
-/

noncomputable section

open Filter Topology CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
/-- The algebra map `C(W'_x) × C(V'_x) → C(W) × C(V)` induced by `W'_x ↪ W`, `V'_x ↪ V`. -/
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- **A `Φ`-image commuting with the image of `Φ` comes from a scalar pair**: for `w ∈ 𝔤'`, if
`Φ(w)` commutes with every `Φ(b)`, then `w = (r₁, r₂)` with `r₁, r₂ ∈ F` (the even part of the
centre of a Clifford algebra of a nondegenerate space is `F`, `eq_algebraMap_of_commute_ι`). -/
theorem eq_algebraMap_of_commute_fixAmb {w : (d').ambient} (hw : w ∈ (d').lie)
    (hc : ∀ b, Commute (Φ w) (Φ b)) :
    ∃ r₁ r₂ : F, w = (algebraMap F _ r₁, algebraMap F _ r₂) := by
  have hinjW := map_injective_of_injective _ (injective_of_isNondeg (d.fixIsoW x) (d').nondeg)
  have hinjV := map_injective_of_injective _ (injective_of_isNondeg (d.fixIsoV hx) (d').nondeg_QV)
  obtain ⟨r₁, h₁⟩ := eq_algebraMap_of_commute_ι (d').nondeg
    (by rw [← even_toSubmodule]; exact hw.1.1) fun v => hinjW <| by
      have := congrArg Prod.fst (hc (ι _ v, 0)).eq
      change CliffordAlgebra.map (d.fixIsoW x) w.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ v) =
        CliffordAlgebra.map (d.fixIsoW x) (ι _ v) * CliffordAlgebra.map (d.fixIsoW x) w.1 at this
      rw [map_mul, map_mul]
      exact this.symm
  obtain ⟨r₂, h₂⟩ := eq_algebraMap_of_commute_ι (d').nondeg_QV
    (by rw [← even_toSubmodule]; exact hw.2.1) fun v => hinjV <| by
      have := congrArg Prod.snd (hc (0, ι _ v)).eq
      change CliffordAlgebra.map (d.fixIsoV hx) w.2 * CliffordAlgebra.map (d.fixIsoV hx) (ι _ v) =
        CliffordAlgebra.map (d.fixIsoV hx) (ι _ v) * CliffordAlgebra.map (d.fixIsoV hx) w.2 at this
      rw [map_mul, map_mul]
      exact this.symm
  exact ⟨r₁, r₂, Prod.ext h₁ h₂⟩

/-- `h⁻¹ Y h − Y` has scalar trace `0` in each factor, so it is `0` if it is a scalar pair. -/
theorem conj_sub_eq_zero_of_eq_algebraMap (h : (d').ambientˣ) (Y : (d').ambient) {r₁ r₂ : F}
    (hr : ((h⁻¹ : (d').ambientˣ) : (d').ambient) * Y * (h : (d').ambient) - Y =
      (algebraMap F _ r₁, algebraMap F _ r₂)) :
    ((h⁻¹ : (d').ambientˣ) : (d').ambient) * Y * (h : (d').ambient) - Y = 0 := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {Q : QuadraticForm F V} (a b c : CliffordAlgebra Q) (r : F), a * b = 1 →
      b * c * a - c = algebraMap F _ r → r = 0 := by
    intro V _ _ _ Q a b c r hab he
    have h1 := congrArg (scalarTrace Q) he
    rw [map_sub, scalarTrace_algebraMap, mul_assoc, scalarTrace_mul_comm, mul_assoc, hab,
      mul_one, sub_self] at h1
    exact h1.symm
  have hab : (h : (d').ambient) * ((h⁻¹ : (d').ambientˣ) : (d').ambient) = 1 := Units.mul_inv h
  have e₁ := key _ _ Y.1 r₁ (congrArg Prod.fst hab) (congrArg Prod.fst hr)
  have e₂ := key _ _ Y.2 r₂ (congrArg Prod.snd hab) (congrArg Prod.snd hr)
  rw [hr, e₁, e₂, map_zero, map_zero]
  rfl

/-- **The centralizer of `g = Φ(h') · diag u` inside `𝔤_x`**: for `u ∈ T_x`, `h' ∈ G'_x(F)` and
`X ∈ 𝔤` commuting with `diag x` and with `g`, there is `Y' ∈ 𝔤'_{h'}` such that `C = X − Φ(Y')`
commutes with the image of `Φ` and with `diag u` (so `C ∈ 𝔤_g`).

`X = Φ(Y) + C` with `C` commuting with the image of `Φ` (`exists_commute_fixAmb_sub`);
`diag u` commutes with the image of `Φ` (`commute_fixAmb_of_fixedSub_le`), so `[X, g] = 0` reads
`Φ(h'⁻¹ Y h' − Y) · diag u = [diag u, C]`.  The right side commutes with the image of `Φ`, hence so
does `Φ(h'⁻¹ Y h' − Y)`, which is therefore a scalar pair (`eq_algebraMap_of_commute_fixAmb`) of
scalar trace `0`, i.e. `0` (`conj_sub_eq_zero_of_eq_algebraMap`). -/
theorem exists_lieCentralizer_fixAmb_mul_sub (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) {X : d.ambient} (hX : X ∈ d.lie)
    (hcx : (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * X =
      X * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient))
    (hcg : (Φ (((h' : (d').ambientˣ) : (d').ambient)) *
        (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) * X =
      X * (Φ (((h' : (d').ambientˣ) : (d').ambient)) *
        (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))) :
    ∃ Y ∈ lieCentralizer (d').lie (((h' : (d').ambientˣ) : (d').ambient)),
      (∀ b, Commute (X - Φ Y) (Φ b)) ∧
        Commute (X - Φ Y) (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨Y, hY, hYc⟩ := d.exists_commute_fixAmb_sub hx hX hcx
  set C := X - Φ Y with hCdef
  set a : (d').ambient := ((h' : (d').ambientˣ) : (d').ambient) with ha_def
  set ai : (d').ambient := (((h' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient) with hai_def
  set uu : d.ambient := (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) with huu_def
  have hfix : fixedSub x ≤ fixedSub u := fun w hw => by
    have := hu.2 w hw
    simpa [fixedSub, sub_eq_zero] using this
  have huc : ∀ b, Commute uu (Φ b) := d.commute_fixAmb_of_fixedSub_le hx hfix
  have haai : a * ai = 1 := Units.mul_inv _
  have haia : ai * a = 1 := Units.inv_mul _
  have hXdef : X = Φ Y + C := by rw [hCdef]; abel
  -- `Φ(a Y − Y a) · u = Φ(a) · (C u − u C)`
  have e1 : Φ (a * Y - Y * a) * uu = Φ a * (C * uu - uu * C) := by
    have h0 : Φ a * uu * X - X * (Φ a * uu) = 0 := sub_eq_zero.mpr hcg
    rw [hXdef] at h0
    have k1' : uu * Φ Y = Φ Y * uu := (huc Y).eq
    have k2 : ∀ z, C * (Φ a * z) = Φ a * (C * z) := fun z => by
      rw [← mul_assoc, (hYc a).eq, mul_assoc]
    rw [← sub_eq_zero, ← h0, map_sub, map_mul, map_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k1', k2]
    abel
  -- `w = a⁻¹ Y a − Y`
  set w : (d').ambient := ai * Y * a - Y with hw_def
  have hwe : Φ w * uu = uu * C - C * uu := by
    have : w = -(ai * (a * Y - Y * a)) := by
      rw [hw_def, mul_sub, ← mul_assoc, haia, one_mul, mul_assoc]; abel
    rw [this, map_neg, map_mul, neg_mul, mul_assoc, e1, ← mul_assoc, ← map_mul, haia, map_one,
      one_mul, neg_sub]
  have hwl : w ∈ (d').lie := by
    refine (d').lie.sub_mem ?_ hY
    have := (d').conj_mem_lie h'⁻¹ hY
    simpa [ha_def, hai_def] using this
  have hwc : ∀ b, Commute (Φ w) (Φ b) := fun b => by
    have hu' : IsUnit uu := ((d.diag u : ↥d.G) : d.ambientˣ).isUnit
    refine (hu'.mul_left_inj).mp ?_
    show Φ w * Φ b * uu = Φ b * Φ w * uu
    have kc : Commute (uu * C - C * uu) (Φ b) :=
      Commute.sub_left ((huc b).mul_left (hYc b)) ((hYc b).mul_left (huc b))
    rw [mul_assoc, ← (huc b).eq, ← mul_assoc, hwe, mul_assoc (Φ b), hwe]
    exact kc.eq
  obtain ⟨r₁, r₂, hr⟩ := d.eq_algebraMap_of_commute_fixAmb hx hwl hwc
  have hw0 : w = 0 := d.conj_sub_eq_zero_of_eq_algebraMap hx (h' : (d').ambientˣ) Y hr
  refine ⟨Y, mem_lieCentralizer.mpr ⟨hY, ?_⟩, hYc, ?_⟩
  · have : ai * Y * a = Y := sub_eq_zero.mp hw0
    calc a * Y = a * (ai * Y * a) := by rw [this]
      _ = Y * a := by rw [← mul_assoc, ← mul_assoc, haai, one_mul]
  · rw [hw0, map_zero, zero_mul] at hwe
    exact (sub_eq_zero.mp hwe.symm).symm

end GGPData

end GSpinGGP
