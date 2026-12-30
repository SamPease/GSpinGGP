/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FixWeylDisc
import GSpinGGP.TraceFormula.OrbitChoiceDescent
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
import GSpinGGP.Foundations.ScalarTraceCommutant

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
* `commute_of_mem_lieCentralizer_of_grpCentralizer_le`: if `G_y ⊆ Z_G(z)`, then `𝔤_y` commutes
  with `z` (`F` non-archimedean; via `e^{tX}`).
* `exists_mem_lieCentralizer_fixAmb_sub`: `𝔤_g = Φ(𝔤'_{h'}) + 𝔠_g` when `G_g ⊆ G_x`.
* `exists_snd_eq_map_inl_add`, `commute_of_commute_fixAmb`: for `u ∈ Γ(G,H)` with `W'_u = W'_x`,
  the elements of `𝔤` commuting with the image of `Φ` and with `diag u` commute pairwise.
* `map_mem_lieCentralizer_fixEmbed_mul`: `Φ(𝔤'_{h'}) ⊆ 𝔤_g` at `g = fixEmbed(h') · diag u`.
* `commutator_add_add_of_commute`: `[a + c, a' + c'] = [a, a']` for commuting corrections.
* `exists_commutator_eq_fixAmb`: `[𝔤_g, 𝔤_g] ⊆ Φ(𝔤'_{h'})` at `g = fixEmbed(h') · diag u`.
* `isSS_of_isSS_algHom`: for an injective algebra homomorphism `φ`, `a` is semisimple when `φ a`
  is (converse of `isSS_algHom`).
* `bilin_fixAmb`: the trace form along `Φ` is `2^k` times the trace form of `d'`,
  `k = dim W - dim W'_x`.
* `bilin_fixAmb_of_commute`: for `C` commuting with the image of `Φ`, `b(C, Φ Y) = 2^k b'(c, Y)`
  with `c` the pair of scalar traces of `C`.
* `isSS_fixEmbed_mul`, `isRegularSS_fixEmbed_mul`, `isRegularSS_lieCentralizer_fixAmb`: under
  these hypotheses, `h'` regular semisimple in `G'_x` gives `g` regular semisimple in `G`, and
  `Y'` regular semisimple in `𝔤'_{h'}` gives `Φ(Y')` regular semisimple in `𝔤_g`.

These are ingredients for the comparison of germs at `μ(y') u` with germs at `y'` in the descent
near `x` (Thesis §6.5 and Prop 12.1.1(i); BP Astérisque 418, §11.2 and Prop 11.2.1).
-/

noncomputable section

open Filter Topology CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-- `[a + c, a' + c'] = [a, a']` when `c` commutes with `a'` and `c'`, and `a` with `c'`. -/
theorem commutator_add_add_of_commute {R : Type*} [Ring R] {a a' c c' : R} (h1 : c * a' = a' * c)
    (h2 : a * c' = c' * a) (h3 : c * c' = c' * c) :
    (a + c) * (a' + c') - (a' + c') * (a + c) = a * a' - a' * a := by
  rw [mul_add, add_mul, add_mul, mul_add, add_mul, add_mul, h1, h2, h3]
  abel

namespace GGPData

section Decomposition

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

/-- **The centralizer of `g = Φ(h') · uu` inside `𝔤_x`** for any unit `uu : d.ambientˣ` commuting
with the image of `Φ`: for `h' ∈ G'_x(F)` and `X ∈ 𝔤` commuting with `diag x` and with `Φ(h') · uu`,
there is `Y' ∈ 𝔤'_{h'}` such that `C = X − Φ(Y')` commutes with the image of `Φ` and with `uu`.

`X = Φ(Y) + C` with `C` commuting with the image of `Φ` (`exists_commute_fixAmb_sub`); since `uu`
commutes with the image of `Φ`, `[X, g] = 0` reads `Φ(h'⁻¹ Y h' − Y) · uu = [uu, C]`. The right
side commutes with the image of `Φ`, hence so does `Φ(h'⁻¹ Y h' − Y)`, which is therefore a scalar
pair (`eq_algebraMap_of_commute_fixAmb`) of scalar trace `0`, i.e. `0`
(`conj_sub_eq_zero_of_eq_algebraMap`). -/
theorem exists_lieCentralizer_fixAmb_mul_unit_sub (h' : ↥(d').G) (uu : d.ambientˣ)
    (huc : ∀ b, Commute (uu : d.ambient) (Φ b)) {X : d.ambient} (hX : X ∈ d.lie)
    (hcx : (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * X =
      X * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient))
    (hcg : (Φ (((h' : (d').ambientˣ) : (d').ambient)) * (uu : d.ambient)) * X =
      X * (Φ (((h' : (d').ambientˣ) : (d').ambient)) * (uu : d.ambient))) :
    ∃ Y ∈ lieCentralizer (d').lie (((h' : (d').ambientˣ) : (d').ambient)),
      (∀ b, Commute (X - Φ Y) (Φ b)) ∧ Commute (X - Φ Y) (uu : d.ambient) := by
  obtain ⟨Y, hY, hYc⟩ := d.exists_commute_fixAmb_sub hx hX hcx
  set C := X - Φ Y with hCdef
  set a : (d').ambient := ((h' : (d').ambientˣ) : (d').ambient) with ha_def
  set ai : (d').ambient := (((h' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient) with hai_def
  have haai : a * ai = 1 := Units.mul_inv _
  have haia : ai * a = 1 := Units.inv_mul _
  have hXdef : X = Φ Y + C := by rw [hCdef]; abel
  -- `Φ(a Y − Y a) · uu = Φ(a) · (C uu − uu C)`
  have e1 : Φ (a * Y - Y * a) * (uu : d.ambient) =
      Φ a * (C * (uu : d.ambient) - (uu : d.ambient) * C) := by
    have h0 : Φ a * (uu : d.ambient) * X - X * (Φ a * (uu : d.ambient)) = 0 := sub_eq_zero.mpr hcg
    rw [hXdef] at h0
    have k1' : (uu : d.ambient) * Φ Y = Φ Y * (uu : d.ambient) := (huc Y).eq
    have k2 : ∀ z, C * (Φ a * z) = Φ a * (C * z) := fun z => by
      rw [← mul_assoc, (hYc a).eq, mul_assoc]
    rw [← sub_eq_zero, ← h0, map_sub, map_mul, map_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k1', k2]
    abel
  -- `w = a⁻¹ Y a − Y`
  set w : (d').ambient := ai * Y * a - Y with hw_def
  have hwe : Φ w * (uu : d.ambient) = (uu : d.ambient) * C - C * (uu : d.ambient) := by
    have : w = -(ai * (a * Y - Y * a)) := by
      rw [hw_def, mul_sub, ← mul_assoc, haia, one_mul, mul_assoc]; abel
    rw [this, map_neg, map_mul, neg_mul, mul_assoc, e1, ← mul_assoc, ← map_mul, haia, map_one,
      one_mul, neg_sub]
  have hwl : w ∈ (d').lie := by
    refine (d').lie.sub_mem ?_ hY
    have := (d').conj_mem_lie h'⁻¹ hY
    simpa [ha_def, hai_def] using this
  have hwc : ∀ b, Commute (Φ w) (Φ b) := fun b => by
    refine (uu.isUnit.mul_left_inj).mp ?_
    change Φ w * Φ b * (uu : d.ambient) = Φ b * Φ w * (uu : d.ambient)
    have kc : Commute ((uu : d.ambient) * C - C * (uu : d.ambient)) (Φ b) :=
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

/-- **The centralizer of `g = Φ(h') · diag u` inside `𝔤_x`**: specialization of
`exists_lieCentralizer_fixAmb_mul_unit_sub` to `uu = diag u` (`u ∈ T_x`). -/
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
        Commute (X - Φ Y) (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) :=
  d.exists_lieCentralizer_fixAmb_mul_unit_sub hx h' ((d.diag u : ↥d.G) : d.ambientˣ)
    (d.commute_fixAmb_of_fixedSub_le hx fun w hw => by
      simpa [fixedSub, sub_eq_zero] using hu.2 w hw)
    hX hcx hcg

/-- **The trace form along `Φ`**: `b(Φ X, Φ Y) = 2^k b'(X, Y)` with `k = dim W - dim W'_x`
(`= dim V - dim V'_x`). Both traces are `2^{dim}` times the scalar trace
(`trace_mulLeft_eq_two_pow_mul_scalarTrace`), which `Φ` preserves (`scalarTrace_map`). -/
theorem bilin_fixAmb (X Y : (d').ambient) :
    d.bilin (Φ X) (Φ Y) = 2 ^ (d.m - d.fixDim x) * (d').bilin X Y := by
  have hle : d.fixDim x ≤ d.m := by
    simpa using Submodule.finrank_le (fixedSub x)
  rw [bilin_apply, bilin_apply, trace_mulLeft_prod, trace_mulLeft_prod, ← map_mul]
  simp only [Prod.fst_mul, Prod.snd_mul, trace_mulLeft_eq_two_pow_mul_scalarTrace,
    Module.finrank_fin_fun, Module.finrank_prod]
  have e1 : (Φ (X * Y)).1 = CliffordAlgebra.map (d.fixIsoW x) (X.1 * Y.1) := rfl
  have e2 : (Φ (X * Y)).2 = CliffordAlgebra.map (d.fixIsoV hx) (X.2 * Y.2) := rfl
  rw [e1, e2, scalarTrace_map, scalarTrace_map]
  have h1 : (2 : F) ^ d.m = 2 ^ (d.m - d.fixDim x) * 2 ^ d.fixDim x := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have h2 : (2 : F) ^ (d.m + (2 * d.r + 1)) =
      2 ^ (d.m - d.fixDim x) * 2 ^ (d.fixDim x + (2 * d.r + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]; ring

/-- **The trace form against the image of `Φ`, on the commutant**: for `C ∈ 𝔤` commuting with the
image of `Φ`, `b(C, Φ Y) = 2^k b'(c, Y)` with `c = (τ(C₁), τ(C₂))` the pair of scalar traces.
The scalar trace factors on the commutant (`scalarTrace_mul_map_of_commute_of_finiteDimensional`,
`C` is even). -/
theorem bilin_fixAmb_of_commute {C : d.ambient} (hC : C ∈ d.lie) (hCb : ∀ b, Commute C (Φ b))
    (Y : (d').ambient) :
    d.bilin C (Φ Y) = 2 ^ (d.m - d.fixDim x) * (d').bilin
      (algebraMap F _ (scalarTrace d.QW C.1), algebraMap F _ (scalarTrace d.QV C.2)) Y := by
  have hle : d.fixDim x ≤ d.m := by
    simpa using Submodule.finrank_le (fixedSub x)
  have hW : ∀ w, Commute C.1 (ι d.QW (d.fixIsoW x w)) := fun w => by
    have h := congrArg Prod.fst (hCb (ι _ w, 0)).eq
    simp only [Prod.fst_mul] at h
    change C.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ w) =
      CliffordAlgebra.map (d.fixIsoW x) (ι _ w) * C.1 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    exact h
  have hV : ∀ v, Commute C.2 (ι d.QV (d.fixIsoV hx v)) := fun v => by
    have h := congrArg Prod.snd (hCb (0, ι _ v)).eq
    simp only [Prod.snd_mul] at h
    change C.2 * CliffordAlgebra.map (d.fixIsoV hx) (ι _ v) =
      CliffordAlgebra.map (d.fixIsoV hx) (ι _ v) * C.2 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    exact h
  have hW0 : C.1 ∈ evenOdd d.QW 0 := by rw [← even_toSubmodule]; exact hC.1.1
  have hV0 : C.2 ∈ evenOdd d.QV 0 := by rw [← even_toSubmodule]; exact hC.2.1
  rw [bilin_apply, bilin_apply, trace_mulLeft_prod, trace_mulLeft_prod]
  simp only [Prod.fst_mul, Prod.snd_mul, trace_mulLeft_eq_two_pow_mul_scalarTrace,
    Module.finrank_fin_fun, Module.finrank_prod]
  have e1 : (Φ Y).1 = CliffordAlgebra.map (d.fixIsoW x) Y.1 := rfl
  have e2 : (Φ Y).2 = CliffordAlgebra.map (d.fixIsoV hx) Y.2 := rfl
  rw [e1, e2, scalarTrace_mul_map_of_commute_of_finiteDimensional _ hW0 hW,
    scalarTrace_mul_map_of_commute_of_finiteDimensional _ hV0 hV, ← Algebra.smul_def,
    ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : (2 : F) ^ d.m = 2 ^ (d.m - d.fixDim x) * 2 ^ d.fixDim x := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have h2 : (2 : F) ^ (d.m + (2 * d.r + 1)) =
      2 ^ (d.m - d.fixDim x) * 2 ^ (d.fixDim x + (2 * d.r + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]; ring

end Decomposition

section Centralizer

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **Lie centralizers follow group centralizers.** If every `g ∈ G(F)` commuting with `y`
commutes with `z`, then every `X ∈ 𝔤_y` commutes with `z`: for `t ≠ 0` small, `e^{tX} ∈ G(F)`
commutes with `y`, hence with `z`, and near `0` the centralizer of `e^{tX}` is that of `tX`. -/
theorem commute_of_mem_lieCentralizer_of_grpCentralizer_le {y z : ↥d.G}
    (hcent : ∀ g : ↥d.G, g * y = y * g → g * z = z * g) {X : d.ambient}
    (hX : X ∈ lieCentralizer d.lie (((y : ↥d.G) : d.ambientˣ) : d.ambient)) :
    (((z : ↥d.G) : d.ambientˣ) : d.ambient) * X = X * (((z : ↥d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨hXl, hXc⟩ := mem_lieCentralizer.mp hX
  obtain ⟨U, hU, hc⟩ := exists_nhds_commute_of_commute_expA F (A := d.ambient)
  have ht : Tendsto (fun t : F => t • X) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : F => t • X) (𝓝 0) (𝓝 ((0 : F) • X)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hG, hUt⟩, ht0⟩ :=
    ((ht.eventually ((eventually_expA_mem_G d).and hU)).and self_mem_nhdsWithin).exists
  obtain ⟨g, hg⟩ := hG (d.lie.smul_mem t hXl)
  have hgy : g * y = y * g := by
    refine Subtype.ext (Units.ext ?_)
    change ((g : d.ambientˣ) : d.ambient) * ((y : d.ambientˣ) : d.ambient) =
      ((y : d.ambientˣ) : d.ambient) * ((g : d.ambientˣ) : d.ambient)
    have hc' : Commute (((y : ↥d.G) : d.ambientˣ) : d.ambient) (t • X) :=
      Commute.smul_right (show Commute _ X from hXc) t
    rw [hg]
    exact (commute_expA_of_commute (F := F) hc').eq.symm
  have hgz := congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) (hcent g hgy)
  change ((g : d.ambientˣ) : d.ambient) * ((z : d.ambientˣ) : d.ambient) =
    ((z : d.ambientˣ) : d.ambient) * ((g : d.ambientˣ) : d.ambient) at hgz
  rw [hg] at hgz
  have h1 : Commute (((z : ↥d.G) : d.ambientˣ) : d.ambient) (t • X) := hc _ hUt _ hgz.symm
  have h2 := h1.smul_right t⁻¹
  rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h2

end Centralizer

section VPart

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

set_option quotPrecheck false in
/-- The algebra map `C(W'_x) × C(V'_x) → C(W) × C(V)` induced by `W'_x ↪ W`, `V'_x ↪ V`. -/
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- **The `V`-part of an element commuting with `Φ` and with `diag u`**: if `D ∈ 𝔤` commutes
with the image of `Φ` and with `diag u`, `W'_u = W'_x`, then `D_V = C(W ↪ V)(Y) + r` with
`r ∈ F` and `Y ∈ gspin(W)` commuting with `u` and with `ι(W'_u)`.  `ad_V D_V` kills
`V'_x = W'_x ⊕ Z`, so (being skew) preserves `W`; `exists_commute_map_sub_of_adV_mem_range` and
`eq_algebraMap_of_commute_ι`. -/
theorem exists_snd_eq_map_inl_add {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    {D : d.ambient} (hD : D ∈ d.lie) (hDb : ∀ b, Commute D (Φ b))
    (hDu : Commute D (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :
    ∃ Y ∈ lieCentralizer (gspin d.QW) ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW),
      (∀ v ∈ fixedSub u, ⁅Y, ι d.QW v⁆ = 0) ∧ ∃ r : F,
        D.2 = CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Y + algebraMap F _ r := by
  set j := QuadraticMap.Isometry.inl d.QW d.QZ with hj
  have hDι : ∀ v' : (d.restrictFix x hx).V,
      D.2 * ι d.QV (d.fixIsoV hx v') = ι d.QV (d.fixIsoV hx v') * D.2 := by
    intro v'
    have h := congrArg Prod.snd (hDb (0, ι _ v')).eq
    simp only [Prod.snd_mul] at h
    change D.2 * CliffordAlgebra.map (d.fixIsoV hx) (ι _ v') =
      CliffordAlgebra.map (d.fixIsoV hx) (ι _ v') * D.2 at h
    rwa [CliffordAlgebra.map_apply_ι] at h
  have hZι : ∀ z : d.Z, D.2 * ι d.QV (0, z) = ι d.QV (0, z) * D.2 := fun z => by
    have h := hDι (0, z)
    simpa using h
  have hZ : ∀ z : d.Z, adV d.QV D.2 (0, z) = 0 := fun z => by
    apply ι_injective d.QV
    rw [ι_adV hD.2, hZι z, sub_self, map_zero]
  have hAR : ∀ v ∈ LinearMap.range j.toLinearMap,
      adV d.QV D.2 v ∈ LinearMap.range j.toLinearMap := by
    rintro _ ⟨w, rfl⟩
    have h2 : (adV d.QV D.2 (j w)).2 = 0 := by
      refine (isNondeg_splitOddForm d.r d.ν.ne_zero).1 _ fun z => ?_
      have e := bform_adV hD.2 (j w) (0, z)
      rw [hZ z, map_zero, neg_zero] at e
      simpa [bform, QuadraticMap.associated_prod, hj] using e
    exact ⟨(adV d.QV D.2 (j w)).1, Prod.ext rfl h2.symm⟩
  obtain ⟨Y, hY, hYc⟩ := exists_commute_map_sub_of_adV_mem_range j d.nondeg hD.2 hAR
  have hmY : CliffordAlgebra.map j Y ∈ gspin d.QV := map_mem_gspin_of_isNondeg j d.nondeg hY
  have hSg : D.2 - CliffordAlgebra.map j Y ∈ gspin d.QV := (gspin d.QV).sub_mem hD.2 hmY
  have hS0 : D.2 - CliffordAlgebra.map j Y ∈ evenOdd d.QV 0 := by
    rw [← even_toSubmodule]; exact hSg.1
  have hSι : ∀ v, ι d.QV v * (D.2 - CliffordAlgebra.map j Y) =
      (D.2 - CliffordAlgebra.map j Y) * ι d.QV v := by
    intro v
    have hv : v = j v.1 + (0, v.2) := Prod.ext (by simp [hj]) (by simp [hj])
    rw [hv, map_add, add_mul, mul_add]
    congr 1
    · have h := (hYc (ι d.QW v.1)).eq
      rw [CliffordAlgebra.map_apply_ι] at h
      exact h.symm
    · have h2 := map_even_commute_ι j (x := Y) (by rw [← even_toSubmodule]; exact hY.1)
        (u := ((0 : Fin d.m → F), v.2)) (fun w => by simp [hj])
      rw [mul_sub, sub_mul, hZι v.2, h2]
  obtain ⟨r, hr⟩ := eq_algebraMap_of_commute_ι d.nondeg_QV hS0 hSι
  have hD2 : D.2 = CliffordAlgebra.map j Y + algebraMap F _ r := by
    rw [← hr, add_sub_cancel]
  have hinj := map_injective_of_injective j (injective_of_isNondeg j d.nondeg)
  have hcomm : ∀ Z : CliffordAlgebra d.QV, D.2 * Z = Z * D.2 →
      CliffordAlgebra.map j Y * Z = Z * CliffordAlgebra.map j Y := fun Z h => by
    rw [hD2, add_mul, mul_add, Algebra.commutes] at h
    exact add_right_cancel h
  refine ⟨Y, mem_lieCentralizer.mpr ⟨hY, ?_⟩, fun v hv => ?_, r, hD2⟩
  · have hu2 : D.2 * ((d.incl u : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
        ((d.incl u : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * D.2 :=
      congr($(hDu.eq).2)
    apply hinj
    rw [map_mul, map_mul]
    exact (hcomm _ hu2).symm
  · rw [Ring.lie_def, sub_eq_zero]
    apply hinj
    rw [map_mul, map_mul, CliffordAlgebra.map_apply_ι]
    obtain ⟨w, rfl⟩ := d.fixIsoW_surj x (hfu ▸ hv)
    exact hcomm _ (hDι (w, 0))

end VPart

section Abelian

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

set_option quotPrecheck false in
/-- The algebra map `C(W'_x) × C(V'_x) → C(W) × C(V)` induced by `W'_x ↪ W`, `V'_x ↪ V`. -/
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- **The complement `𝔠` is abelian** at a `Γ`-element `u ∈ T_x` with `W'_u = W'_x`: two
elements of `𝔤` commuting with the image of `Φ` and with `diag u` commute.  On `W` both lie in
the centralizer of `u` and kill `W'_u`, where `movedPartAbelian_of_isGammaElt` applies; on `V`
they are `C(W ↪ V)(Y) + r` with `Y` of the same kind (`exists_snd_eq_map_inl_add`). -/
theorem commute_of_commute_fixAmb {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huΓ : d.IsGammaElt u) {C C' : d.ambient} (hC : C ∈ d.lie) (hC' : C' ∈ d.lie)
    (hCb : ∀ b, Commute C (Φ b)) (hC'b : ∀ b, Commute C' (Φ b))
    (hCu : Commute C (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
    (hC'u : Commute C' (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :
    Commute C C' := by
  have hMP := movedPartAbelian_of_isGammaElt d u huΓ
  have hW : ∀ D : d.ambient, D ∈ d.lie → (∀ b, Commute D (Φ b)) →
      Commute D (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) →
      D.1 ∈ lieCentralizer (gspin d.QW) ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) ∧
        ∀ v ∈ fixedSub u, ⁅D.1, ι d.QW v⁆ = 0 := by
    intro D hD hDb hDu
    refine ⟨mem_lieCentralizer.mpr ⟨hD.1, (congr($(hDu.eq).1) :
      D.1 * ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * D.1).symm⟩, fun v hv => ?_⟩
    obtain ⟨w, rfl⟩ := d.fixIsoW_surj x (hfu ▸ hv)
    have h := congrArg Prod.fst (hDb (ι _ w, 0)).eq
    simp only [Prod.fst_mul] at h
    change D.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ w) =
      CliffordAlgebra.map (d.fixIsoW x) (ι _ w) * D.1 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    rw [Ring.lie_def, h, sub_self]
  obtain ⟨h1, h1'⟩ := hW C hC hCb hCu
  obtain ⟨h2, h2'⟩ := hW C' hC' hC'b hC'u
  have e1 := hMP _ h1 _ h2 h1' h2'
  rw [Ring.lie_def, sub_eq_zero] at e1
  obtain ⟨Y, hY, hYf, r, hr⟩ := d.exists_snd_eq_map_inl_add hx hfu hC hCb hCu
  obtain ⟨Y', hY', hYf', r', hr'⟩ := d.exists_snd_eq_map_inl_add hx hfu hC' hC'b hC'u
  have e2 := hMP _ hY _ hY' hYf hYf'
  rw [Ring.lie_def, sub_eq_zero] at e2
  refine Prod.ext e1 ?_
  change C.2 * C'.2 = C'.2 * C.2
  rw [hr, hr']
  have e2' := congrArg (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)) e2
  rw [map_mul, map_mul] at e2'
  exact (Commute.add_left ((show Commute _ _ from e2').add_right
    (Algebra.commute_algebraMap_right r' _)) (Algebra.commute_algebraMap_left r _)).eq

/-- **`𝔤_g = Φ(𝔤'_{h'}) + 𝔠_g`** at `g = fixEmbed(h') · diag u`, `u ∈ T_x`, when `G_g ⊆ G_x`:
an element `X ∈ 𝔤_g` lies in `𝔤_x` (`commute_of_mem_lieCentralizer_of_grpCentralizer_le`), hence
is `Φ(Y') + C` with `Y' ∈ 𝔤'_{h'}`, `C ∈ 𝔤` commuting with the image of `Φ` and with `diag u`
(`exists_lieCentralizer_fixAmb_mul_sub`). -/
theorem exists_mem_lieCentralizer_fixAmb_sub (h' : ↥(d.restrictFix x hx).G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {X : d.ambient} (hX : X ∈ lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :
    ∃ Y ∈ lieCentralizer (d.restrictFix x hx).lie
        (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
          (d.restrictFix x hx).ambient),
      X - Φ Y ∈ d.lie ∧ (∀ b, Commute (X - Φ Y) (Φ b)) ∧
        Commute (X - Φ Y) (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have hXx := commute_of_mem_lieCentralizer_of_grpCentralizer_le d hcent hX
  obtain ⟨hXl, hXc⟩ := mem_lieCentralizer.mp hX
  rw [Subgroup.coe_mul, Units.val_mul] at hXc
  obtain ⟨Y, hY, hYb, hYu⟩ := d.exists_lieCentralizer_fixAmb_mul_sub hx h' hu hXl hXx hXc
  have hΦY : Φ Y ∈ d.lie :=
    ⟨map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg (mem_lieCentralizer.mp hY).1.1,
      map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg_QV (mem_lieCentralizer.mp hY).1.2⟩
  exact ⟨Y, hY, d.lie.sub_mem hXl hΦY, hYb, hYu⟩

/-- `fixEmbed(h') · diag u = Φ(h') · diag u` is semisimple for semisimple `h'` and semisimple `u`
fixing `W'_x` pointwise: a product of commuting semisimple elements. -/
theorem isSS_fixEmbed_mul_of_isSS (h' : ↥(d.restrictFix x hx).G) {u : ↥(GSpin d.QW)}
    (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hss' : IsSS F (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
      (d.restrictFix x hx).ambient)) :
    IsSS F (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
  set uu := (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) with huu
  set a := (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
    (d.restrictFix x hx).ambient) with ha
  have hcoe : (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) = Φ a * uu := by
    rw [Subgroup.coe_mul, Units.val_mul]; rfl
  have hcu : Commute (Φ a) uu := (d.commute_fixAmb_of_fixedSub_le hx hfu.ge a).symm
  rw [hcoe]
  exact isSS_mul_of_commute hcu (isSS_algHom Φ hss') (isSS_diag_of_isSS d huss)

/-- `isSS_fixEmbed_mul_of_isSS` for `u ∈ Γ(G,H)`. -/
theorem isSS_fixEmbed_mul (h' : ↥(d.restrictFix x hx).G) {u : ↥(GSpin d.QW)}
    (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hss' : IsSS F (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
      (d.restrictFix x hx).ambient)) :
    IsSS F (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) :=
  d.isSS_fixEmbed_mul_of_isSS hx h' hfu huΓ.1 hss'

-- Since Lean v4.38.0-rc2 this proof exceeds the default 200000 heartbeats (as
-- `exists_commutator_eq_fixAmb` below, the instances on `d.ambient` and its product form).
set_option maxHeartbeats 300000 in
/-- **Regularity transfers from `G'_x` to `G` at `fixEmbed(h') · diag u`**: for `u ∈ Γ(G,H) ∩ T_x`
with `W'_u = W'_x`, if `G_g ⊆ G_x` at `g = fixEmbed(h') · diag u` and `h'` is regular semisimple
in `G'_x`, then `g` is regular semisimple in `G`.  `g = Φ(h') · diag u` is a product of commuting
semisimple elements; `𝔤_g ⊆ 𝔤_x` (`commute_of_mem_lieCentralizer_of_grpCentralizer_le`), so an
element of `𝔤_g` is `Φ(Y') + C` with `Y' ∈ 𝔤'_{h'}` (`exists_lieCentralizer_fixAmb_mul_sub`), the
`Φ(Y')` commute since `𝔤'_{h'}` is abelian, and the `C` commute by `commute_of_commute_fixAmb`. -/
theorem isRegularSS_fixEmbed_mul (h' : ↥(d.restrictFix x hx).G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hreg : IsRegularSS (d.restrictFix x hx).lie
      (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
        (d.restrictFix x hx).ambient)) :
    IsRegularSS d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨hss', hab'⟩ := hreg
  refine ⟨?_, ?_⟩
  · exact d.isSS_fixEmbed_mul hx h' hfu huΓ hss'
  rw [isLieAbelian_iff_forall_commute] at hab' ⊢
  intro X hX X' hX'
  obtain ⟨Y, hY, hCl, hCb, hCu⟩ := d.exists_mem_lieCentralizer_fixAmb_sub hx h' hu hcent hX
  obtain ⟨Y', hY', hCl', hCb', hCu'⟩ := d.exists_mem_lieCentralizer_fixAmb_sub hx h' hu hcent hX'
  have hYY : Commute (Φ Y) (Φ Y') := (show Commute Y Y' from hab' Y hY Y' hY').map Φ
  have hCC := d.commute_of_commute_fixAmb hx hfu huΓ hCl hCl' hCb hCb' hCu hCu'
  have key : Commute (Φ Y + (X - Φ Y)) (Φ Y' + (X' - Φ Y')) :=
    ((hYY.add_right (hCb' Y).symm)).add_left ((hCb Y').add_right hCC)
  rw [add_sub_cancel, add_sub_cancel] at key
  exact key.eq

/-- **Lie regularity transfers from `𝔤'_{h'}` to `𝔤_g`** at `g = fixEmbed(h') · diag u`, under the
hypotheses of `isRegularSS_fixEmbed_mul`: if `Y'` is regular semisimple in `𝔤'_{h'}`, then
`Φ(Y')` is regular semisimple in `𝔤_g`.  An element of the centralizer of `Φ(Y')` in `𝔤_g` is
`Φ(Z') + C` (`exists_mem_lieCentralizer_fixAmb_sub`) with `Z'` commuting with `Y'` (`C` commutes
with `Φ(Y')`, and `Φ` is injective); the `Φ(Z')` commute as `Y'` is regular, the `C` commute by
`commute_of_commute_fixAmb`. -/
theorem isRegularSS_lieCentralizer_fixAmb (h' : ↥(d.restrictFix x hx).G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {Y' : (d.restrictFix x hx).ambient}
    (hreg : IsRegularSS (lieCentralizer (d.restrictFix x hx).lie
      (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
        (d.restrictFix x hx).ambient)) Y') :
    IsRegularSS (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Φ Y') := by
  obtain ⟨hss', hab'⟩ := hreg
  refine ⟨isSS_algHom Φ hss', ?_⟩
  rw [isLieAbelian_iff_forall_commute] at hab' ⊢
  have hdec : ∀ X ∈ lieCentralizer (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Φ Y'),
      ∃ Z ∈ lieCentralizer (lieCentralizer (d.restrictFix x hx).lie
        (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
          (d.restrictFix x hx).ambient)) Y',
        X - Φ Z ∈ d.lie ∧ (∀ b, Commute (X - Φ Z) (Φ b)) ∧
          Commute (X - Φ Z) (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro X hX
    obtain ⟨hXg, hXY⟩ := mem_lieCentralizer.mp hX
    obtain ⟨Z, hZ, hCl, hCb, hCu⟩ := d.exists_mem_lieCentralizer_fixAmb_sub hx h' hu hcent hXg
    refine ⟨Z, mem_lieCentralizer.mpr ⟨hZ, d.fixAmb_injective hx ?_⟩, hCl, hCb, hCu⟩
    have hC := (hCb Y').eq
    rw [map_mul, map_mul]
    have e : Φ Y' * (Φ Z + (X - Φ Z)) = (Φ Z + (X - Φ Z)) * Φ Y' := by
      rw [add_sub_cancel]; exact hXY
    rw [mul_add, add_mul, ← hC] at e
    exact add_right_cancel e
  intro X hX X' hX'
  obtain ⟨Z, hZ, hCl, hCb, hCu⟩ := hdec X hX
  obtain ⟨Z', hZ', hCl', hCb', hCu'⟩ := hdec X' hX'
  have hZZ : Commute (Φ Z) (Φ Z') := (show Commute Z Z' from hab' Z hZ Z' hZ').map Φ
  have hCC := d.commute_of_commute_fixAmb hx hfu huΓ hCl hCl' hCb hCb' hCu hCu'
  have key : Commute (Φ Z + (X - Φ Z)) (Φ Z' + (X' - Φ Z')) :=
    ((hZZ.add_right (hCb' Z).symm)).add_left ((hCb Z').add_right hCC)
  rw [add_sub_cancel, add_sub_cancel] at key
  exact key.eq

/-- **`Φ(𝔤'_{h'}) ⊆ 𝔤_g`** at `g = fixEmbed(h') · diag u` with `W'_u = W'_x`: `Φ` maps `𝔤'` into
`𝔤`, `fixEmbed(h') = Φ(h')`, and `diag u` commutes with the image of `Φ`. -/
theorem map_mem_lieCentralizer_fixEmbed_mul (h' : ↥(d.restrictFix x hx).G) {u : ↥(GSpin d.QW)}
    (hfu : fixedSub u = fixedSub x) {Y : (d.restrictFix x hx).ambient}
    (hY : Y ∈ lieCentralizer (d.restrictFix x hx).lie
      (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
        (d.restrictFix x hx).ambient)) :
    Φ Y ∈ lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨⟨h1, h2⟩, hc⟩ := mem_lieCentralizer.mp hY
  refine mem_lieCentralizer.mpr ⟨⟨map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg h1,
    map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg_QV h2⟩, ?_⟩
  have hcoe : (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
        (d.restrictFix x hx).ambient) * (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [Subgroup.coe_mul, Units.val_mul]; rfl
  have hu : Commute (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) (Φ Y) :=
    d.commute_fixAmb_of_fixedSub_le hx hfu.ge Y
  have hh : Commute (Φ (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
      (d.restrictFix x hx).ambient)) (Φ Y) := by
    change Commute _ _ at hc
    exact hc.map Φ
  rw [hcoe]
  exact (hh.mul_left hu).eq

set_option maxHeartbeats 300000 in
-- the defeq checks between the instances on `d.ambient` and its product form are slow
/-- **`[𝔤_g, 𝔤_g] ⊆ Φ(𝔤'_{h'})`** at `g = fixEmbed(h') · diag u`, under the hypotheses of
`isRegularSS_fixEmbed_mul`: writing `X = Φ(Y) + C`, `X' = Φ(Y') + C'`
(`exists_mem_lieCentralizer_fixAmb_sub`), the `C` commute with the image of `Φ` and with each other
(`commute_of_commute_fixAmb`), so `[X, X'] = Φ([Y, Y'])`. -/
theorem exists_commutator_eq_fixAmb (h' : ↥(d.restrictFix x hx).G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {X X' : d.ambient}
    (hX : X ∈ lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
    (hX' : X' ∈ lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :
    ∃ Y ∈ lieCentralizer (d.restrictFix x hx).lie
        (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
          (d.restrictFix x hx).ambient),
      X * X' - X' * X = Φ Y := by
  obtain ⟨Y, hY, hCl, hCb, hCu⟩ := d.exists_mem_lieCentralizer_fixAmb_sub hx h' hu hcent hX
  obtain ⟨Y', hY', hCl', hCb', hCu'⟩ := d.exists_mem_lieCentralizer_fixAmb_sub hx h' hu hcent hX'
  have hCC := d.commute_of_commute_fixAmb hx hfu huΓ hCl hCl' hCb hCb' hCu hCu'
  refine ⟨Y * Y' - Y' * Y, ?_, ?_⟩
  · have hm := (lieCentralizer (d.restrictFix x hx).lie
      (((h' : ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
        (d.restrictFix x hx).ambient)).lie_mem hY hY'
    rwa [Ring.lie_def] at hm
  have e1 : (X - Φ Y) * Φ Y' = Φ Y' * (X - Φ Y) := (hCb Y').eq
  have e2 : Φ Y * (X' - Φ Y') = (X' - Φ Y') * Φ Y := (hCb' Y).eq.symm
  have e3 : (X - Φ Y) * (X' - Φ Y') = (X' - Φ Y') * (X - Φ Y) := hCC.eq
  have key := commutator_add_add_of_commute e1 e2 e3
  rw [add_sub_cancel (Φ Y) X, add_sub_cancel (Φ Y') X'] at key
  rw [key, map_sub, map_mul, map_mul]

end Abelian

end GGPData

section Semisimple

variable {F : Type} [NontriviallyNormedField F]

/-- A semisimple image under an injective algebra homomorphism comes from a semisimple element:
the converse of `isSS_algHom` for injective `φ`. -/
theorem isSS_of_isSS_algHom {A B : Type*} [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [FiniteDimensional F B] (φ : A →ₐ[F] B) (hφ : Function.Injective φ) {a : A}
    (ha : IsSS F (φ a)) : IsSS F a := by
  set p := minpoly F (LinearMap.mulLeft F (φ a))
  have hsq : Squarefree p := Module.End.IsSemisimple.minpoly_squarefree ha
  have h0 : Polynomial.aeval (Algebra.lmul F B (φ a)) p = 0 := minpoly.aeval F _
  rw [Polynomial.aeval_algHom_apply] at h0
  have h1 : Polynomial.aeval (φ a) p = 0 :=
    Algebra.lmul_injective (R := F) (h0.trans (map_zero _).symm)
  have h2 : Polynomial.aeval a p = 0 :=
    hφ (by rw [← Polynomial.aeval_algHom_apply, h1, map_zero])
  have h3 : Polynomial.aeval (Algebra.lmul F A a) p = 0 := by
    rw [Polynomial.aeval_algHom_apply, h2, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq h3

/-- `Φ Y` is regular semisimple in `Φ(𝔫)` if and only if `Y` is in `𝔫`. -/
theorem isRegularSS_map_iff {A A' : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A] [Ring A']
    [Algebra F A'] [FiniteDimensional F A'] (Φ : A →ₐ[F] A') (hΦ : Function.Injective Φ)
    (𝔫 : LieSubalgebra F A) (Y : A) : IsRegularSS (𝔫.map Φ.toLieHom) (Φ Y) ↔ IsRegularSS 𝔫 Y := by
  have hc : ∀ Z, Φ Z ∈ lieCentralizer (𝔫.map Φ.toLieHom) (Φ Y) ↔ Z ∈ lieCentralizer 𝔫 Y :=
    fun Z => by
    rw [mem_lieCentralizer, mem_lieCentralizer]
    refine ⟨fun ⟨hZ, hZc⟩ => ⟨?_, hΦ (by rw [map_mul, map_mul]; exact hZc)⟩,
      fun ⟨hZ, hZc⟩ => ⟨(LieSubalgebra.mem_map _ _ _).mpr ⟨Z, hZ, rfl⟩,
        by rw [← map_mul, ← map_mul, hZc]⟩⟩
    obtain ⟨Z', hZ', e⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
    rw [← hΦ e]; exact hZ'
  have hex : ∀ {W}, W ∈ lieCentralizer (𝔫.map Φ.toLieHom) (Φ Y) → ∃ Z, Φ Z = W := fun hW => by
    obtain ⟨Z, -, e⟩ := (LieSubalgebra.mem_map _ _ _).mp (mem_lieCentralizer.mp hW).1
    exact ⟨Z, e⟩
  unfold IsRegularSS
  rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
  refine and_congr ⟨fun h => isSS_of_isSS_algHom Φ hΦ h, fun h => isSS_algHom Φ h⟩
    ⟨fun h Z₁ hZ₁ Z₂ hZ₂ => ?_, fun h W₁ hW₁ W₂ hW₂ => ?_⟩
  · exact hΦ (by rw [map_mul, map_mul]; exact h _ ((hc Z₁).mpr hZ₁) _ ((hc Z₂).mpr hZ₂))
  · obtain ⟨Z₁, rfl⟩ := hex hW₁
    obtain ⟨Z₂, rfl⟩ := hex hW₂
    rw [← map_mul, ← map_mul, h Z₁ ((hc Z₁).mp hW₁) Z₂ ((hc Z₂).mp hW₂)]

end Semisimple

end GSpinGGP
