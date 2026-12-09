/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneMeasH0
import GSpinGGP.TraceFormula.SOLieTensor

/-!
# The data of Waldspurger 2010 §7.2 matched with the measures of `J^Lie`

For a Luo datum `L` (`V = W ⊕ D ⊕ Z`), Luo's group `H̄ = SO(W) ⋉ N ⊆ SO(W) × SO(V)` projects
isomorphically onto Waldspurger's `U(F)H(F) = U(F)SO(W)(F) ⊆ SO(V)(F)` (Waldspurger 2010 §7.2),
and `𝔥 = so(W) ⊕ 𝔫` onto `so(W) ⊕ 𝔲`.  This file shows that the measures of `J^Lie`
(`distribJLie`: a Haar measure on `H̄(F)` and the measure on `𝔥(F)` deduced from it through
`exp`, `IsExpCompatH`) are those of Waldspurger 2010 §1.2, §7.2 (`W1Input`: `d(uh) = du dh`, and
`dY`, `dN` deduced through `exp` from `dh`, `du`), with constant `1`.

* `uhW`: the `SO(W)`-component `g` of `x = n (g ⊕ 1) ∈ U(F)SO(W)(F)` (its compression to `W`).
* `hbarUHEquiv`: `H̄(F) ≅ U(F)SO(W)(F)`, `(g, x) ↦ x`.
* `uhLieSub`: the endomorphisms of `V` preserving the full flag
  `Z_1 ⊂ ⋯ ⊂ Z_r ⊂ Z_r^⊥ ⊂ ⋯` and acting on its graded pieces by `Y ⊕ c` (`Y ∈ End W` on
  `Z_r^⊥ / Z_r ⊇ W`, the scalar `c` elsewhere); a subalgebra containing `U(F)SO(W)(F)`.
* `exists_UHbar_eq_expA`: **every point of `U(F)SO(W)(F)` near `1` is `e^{Y ⊕ 0 + N}`** with
  `Y ∈ so(W)`, `N ∈ 𝔲` small (`exp` detects the subalgebra `uhLieSub` and skewness near `0`).
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## `H̄(F) ≅ U(F)SO(W)(F)` -/

section UHbar

/-- For `x = n (g ⊕ 1)` with `n ∈ U(F)`, `g ∈ SO(W)(F)`: `x⁻¹ = n' (g⁻¹ ⊕ 1)` with `n' ∈ U(F)`. -/
theorem exists_inv_eq_mul_extU {x n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ} (hg : g ∈ L.SOW)
    (hx : x = n * L.extU g) : ∃ n' ∈ L.UV, x⁻¹ = n' * L.extU g⁻¹ := by
  refine ⟨L.extU g⁻¹ * n⁻¹ * (L.extU g⁻¹)⁻¹, ?_, ?_⟩
  · rw [L.UV_eq_NsetSub] at hn ⊢
    exact L.extU_conj_mem_Nset ((SOu L.QW).inv_mem hg) (L.NsetSub.inv_mem hn)
  · rw [hx, map_inv]; group

/-- For `x = n (g ⊕ 1)` with `n ∈ U(F)`, the compression of `x` to `W` is `g`. -/
theorem comprLie_eq_of_eq_mul_extU {x n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ}
    (hx : x = n * L.extU g) : L.comprLie (L.asV (x : L.EndV)) = L.asW (g : L.EndW) := by
  rw [hx]
  exact L.comprLie_mul_extGrp hn _

/-- **The `SO(W)`-component of `x ∈ U(F)SO(W)(F)`**: for `x = n (g ⊕ 1)` (`n ∈ U(F)`), the unit
`g`, computed as the compression of `x` to `W` (`uhW_eq`). -/
def uhW (x : ↥L.UHbar) : L.EndWˣ where
  val := L.comprLie (L.asV (((x : ↥L.SOV) : L.EndVˣ) : L.EndV))
  inv := L.comprLie (L.asV ((((x : ↥L.SOV) : L.EndVˣ)⁻¹ : L.EndVˣ) : L.EndV))
  val_inv := by
    obtain ⟨n, hn, g, hg, hx⟩ := L.mem_UHV_iff.1 (Subgroup.mem_subgroupOf.1 x.2)
    obtain ⟨n', hn', hx'⟩ := L.exists_inv_eq_mul_extU hn hg hx
    rw [L.comprLie_eq_of_eq_mul_extU hn hx, L.comprLie_eq_of_eq_mul_extU hn' hx']
    exact g.mul_inv
  inv_val := by
    obtain ⟨n, hn, g, hg, hx⟩ := L.mem_UHV_iff.1 (Subgroup.mem_subgroupOf.1 x.2)
    obtain ⟨n', hn', hx'⟩ := L.exists_inv_eq_mul_extU hn hg hx
    rw [L.comprLie_eq_of_eq_mul_extU hn hx, L.comprLie_eq_of_eq_mul_extU hn' hx']
    exact g.inv_mul

theorem uhW_eq {x : ↥L.UHbar} {n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ}
    (hx : ((x : ↥L.SOV) : L.EndVˣ) = n * L.extU g) : L.uhW x = g :=
  Units.ext (L.comprLie_eq_of_eq_mul_extU hn hx)

theorem uhW_mem (x : ↥L.UHbar) : L.uhW x ∈ L.SOW := by
  obtain ⟨n, hn, g, hg, hx⟩ := L.mem_UHV_iff.1 (Subgroup.mem_subgroupOf.1 x.2)
  rw [L.uhW_eq hn hx]
  exact hg

theorem continuous_uhW : Continuous L.uhW := by
  have hc : Continuous fun X : L.EndV => (L.comprLie (L.asV X) : L.EndW) :=
    IsModuleTopology.continuous_of_linearMap (L.comprLie : L.EndV →ₗ[F] L.EndW)
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact hc.comp (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  · exact hc.comp
      (Units.continuous_coe_inv.comp (continuous_subtypeVal.comp continuous_subtypeVal))

/-- Two units of `End W × End V` with the same components are equal. -/
theorem units_ext_of_unitFst_of_unitSnd {u v : L.Ambˣ} (h1 : L.unitFst u = L.unitFst v)
    (h2 : L.unitSnd u = L.unitSnd v) : u = v :=
  Units.ext (Prod.ext (congrArg Units.val h1) (congrArg Units.val h2))

/-- For `g ∈ SO(W)` and `n ∈ N`: `(g ⊕ 1) n = n' (g ⊕ 1)` with `n' ∈ U`. -/
theorem extU_mul_mem_UHV {g : L.EndWˣ} (hg : g ∈ L.SOW) {n : L.EndVˣ} (hn : n ∈ L.Nset) :
    L.extU g * n ∈ L.UHV := by
  refine L.mem_UHV_iff.2 ⟨L.extU g * n * (L.extU g)⁻¹, ?_, g, hg, by group⟩
  rw [L.UV_eq_NsetSub]
  exact L.extU_conj_mem_Nset hg hn

/-- The second component of an element of `H̄` lies in `U H`: `(g ⊕ 1) n = n' (g ⊕ 1)`. -/
theorem unitSnd_mem_UHV {u : L.Ambˣ} (hu : u ∈ L.HbarU) : L.unitSnd u ∈ L.UHV := by
  obtain ⟨g, hg, n, hn, rfl⟩ := L.mem_HbarU_iff.1 hu
  rw [map_mul, unitSnd_diagU, unitSnd_inrU]
  exact L.extU_mul_mem_UHV (g := g) hg (n := n) hn

/-- `(g, x) ↦ x`, `H̄(F) → U(F)SO(W)(F)`. -/
def hbarToUH (h : ↥L.Hbar) : ↥L.UHbar :=
  ⟨⟨L.unitSnd ((h : ↥L.Gbar) : L.Ambˣ), (Subgroup.mem_inf.1 (h : ↥L.Gbar).2).2⟩,
    Subgroup.mem_subgroupOf.2 (L.unitSnd_mem_UHV (Subgroup.mem_subgroupOf.1 h.2))⟩

/-- For `g ∈ SO(W)` and `n ∈ N`: `(g ⊕ 1)⁻¹ n (g ⊕ 1) ∈ N`. -/
theorem extU_inv_conj_mem_Nset {g : L.EndWˣ} (hg : g ∈ L.SOW) {n : L.EndVˣ} (hn : n ∈ L.Nset) :
    (L.extU g)⁻¹ * n * L.extU g ∈ L.Nset := by
  have h := L.extU_conj_mem_Nset ((SOu L.QW).inv_mem hg) hn
  erw [map_inv, inv_inv] at h
  exact h

theorem unitPair_uhW_mem_HbarU (x : ↥L.UHbar) :
    L.unitPair (L.uhW x) ((x : ↥L.SOV) : L.EndVˣ) ∈ L.HbarU := by
  obtain ⟨n, hn, g, hg, hx⟩ := L.mem_UHV_iff.1 (Subgroup.mem_subgroupOf.1 x.2)
  rw [L.uhW_eq hn hx, L.mem_HbarU_iff]
  have hn' : n ∈ L.Nset := by rw [L.UV_eq_NsetSub] at hn; exact hn
  refine ⟨g, hg, (L.extU g)⁻¹ * n * L.extU g, L.extU_inv_conj_mem_Nset hg hn', ?_⟩
  refine Units.ext (Prod.ext (mul_one _).symm ?_)
  have e : ((x : ↥L.SOV) : L.EndVˣ) = L.extU g * ((L.extU g)⁻¹ * n * L.extU g) := by
    rw [hx]; group
  exact congrArg Units.val e

/-- For `x = (g ⊕ 1) n` (`g ∈ SO(W)`, `n ∈ N`): `uhW x = g`. -/
theorem uhW_eq_of_eq_extU_mul {x : ↥L.UHbar} {g : L.EndWˣ} (hg : g ∈ L.SOW) {n : L.EndVˣ}
    (hn : n ∈ L.Nset) (hx : ((x : ↥L.SOV) : L.EndVˣ) = L.extU g * n) : L.uhW x = g := by
  refine L.uhW_eq (n := L.extU g * n * (L.extU g)⁻¹) ?_ ?_
  · rw [L.UV_eq_NsetSub]; exact L.extU_conj_mem_Nset hg hn
  · rw [hx]; group

/-- `x ↦ (g, x)`, `U(F)SO(W)(F) → H̄(F)`, with `g = uhW x`. -/
def uhToHbar (x : ↥L.UHbar) : ↥L.Hbar :=
  ⟨⟨L.unitPair (L.uhW x) ((x : ↥L.SOV) : L.EndVˣ),
      L.unitPair_mem_Gbar (L.uhW_mem x) (x : ↥L.SOV).2⟩,
    Subgroup.mem_subgroupOf.2 (L.unitPair_uhW_mem_HbarU x)⟩

theorem uhW_hbarToUH (h : ↥L.Hbar) :
    L.uhW (L.hbarToUH h) = L.unitFst ((h : ↥L.Gbar) : L.Ambˣ) := by
  obtain ⟨g, hg, n, hn, hgn⟩ := L.mem_HbarU_iff.1 (Subgroup.mem_subgroupOf.1 h.2)
  refine (L.uhW_eq_of_eq_extU_mul (g := g) hg (n := n) hn ?_).trans ?_
  · change L.unitSnd ((h : ↥L.Gbar) : L.Ambˣ) = _
    rw [hgn, map_mul, unitSnd_diagU, unitSnd_inrU]
    rfl
  · exact (show L.unitFst ((h : ↥L.Gbar) : L.Ambˣ) = g by
      rw [hgn, map_mul, unitFst_diagU, unitFst_inrU, mul_one]).symm

theorem continuous_unitSnd : Continuous (L.unitSnd : L.Ambˣ → L.EndVˣ) := by
  have hV : Continuous (L.sndA.toLinearMap : L.Amb →ₗ[F] L.EndV) :=
    IsModuleTopology.continuous_of_linearMap _
  exact Units.continuous_iff.2 ⟨hV.comp Units.continuous_val, hV.comp Units.continuous_coe_inv⟩

/-- **`H̄(F) ≅ U(F)SO(W)(F)`** as topological groups (Luo §2.1, Waldspurger 2010 §7.2): the
projection `(g, x) ↦ x` to `SO(V)`, with inverse `x ↦ (uhW x, x)`. -/
def hbarUHEquiv : ↥L.Hbar ≃ₜ* ↥L.UHbar where
  toFun := L.hbarToUH
  invFun := L.uhToHbar
  left_inv h := by
    refine Subtype.ext (Subtype.ext (L.units_ext_of_unitFst_of_unitSnd ?_ rfl))
    change L.unitFst (L.unitPair (L.uhW (L.hbarToUH h)) _) = _
    rw [unitFst_unitPair, L.uhW_hbarToUH]
  right_inv x := Subtype.ext (Subtype.ext rfl)
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul L.unitSnd _ _))
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk (L.continuous_unitSnd.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)) _) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hval : Continuous fun x : ↥L.UHbar =>
        (((L.uhW x : L.EndWˣ) : L.EndW), (((x : ↥L.SOV) : L.EndVˣ) : L.EndV)) :=
      (Units.continuous_val.comp L.continuous_uhW).prodMk
        (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    have hinv : Continuous fun x : ↥L.UHbar =>
        ((((L.uhW x)⁻¹ : L.EndWˣ) : L.EndW), ((((x : ↥L.SOV) : L.EndVˣ)⁻¹ : L.EndVˣ) : L.EndV)) :=
      (Units.continuous_coe_inv.comp L.continuous_uhW).prodMk
        (Units.continuous_coe_inv.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    exact Units.continuous_iff.2 ⟨L.continuous_pairLin.comp hval, L.continuous_pairLin.comp hinv⟩

@[simp] theorem hbarUHEquiv_apply_coe (h : ↥L.Hbar) :
    ((L.hbarUHEquiv h : ↥L.SOV) : L.EndVˣ) = L.unitSnd ((h : ↥L.Gbar) : L.Ambˣ) := rfl

end UHbar

/-! ## The Lie algebra of `U(F)SO(W)(F)` near `1` -/

section Blocks

variable {K : Type*} [Field K] [Invertible (2 : K)] (L : LuoDatum K)

/-- The block endomorphism `Y ⊕ c` of `V = W ⊕ (D ⊕ Z)`: `Y` on `W`, the scalar `c` on `D ⊕ Z`. -/
def uhBlk (Y : Module.End K L.W) (c : K) : Module.End K L.V := L.extLie Y + c • L.extGrp 0

theorem uhBlk_apply (Y : Module.End K L.W) (c : K) (v : L.V) :
    L.uhBlk Y c v = (Y v.1, c • v.2) := by
  simp [uhBlk, extLie_apply, extGrp_apply]

theorem uhBlk_mul (Y Y' : Module.End K L.W) (c c' : K) :
    L.uhBlk Y c * L.uhBlk Y' c' = L.uhBlk (Y * Y') (c * c') := by
  ext v <;> simp [uhBlk_apply, mul_smul]

theorem uhBlk_add (Y Y' : Module.End K L.W) (c c' : K) :
    L.uhBlk Y c + L.uhBlk Y' c' = L.uhBlk (Y + Y') (c + c') := by
  ext v <;> simp [uhBlk_apply, add_smul]

theorem uhBlk_smul_one (t : K) : L.uhBlk (t • 1) t = t • 1 := by
  ext v <;> simp [uhBlk_apply]

theorem uhBlk_one (g : Module.End K L.W) : L.uhBlk g 1 = L.extGrp g := by
  ext v <;> simp [uhBlk_apply, extGrp_apply]

theorem comprLie_uhBlk (Y : Module.End K L.W) (c : K) : L.comprLie (L.uhBlk Y c) = Y :=
  LinearMap.ext fun w => by rw [comprLie_apply, uhBlk_apply]

/-- `g ⊕ 1` preserves the full flag. -/
theorem extGrp_mem_chainFil (g : Module.End K L.W) : L.extGrp g ∈ chainFil L.flagChain 0 := by
  intro j v hv
  rw [sub_zero]
  unfold flagChain at hv ⊢
  split_ifs at hv ⊢ with h
  · rw [L.extGrp_apply_of_mem_flagSub g hv]; exact hv
  · exact L.extGrp_apply_mem_orthogonal g hv

/-- The blocks `Y ⊕ c` preserve the full flag. -/
theorem uhBlk_mem_chainFil (Y : Module.End K L.W) (c : K) :
    L.uhBlk Y c ∈ chainFil L.flagChain 0 := by
  have e : L.extLie Y = L.extGrp Y - L.extGrp 0 := by
    ext v <;> simp [extLie_apply, extGrp_apply]
  rw [uhBlk, e]
  exact add_mem (sub_mem (L.extGrp_mem_chainFil Y) (L.extGrp_mem_chainFil 0))
    (Submodule.smul_mem _ c (L.extGrp_mem_chainFil 0))

theorem chainFil_one_le_zero : chainFil L.flagChain 1 ≤ chainFil L.flagChain 0 :=
  chainFil_anti L.flagChain_mono (by norm_num)

theorem mul_mem_chainFil_one_left {A B : Module.End K L.V} (hA : A ∈ chainFil L.flagChain 1)
    (hB : B ∈ chainFil L.flagChain 0) : A * B ∈ chainFil L.flagChain 1 := by
  simpa using mul_mem_chainFil hA hB

theorem mul_mem_chainFil_one_right {A B : Module.End K L.V} (hA : A ∈ chainFil L.flagChain 0)
    (hB : B ∈ chainFil L.flagChain 1) : A * B ∈ chainFil L.flagChain 1 := by
  simpa using mul_mem_chainFil hA hB

/-- An endomorphism `Y ⊕ c + a` (`a` lowering the full flag) that is skew for `q` has `c = 0`, a
skew compression `Y` to `W`, and `a ∈ 𝔫`: it is `(Y ⊕ 0) + a` with `Y ∈ so(W)`, `a ∈ 𝔲`. -/
theorem comprLie_mem_and_sub_mem_lieN {Z : Module.End K L.V}
    (hZ : LinearMap.IsAdjointPair (bform L.QV) (bform L.QV) ⇑Z ⇑(-Z)) {Y : Module.End K L.W}
    {c : K} (ha : Z - L.uhBlk Y c ∈ chainFil L.flagChain 1) :
    L.comprLie Z ∈ skewAdjointLieSubalgebra (bform L.QW) ∧ Z - L.extLie (L.comprLie Z) ∈ L.lieN := by
  set a := Z - L.uhBlk Y c with ha_def
  have hfl := L.flag_conditions_of_mem_chainFil ha
  -- `a` maps `W` into `Z_r`, so `compr Z = Y`
  have ha0 : L.comprLie a = 0 := LinearMap.ext fun w => by
    rw [comprLie_apply]
    exact L.fst_eq_zero_of_mem_flagSub (hfl.2 _ (L.inl_mem_orthogonal_flagSub w))
  have hcZ : L.comprLie Z = Y := by
    have : Z = L.uhBlk Y c + a := by rw [ha_def]; abel
    rw [this, map_add, comprLie_uhBlk, ha0, add_zero]
  -- `c = 0`, tested on `z_0 ∈ Z_r^⊥`
  have hc : c = 0 := by
    have hz := L.zV_zero_mem_orthogonal
    have h1 : bform L.QV (a (L.zV 0)) (L.zV 0) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hz) _ (hfl.2 _ hz)
    have hZz : Z (L.zV 0) = c • L.zV 0 + a (L.zV 0) := by
      rw [ha_def, LinearMap.sub_apply, uhBlk_apply]
      ext
      · simp [fst_zV]
      · simp [zV]
    have h2 := hZ (L.zV 0) (L.zV 0)
    rw [LinearMap.neg_apply, map_neg, bform_comm (L.QV) (L.zV 0)] at h2
    have h3 : bform L.QV (Z (L.zV 0)) (L.zV 0) = 0 := by
      have : (2 : K) * bform L.QV (Z (L.zV 0)) (L.zV 0) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left (Invertible.ne_zero (2 : K))
    have hq : bform L.QV (L.zV 0) (L.zV 0) = L.QZ (L.z 0) := by
      rw [bform_prod]
      change bform L.QW 0 0 + bform L.QZ (L.z 0) (L.z 0) = _
      rw [map_zero, zero_add, bform_self]
    rw [hZz, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h1, add_zero, hq,
      smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right L.aniso
  refine ⟨?_, ?_⟩
  · refine (LinearMap.mem_skewAdjointSubmodule (B := bform L.QW) _).2 fun w w' => ?_
    have := hZ (w, 0) (w', 0)
    rw [bform_prod, bform_prod] at this
    simpa [comprLie_apply] using this
  · have hN : Z - L.extLie (L.comprLie Z) = a := by
      rw [hcZ, ha_def, hc, uhBlk, zero_smul, add_zero]
    rw [hN]
    refine ⟨?_, hfl.1, hfl.2⟩
    rw [← hN]
    refine sub_mem ?_ (L.extLie_mem_skewAdjoint ?_)
    · exact (LinearMap.mem_skewAdjointSubmodule (B := bform L.QV) Z).2 hZ
    · refine (LinearMap.mem_skewAdjointSubmodule (B := bform L.QW) _).2 fun w w' => ?_
      have := hZ (w, 0) (w', 0)
      rw [bform_prod, bform_prod] at this
      simpa [comprLie_apply] using this

end Blocks

section Detect

/-- The endomorphisms `(Y ⊕ c) + a` with `a` lowering the full flag
`Z_1 ⊂ ⋯ ⊂ Z_r ⊆ Z_r^⊥ ⊂ ⋯ ⊂ V`: a subalgebra of `End V` containing `U(F)SO(W)(F)`. -/
def uhLieSub : Subalgebra F L.EndV where
  carrier := {X | ∃ (Y : Module.End F L.W) (c : F), L.asV X - L.uhBlk Y c ∈ chainFil L.flagChain 1}
  mul_mem' := by
    rintro X X' ⟨Y, c, ha⟩ ⟨Y', c', ha'⟩
    refine ⟨Y * Y', c * c', ?_⟩
    have e : L.asV (X * X') - L.uhBlk (Y * Y') (c * c') =
        L.uhBlk Y c * (L.asV X' - L.uhBlk Y' c') + (L.asV X - L.uhBlk Y c) * L.uhBlk Y' c' +
          (L.asV X - L.uhBlk Y c) * (L.asV X' - L.uhBlk Y' c') := by
      rw [← uhBlk_mul]
      change L.asV X * L.asV X' - _ = _
      simp only [mul_sub, sub_mul]
      abel
    rw [e]
    refine add_mem (add_mem (L.mul_mem_chainFil_one_right (L.uhBlk_mem_chainFil Y c) ha')
      (L.mul_mem_chainFil_one_left ha (L.uhBlk_mem_chainFil Y' c')))
      (L.mul_mem_chainFil_one_left ha (L.chainFil_one_le_zero ha'))
  add_mem' := by
    rintro X X' ⟨Y, c, ha⟩ ⟨Y', c', ha'⟩
    refine ⟨Y + Y', c + c', ?_⟩
    have e : L.asV (X + X') - L.uhBlk (Y + Y') (c + c') =
        (L.asV X - L.uhBlk Y c) + (L.asV X' - L.uhBlk Y' c') := by
      rw [← uhBlk_add]
      change L.asV X + L.asV X' - _ = _
      abel
    rw [e]
    exact add_mem ha ha'
  algebraMap_mem' t := ⟨t • 1, t, by
    have e : L.asV (algebraMap F L.EndV t) = t • 1 := LinearMap.ext fun v => by
      rw [LinearMap.smul_apply, one_apply_eq_self]
      exact Module.algebraMap_end_apply _ _ _ t v
    rw [e, uhBlk_smul_one, sub_self]
    exact zero_mem _⟩

/-- `U(F)SO(W)(F) ⊆ uhLieSub`: `n (g ⊕ 1) − (g ⊕ 1) = (n − 1)(g ⊕ 1)`. -/
theorem mem_uhLieSub_of_mem_UHV {x : L.EndVˣ} (hx : x ∈ L.UHV) : (x : L.EndV) ∈ L.uhLieSub := by
  obtain ⟨n, hn, g, -, rfl⟩ := L.mem_UHV_iff.1 hx
  rw [L.UV_eq_NsetSub] at hn
  refine ⟨L.asW (g : L.EndW), 1, ?_⟩
  have e : L.asV ((n * L.extU g : L.EndVˣ) : L.EndV) - L.uhBlk (L.asW (g : L.EndW)) 1 =
      (L.asV (n : L.EndV) - 1) * L.extGrp (L.asW (g : L.EndW)) := by
    rw [uhBlk_one, sub_mul, one_mul]; rfl
  rw [e]
  exact L.mul_mem_chainFil_one_left (L.sub_one_mem_chainFil_of_mem_Nset hn)
    (L.extGrp_mem_chainFil _)

/-- **Every point of `U(F)SO(W)(F)` near `1` is `e^{(Y ⊕ 0) + N}`** with `Y ∈ so(W)`, `N ∈ 𝔲`:
for `Z` near `0` with `e^Z ∈ U(F)SO(W)(F)`, `Z` lies in the subalgebra `uhLieSub` (`exp` detects
subalgebras near `0`) and is skew (`exp` detects skewness near `0`), hence `Z = (Y ⊕ 0) + N` with
`Y = compr Z ∈ so(W)` and `N ∈ 𝔲` (`comprLie_mem_and_sub_mem_lieN`). -/
theorem eventually_mem_soW_lieU_of_expA_mem_UHbar :
    ∀ᶠ Z in 𝓝 (0 : L.EndV), ∀ x : ↥L.UHbar,
      (((x : ↥L.SOV) : L.EndVˣ) : L.EndV) = expA F Z →
        L.comprW Z ∈ L.soW ∧ Z - L.extLieV (L.comprW Z) ∈ L.lieU := by
  letI : TopologicalSpace (Module.End F L.V) := L.instTopologicalSpaceEndV
  haveI : IsModuleTopology F (Module.End F L.V) := ⟨rfl⟩
  obtain ⟨U1, hU1, hsub⟩ := exists_nhds_mem_of_expA_mem F (A := L.EndV)
  have hsk := eventually_isAdjointPair_neg_of_isOrthogonal_expA (F := F) (U := L.V) (bform L.QV)
  filter_upwards [hU1, hsk] with Z hZ1 hZ2 x hx
  have hmem := hsub Z hZ1 L.uhLieSub
    (hx ▸ L.mem_uhLieSub_of_mem_UHV (Subgroup.mem_subgroupOf.1 x.2))
  obtain ⟨Y, c, ha⟩ := hmem
  have hskew : LinearMap.IsAdjointPair (bform L.QV) (bform L.QV) ⇑(L.asV Z) ⇑(-(L.asV Z)) := by
    refine hZ2 ?_
    have := isOrthogonal_of_mem_SOu (x : ↥L.SOV).2
    change (bform L.QV).IsOrthogonal (L.asV (expA F Z))
    rw [← hx]; exact this
  exact L.comprLie_mem_and_sub_mem_lieN hskew ha

end Detect

end LuoDatum

end GSpinGGP
