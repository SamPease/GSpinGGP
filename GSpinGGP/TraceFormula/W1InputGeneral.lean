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
`exp`, `IsExpCompatH`) are those of Waldspurger 2010 §1.2, pp. 1185–1186, and §7.2, p. 1212
(`W1Input`: `d(uh) = du dh`, and `dY`, `dN` deduced through `exp` from `dh`, `du`), with
constant `1`.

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
    L.comprLie Z ∈ skewAdjointLieSubalgebra (bform L.QW) ∧
      Z - L.extLie (L.comprLie Z) ∈ L.lieN := by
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

/-! ## `dX = dY dN` on `𝔥 = so(W) ⊕ 𝔫` -/

section Rect

/-- `𝔥 ≅ so(W) × 𝔲`, `X ↦ (X_W, X_V − (X_W ⊕ 0))`, as topological vector spaces. -/
def lieHCLE : ↥L.lieH ≃L[F] ↥L.soW × ↥L.lieU :=
  haveI := t2Space_of_moduleTopology F L.Amb
  haveI := IsModuleTopology.toContinuousSMul F L.Amb
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  haveI := IsModuleTopology.toContinuousSMul F L.EndW
  haveI := IsModuleTopology.toContinuousSMul F L.EndV
  L.lieHEquiv.toContinuousLinearEquiv

theorem lieHCLE_apply (X : ↥L.lieH) : L.lieHCLE X = L.lieHEquiv X := rfl

theorem fstA_lieHCLE_symm (p : ↥L.soW × ↥L.lieU) :
    L.fstA ((L.lieHCLE.symm p : ↥L.lieH) : L.Amb) = L.asW (p.1 : L.EndW) := rfl

theorem sndA_lieHCLE_symm (p : ↥L.soW × ↥L.lieU) :
    L.sndA ((L.lieHCLE.symm p : ↥L.lieH) : L.Amb) =
      L.extLie (L.asW (p.1 : L.EndW)) + L.asV (p.2 : L.EndV) := rfl

/-- **`e^X = (e^{X_W}, e^{X_V})`** in `End W × End V`, for `X` near `0`. -/
theorem eventually_expA_eq_pair :
    ∀ᶠ X in 𝓝 (0 : L.Amb),
      expA F X = L.pair (expA F (A := L.EndW) (L.fstA X)) (expA F (A := L.EndV) (L.sndA X)) := by
  let φW : L.Amb →ₗ[F] L.EndW := L.fstA.toLinearMap
  let φV : L.Amb →ₗ[F] L.EndV := L.sndA.toLinearMap
  have h1 := eventually_map_expA (F := F) (A := L.Amb) (B := L.EndW) φW
    (fun X n => map_pow L.fstA X n)
  have h2 := eventually_map_expA (F := F) (A := L.Amb) (B := L.EndV) φV
    (fun X n => map_pow L.sndA X n)
  filter_upwards [h1, h2] with X hX1 hX2
  exact Prod.ext hX1 hX2

variable {L} {ψ : NontrivialAddChar F}

/-- **One rectangle with equal measures** (the comparison of `exp` on `𝔥` with `d(uh) = du dh`):
for a measure `dX` on `𝔥(F)` deduced through `exp` from a Haar measure `dh` of `H̄(F)`, and data of
`W1Input` whose measure on `U(F)SO(W)(F)` is the image of `dh` under `H̄(F) ≅ U(F)SO(W)(F)`, there
is a measurable `R ⊆ so(W) × 𝔲` with `0 < (dY dN)(R) < ∞` and `dX(R) = (dY dN)(R)`.
`R = A_s × B_s` for `lmulPi`-balls of radius `s`; the sets `{e^{(Y ⊕ 0) + N}}` and `e^{B_s} e^{A_s}`
coincide in `U(F)SO(W)(F)` (`exp` is an isometry of `End V` near `0`, `compr(e^Z) = e^{compr Z}`,
and every point of `U(F)SO(W)(F)` near `1` is `e^{(Y ⊕ 0) + N}`,
`eventually_mem_soW_lieU_of_expA_mem_UHbar`). -/
theorem exists_rect_map_lieHCLE (I : L.W1Input ψ) {μH : Measure ↥L.Hbar} {μ : Measure ↥L.lieH}
    (hμ : L.IsExpCompatH μH μ) (hUH : I.μUH = μH.map L.hbarUHEquiv) :
    ∃ R : Set (↥L.soW × ↥L.lieU), MeasurableSet R ∧ (I.μ𝔥.prod I.μ𝔲) R ≠ 0 ∧
      (I.μ𝔥.prod I.μ𝔲) R ≠ ⊤ ∧ μ.map L.lieHCLE R = (I.μ𝔥.prod I.μ𝔲) R := by
  classical
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  haveI := IsModuleTopology.toContinuousSMul F L.EndW
  haveI := IsModuleTopology.toContinuousSMul F L.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieU
  obtain ⟨hW1, _, hW3, hW4, _⟩ := submodule_topology L.soW.toSubmodule
  haveI : LocallyCompactSpace ↥L.soW := hW1
  haveI : SigmaCompactSpace ↥L.soW := hW3
  haveI : SecondCountableTopology ↥L.soW := hW4
  haveI := I.h𝔥.1
  haveI := I.h𝔲.1
  -- the map `T(Y, N) = Y ⊕ 0 + N` and the rectangles `R_s = A_s × B_s`
  set T : ↥L.soW × ↥L.lieU →ₗ[F] L.EndV :=
    LinearMap.coprod (L.extLieV ∘ₗ L.soW.toSubmodule.subtype) L.lieU.subtype with hT
  have hTapp : ∀ p, T p = L.extLieV (p.1 : L.EndW) + (p.2 : L.EndV) := fun p => rfl
  have hTe : Topology.IsClosedEmbedding T :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot'.2 fun p hp =>
      L.extLieV_add_injective (q := 0) (by rw [← hTapp, hp]; simp))
  set A : ℝ → Set ↥L.soW := fun s => {Y | ‖lmulPi F (L.extLieV (Y : L.EndW))‖ ≤ s} with hA
  set B : ℝ → Set ↥L.lieU := fun s => {N | ‖lmulPi F (N : L.EndV)‖ ≤ s} with hB
  have hbasis : ∀ V ∈ 𝓝 (0 : ↥L.soW × ↥L.lieU), ∃ s > 0, A s ×ˢ B s ⊆ V := by
    intro V hV
    rw [hTe.isInducing.nhds_eq_comap, map_zero] at hV
    obtain ⟨V', hV', hV'V⟩ := hV
    obtain ⟨s, hs, hsV⟩ := exists_lmulPi_ball_subset F hV'
    refine ⟨s, hs, fun p hp => hV'V (hsV _ ?_)⟩
    rw [hTapp]
    exact (norm_lmulPi_add_le F _ _).trans (max_le hp.1 hp.2)
  -- injectivity of `exp` on `End W` near `0`
  obtain ⟨rW, hrW0, -, -, hisoW, -⟩ := exists_expA_isometry F (A := L.EndW) Filter.univ_mem
  have hinjW : ∀ Y Y' : L.EndW, ‖lmulPi F Y‖ ≤ rW → ‖lmulPi F Y'‖ ≤ rW →
      expA F Y = expA F Y' → Y = Y' := fun Y Y' hY hY' he => by
    have := hisoW Y Y' hY hY'
    rw [he, sub_self, lmulPi_zero, norm_zero] at this
    rw [← sub_eq_zero, ← lmulPiInv_lmulPi F (Y - Y'), norm_eq_zero.1 this.symm, map_zero]
  -- the neighbourhood of `0` in `End V` on which `exp` is used
  have hcW : Continuous L.comprW := IsModuleTopology.continuous_of_linearMap _
  set U0 : Set L.EndV :=
    ({Z | L.IsComprMul (L.asV Z) → L.comprW (expA F Z) = expA F (L.comprW Z)} ∩
      {Z | ∀ x : ↥L.UHbar, (((x : ↥L.SOV) : L.EndVˣ) : L.EndV) = expA F Z →
        L.comprW Z ∈ L.soW ∧ Z - L.extLieV (L.comprW Z) ∈ L.lieU}) ∩
    L.comprW ⁻¹' ({Y | ‖lmulPi F Y‖ ≤ rW} ∩
      {Y | expA F (L.extLieV Y) = L.ofV (L.extGrp (expA F Y))}) with hU0def
  have hU0 : U0 ∈ 𝓝 (0 : L.EndV) :=
    inter_mem (inter_mem L.eventually_comprLie_expA L.eventually_mem_soW_lieU_of_expA_mem_UHbar)
      (hcW.continuousAt.preimage_mem_nhds (by
        rw [map_zero]
        exact inter_mem (lmulPi_ball_mem_nhds F (A := L.EndW) hrW0) L.eventually_expA_extLie))
  obtain ⟨r, hr0, hr1, hrU, hiso, honto⟩ := exists_expA_isometry F (A := L.EndV) hU0
  have hε0 : ∀ X : L.EndV, ‖lmulPi F X‖ = 0 → X = 0 := fun X hX => by
    rw [← lmulPiInv_lmulPi F X, norm_eq_zero.1 hX, map_zero]
  have hexp1 : ∀ X : L.EndV, ‖lmulPi F X‖ ≤ r →
      ‖lmulPi F (expA F X - 1)‖ = ‖lmulPi F X‖ := fun X hX => by
    have := hiso X 0 hX (by simpa [lmulPi_zero] using hr0.le)
    rwa [expA_zero_eq_one, sub_zero] at this
  have hmul : ∀ (s : ℝ), s ≤ r → ∀ a b : L.EndV, ‖lmulPi F (a - 1)‖ ≤ s →
      ‖lmulPi F (b - 1)‖ ≤ s → ‖lmulPi F (a * b - 1)‖ ≤ s := by
    intro s hs a b ha hb
    have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
    have hs1 : s ≤ 1 := hs.trans hr1.le
    have h0 : 0 ≤ s := (norm_nonneg _).trans ha
    rw [e]
    refine (norm_lmulPi_add_le F _ _).trans (max_le ((norm_lmulPi_add_le F _ _).trans
      (max_le ?_ ha)) hb)
    calc ‖lmulPi F ((a - 1) * (b - 1))‖ ≤ ‖lmulPi F (a - 1)‖ * ‖lmulPi F (b - 1)‖ :=
          norm_lmulPi_mul_le F _ _
      _ ≤ s * s := mul_le_mul ha hb (norm_nonneg _) h0
      _ ≤ s * 1 := by gcongr
      _ = s := mul_one s
  -- `exp : 𝔲 → U(F)` and its inverse near `1`
  obtain ⟨eU, heU, -⟩ := L.exists_homeomorph_lieU_Ubar
  letI : Algebra ℚ L.EndV := inferInstanceAs (Algebra ℚ (Module.End F L.V))
  have heU0 : eU 0 = 1 := L.isEmbedding_ubarIncl.injective (Units.ext (by
    rw [heU, ZeroMemClass.coe_zero, IsNilpotent.exp_zero, map_one]; rfl))
  have hlogU : {u : ↥L.Ubar | ‖lmulPi F ((eU.symm u : ↥L.lieU) : L.EndV)‖ ≤ r}
      ∈ 𝓝 (1 : ↥L.Ubar) := by
    show eU.symm ⁻¹' {N : ↥L.lieU | ‖lmulPi F (N : L.EndV)‖ ≤ r} ∈ _
    refine eU.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [← heU0, Homeomorph.symm_apply_apply]
    exact continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (x := (0 : ↥L.lieU)) (lmulPi_ball_mem_nhds F (A := L.EndV) hr0)
  obtain ⟨sU, hsU, hsUO⟩ := exists_lmulPi_sub_one_le_subset (F := F) (A := L.EndV)
    (f := L.ubarIncl) L.isEmbedding_ubarIncl.isInducing (map_one _) hlogU
  -- the conditions on `X ∈ 𝔥`
  obtain ⟨-, UH, hUHn, hUS⟩ := hμ
  set WH : Set ↥L.lieH := UH ∩ {X | expA F (X : L.Amb) =
    L.pair (expA F (A := L.EndW) (L.fstA X)) (expA F (A := L.EndV) (L.sndA X))} with hWHdef
  have hWH : WH ∈ 𝓝 (0 : ↥L.lieH) :=
    inter_mem hUHn ((continuous_subtypeVal.tendsto' (0 : ↥L.lieH) 0 rfl).eventually
      L.eventually_expA_eq_pair)
  -- the conditions on `(Y, N)`
  obtain ⟨O𝔥, hO𝔥, hO𝔥S⟩ := I.h𝔥.2
  obtain ⟨O𝔲, hO𝔲, hO𝔲S⟩ := I.h𝔲.2
  have hVp : {p | L.lieHCLE.symm p ∈ WH} ∩ O𝔥 ×ˢ O𝔲 ∈ 𝓝 (0 : ↥L.soW × ↥L.lieU) :=
    inter_mem (L.lieHCLE.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hWH))
      (prod_mem_nhds hO𝔥 hO𝔲)
  obtain ⟨sR, hsR, hsRV⟩ := hbasis _ hVp
  set s := min (min r sU) sR with hsdef
  have hs0 : 0 < s := lt_min (lt_min hr0 hsU) hsR
  have hsr : s ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hsU' : s ≤ sU := (min_le_left _ _).trans (min_le_right _ _)
  have hsR' : s ≤ sR := min_le_right _ _
  -- the rectangle `R = A_s × B_s`
  have hextc : Continuous fun Y : ↥L.soW => L.extLieV (Y : L.EndW) :=
    (IsModuleTopology.continuous_of_linearMap L.extLieV).comp continuous_subtypeVal
  have hAm : MeasurableSet (A s) :=
    (isClosed_le (continuous_norm.comp ((continuous_lmulPi F).comp hextc))
      continuous_const).measurableSet
  have hBm : MeasurableSet (B s) :=
    (isClosed_le (continuous_norm.comp ((continuous_lmulPi F).comp continuous_subtypeVal))
      continuous_const).measurableSet
  have hRV : A s ×ˢ B s ⊆ {p | L.lieHCLE.symm p ∈ WH} ∩ O𝔥 ×ˢ O𝔲 :=
    (Set.prod_mono (fun Y (hY : Y ∈ A s) => show Y ∈ A sR from le_trans hY hsR')
      (fun N (hN : N ∈ B s) => show N ∈ B sR from le_trans hN hsR')).trans hsRV
  have h0A : (0 : ↥L.soW) ∈ A s := by
    show ‖lmulPi F (L.extLieV ((0 : ↥L.soW) : L.EndW))‖ ≤ s
    rw [ZeroMemClass.coe_zero, map_zero, lmulPi_zero, norm_zero]; exact hs0.le
  have h0B : (0 : ↥L.lieU) ∈ B s := by
    show ‖lmulPi F ((0 : ↥L.lieU) : L.EndV)‖ ≤ s
    rw [ZeroMemClass.coe_zero, lmulPi_zero, norm_zero]; exact hs0.le
  have hAO : A s ⊆ O𝔥 := fun Y hY => (hRV (Set.mk_mem_prod hY h0B)).2.1
  have hBO : B s ⊆ O𝔲 := fun N hN => (hRV (Set.mk_mem_prod h0A hN)).2.2
  have hAn : A s ∈ 𝓝 (0 : ↥L.soW) := by
    have h := ((continuous_lmulPi F).comp hextc).tendsto' (0 : ↥L.soW) 0
      (by simp [lmulPi_zero])
    filter_upwards [h (Metric.closedBall_mem_nhds 0 hs0)] with Y hY
    exact mem_closedBall_zero_iff.1 hY
  have hBn : B s ∈ 𝓝 (0 : ↥L.lieU) := by
    have h := ((continuous_lmulPi F).comp continuous_subtypeVal).tendsto' (0 : ↥L.lieU) 0
      (by simp [lmulPi_zero])
    filter_upwards [h (Metric.closedBall_mem_nhds 0 hs0)] with N hN
    exact mem_closedBall_zero_iff.1 hN
  have hAc : IsCompact (A s) := by
    have he : Topology.IsClosedEmbedding fun Y : ↥L.soW => L.extLieV (Y : L.EndW) :=
      LinearMap.isClosedEmbedding_of_injective
        (f := L.extLieV ∘ₗ L.soW.toSubmodule.subtype)
        (LinearMap.ker_eq_bot'.2 fun Y hY => Subtype.ext (by
          have := congrArg L.comprW hY
          simpa [L.comprW_extLieV] using this))
    exact he.isCompact_preimage (isCompact_lmulPi_ball F s)
  have hBc : IsCompact (B s) := by
    have he : Topology.IsClosedEmbedding fun N : ↥L.lieU => (N : L.EndV) :=
      LinearMap.isClosedEmbedding_of_injective (f := L.lieU.subtype)
        (Submodule.ker_subtype _)
    exact he.isCompact_preimage (isCompact_lmulPi_ball F s)
  refine ⟨A s ×ˢ B s, hAm.prod hBm, ?_, ?_, ?_⟩
  · rw [Measure.prod_prod]
    exact mul_ne_zero (Measure.measure_pos_of_mem_nhds _ hAn).ne'
      (Measure.measure_pos_of_mem_nhds _ hBn).ne'
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hAc.measure_lt_top.ne hBc.measure_lt_top.ne
  -- the two images
  set Q : Set ↥L.Hbar := {h | ∃ X ∈ L.lieHCLE ⁻¹' (A s ×ˢ B s),
    (((h : ↥L.Gbar) : L.Ambˣ) : L.Amb) = expA F (X : L.Amb)} with hQdef
  set eA : Set ↥L.Hbar' := {h | ∃ Y ∈ A s, ((((h : ↥L.SOV) : L.EndVˣ)) :
    L.EndV) = expA F (L.ofV (L.extLie (L.asW (Y : L.EndW))))} with heAdef
  set eB : Set ↥L.Ubar := {u | ∃ N ∈ B s, ((((u : ↥L.SOV) : L.EndVˣ)) :
    L.EndV) = expA F (N : L.EndV)} with heBdef
  have hset : L.hbarUHEquiv '' Q = {x | ∃ u ∈ eB, ∃ h ∈ eA, x =
      Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h} := by
    obtain ⟨eUH, heUH⟩ := L.exists_homeomorph_Ubar_prod_Hbar'
    -- the `H(F)`-factor of an element of `U(F)SO(W)(F)` is `g ⊕ 1` with `g = compr`
    have hfac : ∀ (u : ↥L.Ubar) (h' : ↥L.Hbar'), ∃ g : L.EndWˣ,
        ((((h' : ↥L.SOV) : L.EndVˣ)) : L.EndV) = L.ofV (L.extGrp (g : L.EndW)) ∧
        L.comprW ((((u : ↥L.SOV) : L.EndVˣ)) * (((h' : ↥L.SOV) :
          L.EndVˣ)) : L.EndV) = g := by
      intro u h'
      obtain ⟨g, -, hg⟩ := Subgroup.mem_subgroupOf.1 h'.2
      refine ⟨g, by rw [← hg]; rfl, ?_⟩
      rw [← hg]
      exact L.comprLie_mul_extGrp (Subgroup.mem_subgroupOf.1 u.2) _
    have hTR : ∀ p ∈ A s ×ˢ B s, ‖lmulPi F (T p)‖ ≤ s := fun p hp => by
      rw [hTapp]; exact (norm_lmulPi_add_le F _ _).trans (max_le hp.1 hp.2)
    have hcm : ∀ p : ↥L.soW × ↥L.lieU, L.IsComprMul (L.asV (T p)) :=
      fun p => L.isComprMul_extLie_add _ p.2.2
    have hcomprT : ∀ p : ↥L.soW × ↥L.lieU, ‖lmulPi F (T p)‖ ≤ r →
        L.comprW (expA F (T p)) = expA F (p.1 : L.EndW) := fun p hp => by
      rw [(hrU _ hp).1.1 (hcm p), hTapp, map_add, L.comprW_extLieV,
        show L.comprW (p.2 : L.EndV) = L.comprLie (L.asV p.2) from rfl,
        L.comprLie_eq_zero_of_mem_lieN (N := L.asV p.2) p.2.2]
      exact congrArg (expA F) (add_zero _)
    have hinvU : ∀ b : L.EndVˣ, ‖lmulPi F ((b : L.EndV) - 1)‖ ≤ s →
        ‖lmulPi F (((b⁻¹ : L.EndVˣ) : L.EndV) - 1)‖ ≤ s := fun b hb =>
      (norm_lmulPi_inv_sub_one_le F b (hb.trans_lt (hsr.trans_lt hr1))).trans hb
    have hcE : ∀ A : Module.End F L.W, L.comprW (L.ofV (L.extGrp A)) = A := fun A => by
      have := L.comprLie_mul_extGrp (n := 1) L.UV.one_mem A
      rw [Units.val_one] at this
      exact (congrArg L.comprLie (one_mul _)).symm.trans this
    -- `exp` of `Y ⊕ 0` for `Y ∈ A_s`
    have hW1 : ∀ Y ∈ A s, expA F (L.extLieV (Y : L.EndW)) =
        L.ofV (L.extGrp (expA F (Y : L.EndW))) := fun Y hY => by
      have := (hrU _ (le_trans hY hsr)).2.2
      rwa [Set.mem_ofPred_eq, L.comprW_extLieV] at this
    have hYW : ∀ Y ∈ A s, ‖lmulPi F (Y : L.EndW)‖ ≤ rW := fun Y hY => by
      have := (hrU _ (le_trans hY hsr)).2.1
      rwa [Set.mem_ofPred_eq, L.comprW_extLieV] at this
    ext x
    constructor
    · rintro ⟨h, ⟨X, hXR, hh⟩, rfl⟩
      have hXW : X ∈ WH := by
        have := (hRV hXR).1
        simpa only [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] using this
      obtain ⟨p, hpdef⟩ : ∃ p, p = L.lieHCLE X := ⟨_, rfl⟩
      have hXR' : p ∈ A s ×ˢ B s := hpdef ▸ hXR
      have hval : (((L.hbarUHEquiv h : ↥L.SOV) : L.EndVˣ) : L.EndV) = expA F (T p) := by
        rw [hbarUHEquiv_apply_coe]
        change L.sndA (((h : ↥L.Gbar) : L.Ambˣ) : L.Amb) = _
        rw [hh, hXW.2]
        change expA F (A := L.EndV) (L.sndA (X : L.Amb)) = expA F (T p)
        rw [hpdef, hTapp]
        congr 1
        change L.sndA (X : L.Amb) = L.extLie (L.fstA (X : L.Amb)) +
          (L.sndA (X : L.Amb) - L.extLie (L.fstA (X : L.Amb)))
        abel
      obtain ⟨x, hxdef⟩ : ∃ x, x = L.hbarUHEquiv h := ⟨_, rfl⟩
      rw [← hxdef] at hval ⊢
      obtain ⟨uh, huh⟩ : ∃ uh, uh = eUH.symm x := ⟨_, rfl⟩
      have hx : x = Subgroup.inclusion L.Ubar_le_UHbar uh.1 *
          Subgroup.inclusion L.Hbar'_le_UHbar uh.2 := by
        rw [← heUH, huh, Homeomorph.apply_symm_apply]
      have hxv : ((x : ↥L.SOV) : L.EndVˣ) =
          ((uh.1 : ↥L.SOV) : L.EndVˣ) * ((uh.2 : ↥L.SOV) : L.EndVˣ) := by
        rw [hx]; rfl
      obtain ⟨g, hg, hgc⟩ := hfac uh.1 uh.2
      have hTp := hTR p hXR'
      have hgY : (g : L.EndW) = expA F (p.1 : L.EndW) := by
        rw [← hgc, ← Units.val_mul, ← hxv, hval, hcomprT p (hTp.trans hsr)]
      have hh' : ((((uh.2 : ↥L.SOV) : L.EndVˣ)) : L.EndV) =
          expA F (L.extLieV (p.1 : L.EndW)) := by
        rw [hg, hgY, hW1 p.1 hXR'.1]
        rfl
      refine ⟨uh.1, ?_, uh.2, ⟨p.1, hXR'.1, hh'⟩, hx⟩
      -- the `U(F)`-factor
      have hu : ((uh.1 : ↥L.SOV) : L.EndVˣ) =
          ((x : ↥L.SOV) : L.EndVˣ) * ((uh.2 : ↥L.SOV) : L.EndVˣ)⁻¹ := by
        rw [hxv, mul_inv_cancel_right]
      have ha : ‖lmulPi F (((x : ↥L.SOV) : L.EndVˣ) - 1 : L.EndV)‖ ≤ s := by
        rw [hval, hexp1 _ (hTp.trans hsr)]; exact hTp
      have hb : ‖lmulPi F ((((uh.2 : ↥L.SOV) : L.EndVˣ) : L.EndV) - 1)‖ ≤ s := by
        rw [hh', hexp1 _ (hXR'.1.trans hsr)]; exact hXR'.1
      have hu1 : ‖lmulPi F ((((uh.1 : ↥L.SOV) : L.EndVˣ) : L.EndV) - 1)‖ ≤ s := by
        rw [hu, Units.val_mul]
        exact hmul s hsr _ _ ha (hinvU _ hb)
      have hlog' := hsUO uh.1 (hu1.trans hsU')
      obtain ⟨N', hN'⟩ : ∃ N', N' = eU.symm uh.1 := ⟨_, rfl⟩
      have hlog : ‖lmulPi F (N' : L.EndV)‖ ≤ r := by rw [hN']; exact hlog'
      have hN'v : expA F (N' : L.EndV) =
          ((((uh.1 : ↥L.SOV) : L.EndVˣ)) : L.EndV) := by
        rw [expA_eq_exp_of_isNilpotent ⟨_, L.pow_eq_zero_of_mem_lieU N'.2⟩]
        refine (heU N').symm.trans ?_
        rw [hN', Homeomorph.apply_symm_apply]
        rfl
      refine ⟨N', ?_, hN'v.symm⟩
      show ‖lmulPi F (N' : L.EndV)‖ ≤ s
      rw [← hexp1 _ hlog, hN'v]; exact hu1
    · rintro ⟨u, ⟨N', hN', hu⟩, h', ⟨Y, hY, hh'⟩, rfl⟩
      have ha : ‖lmulPi F ((((u : ↥L.SOV) : L.EndVˣ) : L.EndV) - 1)‖ ≤ s := by
        rw [hu, hexp1 _ (hN'.trans hsr)]; exact hN'
      have hb : ‖lmulPi F ((((h' : ↥L.SOV) : L.EndVˣ) : L.EndV) - 1)‖ ≤ s := by
        rw [hh', show L.ofV (L.extLie (L.asW (Y : L.EndW))) =
          L.extLieV (Y : L.EndW) from rfl, hexp1 _ (hY.trans hsr)]; exact hY
      have hx1 := hmul s hsr _ _ ha hb
      set x := Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h'
        with hxdef
      have hxv : (((x : ↥L.SOV) : L.EndVˣ) : L.EndV) =
          (((u : ↥L.SOV) : L.EndVˣ) * ((h' : ↥L.SOV) : L.EndVˣ) : L.EndV) := rfl
      -- the logarithm of `x`
      obtain ⟨Z, hZr, hZx0⟩ := honto _ (hx1.trans hsr)
      have hZs : ‖lmulPi F Z‖ ≤ s := by
        rw [← hexp1 Z hZr, hZx0]; exact hx1
      have hZx : expA F Z = (((x : ↥L.SOV) : L.EndVˣ) : L.EndV) := hZx0
      have hZU := hrU Z hZr
      obtain ⟨hY'm, hN'm⟩ := hZU.1.2 x hZx.symm
      set p' : ↥L.soW × ↥L.lieU := (⟨L.comprW Z, hY'm⟩, ⟨Z - L.extLieV (L.comprW Z), hN'm⟩)
        with hp'def
      have hTp' : T p' = Z := by rw [hTapp]; exact add_sub_cancel _ _
      -- the `so(W)`-coordinate of `Z` is `Y`
      obtain ⟨g, hg, hgc⟩ := hfac u h'
      have hgZ : expA F (L.comprW Z) = (g : L.EndW) := by
        have := hcomprT p' (by rw [hTp']; exact hZr)
        rw [hTp', hZx] at this
        rw [← this, ← hgc]
        rfl
      have hgY : (g : L.EndW) = expA F (Y : L.EndW) := by
        have h1 := hcomprT (Y, 0) (by
          rw [hTapp]; simpa using hY.trans hsr)
        rw [hTapp, ZeroMemClass.coe_zero, add_zero] at h1
        rw [← hcE (g : L.EndW), ← hg, hh']
        exact h1
      have hYZ : L.comprW Z = (Y : L.EndW) :=
        hinjW _ _ hZU.2.1 (hYW Y hY) (hgZ.trans hgY)
      have hp'A : p' ∈ A s ×ˢ B s := by
        refine ⟨show ‖lmulPi F (L.extLieV (L.comprW Z))‖ ≤ s by rw [hYZ]; exact hY, ?_⟩
        show ‖lmulPi F (Z - L.extLieV (L.comprW Z))‖ ≤ s
        rw [sub_eq_add_neg]
        refine (norm_lmulPi_add_le F _ _).trans (max_le hZs ?_)
        rw [lmulPi_neg, norm_neg, hYZ]; exact hY
      -- the element of `H̄(F)` over `x`
      refine ⟨L.hbarUHEquiv.symm x, ⟨L.lieHCLE.symm p', ?_, ?_⟩,
        ContinuousMulEquiv.apply_symm_apply _ _⟩
      · rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hp'A
      · have hX' := (hRV hp'A).1.2
        rw [hX']
        change L.unitPair (L.uhW x) ((x : ↥L.SOV) : L.EndVˣ) = (_ : L.Amb)
        refine Prod.ext ?_ ?_
        · change L.comprLie (L.asV (((x : ↥L.SOV) : L.EndVˣ) : L.EndV)) =
            expA F (A := L.EndW) (L.fstA ((L.lieHCLE.symm p' : ↥L.lieH) : L.Amb))
          rw [fstA_lieHCLE_symm]
          change L.comprW (((x : ↥L.SOV) : L.EndVˣ) : L.EndV) = expA F (L.comprW Z)
          rw [hgZ, hxv]
          exact hgc
        · change (((x : ↥L.SOV) : L.EndVˣ) : L.EndV) =
            expA F (A := L.EndV) (L.sndA ((L.lieHCLE.symm p' : ↥L.lieH) : L.Amb))
          rw [sndA_lieHCLE_symm]
          change _ = expA F (T p')
          rw [hTp', hZx]
  have hκm : Measurable L.lieHCLE := L.lieHCLE.continuous.measurable
  have hpre : L.lieHCLE ⁻¹' (A s ×ˢ B s) ⊆ UH := fun X hX => by
    have := (hRV hX).1
    simp only [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] at this
    exact this.1
  rw [Measure.map_apply hκm (hAm.prod hBm), hUS _ (hκm (hAm.prod hBm)) hpre, Measure.prod_prod,
    hO𝔥S _ hAm hAO, hO𝔲S _ hBm hBO]
  rw [mul_comm (I.μH _), ← I.μUH_mul, ← hset, hUH,
    show μH.map L.hbarUHEquiv = μH.map L.hbarUHEquiv.toHomeomorph.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply]
  congr 1
  exact (L.hbarUHEquiv.injective.preimage_image Q).symm

/-- **`dX` on `𝔥` is `dY dN` on `so(W) × 𝔲`** (Waldspurger 2010 §1.2, §7.2 against Luo §4): for a
measure `dX` on `𝔥(F)` deduced through `exp` from a Haar measure `dh` of `H̄(F)`
(`IsExpCompatH`) and data of `W1Input` whose measure `d(uh) = du dh` on `U(F)SO(W)(F)` is the image
of `dh` under `H̄(F) ≅ U(F)SO(W)(F)`, the image of `dX` under `𝔥 ≅ so(W) × 𝔲` is `dY dN`: both
are additive Haar measures and they agree on one rectangle of positive finite measure
(`exists_rect_map_lieHCLE`). -/
theorem map_lieHCLE_eq_prod (I : L.W1Input ψ) {μH : Measure ↥L.Hbar} {μ : Measure ↥L.lieH}
    (hμ : L.IsExpCompatH μH μ) (hUH : I.μUH = μH.map L.hbarUHEquiv) :
    μ.map L.lieHCLE = I.μ𝔥.prod I.μ𝔲 := by
  haveI := t2Space_of_moduleTopology F L.EndW
  haveI := t2Space_of_moduleTopology F L.EndV
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieU
  obtain ⟨hW1, _, hW3, hW4, _⟩ := submodule_topology L.soW.toSubmodule
  haveI : LocallyCompactSpace ↥L.soW := hW1
  haveI : SigmaCompactSpace ↥L.soW := hW3
  haveI : SecondCountableTopology ↥L.soW := hW4
  obtain ⟨_, _, _, _, _⟩ := submodule_topology L.lieH
  haveI := I.h𝔥.1
  haveI := I.h𝔲.1
  haveI := hμ.1
  haveI : (μ.map L.lieHCLE).IsAddHaarMeasure := L.lieHCLE.isAddHaarMeasure_map μ
  obtain ⟨R, -, hR0, hRtop, hReq⟩ := L.exists_rect_map_lieHCLE I hμ hUH
  exact addHaar_eq_of_measure_eq _ _ hR0 hRtop hReq

end Rect

/-! ## The data of Waldspurger 2010 §7.2 for an arbitrary Luo datum -/

section Exists

variable {L}

/-- **A `W1Input` with the measures of `J^Lie`**: for every Luo datum, every Haar measure `dg` on
`G(F) = SO(V)(F)`, every Haar measure `dh` on `H̄(F)` and every family of measures `ν(T) dY` on the
Lie algebras of the tori of `𝒯` deduced through `exp` from the measures of total mass `1`, there are
data of Waldspurger 2010 §7.2 with `ξ_i = 1`, these `dg` and `ν(T) dY`, and the measure
`d(uh) = du dh` on `U(F)SO(W)(F)` equal to the image of `dh` under `H̄(F) ≅ U(F)SO(W)(F)`.
The Haar measure `du` of `U(F)` is arbitrary; `dh` on `SO(W)(F)` is then fixed by `d(uh) = du dh`;
`dY`, `dN` are deduced from `dh`, `du` through `exp` (Waldspurger 2010 §1.2); the quotient
measure is the Weil measure; the lattice data are those of `exists_lattice_data`. -/
theorem exists_w1Input (ψ : NontrivialAddChar F) (μG : Measure ↥L.SOV) [μG.IsHaarMeasure]
    (μH : Measure ↥L.Hbar) [μH.IsHaarMeasure]
    (μT : ∀ T : L.W1Torus, Measure ↥(L.lieTorusW T.val))
    (hμT : ∀ T : L.W1Torus, L.IsExpCompatTW T.val (μT T)) :
    ∃ I : L.W1Input ψ, I.ξc = (fun _ => 1) ∧ I.μG = μG ∧ I.μUH = μH.map L.hbarUHEquiv ∧
      I.μT = μT := by
  -- the Haar measures on `U(F)`, `H(F)` and `U(F)SO(W)(F)` with `d(uh) = du dh`
  set μUH : Measure ↥L.UHbar := μH.map L.hbarUHEquiv
  obtain ⟨μUH₁, hμUH₁, hprod₁⟩ := L.exists_haar_UHbar_prod
    (Measure.haar : Measure ↥L.Ubar) (Measure.haar : Measure ↥L.Hbar')
  have := hμUH₁
  set c : NNReal := Measure.haarScalarFactor μUH μUH₁
  have hc : μUH = c • μUH₁ := Measure.isMulLeftInvariant_eq_smul μUH μUH₁
  have hc0 : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μUH μUH₁).ne'
  set μH' : Measure ↥L.Hbar' := (c : ENNReal) • Measure.haar
  have hμH' : μH'.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ (by simpa using hc0) ENNReal.coe_ne_top
  have hprod : ∀ φ : ↥L.UHbar → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ x ∂μUH = ∫ u, ∫ h, φ (Subgroup.inclusion L.Ubar_le_UHbar u *
        Subgroup.inclusion L.Hbar'_le_UHbar h) ∂μH' ∂(Measure.haar : Measure ↥L.Ubar) := by
    intro φ hφ hφc
    rw [hc, integral_smul_nnreal_measure, hprod₁ φ hφ hφc, NNReal.smul_def, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [μH']
    rw [integral_smul_measure, ENNReal.coe_toReal]
  obtain ⟨m, hm⟩ := L.exists_isWeilMeasure_UHbar μG μUH
  obtain ⟨μ𝔥, hμ𝔥⟩ := L.exists_isAddHaarMeasure_soW_eq_expA_image μH'
  obtain ⟨μ𝔲, hμ𝔲⟩ := L.exists_isAddHaarMeasure_lieU_eq_expA_image
    (Measure.haar : Measure ↥L.Ubar)
  obtain ⟨ϖ, R0, cZ, hϖ, hR0, hcZ, hRl⟩ := L.exists_lattice_data
  exact ⟨{
    ξc := fun _ => 1
    ξc_ne := fun _ => one_ne_zero
    ϖ := ϖ
    hϖ := hϖ
    R0 := R0
    hR0 := hR0
    cZ := cZ
    cZ_ne := hcZ
    hR := hRl
    μG := μG
    μG_haar := inferInstance
    μU := Measure.haar
    μU_haar := inferInstance
    μH := μH'
    μH_haar := hμH'
    μUH := μUH
    μUH_haar := inferInstance
    μUH_prod := hprod
    m := m
    hm := hm
    μ𝔥 := μ𝔥
    h𝔥 := hμ𝔥
    μ𝔲 := μ𝔲
    h𝔲 := hμ𝔲
    μT := μT
    hμT := hμT }, rfl, rfl, rfl, rfl⟩

/-- **The measures of `J^Lie` are those of Waldspurger 2010 §7.2, with constant `1`**: for a Haar
measure `dh` on `H̄(F)` and the measure `dX` on `𝔥(F)` deduced from it through `exp` (Luo §4,
`IsExpCompatH`), the data of `exists_w1Input` satisfy `dX = dY dN` under `𝔥 ≅ so(W) × 𝔲`
(`map_lieHCLE_eq_prod`). -/
theorem exists_w1Input_map_lieHCLE (ψ : NontrivialAddChar F) (μG : Measure ↥L.SOV)
    [μG.IsHaarMeasure] (μH : Measure ↥L.Hbar) [μH.IsHaarMeasure] {μ : Measure ↥L.lieH}
    (hμ : L.IsExpCompatH μH μ) (μT : ∀ T : L.W1Torus, Measure ↥(L.lieTorusW T.val))
    (hμT : ∀ T : L.W1Torus, L.IsExpCompatTW T.val (μT T)) :
    ∃ I : L.W1Input ψ, I.ξc = (fun _ => 1) ∧ I.μG = μG ∧ I.μUH = μH.map L.hbarUHEquiv ∧
      I.μT = μT ∧ μ.map L.lieHCLE = I.μ𝔥.prod I.μ𝔲 := by
  obtain ⟨I, h1, h2, h3, h4⟩ := exists_w1Input ψ μG μH μT hμT
  exact ⟨I, h1, h2, h3, h4, L.map_lieHCLE_eq_prod I hμ h3⟩

end Exists

end LuoDatum

end GSpinGGP
