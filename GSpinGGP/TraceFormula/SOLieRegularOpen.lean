/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SkewRegularOpen
import GSpinGGP.TraceFormula.W1Lie

/-!
# The regular semisimple sets of centralizers in `so(W)` and `so(V)` are open

For a Luo datum `L` and a semisimple `X` in `so(W)` (resp. `so(V)`), the regular semisimple set of
the centralizer `so(W)_X` (resp. `so(V)_X`) is open (`isOpen_setOf_isRegularSS_lieCentralizer_soW`,
`isOpen_setOf_isRegularSS_lieCentralizer_soV`): `isOpen_setOf_isRegularSS_lieCentralizer_of_skew`
for `End W = End W` and `End V = End V`.

* `isOpen_setOf_isRegularSS_soW`: the regular semisimple set of `so(W)` is open in `so(W)`.
* `exists_isRegularSS_soW`, `exists_isRegularSS_soV`: `so(W)` and `so(V)` contain a regular
  semisimple element (`exists_isRegularSS_of_skew`).
* `LuoDatum.mem_SOu_iff`, `conjAlgEquiv_mem_SOu_iff`: membership in `SO(Q)`, and its transport
  along an isometry.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section Isometry

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {U U' : Type*} [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']
  {Q : QuadraticForm K U} {Q' : QuadraticForm K U'} (e : Q.IsometryEquiv Q')

omit [Invertible (2 : K)] in
/-- `u ∈ SO(Q)` iff `u` preserves `Q` and has determinant `1`. -/
theorem LuoDatum.mem_SOu_iff {u : (Module.End K U)ˣ} :
    u ∈ LuoDatum.SOu Q ↔
      (∀ x, Q ((u : Module.End K U) x) = Q x) ∧ LinearMap.det (u : Module.End K U) = 1 :=
  Iff.rfl

/-- Conjugation by an isometry `e : (U, Q) ≅ (U', Q')` matches `SO(Q)` with `SO(Q')`. -/
theorem conjAlgEquiv_mem_SOu_iff [FiniteDimensional K U]
    {u : (Module.End K U)ˣ} {v : (Module.End K U')ˣ}
    (h : (v : Module.End K U') = e.toLinearEquiv.conjAlgEquiv K (u : Module.End K U)) :
    v ∈ LuoDatum.SOu Q' ↔ u ∈ LuoDatum.SOu Q := by
  rw [LuoDatum.mem_SOu_iff, LuoDatum.mem_SOu_iff, h, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.det_conj]
  refine and_congr_left fun _ => ⟨fun H x => ?_, fun H y => ?_⟩
  · have := H (e x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rwa [show e.toLinearEquiv.symm (e x) = x from e.symm_apply_apply x,
      show Q' (e.toLinearEquiv _) = Q _ from e.map_app _, e.map_app] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show Q' (e.toLinearEquiv _) = Q _ from e.map_app _, H]
    conv_rhs => rw [← e.apply_symm_apply y]
    exact (e.map_app _).symm

end Isometry

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-- `End W` (the type synonym) as `Module.End F W`, an algebra isomorphism (the identity). -/
def endWAlgEquiv : L.EndW ≃ₐ[F] Module.End F L.W := AlgEquiv.refl

/-- `End V` (the type synonym) as `Module.End F V`, an algebra isomorphism (the identity). -/
def endVAlgEquiv : L.EndV ≃ₐ[F] Module.End F L.V := AlgEquiv.refl

theorem mem_soW_iff_isSkewAdjoint (Y : L.EndW) :
    Y ∈ L.soW ↔ (bform L.QW).IsSkewAdjoint (L.endWAlgEquiv Y) := by
  change L.asW Y ∈ (bform L.QW).skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule]
  rfl

theorem mem_soV_iff_isSkewAdjoint (Y : L.EndV) :
    Y ∈ L.soV ↔ (bform L.QV).IsSkewAdjoint (L.endVAlgEquiv Y) := by
  change L.asV Y ∈ (bform L.QV).skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule]
  rfl

/-- **The regular semisimple set of `so(W)_X` is open**, for every semisimple `X ∈ so(W)`
(`isOpen_setOf_isRegularSS_lieCentralizer_of_skew`). -/
theorem isOpen_setOf_isRegularSS_lieCentralizer_soW {X : L.EndW} (hX : X ∈ L.soW)
    (hss : IsSS F X) :
    IsOpen {Z : ↥(lieCentralizer L.soW X) | IsRegularSS (lieCentralizer L.soW X) (Z : L.EndW)} :=
  isOpen_setOf_isRegularSS_lieCentralizer_of_skew L.nondeg L.endWAlgEquiv
    L.mem_soW_iff_isSkewAdjoint hX hss

/-- **The regular semisimple set of `so(V)_X` is open**, for every semisimple `X ∈ so(V)`
(`isOpen_setOf_isRegularSS_lieCentralizer_of_skew`). -/
theorem isOpen_setOf_isRegularSS_lieCentralizer_soV {X : L.EndV} (hX : X ∈ L.soV)
    (hss : IsSS F X) :
    IsOpen {Z : ↥(lieCentralizer L.soV X) | IsRegularSS (lieCentralizer L.soV X) (Z : L.EndV)} :=
  isOpen_setOf_isRegularSS_lieCentralizer_of_skew L.isNondeg_QV L.endVAlgEquiv
    L.mem_soV_iff_isSkewAdjoint hX hss

/-- **The regular semisimple set of `so(W)` is open in `so(W)`.** -/
theorem isOpen_setOf_isRegularSS_soW :
    IsOpen {Y : ↥L.soW | IsRegularSS L.soW (Y : L.EndW)} := by
  have h0 : lieCentralizer L.soW (0 : L.EndW) = L.soW := lieCentralizer_zero L.soW
  have hop := L.isOpen_setOf_isRegularSS_lieCentralizer_soW (zero_mem L.soW) (isSS_zero F)
  let e : ↥L.soW ≃ₜ ↥(lieCentralizer L.soW (0 : L.EndW)) :=
    { toFun := fun Y => ⟨Y.val, by rw [h0]; exact Y.property⟩
      invFun := fun Y => ⟨Y.val, (mem_lieCentralizer.mp Y.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk (fun x => by rw [h0]; exact x.property)
      continuous_invFun := continuous_subtypeVal.subtype_mk
        (fun x => (mem_lieCentralizer.mp x.property).1) }
  have hpre : {Y : ↥L.soW | IsRegularSS L.soW (Y : L.EndW)} =
      e ⁻¹' {Z : ↥(lieCentralizer L.soW (0 : L.EndW)) |
        IsRegularSS (lieCentralizer L.soW (0 : L.EndW)) (Z : L.EndW)} := by
    ext Y
    change IsRegularSS L.soW (Y : L.EndW) ↔
      IsRegularSS (lieCentralizer L.soW (0 : L.EndW)) (Y : L.EndW)
    rw [h0]
  rw [hpre]
  exact hop.preimage e.continuous

/-- **A regular semisimple element exists in `so(W)`** (`exists_isRegularSS_of_skew`). -/
theorem exists_isRegularSS_soW : ∃ X ∈ L.soW, IsRegularSS L.soW X :=
  exists_isRegularSS_of_skew L.nondeg L.endWAlgEquiv L.mem_soW_iff_isSkewAdjoint

/-- **A regular semisimple element exists in `so(V)`** (`exists_isRegularSS_of_skew`). -/
theorem exists_isRegularSS_soV : ∃ X ∈ L.soV, IsRegularSS L.soV X :=
  exists_isRegularSS_of_skew L.isNondeg_QV L.endVAlgEquiv L.mem_soV_iff_isSkewAdjoint

end LuoDatum

end GSpinGGP
