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

/-- **A regular semisimple element exists in `so(W)`** (`exists_isRegularSS_of_skew`). -/
theorem exists_isRegularSS_soW : ∃ X ∈ L.soW, IsRegularSS L.soW X :=
  exists_isRegularSS_of_skew L.nondeg L.endWAlgEquiv L.mem_soW_iff_isSkewAdjoint

/-- **A regular semisimple element exists in `so(V)`** (`exists_isRegularSS_of_skew`). -/
theorem exists_isRegularSS_soV : ∃ X ∈ L.soV, IsRegularSS L.soV X :=
  exists_isRegularSS_of_skew L.isNondeg_QV L.endVAlgEquiv L.mem_soV_iff_isSkewAdjoint

end LuoDatum

end GSpinGGP
