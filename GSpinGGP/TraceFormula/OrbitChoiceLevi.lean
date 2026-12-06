/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitChoiceDescent
import GSpinGGP.GGP.RegularNilpotentConverse
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.GGP.LeviDiagConj
import GSpinGGP.Foundations.QuasiSplitClass

/-!
# The orbit `O_x` along a Levi embedding: the degenerate case

A step towards Thesis Lemma 7.3.1.  Suppose `W ≅ Hᵃ ⊥ W̃` and `V ≅ Hᵇ ⊥ Ṽ` (the first disjunct of
`LeviSpec`), or the same with the two spaces of `d'` exchanged (the second disjunct), and let
`j : W̃ → W` (resp. `Ṽ → W`) be any isometric embedding; its image then has a hyperbolic
orthogonal complement (`equivalent_orthogonal_range_hypForm`, proved by Witt cancellation).  For a
`Γ`-element `t` of `d'` and `μ = GSpin.map j`, `orbitChoice d' t` is regular iff
`orbitChoice d (μ t)` is (`orbitChoice_mem_nilReg_iff_map`, `orbitChoice_mem_nilReg_iff_map_swap`).
So the non-regular value of `orbitChoice` occurs for both or for neither.

Proof: `orbitChoice d x` is regular iff `W'_x` and `V'_x` are quasi-split
(`orbitChoice_mem_nilReg_iff`, from `exists_orbitSpec_of_quasiSplit` and
`nilReg_centralizer_nonempty_imp`); the fixed spaces of `μ(t)` are those of `t` plus hyperbolic
spaces (`W'_{μ t} = j(W̃'_t) ⊥ j(W̃)^⊥`, Witt cancellation for the `V`-side), and adding a
hyperbolic space does not change quasi-splitness (`isQuasiSplitQF_iff_of_formClass_eq`).
-/

noncomputable section

open Module CliffordAlgebra TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- `W'_x` is nondegenerate for semisimple `x`, in Mathlib's sense `QuadraticMap.Nondegenerate`
(`isNondeg_fixedSub_of_isSS`). -/
theorem nondegenerate_QWfix {x : GSpin d.QW}
    (hx : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (d.QWfix x).Nondegenerate :=
  (isNondeg_iff_nondegenerate _).1 (isNondeg_fixedSub_of_isSS d.nondeg x hx)

/-- **`O_x` is a genuine regular orbit iff `W'_x` and `V'_x` are quasi-split**, for
`x ∈ Γ(G,H)` (`exists_orbitSpec_of_quasiSplit`, `orbitChoice_eq_of_orbitSpec`; conversely
`nilReg_centralizer_nonempty_imp`).  Otherwise `orbitChoice d x` is the zero orbit and is not
regular. -/
theorem orbitChoice_mem_nilReg_iff {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    orbitChoice d x ∈ NilReg _ _ ↔ IsQuasiSplitQF (d.QWfix x) ∧ IsQuasiSplitQF (d.QVfix x) := by
  refine ⟨fun h => nilReg_centralizer_nonempty_imp d x hx.1 ⟨_, h⟩, fun ⟨hW, hV⟩ => ?_⟩
  obtain ⟨O, hO, hX⟩ := d.exists_orbitSpec_of_quasiSplit x hx.1
    (movedPartAbelian_of_isGammaElt d x hx) hW hV
  rw [d.orbitChoice_eq_of_orbitSpec hx hO hX]
  exact hO

/-- **The degenerate case of the orbit choice along a Levi embedding** (a step towards Thesis
Lemma 7.3.1): for `W ≅ Hᵃ ⊥ W̃`, `V ≅ Hᵇ ⊥ Ṽ` (as in the first disjunct of `LeviSpec`), any
isometric embedding `j : W̃ → W` and `t ∈ Γ(G̃,H̃)`, `orbitChoice d' t` is regular iff
`orbitChoice d (μ t)` is, `μ = GSpin.map j`.  Here `W'_{μt} ≅ W̃'_t ⊥ Hᵃ`
(`equivalent_fixedSub_map_hypForm`) and `V'_{μt} ≅ Ṽ'_t ⊥ Hᵇ` (Witt cancellation of `W̃` in
`Hᵃ ⊥ W̃ ⊥ Z ≅ V ≅ Hᵇ ⊥ W̃ ⊥ Z̃`). -/
theorem orbitChoice_mem_nilReg_iff_map {d' : GGPData F} {a b : ℕ}
    (hW : Nonempty (d.QW.IsometryEquiv ((hypForm F a).prod d'.QW)))
    (hV : Nonempty (d.QV.IsometryEquiv ((hypForm F b).prod d'.QV)))
    (j : d'.QW →qᵢ d.QW) {t : ↥(GSpin d'.QW)} (ht : d'.IsGammaElt t) :
    orbitChoice d' t ∈ NilReg _ _ ↔ orbitChoice d (GSpin.map j d'.nondeg t) ∈ NilReg _ _ := by
  have hμ : d.IsGammaElt (GSpin.map j d'.nondeg t) := (isGammaElt_map_iff j t).2 ht
  rw [d'.orbitChoice_mem_nilReg_iff ht, d.orbitChoice_mem_nilReg_iff hμ]
  set x := GSpin.map j d'.nondeg t
  have n1 := d'.nondegenerate_QWfix ht.1
  have n2 := d.nondegenerate_QWfix hμ.1
  have nW := (isNondeg_iff_nondegenerate _).1 d.nondeg
  have nW' := (isNondeg_iff_nondegenerate _).1 d'.nondeg
  have nZ := d.nondegenerate_QZ
  have nZ' := d'.nondegenerate_QZ
  have cW : formClass (d.QWfix x) n2 = a • hyperbolicClass F + formClass (d'.QWfix t) n1 := by
    rw [add_comm, ← formClass_hypForm, ← formClass_prod _ n1 _ (nondegenerate_hypForm a),
      formClass_eq_iff]
    exact equivalent_fixedSub_map_hypForm j d'.nondeg t hW
  have cQW : formClass d.QW nW = a • hyperbolicClass F + formClass d'.QW nW' := by
    rw [← formClass_hypForm, ← formClass_prod _ (nondegenerate_hypForm a), formClass_eq_iff]
    exact hW
  have cQV : formClass d.QW nW + formClass d.QZ nZ =
      b • hyperbolicClass F + (formClass d'.QW nW' + formClass d'.QZ nZ') := by
    rw [← formClass_prod, ← formClass_prod, ← formClass_hypForm,
      ← formClass_prod _ (nondegenerate_hypForm b), formClass_eq_iff]
    exact hV
  have key : a • hyperbolicClass F + formClass d.QZ nZ =
      b • hyperbolicClass F + formClass d'.QZ nZ' := by
    apply add_left_cancel (a := formClass d'.QW nW')
    rw [show formClass d'.QW nW' + (a • hyperbolicClass F + formClass d.QZ nZ) =
      formClass d.QW nW + formClass d.QZ nZ by rw [cQW]; abel, cQV]
    abel
  have cV : formClass (d.QVfix x) (n2.prod nZ) =
      b • hyperbolicClass F + formClass (d'.QVfix t) (n1.prod nZ') := by
    rw [formClass_prod _ n2 _ nZ, formClass_prod _ n1 _ nZ', cW,
      show a • hyperbolicClass F + formClass (d'.QWfix t) n1 + formClass d.QZ nZ =
        formClass (d'.QWfix t) n1 + (a • hyperbolicClass F + formClass d.QZ nZ) by abel, key]
    abel
  exact and_congr (isQuasiSplitQF_iff_of_formClass_eq n2 n1 cW).symm
    (isQuasiSplitQF_iff_of_formClass_eq _ _ cV).symm

/-- **The degenerate case of the orbit choice along a swapped Levi embedding**: as
`orbitChoice_mem_nilReg_iff_map`, under the decompositions of the second disjunct of `LeviSpec`
(`W ≅ Hᵃ ⊥ Ṽ`, `V ≅ Hᵇ ⊥ W̃`), `j : Ṽ → W` and `μ = GSpin.map (j ∘ (W̃ ⊆ Ṽ))`.  Here
`W'_{μt} ≅ Ṽ'_t ⊥ Hᵃ` and `V'_{μt} ≅ W̃'_t ⊥ Hᵇ`. -/
theorem orbitChoice_mem_nilReg_iff_map_swap {d' : GGPData F} {a b : ℕ}
    (hW : Nonempty (d.QW.IsometryEquiv ((hypForm F a).prod d'.QV)))
    (hV : Nonempty (d.QV.IsometryEquiv ((hypForm F b).prod d'.QW)))
    (j : d'.QV →qᵢ d.QW) {t : ↥(GSpin d'.QW)} (ht : d'.IsGammaElt t) :
    orbitChoice d' t ∈ NilReg _ _ ↔
      orbitChoice d (GSpin.map (j.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t) ∈
        NilReg _ _ := by
  have hμ : d.IsGammaElt (GSpin.map (j.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
      d'.nondeg t) := (isGammaElt_map_iff _ t).2 ht
  rw [d'.orbitChoice_mem_nilReg_iff ht, d.orbitChoice_mem_nilReg_iff hμ]
  set x := GSpin.map (j.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t
  have hx : x = GSpin.map j d'.nondeg_QV (d'.incl t) :=
    GSpin.map_comp j _ d'.nondeg d'.nondeg_QV t
  have n1 := d'.nondegenerate_QWfix ht.1
  have n2 := d.nondegenerate_QWfix hμ.1
  have nW := (isNondeg_iff_nondegenerate _).1 d.nondeg
  have nW' := (isNondeg_iff_nondegenerate _).1 d'.nondeg
  have nV' := (isNondeg_iff_nondegenerate _).1 d'.nondeg_QV
  have nZ := d.nondegenerate_QZ
  have nZ' := d'.nondegenerate_QZ
  have nI : (d'.QV.comp (fixedSub (d'.incl t)).subtype).Nondegenerate :=
    (d'.QVfixIso t).nondegenerate_iff.mp (n1.prod nZ')
  have cI : formClass (d'.QV.comp (fixedSub (d'.incl t)).subtype) nI =
      formClass (d'.QWfix t) n1 + formClass d'.QZ nZ' := by
    rw [← formClass_prod, formClass_eq_iff]
    exact ⟨(d'.QVfixIso t).symm⟩
  have cW : formClass (d.QWfix x) n2 = a • hyperbolicClass F +
      (formClass (d'.QWfix t) n1 + formClass d'.QZ nZ') := by
    rw [← cI, add_comm, ← formClass_hypForm, ← formClass_prod _ nI _ (nondegenerate_hypForm a),
      formClass_eq_iff]
    have h := equivalent_fixedSub_map_hypForm j d'.nondeg_QV (d'.incl t) hW
    rw [← hx] at h
    exact h
  have cQW : formClass d.QW nW =
      a • hyperbolicClass F + (formClass d'.QW nW' + formClass d'.QZ nZ') := by
    rw [← formClass_prod, ← formClass_hypForm, ← formClass_prod _ (nondegenerate_hypForm a),
      formClass_eq_iff]
    exact hW
  have cQV : formClass d.QW nW + formClass d.QZ nZ =
      b • hyperbolicClass F + formClass d'.QW nW' := by
    rw [← formClass_prod, ← formClass_hypForm, ← formClass_prod _ (nondegenerate_hypForm b),
      formClass_eq_iff]
    exact hV
  have key : a • hyperbolicClass F + formClass d'.QZ nZ' + formClass d.QZ nZ =
      b • hyperbolicClass F := by
    apply add_left_cancel (a := formClass d'.QW nW')
    rw [show formClass d'.QW nW' + (a • hyperbolicClass F + formClass d'.QZ nZ' +
      formClass d.QZ nZ) = formClass d.QW nW + formClass d.QZ nZ by rw [cQW]; abel, cQV]
    abel
  have cV : formClass (d.QVfix x) (n2.prod nZ) =
      b • hyperbolicClass F + formClass (d'.QWfix t) n1 := by
    rw [formClass_prod _ n2 _ nZ, cW, ← key]
    abel
  have e1 := isQuasiSplitQF_iff_of_formClass_eq _ _ cV
  have e2 := isQuasiSplitQF_iff_of_formClass_eq n2 (n1.prod nZ')
    (by rw [cW, formClass_prod _ n1 _ nZ'])
  exact ⟨fun ⟨h1, h2⟩ => ⟨e2.2 h2, e1.2 h1⟩, fun ⟨h1, h2⟩ => ⟨e1.1 h2, e2.1 h1⟩⟩

end GGPData

end GSpinGGP
