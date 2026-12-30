/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# The Iwasawa decomposition of `GL_n`

Let `F` be a non-archimedean local field and `𝒪` its ring of integers.

* `integralGL F n`: the subgroup `GL_n(𝒪)` of `GL_n(F)`; it is compact (`isCompact_integralGL`) and
  open (`isOpen_integralGL`).
* `exists_eq_mul_mem_integralGL`: `GL_n(F) = B(F) GL_n(𝒪)`, `B` the upper triangular subgroup.  This
  is read off from the Iwasawa–Bruhat decomposition `g = u t σ k` of Tau Ceti
  (`exists_eq_mul_diagGL_mul_permutationGL_mul`).

*The three cases.*  Non-archimedean.  Over `ℝ` and `ℂ` the compact subgroup is `O(n)` or `U(n)`; the
decomposition is `TauCeti.iwasawaHomeomorph`.
-/

noncomputable section

open TauCeti Matrix

namespace GSpinGGP

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] (n : ℕ)

/-- `GL_n(𝒪)`, as a subgroup of `GL_n(F)`, for `F` non-archimedean with ring of integers `𝒪`. -/
def integralGL : Subgroup (GL (Fin n) F) :=
  (GeneralLinearGroup.map (NormedField.valuation (K := F)).valuationSubring.subtype).range

variable [LocalField F]

/-- The ring of integers of a non-archimedean local field is compact. -/
private theorem compactSpace_valuationSubring :
    CompactSpace (NormedField.valuation (K := F)).valuationSubring := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  refine isCompact_iff_compactSpace.1 ?_
  convert isCompact_closedBall (0 : F) 1 using 1
  ext x
  simp [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]

/-- `GL_n(𝒪)` is compact. -/
theorem isCompact_integralGL : IsCompact (integralGL F n : Set (GL (Fin n) F)) := by
  let : Valued F NNReal := NormedField.toValued
  have : CompactSpace (Valued.v (R := F)).valuationSubring := compactSpace_valuationSubring F
  exact isCompact_range
    (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring (K := F) (Fin n)).continuous

/-- `GL_n(𝒪)` is open. -/
theorem isOpen_integralGL : IsOpen (integralGL F n : Set (GL (Fin n) F)) := by
  let : Valued F NNReal := NormedField.toValued
  have : CompactSpace (Valued.v (R := F)).valuationSubring := compactSpace_valuationSubring F
  exact (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring
    (K := F) (Fin n)).isOpen_range

variable {F n}

/-- **The Iwasawa decomposition** `GL_n(F) = B(F) GL_n(𝒪)`. -/
theorem exists_eq_mul_mem_integralGL (g : GL (Fin n) F) :
    ∃ b ∈ upperTriangularGroup (Fin n) F, ∃ k ∈ integralGL F n, g = b * k := by
  let : Valued F NNReal := NormedField.toValued
  have : CompactSpace (Valued.v (R := F)).valuationSubring := compactSpace_valuationSubring F
  let A := (Valued.v (R := F)).valuationSubring
  obtain ⟨u, hu, t, σ, _, ⟨k, -, rfl⟩, h⟩ := exists_eq_mul_diagGL_mul_permutationGL_mul (A := A) g
  refine ⟨u * GeneralLinearGroup.diagonal t,
    mul_mem (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)
      (diagGL_mem_upperTriangularGroup t),
    permutationGL σ * GeneralLinearGroup.map A.subtype k,
    mul_mem ⟨permutationGL σ, map_permutationGL _ σ⟩ ⟨k, rfl⟩, ?_⟩
  rw [h, mul_assoc]
  rfl

end GSpinGGP
