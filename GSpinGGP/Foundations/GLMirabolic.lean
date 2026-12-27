/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing

/-!
# The mirabolic subgroup of `GL_{n+1}`

`glMirabolic n K` is the group of the invertible matrices of size `n + 1` with last row
`(0, …, 0, 1)`: in the basis `e₀, …, eₙ` of `K^{n+1}`, the `g` preserving `U = ⟨e₀, …, e_{n−1}⟩`
and acting trivially on `K^{n+1}/U` (I. N. Bernstein, A. V. Zelevinsky, *Representations of the
group `GL(n, F)`, where `F` is a non-archimedean local field*, Russian Math. Surveys 31
(1976)).  It is Tau Ceti's `columnRowFixingSubgroup` for the last row.  Any field `K`.
-/

noncomputable section

open Matrix TauCeti

namespace GSpinGGP

variable {n : ℕ} {K : Type*} [Field K]

variable (n K) in
/-- **The mirabolic subgroup** of `GL_{n+1}(K)`: the matrices with last row `(0, …, 0, 1)`.
Unified: any field. -/
abbrev glMirabolic : Subgroup (GL (Fin (n + 1)) K) := columnRowFixingSubgroup K ∅ {Fin.last n}

theorem mem_glMirabolic_iff {g : GL (Fin (n + 1)) K} : g ∈ glMirabolic n K ↔
    ∀ j, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) j =
      if j = Fin.last n then 1 else 0 := by
  simp [mem_columnRowFixingSubgroup_iff, Matrix.one_apply, eq_comm]

end GSpinGGP
