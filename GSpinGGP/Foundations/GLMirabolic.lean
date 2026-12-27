/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Mirabolic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# The mirabolic subgroup of `GL_{n+1}`

`glMirabolic n K` is the group of the invertible matrices of size `n + 1` with last row
`(0, …, 0, 1)`: in the basis `e₀, …, eₙ` of `K^{n+1}`, the `g` preserving `U = ⟨e₀, …, e_{n−1}⟩`
and acting trivially on `K^{n+1}/U` (I. N. Bernstein, A. V. Zelevinsky, *Representations of the
group `GL(n, F)`, where `F` is a non-archimedean local field*, Russian Math. Surveys 31
(1976)).  For `n = 1` it is Tau Ceti's `GL2Mirabolic` (`glMirabolic_one`).  Any field `K`.
-/

noncomputable section

open Matrix TauCeti

namespace GSpinGGP

variable {n : ℕ} {K : Type*} [Field K]

variable (n K) in
/-- **The mirabolic subgroup** of `GL_{n+1}(K)`: the matrices with last row `(0, …, 0, 1)`.
Unified: any field. -/
def glMirabolic : Subgroup (GL (Fin (n + 1)) K) where
  carrier := {g | Pi.single (Fin.last n) 1 ᵥ* (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
    Pi.single (Fin.last n) 1}
  one_mem' := vecMul_one _
  mul_mem' := fun {g h} hg hh => by
    change _ ᵥ* (g.val * h.val) = _
    rw [← vecMul_vecMul, show _ ᵥ* g.val = _ from hg, show _ ᵥ* h.val = _ from hh]
  inv_mem' := fun {g} hg => by
    change _ ᵥ* (g⁻¹).val = _
    conv_lhs => rw [← show _ ᵥ* g.val = _ from hg]
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]

theorem mem_glMirabolic_iff {g : GL (Fin (n + 1)) K} : g ∈ glMirabolic n K ↔
    ∀ j, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) j =
      if j = Fin.last n then 1 else 0 := by
  change _ ᵥ* g.val = _ ↔ _
  rw [single_one_vecMul, funext_iff]
  exact forall_congr' fun j => by rw [Pi.single_apply]; rfl

/-- The upper unitriangular matrices lie in the mirabolic subgroup. -/
theorem upperUnitriangularGroup_le_glMirabolic :
    upperUnitriangularGroup (Fin (n + 1)) K ≤ glMirabolic n K := fun g hg => by
  have hg' := (isUpperUnitriangular_def _).1 (UpperUnitriangularGroup.mem_iff.1 hg)
  refine mem_glMirabolic_iff.2 fun j => ?_
  split_ifs with h
  · rw [h, hg'.2]
  · exact hg'.1 (lt_of_le_of_ne (Fin.le_last j) h)

theorem glMirabolic_one : glMirabolic 1 K = GL2Mirabolic K := by
  ext g
  rw [mem_glMirabolic_iff, Fin.forall_fin_two]
  rfl

end GSpinGGP
