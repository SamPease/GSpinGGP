/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# Elements of `gspin(V)` preserving a weight filtration have weight `≥ 0`

Let `Vf` be a self-dual weight filtration of a nondegenerate quadratic space `V` (`IsWtFil`), with
the induced weight filtration `C(V)_{≥j}` of the Clifford algebra (`wtFil`).

* `mem_wtFil_zero_of_mem_gspin`: an `X ∈ gspin(V)` whose action `ad X` on `V` preserves the
  filtration has weight `≥ 0` (the Lie-algebra form of "the parabolic subalgebra has weight `≥ 0`";
  the group form for `N_F` is `sub_one_mem_wtFil_of_mem_flagUnip`).  Here
  `polar(v, ·) ⌋ X = ι(v) X − X ι(v) = −ι(ad X v)` has weight `≥ w`, which is `≥ m + w + 1` as
  long as `m ≤ −1`; iterating from the bottom weight (`mem_wtFil_zero_of_contractLeft`, in
  `Foundations/GSpin.lean`) gives `X = c + (weight ≥ 0)`.
* `mem_of_ι_mem_wtFil`: `ι(y) ∈ C(V)_{≥j}` forces `y ∈ V_{≥j}`.
* `presFil_specP_of_mem_wtFil`, `raisesFil_specP_sub_of_mem_wtFil`: for `g ∈ GSpin(V)` with
  `g, g⁻¹` of weight `≥ 0`, `P(g)` preserves the filtration; if moreover `g − 1` has weight `≥ 1`,
  `P(g) − 1` raises it.
-/

noncomputable section

open CliffordAlgebra Module

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {Vf : ℤ → Submodule K V}

/-- **An element of `gspin(V)` whose action on `V` preserves the weight filtration has weight
`≥ 0`** in `C(V)` (`V` nondegenerate, the filtration self-dual).  For `v ∈ V_{≥w}`,
`polar(v, ·) ⌋ X = −ι(ad X v)` has weight `≥ w`; so for `X` of weight `≥ m` with `m ≤ −1` the
leading-term step (`exists_sub_algebraMap_mem_wtFil_of_contractLeft`) gives
`X = c + (weight ≥ m + 1)`, and iterating from the bottom weight
(`mem_wtFil_zero_of_contractLeft`) gives weight `≥ 0`. -/
theorem mem_wtFil_zero_of_mem_gspin [Module.Finite K V] (hQ : IsNondeg Q) {N : ℕ}
    (hV : IsWtFil Q Vf N) (hdual : ∀ w, (bform Q).orthogonal (Vf (w + 1)) ≤ Vf (-w))
    {X : CliffordAlgebra Q} (hX : X ∈ gspin Q) (hA : PresFil Vf (adV Q X)) :
    X ∈ wtFil Q Vf 0 := by
  have hX0 : X ∈ evenOdd Q 0 := by rw [← even_toSubmodule]; exact hX.1
  -- the contraction by `polar(v, ·)` is `−ι(ad X v)`
  have hcon : ∀ (m : ℤ), m ≤ -1 → ∀ w, ∀ v ∈ Vf w,
      contractLeft (QuadraticMap.polarBilin Q v) X ∈ wtFil Q Vf (m + w + 1) := by
    intro m hm w v hv
    rw [← ι_mul_sub_involute_mul, involute_eq_of_mem_even hX0,
      show ι Q v * X - X * ι Q v = -(X * ι Q v - ι Q v * X) by abel, ← ι_adV hX]
    refine neg_mem (wtFil_anti (show m + w + 1 ≤ w by omega) ?_)
    simpa using ι_mul_mem_wtFil (Q := Q) (hA w v hv)
      (algebraMap_mem_wtFil (Q := Q) (Vf := Vf) (1 : K) (le_refl 0))
  exact mem_wtFil_zero_of_contractLeft hQ hV hdual (fun m hm _ => hcon m hm)

/-- The weight `≥ 0` part of `C(V)` is a subalgebra. -/
def wtFilZeroSubalgebra (Q : QuadraticForm K V) (Vf : ℤ → Submodule K V) :
    Subalgebra K (CliffordAlgebra Q) where
  carrier := wtFil Q Vf 0
  mul_mem' hx hy := by simpa using mul_mem_wtFil hx hy
  add_mem' := add_mem
  algebraMap_mem' r := algebraMap_mem_wtFil r le_rfl

omit [Invertible (2 : K)] in
theorem mem_wtFilZeroSubalgebra {x : CliffordAlgebra Q} :
    x ∈ wtFilZeroSubalgebra Q Vf ↔ x ∈ wtFil Q Vf 0 := Iff.rfl

omit [Invertible (2 : K)] in
/-- `ι(v) ∈ C(V)_{≥w}` for `v ∈ V_{≥w}`. -/
theorem ι_mem_wtFil {w : ℤ} {v : V} (hv : v ∈ Vf w) : ι Q v ∈ wtFil Q Vf w := by
  simpa using ι_mul_mem_wtFil (Q := Q) hv (algebraMap_mem_wtFil (Q := Q) (Vf := Vf) (1 : K) le_rfl)

/-- **A vector of weight `≥ j` in `C(V)` lies in `V_{≥j}`**: `ι(y) ∈ C(V)_{≥j}` forces `y ∈ V_{≥j}`.
In a basis adapted to the filtration, the coordinate `bᵢ*(y)` with `wtᵢ < j` is the scalar
`bᵢ* ⌋ ι(y)`, of weight `≥ j − wtᵢ ≥ 1` (`contractLeft_mem_wtFil`), hence nilpotent, hence `0`. -/
theorem mem_of_ι_mem_wtFil [Module.Finite K V] {N : ℕ} (hV : IsWtFil Q Vf N) {y : V} {j : ℤ}
    (hy : ι Q y ∈ wtFil Q Vf j) : y ∈ Vf j := by
  classical
  obtain ⟨s, b, wt, hb, hcoord⟩ := exists_adapted_basis hV.anti (N + 1)
    (hV.top _ (by push_cast; omega)) (hV.bot _ (by push_cast; omega))
  have : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have h0 : ∀ i, wt i < j → b.coord i y = 0 := by
    intro i hi
    have h := contractLeft_mem_wtFil (Q := Q) (d := b.coord i) (w := -wt i)
      (fun a ha v hv => hcoord i a (by omega) v hv) hy
    rw [contractLeft_ι] at h
    obtain ⟨k, hk⟩ := isNilpotent_of_mem_wtFil_one hV (wtFil_anti (by omega) h)
    rw [← map_pow, ← map_zero (algebraMap K (CliffordAlgebra Q))] at hk
    exact IsNilpotent.eq_zero ⟨k, (algebraMap K (CliffordAlgebra Q)).injective hk⟩
  rw [← b.sum_repr y]
  refine sum_mem fun i _ => ?_
  by_cases hi : wt i < j
  · rw [show b.repr y i = b.coord i y from rfl, h0 i hi, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (hV.anti (by omega) (hb i))

variable [Module.Finite K V] {N : ℕ}

/-- An element `g ∈ GSpin(V)` with `g, g⁻¹` of weight `≥ 0` in `C(V)` preserves the filtration:
`ι(P(g) v) = g ι(v) g⁻¹`. -/
theorem presFil_specP_of_mem_wtFil (hV : IsWtFil Q Vf N) {g : GSpin Q}
    (h1 : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ wtFil Q Vf 0)
    (h2 : (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      wtFil Q Vf 0) :
    PresFil Vf (specP Q g : V →ₗ[K] V) := by
  intro w v hv
  refine mem_of_ι_mem_wtFil hV ?_
  rw [LinearEquiv.coe_coe, ι_specP]
  exact wtFil_anti (le_of_eq (by ring)) (mul_mem_wtFil (mul_mem_wtFil h1 (ι_mem_wtFil hv)) h2)

/-- An element `g ∈ GSpin(V)` with `g − 1` of weight `≥ 1` and `g⁻¹` of weight `≥ 0` acts trivially
on the graded pieces: `P(g) − 1` raises the filtration
(`ι(P(g) v − v) = (g − 1) ι(v) g⁻¹ + ι(v) (g⁻¹ − 1)`, with `g⁻¹ − 1 = −g⁻¹ (g − 1)`). -/
theorem raisesFil_specP_sub_of_mem_wtFil (hV : IsWtFil Q Vf N) {g : GSpin Q}
    (h1 : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1 ∈ wtFil Q Vf 1)
    (h2 : (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      wtFil Q Vf 0) :
    RaisesFil Vf ((specP Q g : V →ₗ[K] V) - LinearMap.id) := by
  intro w v hv
  set a := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set b := (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  have hba : b * a = 1 := Units.inv_mul _
  have hb1 : b - 1 ∈ wtFil Q Vf 1 := by
    have e : b - 1 = -(b * (a - 1)) := by rw [mul_sub, hba, mul_one]; abel
    rw [e]
    exact neg_mem (by simpa using mul_mem_wtFil h2 h1)
  refine mem_of_ι_mem_wtFil hV ?_
  have e : ι Q (((specP Q g : V →ₗ[K] V) - LinearMap.id : V →ₗ[K] V) v) =
      (a - 1) * ι Q v * b + ι Q v * (b - 1) := by
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub, ι_specP]
    noncomm_ring
  rw [e]
  exact add_mem
    (wtFil_anti (le_of_eq (by ring)) (mul_mem_wtFil (mul_mem_wtFil h1 (ι_mem_wtFil hv)) h2))
    (wtFil_anti (le_of_eq (by ring)) (mul_mem_wtFil (ι_mem_wtFil hv) hb1))

end GSpinGGP
