/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# Elements of `gspin(V)` preserving a weight filtration have weight `≥ 0`

Let `Vf` be a self-dual weight filtration of a nondegenerate quadratic space `V` (`IsWtFil`), with
the induced weight filtration `C(V)_{≥j}` of the Clifford algebra (`wtFil`).

* `exists_sub_algebraMap_mem_wtFil_of_contractLeft`: the leading-term step of
  `exists_sub_algebraMap_mem_wtFil`, with its hypothesis on `x` replaced by the only property used:
  contraction with `polar(v, ·)`, `v ∈ V_{≥w}`, raises the weight `m` of `x` to `m + w + 1`.
* `mem_wtFil_zero_of_mem_gspin`: an `X ∈ gspin(V)` whose action `ad X` on `V` preserves the
  filtration has weight `≥ 0` (the Lie-algebra form of "the parabolic subalgebra has weight `≥ 0`";
  the group form for `N_F` is `sub_one_mem_wtFil_of_mem_flagUnip`).  Here
  `polar(v, ·) ⌋ X = ι(v) X − X ι(v) = −ι(ad X v)` has weight `≥ w`, which is `≥ m + w + 1` as
  long as `m ≤ −1`; iterating from the bottom weight gives `X = c + (weight ≥ 0)`.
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

/-- **Leading-term step, contraction form.**  With `V` nondegenerate and the filtration self-dual,
an `x` such that `polar(v, ·) ⌋ x` has weight `≥ m + w + 1` for every `v ∈ V_{≥w}` is a scalar
modulo weight `≥ m + 1`. -/
theorem exists_sub_algebraMap_mem_wtFil_of_contractLeft [Module.Finite K V] (hQ : IsNondeg Q)
    {N : ℕ} (hV : IsWtFil Q Vf N) (hdual : ∀ w, (bform Q).orthogonal (Vf (w + 1)) ≤ Vf (-w))
    {x : CliffordAlgebra Q} {m : ℤ}
    (hx : ∀ w, ∀ v ∈ Vf w,
      contractLeft (QuadraticMap.polarBilin Q v) x ∈ wtFil Q Vf (m + w + 1)) :
    ∃ c : K, x - algebraMap K _ c ∈ wtFil Q Vf (m + 1) := by
  classical
  obtain ⟨s, b, wt, hb, hcoord⟩ := exists_adapted_basis hV.anti (N + 1)
    (hV.top _ (by push_cast; omega)) (hV.bot _ (by push_cast; omega))
  have : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hX : ∀ i, contractLeft (b.coord i) (equivExterior Q x) ∈
      wtFil (0 : QuadraticForm K V) Vf (m - wt i + 1) := by
    intro i
    obtain ⟨w0, hw0⟩ := ((bform Q).toDual hQ).surjective (b.coord i)
    have hpol : QuadraticMap.polarBilin Q ((⅟2 : K) • w0) = b.coord i := by
      rw [← hw0]
      ext y
      change _ = bform Q w0 y
      rw [QuadraticMap.polarBilin_apply_apply,
        polar_eq_two_mul_bform, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_invOf_self, one_mul]
    have hu : (⅟2 : K) • w0 ∈ Vf (-wt i) := by
      refine Submodule.smul_mem _ _ (hdual (wt i) ?_)
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro n hn
      rw [bform_comm]
      have : bform Q w0 n = b.coord i n := by rw [← hw0]; rfl
      rw [this]
      exact hcoord i (wt i + 1) (by omega) n hn
    rw [← hpol]
    simp only [equivExterior, changeFormEquiv_apply]
    rw [← changeForm_contractLeft]
    have h2 := equivExterior_mem_wtFil hV (hx _ _ hu)
    simp only [equivExterior, changeFormEquiv_apply] at h2
    exact wtFil_anti (le_of_eq (by ring)) h2
  obtain ⟨r, hr⟩ := exterior_sub_algebraMap_mem_wtFil b wt hb hcoord _ hX
  refine ⟨r, ?_⟩
  have := equivExterior_symm_mem_wtFil hV hr
  rwa [map_sub, LinearEquiv.symm_apply_apply, show (equivExterior Q).symm (algebraMap K _ r) =
    algebraMap K _ r by simp [equivExterior, changeFormEquiv_symm]] at this

/-- **An element of `gspin(V)` whose action on `V` preserves the weight filtration has weight
`≥ 0`** in `C(V)` (`V` nondegenerate, the filtration self-dual).  For `v ∈ V_{≥w}`,
`polar(v, ·) ⌋ X = −ι(ad X v)` has weight `≥ w`; so for `X` of weight `≥ m` with `m ≤ −1` the
leading-term step (`exists_sub_algebraMap_mem_wtFil_of_contractLeft`) gives
`X = c + (weight ≥ m + 1)`, and iterating from the bottom weight gives weight `≥ 0`. -/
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
  have hup : ∀ k : ℕ, X ∈ wtFil Q Vf (-k) → X ∈ wtFil Q Vf 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro _
      obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_wtFil_of_contractLeft hQ hV hdual
        (m := -((k + 1 : ℕ) : ℤ)) (hcon _ (by omega))
      refine ih ?_
      have hc' : X - algebraMap K _ c ∈ wtFil Q Vf (-k) :=
        wtFil_anti (le_of_eq (by push_cast; ring)) hc
      simpa using add_mem hc' (algebraMap_mem_wtFil (Q := Q) (Vf := Vf) c
        (by omega : -(k : ℤ) ≤ 0))
  obtain ⟨j, hj⟩ := exists_mem_wtFil (Q := Q) (Vf := Vf) (R := -(N : ℤ))
    (fun v => by rw [hV.top _ le_rfl]; trivial) X
  exact hup (-j).toNat (wtFil_anti (by omega) hj)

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
