/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.WeakCartan
import GSpinGGP.TraceFormula.GoodParabolicOpen
import GSpinGGP.Foundations.GSpinLipschitz

/-!
# The simple roots of `A_min` in `N` (Thesis Lemma 8.3.2(i), (iii))

`P = M N` is the stabilizer of the flag `⟨z_r⟩ ⊂ ⋯ ⊂ ⟨z_r, …, z_1⟩` of `V` and `A_min = A₀ A`
the split torus of `P̄_min = P̄₀ T N̄` (Thesis §8.3). The simple roots of `A_min` in `N` are
`a_{i+1} / a_i` (`1 ≤ i < r`) and, at the junction with `V₀`, the products `a₁ μ` with `μ` the
highest weight of `A₀` in `V₀` (both weights if `V₀` is a hyperbolic plane).

* `exists_rootSubgroup_step`, `exists_rootSubgroup_junction`: explicit one-parameter subgroups
  `u : F → N(F)` for these roots, with `λ(u(t)) = t` and `a⁻¹ u(t) a = u(α(a)⁻¹ t)`; hence `ξ` is
  nontrivial on them (`exists_xi_ne_one`; Thesis Lemma 8.3.2(iii)). They are the Eichler
  transvections `u(t) = 1 + t c ι(v) ι(z_{i+1})` with `v = z_{-i}`, respectively `v = x ∈ V₀`
  (`exists_rootSubgroup`). The thesis cites Luo for the lemma; the explicit subgroups used here
  also give the action of `A_min` on them.
* `exists_rootSubgroup_iota0`, `exists_rootSubgroup_frame_add`, `exists_rootSubgroup_frame_sub`: the
  junction roots for the frame of `V₀` defining `P̄₀`.
* `nRootsLE_iff`, `mem_minConeSO_iff`: `A_min⁺` is cut out in `A₀⁺ A(F)` by the simple roots in `N`
  (Thesis Lemma 8.3.2(i)).
  The root sets are written in coordinates. `N` has the root spaces `z_j ∧ z_{-i}`, `z_i ∧ z_j`
  (`i < j`) and `z_j ∧ x` (`x ∈ V₀`), which gives the list `NRootsLE`; in the characters
  `a_r, …, a_1, t_1, …, t_k` (`a_i` on `z_i`, `t_j` on `u_{-j}`) the positive system of `P_min` is
  the standard one of type `B_{r+k}` (`dim V₀ > 2k`) or `D_{r+k}` (`dim V₀ = 2k`), which gives the
  list `NSimpleRootsLE`. Lean proves that the two lists are equivalent on `A₀⁺ A(F)`
  (`nRootsLE_iff`) and gives a root subgroup of `N` for each element of the second list (sections 2
  and 3); the root system of `A_min` is not defined, so that the lists are `R(A_min, N)` and `Δ_P`
  is this computation and not a Lean statement.

The transvections are in `GSpinGGP.Foundations.GSpinLipschitz`, and part (ii) of the lemma is in
`GSpinGGP.TraceFormula.WeakCartan`. Sections 1 and 2 are unified over local fields; sections 3 and 4
are for `F` `p`-adic where they use `iota0`, `torusZ`, `coneSO`, which are.
-/

noncomputable section

open Module QuadraticMap CliffordAlgebra

namespace GSpinGGP

namespace GGPData

/-! ## 1. One-parameter subgroups of `N` -/

section Algebraic

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-- `λ` on `E(z_{i+1}, v)`. -/
private theorem lam_eq_of_nPart_eq {i : ℕ} (hi : i < d.r) {v : d.V}
    (hv : ∀ k : ℕ, k ≤ d.r → k ≠ i → bform d.QV v (d.zV k) = 0)
    (huv : bform d.QV (d.zV ((i : ℤ) + 1)) v = 0) (h : d.H)
    (hu : d.QV (d.zV ((i : ℤ) + 1)) = 0) (hn : d.nPart h = gspinTransvection d.nondeg_QV hu huv) :
    d.lam h = -(2 * d.ν * bform d.QV v (d.zV i)) := by
  have hz : ∀ k : ℕ, k < d.r → specP d.QV (d.nPart h) (d.zV k) =
      d.zV k - (2 * bform d.QV v (d.zV k)) • d.zV ((i : ℤ) + 1) := fun k hk => by
    rw [hn, specP_gspinTransvection, bform_zV_zV (by rw [abs_le]; constructor <;> omega)
      (by rw [abs_le]; constructor <;> omega), ite_eq_right (by omega)]
    module
  rw [lam, Finset.sum_eq_single ⟨i, hi⟩]
  · rw [hz i hi, map_sub, map_smul, bform_zV_zV (by rw [abs_le]; constructor <;> omega)
      (by rw [abs_le]; constructor <;> omega), bform_zV_zV
      (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega),
      ite_eq_right (by simp only; omega), ite_eq_left (by simp only; omega)]
    simp only [smul_eq_mul]
    ring
  · intro j _ hj
    have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    rw [hz j j.2, hv j (by omega) hj', mul_zero, zero_smul, sub_zero, bform_zV_zV
      (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega),
      ite_eq_right (by omega)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The one-parameter subgroup of `N` along `z_{i+1}` and `v`** (`0 ≤ i < r`), for `v`
orthogonal to `z_{i+1}` and to every `z_k`, `0 ≤ k ≤ r`, except `z_i`:
`u(t) = 1 + t X`, `X = c ι(v) ι(z_{i+1})`, `c = -(2 ν b(v, z_i))⁻¹`. The constant `c` is chosen
so that `λ(u(t)) = t`. -/
private theorem exists_rootSubgroup {i : ℕ} (hi : i < d.r) {v : d.V}
    (hv : ∀ k : ℕ, k ≤ d.r → k ≠ i → bform d.QV v (d.zV k) = 0)
    (hvi : bform d.QV v (d.zV i) ≠ 0) :
    ∃ (u : K → d.N) (X : CliffordAlgebra d.QV),
      (∀ t : K, (((u t : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
        1 + t • X) ∧
      u 0 = 1 ∧ (∀ s t : K, u (s + t) = u s * u t) ∧
      (∀ (t : K) (h : d.H), d.nPart h = u t → d.lam h = t) ∧
      ∀ (a : GSpin d.QV) (α μ : Kˣ),
        specP d.QV a (d.zV ((i : ℤ) + 1)) = (α : K) • d.zV ((i : ℤ) + 1) →
        specP d.QV a v = (μ : K) • v →
        ∀ t : K, a⁻¹ * (u t : GSpin d.QV) * a = u (((α : K) * μ)⁻¹ * t) := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hν : (d.ν : K) ≠ 0 := d.ν.ne_zero
  set c : K := -(2 * d.ν * bform d.QV v (d.zV i))⁻¹ with hc
  have hzv : bform d.QV (d.zV ((i : ℤ) + 1)) v = 0 := by
    rw [bform_comm]
    have := hv (i + 1) hi (by omega)
    rwa [Nat.cast_add, Nat.cast_one] at this
  have hzcv : bform d.QV (d.zV ((i : ℤ) + 1)) (c • v) = 0 := by rw [map_smul, hzv, smul_zero]
  have hu : d.QV (d.zV ((i : ℤ) + 1)) = 0 :=
    d.QV_zV_of_ne_zero (by omega) (by rw [abs_le]; constructor <;> omega)
  obtain ⟨g, hg, hgX, h0, hadd, hconj⟩ :=
    exists_oneParam_gspinTransvection d.nondeg_QV hu hzcv
  have huv : ∀ t : K, bform d.QV (d.zV ((i : ℤ) + 1)) (t • c • v) = 0 := fun t => by
    rw [map_smul, hzcv, smul_zero]
  have hb : ∀ (t : K) (k : ℕ), bform d.QV (t • c • v) (d.zV k) = t * (c * bform d.QV v (d.zV k)) :=
    fun t k => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hvt : ∀ (t : K) (k : ℕ), k ≤ d.r → k ≠ i → bform d.QV (t • c • v) (d.zV k) = 0 :=
    fun t k hk hki => by rw [hb, hv k hk hki, mul_zero, mul_zero]
  have hgN : ∀ t, g t ∈ d.N := fun t => by
    have h1 := d.gspinTransvection_mem_N (v := t • c • v) hi
      (fun k hk hkr => hvt t k hkr hk.ne') hu (huv t)
    rwa [← hg t (huv t)] at h1
  refine ⟨fun t => ⟨g t, hgN t⟩, ι d.QV (c • v) * ι d.QV (d.zV ((i : ℤ) + 1)), ?_, ?_, ?_, ?_, ?_⟩
  · exact hgX
  · exact Subtype.ext h0
  · exact fun s t => Subtype.ext (hadd s t)
  · intro t h hn
    rw [d.lam_eq_of_nPart_eq (v := t • c • v) hi (hvt t) (huv t) h hu (hn.trans (hg t (huv t))),
      hb, hc]
    field_simp
  · intro a α μ hα hμ
    refine hconj a α μ hα ?_
    exact (map_smul (specP d.QV a) c v).trans ((congrArg (c • ·) hμ).trans (smul_comm c (μ : K) v))

end Algebraic

/-! ## 2. The simple roots in `N` and `ξ` (Thesis Lemma 8.3.2(iii)) -/

section LocalFields

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

private theorem continuous_of_coe_eq {u : F → d.N} {X : CliffordAlgebra d.QV}
    (hu : ∀ t, (((u t : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) = 1 + t • X)
    (h0 : u 0 = 1) (hadd : ∀ s t, u (s + t) = u s * u t) : Continuous u := by
  have hinv : ∀ t, (u t)⁻¹ = u (-t) := fun t =>
    inv_eq_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, h0])
  have hc : Continuous fun t : F => 1 + t • X := by fun_prop
  refine Continuous.subtype_mk (Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _) _
  · exact hc.congr fun t => (hu t).symm
  · refine (hc.comp continuous_neg).congr fun t => ?_
    show 1 + (-t) • X = (((u t)⁻¹ : d.N) : GSpin d.QV).1.val
    rw [hinv]
    exact (hu (-t)).symm

/-- **The simple roots `z_i ↦ z_{i+1}`, `1 ≤ i < r`, of `N`** (Thesis Lemma 8.3.2(iii); BP
Lemma 6.6.2(iii), Luo Lemma 2.2.3): a continuous one-parameter subgroup `u : F → N(F)` with
`λ(u(t)) = t`, on which `a` with eigenvalues `a_{i+1}` on `z_{i+1}` and `a_i⁻¹` on `z_{-i}` acts by
`a⁻¹ u(t) a = u((a_i / a_{i+1}) t)`, i.e. through `α(a)⁻¹` for the root `α = a_{i+1} / a_i`.
The statement also holds for `i = 0`, where `z_{-0} = z_0` and it is a case of
`exists_rootSubgroup_junction`. Unified over local fields. -/
theorem exists_rootSubgroup_step {i : ℕ} (hir : i < d.r) :
    ∃ u : F → d.N, Continuous u ∧ u 0 = 1 ∧ (∀ s t : F, u (s + t) = u s * u t) ∧
      (∀ (t : F) (h : d.H), d.nPart h = u t → d.lam h = t) ∧
      ∀ (a : GSpin d.QV) (a_i a_next : Fˣ),
        specP d.QV a (d.zV ((i : ℤ) + 1)) = (a_next : F) • d.zV ((i : ℤ) + 1) →
        specP d.QV a (d.zV (-(i : ℤ))) = (a_i : F)⁻¹ • d.zV (-(i : ℤ)) →
        ∀ t : F, a⁻¹ * (u t : GSpin d.QV) * a = u ((a_i : F) / a_next * t) := by
  have hb : ∀ k : ℕ, k ≤ d.r → bform d.QV (d.zV (-(i : ℤ))) (d.zV k) =
      if k = i then (d.ν : F) else 0 := fun k hk => by
    rw [bform_zV_zV (by rw [abs_le]; constructor <;> omega)
      (by rw [abs_le]; constructor <;> omega)]
    exact if_congr (by omega) rfl rfl
  obtain ⟨u, X, hX, h0, hadd, hlam, hconj⟩ := d.exists_rootSubgroup hir
    (v := d.zV (-(i : ℤ))) (fun k hk hki => by rw [hb k hk, ite_eq_right hki])
    (by rw [hb i hir.le, ite_eq_left rfl]; exact d.ν.ne_zero)
  refine ⟨u, d.continuous_of_coe_eq hX h0 hadd, h0, hadd, hlam, fun a a_i a_next h1 h2 t => ?_⟩
  rw [hconj a a_next a_i⁻¹ h1 (by rw [h2, Units.val_inv_eq_inv_val]) t, Units.val_inv_eq_inv_val,
    mul_inv, inv_inv, div_eq_inv_mul]

/-- **The simple roots of `N` at the junction of `z_1` and `V₀`** (Thesis Lemma 8.3.2(iii); BP
Lemma 6.6.2(iii), Luo Lemma 2.2.3): for `x ∈ V` orthogonal to `z_1, …, z_r` with `b(x, z₀) ≠ 0`, a
continuous one-parameter subgroup `u : F → N(F)` with `λ(u(t)) = t`, on which `a` with eigenvalues
`a₁` on `z_1` and `μ` on `x` acts by `a⁻¹ u(t) a = u((a₁ μ)⁻¹ t)`, i.e. through `α(a)⁻¹` for the
root `α = a₁ μ`. Unified over local fields. -/
theorem exists_rootSubgroup_junction (hr : 1 ≤ d.r) {x : d.V}
    (hx : ∀ k : ℕ, 1 ≤ k → k ≤ d.r → bform d.QV x (d.zV k) = 0)
    (hx0 : bform d.QV x (d.zV 0) ≠ 0) :
    ∃ u : F → d.N, Continuous u ∧ u 0 = 1 ∧ (∀ s t : F, u (s + t) = u s * u t) ∧
      (∀ (t : F) (h : d.H), d.nPart h = u t → d.lam h = t) ∧
      ∀ (a : GSpin d.QV) (a₁ μ : Fˣ), specP d.QV a (d.zV 1) = (a₁ : F) • d.zV 1 →
        specP d.QV a x = (μ : F) • x →
        ∀ t : F, a⁻¹ * (u t : GSpin d.QV) * a = u (((a₁ : F) * μ)⁻¹ * t) := by
  obtain ⟨u, X, hX, h0, hadd, hlam, hconj⟩ := d.exists_rootSubgroup (i := 0) hr (v := x)
    (fun k hk hk0 => hx k (by omega) hk) (by simpa using hx0)
  exact ⟨u, d.continuous_of_coe_eq hX h0 hadd, h0, hadd, hlam,
    fun a a₁ μ h1 h2 t => hconj a a₁ μ (by simpa using h1) h2 t⟩

/-- **`ξ` is nontrivial on each one-parameter subgroup with `λ(u(t)) = t`** (Thesis
Lemma 8.3.2(iii)), in particular on those of `exists_rootSubgroup_step` and
`exists_rootSubgroup_junction`. Unified over local fields. -/
theorem exists_xi_ne_one {u : F → d.N}
    (hu : ∀ (t : F) (h : d.H), d.nPart h = u t → d.lam h = t) {ψ : AddChar F Circle} (hψ : ψ ≠ 1) :
    ∃ t : F, d.xi ψ ⟨d.inr (u t), d.inr_mem_H (u t).2⟩ ≠ 1 := by
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
  have hl : d.lam ⟨d.inr (u t), d.inr_mem_H (u t).2⟩ = t := hu t _ (d.nPart_inr _)
  refine ⟨t, fun h => ht ?_⟩
  rw [xi, hl] at h
  exact Circle.coe_eq_one.1 h

end LocalFields

/-! ## 3. The junction roots for the frame of `V₀`

The eigenvectors `x ∈ V₀` of `A₀` with `b(x, z₀) ≠ 0` for which `a₁ μ` is a simple root:
`x = z₀` if `V₀` is anisotropic; `x = u₁ = w₀ + w₁` otherwise; and, if `V₀` is a hyperbolic plane,
also `x = w₀ - w₁`. -/

section Frame

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

open WeakCartan

/-- The junction root subgroup of an eigenvector `x ∈ V₀`, `b(x, z₀) ≠ 0`, and the action of
`a = a(τ) (m ⊕ 1)`, `m x = μ x`: through `α(a)⁻¹`, `α = τ_0 μ` (Thesis Lemma 8.3.2(iii)).  With
`x = z₀`, `m = 1`, `μ = 1` it covers the case of `V₀` anisotropic.  For `F` `p`-adic because
`iota0`, `torusZ` and `extV0` are; over `ℝ` and `ℂ` the statement and proof are the same. -/
theorem exists_rootSubgroup_iota0 (hr : 0 < d.r) {x : d.V0} (hx : bform d.Q0 x d.z00 ≠ 0) :
    ∃ u : F → d.N, Continuous u ∧ u 0 = 1 ∧ (∀ s t : F, u (s + t) = u s * u t) ∧
      (∀ (t : F) (h : d.H), d.nPart h = u t → d.lam h = t) ∧
      ∀ (a : GSpin d.QV) (τ : Fin d.r → Fˣ) (m : d.V0 ≃ₗ[F] d.V0) (μ : Fˣ),
        specP d.QV a = d.torusZ τ * d.extV0 m → m x = (μ : F) • x →
        ∀ t : F, a⁻¹ * (u t : GSpin d.QV) * a = u (((τ ⟨0, hr⟩ : F) * μ)⁻¹ * t) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hx0 : bform d.QV (d.iota0 x) (d.zV 0) = bform d.Q0 x d.z00 := by
    have := d.polar_iota0 x d.z00
    rwa [d.iota0_z00, polar_eq_two_mul_bform, polar_eq_two_mul_bform,
      mul_right_inj' h2] at this
  obtain ⟨u, hc, h0, hadd, hlam, hconj⟩ := d.exists_rootSubgroup_junction hr
    (x := d.iota0 x) (fun k h1 hk => d.bform_iota0_zV (by omega) (by rw [abs_le]; omega) x)
    (by rwa [hx0])
  refine ⟨u, hc, h0, hadd, hlam, fun a τ m μ ha hm t => hconj a _ μ ?_ ?_ t⟩
  · rw [ha, mul_apply_eq_comp, extV0_apply, d.pi0_zV one_ne_zero, map_zero, sub_zero, map_zero,
      add_zero, d.torusZ_zV τ (by rw [abs_le]; constructor <;> omega)]
    congr 2
    rw [← d.torusCoeff_pos τ ⟨0, hr⟩]
    congr 1
    exact Fin.ext (by simp only; omega)
  · rw [ha, mul_apply_eq_comp, extV0_iota0, torusZ_iota0, hm, map_smul]

variable {n l : ℕ} {b : Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b) {ν : F}
  (hf : IsFrame d.Q0 b ν l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

include hb h0 in
private theorem bform_basisNat_z00 (hl : 1 ≤ l) (hln : l < n) :
    bform d.Q0 (basisNat b 0) d.z00 ≠ 0 ∧ bform d.Q0 (basisNat b 1) d.z00 = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [basisNat_of_lt (by omega), basisNat_of_lt (by omega), h0, ← h0 (by omega)]
  constructor
  · intro h
    have := hb.polar_self_ne_zero ⟨0, by omega⟩
    rw [polar_eq_two_mul_bform, h, mul_zero] at this
    exact this rfl
  · have := hb.polar_eq_zero ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left h2

include h0 in
/-- **The simple root `a₁ t₀⁻¹` for `V₀` isotropic** (Thesis Lemma 8.3.2(iii)): the junction root
subgroup of `u₁ = w₀ + w₁`; the point `a = a(τ) ((multiTorus hb hf 0 t)⁻¹ ⊕ 1)` of the cone
`A₀⁺ A(F)` (`coneSO`) acts on it by `a⁻¹ u(s) a = u((τ_0 t₀⁻¹)⁻¹ s)`.  For `F` `p`-adic because
`coneSO` is; the real and complex case is the same statement. -/
theorem exists_rootSubgroup_frame_add (hr : 0 < d.r) (hl : 1 ≤ l) :
    ∃ u : F → d.N, Continuous u ∧ u 0 = 1 ∧ (∀ s t : F, u (s + t) = u s * u t) ∧
      (∀ (t : F) (h : d.H), d.nPart h = u t → d.lam h = t) ∧
      ∀ (a : GSpin d.QV) (τ : Fin d.r → Fˣ) (t₀ : Fˣ) (ts : List Fˣ),
        specP d.QV a = d.torusZ τ * d.extV0 (multiTorus hb hf 0 (t₀ :: ts))⁻¹ →
        ∀ s : F, a⁻¹ * (u s : GSpin d.QV) * a = u (((τ ⟨0, hr⟩ : F) * (t₀ : F)⁻¹)⁻¹ * s) := by
  obtain ⟨hb0, hb1⟩ := d.bform_basisNat_z00 hb h0 hl hf.lt
  obtain ⟨u, hc, h0, hadd, hlam, hconj⟩ := d.exists_rootSubgroup_iota0 hr
    (x := basisNat b 0 + basisNat b 1) (by rwa [map_add, LinearMap.add_apply, hb1, add_zero])
  refine ⟨u, hc, h0, hadd, hlam, fun a τ t₀ ts ha s => ?_⟩
  rw [← multiTorus_map_inv] at ha
  rw [hconj a τ _ t₀⁻¹ ha (by
    simpa using multiTorus_apply_add hb hf ((t₀ :: ts).map (·⁻¹)) 0 0 (by simp) (by omega)) s,
    Units.val_inv_eq_inv_val]

include h0 in
/-- **The simple root `a₁ t₀` for `V₀` a hyperbolic plane** (Thesis Lemma 8.3.2(iii)): the junction
root subgroup of `w₀ - w₁`; the point `a` of the cone acts by `a⁻¹ u(s) a = u((τ_0 t₀)⁻¹ s)`.  (The
statement holds for every isotropic `V₀`; `a₁ t₀` is simple when `V₀` is a hyperbolic plane.)
For `F` `p`-adic because `coneSO` is; the real and complex case is the same statement. -/
theorem exists_rootSubgroup_frame_sub (hr : 0 < d.r) (hl : 1 ≤ l) :
    ∃ u : F → d.N, Continuous u ∧ u 0 = 1 ∧ (∀ s t : F, u (s + t) = u s * u t) ∧
      (∀ (t : F) (h : d.H), d.nPart h = u t → d.lam h = t) ∧
      ∀ (a : GSpin d.QV) (τ : Fin d.r → Fˣ) (t₀ : Fˣ) (ts : List Fˣ),
        specP d.QV a = d.torusZ τ * d.extV0 (multiTorus hb hf 0 (t₀ :: ts))⁻¹ →
        ∀ s : F, a⁻¹ * (u s : GSpin d.QV) * a = u (((τ ⟨0, hr⟩ : F) * t₀)⁻¹ * s) := by
  obtain ⟨hb0, hb1⟩ := d.bform_basisNat_z00 hb h0 hl hf.lt
  obtain ⟨u, hc, h0, hadd, hlam, hconj⟩ := d.exists_rootSubgroup_iota0 hr
    (x := basisNat b 0 - basisNat b 1) (by rwa [map_sub, LinearMap.sub_apply, hb1, sub_zero])
  refine ⟨u, hc, h0, hadd, hlam, fun a τ t₀ ts ha s => ?_⟩
  rw [← multiTorus_map_inv] at ha
  exact hconj a τ _ t₀ ha (by
    simpa using multiTorus_apply_sub hb hf ((t₀ :: ts).map (·⁻¹)) 0 0 (by simp) (by omega)) s

end Frame

/-! ## 4. The chamber `A_min⁺` (Thesis Lemma 8.3.2(i)) -/

section Chamber

open WeakCartan

section Conditions

variable {F : Type*} [NontriviallyNormedField F] [CharZero F]

/-- `|α(a)| ≤ 1` for every root `α` of `A_min` in `N`, at the point `a` of `A₀ A` with coordinates
`τ` on `z_1, …, z_r` and `t_k⁻¹`, `t_k` on the hyperbolic pairs of `V₀` (`dim V₀ = n`): the roots
are `τ_j / τ_i` and `τ_i τ_j` (`i < j`), `τ_i t_k^{±1}`, and `τ_i` if `V₀` has a nonzero vector
fixed by `A₀`. -/
def NRootsLE (n : ℕ) {r : ℕ} (τ : Fin r → Fˣ) (t : List Fˣ) : Prop :=
  (∀ i j, i < j → ‖(τ j : F)‖ ≤ ‖(τ i : F)‖ ∧ ‖(τ i : F) * τ j‖ ≤ 1) ∧
  (∀ i, ∀ s ∈ t, ‖(τ i : F)‖ ≤ ‖(s : F)‖ ∧ ‖(τ i : F) * s‖ ≤ 1) ∧
  (2 * t.length < n → ∀ i, ‖(τ i : F)‖ ≤ 1)

/-- `|α(a)| ≤ 1` for the simple roots `α ∈ Δ_P` only: `τ_{i+1} / τ_i`, and at the junction with
`V₀` the root `τ_0 t_0⁻¹`, together with `τ_0 t_0` if `V₀` is a hyperbolic plane (`n = 2`), or `τ_0`
if `V₀` is anisotropic. -/
def NSimpleRootsLE (n : ℕ) {r : ℕ} (τ : Fin r → Fˣ) (t : List Fˣ) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < r), ‖(τ ⟨i + 1, hi⟩ : F)‖ ≤ ‖(τ ⟨i, by omega⟩ : F)‖) ∧
  ∀ hr : 0 < r, (t = [] → ‖(τ ⟨0, hr⟩ : F)‖ ≤ 1) ∧
    ∀ ht : 0 < t.length, ‖(τ ⟨0, hr⟩ : F)‖ ≤ ‖(t[0] : F)‖ ∧
      (n = 2 → ‖(τ ⟨0, hr⟩ : F) * t[0]‖ ≤ 1)

/-- `|α(a)| ≤ c` for the simple roots `α ∈ Δ_P`, in the coordinates of `NSimpleRootsLE`. -/
def NSimpleRootsLEWith {F : Type*} [NontriviallyNormedField F] (c : ℝ) (n : ℕ) {r : ℕ}
    (τ : Fin r → Fˣ) (t : List Fˣ) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < r), ‖(τ ⟨i + 1, hi⟩ : F)‖ ≤ c * ‖(τ ⟨i, by omega⟩ : F)‖) ∧
  ∀ hr : 0 < r, (t = [] → ‖(τ ⟨0, hr⟩ : F)‖ ≤ c) ∧
    ∀ ht : 0 < t.length, ‖(τ ⟨0, hr⟩ : F)‖ ≤ c * ‖(t[0] : F)‖ ∧
      (n = 2 → ‖(τ ⟨0, hr⟩ : F) * t[0]‖ ≤ c)

omit [CharZero F] in
theorem nSimpleRootsLEWith_one {n r : ℕ} (τ : Fin r → Fˣ) (t : List Fˣ) :
    NSimpleRootsLEWith 1 n τ t ↔ NSimpleRootsLE n τ t := by
  simp [NSimpleRootsLEWith, NSimpleRootsLE]

/-- **On `A₀⁺ A`, the conditions for all roots in `N` follow from those for the simple roots**
(the content of Thesis Lemma 8.3.2(i); BP Lemma 6.6.2(i)). Unified over local fields
(any nontrivially normed field of characteristic zero). -/
theorem nRootsLE_iff {n l r : ℕ} (hl : l < n) {τ : Fin r → Fˣ} {t : List Fˣ}
    (ht : InChamber n l 0 t) : NRootsLE n τ t ↔ NSimpleRootsLE n τ t := by
  have hlen : t.length = (l + 1) / 2 := ht.1
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => (h1 _ _ (by simp [Fin.lt_def])).1, fun hr => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact h3 (by subst h; simp only [List.length_nil]; omega) _
    · exact ⟨(h2 _ _ (List.getElem_mem h)).1, fun _ => (h2 _ _ (List.getElem_mem h)).2⟩
  · rintro ⟨h1, h2⟩
    have hle : ∀ (k i : ℕ) (hi : i + k < r),
        ‖(τ ⟨i + k, hi⟩ : F)‖ ≤ ‖(τ ⟨i, by omega⟩ : F)‖ := by
      intro k
      induction k with
      | zero => intro i hi; exact le_rfl
      | succ k ih => intro i hi; exact (h1 (i + k) hi).trans (ih i (by omega))
    have hmono : ∀ i j : Fin r, i ≤ j → ‖(τ j : F)‖ ≤ ‖(τ i : F)‖ := fun i j hij => by
      have h := hle (j - i) i (by have := j.2; omega)
      have e : (⟨i + (j - i), by have := j.2; omega⟩ : Fin r) = j :=
        Fin.ext (by have : (i : ℕ) ≤ j := hij; simp only; omega)
      rwa [e] at h
    have h0 : ∀ i : Fin r, ‖(τ i : F)‖ ≤ ‖(τ ⟨0, i.pos⟩ : F)‖ := fun i =>
      hmono _ _ (Fin.mk_le_of_le_val (Nat.zero_le _))
    -- the first coordinate satisfies `‖τ_0‖ ≤ 1` and `‖τ_0 t_k‖ ≤ 1`
    have hkey : ∀ hr : 0 < r, ‖(τ ⟨0, hr⟩ : F)‖ ≤ 1 ∧
        ∀ (k : ℕ) (hk : k < t.length), ‖(τ ⟨0, hr⟩ : F)‖ ≤ ‖(t[k] : F)‖ ∧
          ‖(τ ⟨0, hr⟩ : F)‖ * ‖(t[k] : F)‖ ≤ 1 := by
      intro hr
      obtain ⟨hnil, hcons⟩ := h2 hr
      rcases Nat.eq_zero_or_pos t.length with ht0 | ht0
      · exact ⟨hnil (List.length_eq_zero_iff.1 ht0), fun k hk => absurd hk (by omega)⟩
      obtain ⟨hc1, hc2⟩ := hcons ht0
      have hT : ‖(τ ⟨0, hr⟩ : F)‖ ≤ 1 ∧ ‖(τ ⟨0, hr⟩ : F)‖ * ‖(t[0] : F)‖ ≤ 1 := by
        by_cases hn : n = 2
        · have h3 := hc2 hn
          rw [norm_mul] at h3
          exact ⟨by nlinarith [norm_nonneg (τ ⟨0, hr⟩ : F)], h3⟩
        · have h3 := ht.norm_le_one ht0 (by omega)
          exact ⟨hc1.trans h3, (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans
            (by rw [mul_one]; exact hc1.trans h3)⟩
      refine ⟨hT.1, fun k hk => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨hc1, hT.2⟩
      · obtain ⟨h3, h4⟩ := ht.rel_of_lt hk0 hk
        rw [norm_mul] at h4
        exact ⟨hc1.trans h3, (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)).trans h4⟩
    have h1' : ∀ i : Fin r, ‖(τ i : F)‖ ≤ 1 := fun i => (h0 i).trans (hkey i.pos).1
    refine ⟨fun i j hij => ⟨hmono i j hij.le, ?_⟩, fun i s hs => ?_, fun _ => h1'⟩
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (h1' j) (norm_nonneg _)).trans (by rw [mul_one]; exact h1' i)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      obtain ⟨h3, h4⟩ := (hkey i.pos).2 k hk
      refine ⟨(h0 i).trans h3, ?_⟩
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (h0 i) (norm_nonneg _)).trans h4

end Conditions

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)
variable {n l : ℕ} {b : Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b) {ν : F}
  (hf : IsFrame d.Q0 b ν l)

/-- **The chamber `A_min⁺`** of `A_min = A₀ A` in `SO(W) × SO(V)` (Thesis §8.3): `|α(a)| ≥ 1` for
the roots of `A_min` in `P̄_min = P̄₀ T N̄`.  These are the roots of `A₀` in `P̄₀` (the chamber
conditions `InChamber` of `coneSO`) and the inverses of the roots in `N` (`NRootsLE`).  For `F`
`p`-adic because `coneSO` is; the real and complex case is the same definition. -/
def minConeSO : Set d.GbarGrp :=
  {y | ∃ (s t : List Fˣ) (τ : Fin d.r → Fˣ), InChamber n l 1 s ∧ InChamber n l 0 t ∧
    d.base.extZ (y.1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) = (multiTorus hb hf 1 s)⁻¹ ∧
    (y.2 : d.V ≃ₗ[F] d.V) = d.torusZ τ * d.extV0 (multiTorus hb hf 0 t)⁻¹ ∧ NRootsLE n τ t}

theorem minConeSO_subset_coneSO : d.minConeSO hb hf ⊆ d.coneSO hb hf :=
  fun _ ⟨s, t, τ, hs, ht, h1, h2, _⟩ => ⟨s, t, τ, hs, ht, h1, h2⟩

/-- **Thesis Lemma 8.3.2(i)** (BP Lemma 6.6.2(i), Luo Lemma 2.2.3): `A_min⁺` is the set of the
`a ∈ A₀⁺ A(F)` with `|α(a)| ≤ 1` for the simple roots `α ∈ Δ_P`, both sets of roots being given
in coordinates (`NRootsLE`, `NSimpleRootsLE`; see the module docstring).  For `F` `p`-adic because
`coneSO` is; the real and complex case is the same statement and proof (`nRootsLE_iff`). -/
theorem mem_minConeSO_iff {y : d.GbarGrp} : y ∈ d.minConeSO hb hf ↔
    ∃ (s t : List Fˣ) (τ : Fin d.r → Fˣ), InChamber n l 1 s ∧ InChamber n l 0 t ∧
      d.base.extZ (y.1 : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) = (multiTorus hb hf 1 s)⁻¹ ∧
      (y.2 : d.V ≃ₗ[F] d.V) = d.torusZ τ * d.extV0 (multiTorus hb hf 0 t)⁻¹ ∧
      NSimpleRootsLE n τ t :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun ht => and_congr_right fun _ => and_congr_right fun _ =>
      nRootsLE_iff hf.lt ht

end Chamber

end GGPData

end GSpinGGP
