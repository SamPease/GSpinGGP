/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.W1Kappa
import GSpinGGP.GGP.SpecialLatticeMax
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

/-!
# The special lattice `R = R₀ ⊕ R_Z` of Waldspurger 2010, §7.2, adapted to the `z_i`

W1 §7.2 (Compositio p. 1212): "On fixe un réseau spécial `R₀` de `V₀`. On peut choisir un réseau
`R_Z` de `Z` ayant une base formée de vecteurs proportionnels aux `v_i`, de sorte que le réseau
`R = R₀ ⊕ R_Z` de `V` soit spécial."  Here `R_Z` has basis `(c_i z_i)_{1 ≤ |i| ≤ r}`
(`LuoDatum.latR`).  Nothing is assumed of the constants `c_i` beyond `R` being special; we show
that this forces a special structure of `R` *adapted to the `z_i`*: its hyperbolic system begins
with `c_r z_r, …, c_1 z_1` (`LuoDatum.exists_specialLattice_latR`).

The constants are forced because a special lattice is a maximal `ϖ^c`-integral lattice
(`SpecialLattice.mem_R_of_norm_le`) and `|ϖ^c| = max_R ‖q‖`:
* `LuoDatum.norm_two_mul_cZ_eq`: `‖2 c_i c_{−i}‖ = |ϖ^c|` for `1 ≤ i ≤ r` (test vector
  `ϖ⁻¹ c_i z_i`);
* `LuoDatum.r_eq_of_latR`: `R₀` has the same `|ϖ^c|` as `R` (test vector `ϖ⁻¹ s v'_0` if `R₀`
  has a hyperbolic part; if `V₀` is anisotropic, Witt's extension theorem, Tau Ceti
  `QuadraticMap.IsometryEquiv.exists_extension`, carries the anisotropic part of `R` into `V₀`).
-/

noncomputable section

open Module

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}

/-! ## Hyperbolic families and Witt's extension theorem -/

section Witt

variable {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}

omit [PAdicField F] in
/-- Two families with the same Gram matrix for the polar forms have the same values of the
quadratic forms on combinations. -/
theorem quadForm_sum_eq_of_polar_eq [Invertible (2 : F)] {U' : Type*} [AddCommGroup U']
    [Module F U'] {Q' : QuadraticForm F U'} {ι : Type*} [Fintype ι] {f : ι → U} {g : ι → U'}
    (h : ∀ i j, QuadraticMap.polar Q (f i) (f j) = QuadraticMap.polar Q' (g i) (g j))
    (c : ι → F) : Q (∑ i, c i • f i) = Q' (∑ i, c i • g i) := by
  have key : QuadraticMap.polar Q (∑ i, c i • f i) (∑ i, c i • f i) =
      QuadraticMap.polar Q' (∑ i, c i • g i) (∑ i, c i • g i) := by
    simp only [← QuadraticMap.polarBilin_apply_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    simp only [QuadraticMap.polarBilin_apply_apply, h]
  rw [QuadraticMap.polar_self, QuadraticMap.polar_self, two_nsmul, two_nsmul] at key
  have h2 : (2 : F) ≠ 0 := (isUnit_of_invertible (2 : F)).ne_zero
  have : (2 : F) * Q (∑ i, c i • f i) = 2 * Q' (∑ i, c i • g i) := by
    rw [two_mul, two_mul]; exact key
  exact mul_left_cancel₀ h2 this

omit [PAdicField F] in
/-- In a hyperbolic family (`polar(f_i, f_j) = δ_{j, swap i}`), the coefficient of `f_j` is
`polar(·, f_{swap j})`. -/
theorem polar_sum_hyp {m : ℕ} {f : Fin m ⊕ Fin m → U}
    (hf : ∀ i j, QuadraticMap.polar Q (f i) (f j) = if j = i.swap then 1 else 0)
    (c : Fin m ⊕ Fin m → F) (j : Fin m ⊕ Fin m) :
    QuadraticMap.polar Q (∑ i, c i • f i) (f j.swap) = c j := by
  classical
  rw [← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single j]
  · rw [map_smul, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, hf,
      ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [map_smul, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, hf,
      ite_eq_right (fun h => hij (by simpa using (congrArg Sum.swap h).symm)), smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

variable [FiniteDimensional F U]

/-- **Witt's extension theorem for hyperbolic families**: two hyperbolic families of the same
length are exchanged by an isometry of `(U, Q)` (Tau Ceti
`QuadraticMap.IsometryEquiv.exists_extension`). -/
theorem exists_isometryEquiv_of_hyp {m : ℕ} {f g : Fin m ⊕ Fin m → U}
    (hf : ∀ i j, QuadraticMap.polar Q (f i) (f j) = if j = i.swap then 1 else 0)
    (hg : ∀ i j, QuadraticMap.polar Q (g i) (g j) = if j = i.swap then 1 else 0) :
    ∃ e : Q.IsometryEquiv Q, ∀ i, e (f i) = g i := by
  classical
  set φf := Fintype.linearCombination F f with hφf
  set φg := Fintype.linearCombination F g with hφg
  have hinj : ∀ {h : Fin m ⊕ Fin m → U},
      (∀ i j, QuadraticMap.polar Q (h i) (h j) = if j = i.swap then 1 else 0) →
      Function.Injective (Fintype.linearCombination F h) := by
    intro h hh
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext j
    have := polar_sum_hyp hh c j
    rw [← Fintype.linearCombination_apply, hc, QuadraticMap.polar_zero_left] at this
    exact this.symm
  let e1 := LinearEquiv.ofInjective φf (hinj hf)
  let e2 := LinearEquiv.ofInjective φg (hinj hg)
  have hQ : ∀ c, Q (φg c) = Q (φf c) := fun c => by
    simp only [hφf, hφg, Fintype.linearCombination_apply]
    exact (quadForm_sum_eq_of_polar_eq (fun i j => by rw [hf, hg]) c).symm
  let f' : (Q.restrict (LinearMap.range φf)).IsometryEquiv (Q.restrict (LinearMap.range φg)) :=
    { toLinearEquiv := e1.symm.trans e2
      map_app' := fun w => by
        obtain ⟨c, rfl⟩ := e1.surjective w
        change Q ((e2 (e1.symm (e1 c)) : U)) = Q (e1 c : U)
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.ofInjective_apply,
          LinearEquiv.ofInjective_apply]
        exact hQ c }
  have hnd : (Q.restrict (LinearMap.range φf)).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
      LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨c, rfl⟩ := e1.surjective w
    have hc : c = 0 := by
      funext j
      have h1 := LinearMap.congr_fun hw ⟨f j.swap, ⟨Pi.single j.swap 1, by
        simp [hφf, Fintype.linearCombination_apply, Pi.single_apply]⟩⟩
      change QuadraticMap.polar Q (φf c) (f j.swap) = 0 at h1
      have := polar_sum_hyp hf c j
      rw [hφf, Fintype.linearCombination_apply] at h1
      show c j = 0
      rw [← this, h1]
    rw [hc, map_zero]
  obtain ⟨e, he⟩ := QuadraticMap.IsometryEquiv.exists_extension f' hnd
  refine ⟨e, fun i => ?_⟩
  have h1 : ∀ {h : Fin m ⊕ Fin m → U}, Fintype.linearCombination F h (Pi.single i 1) = h i :=
    fun {h} => by simp [Fintype.linearCombination_apply, Pi.single_apply]
  have := he (e1 (Pi.single i 1))
  change e (e1 (Pi.single i 1) : U) = (e2 (e1.symm (e1 (Pi.single i 1))) : U) at this
  rwa [LinearEquiv.symm_apply_apply, LinearEquiv.ofInjective_apply,
    LinearEquiv.ofInjective_apply, hφf, hφg, h1, h1] at this

end Witt

/-! ## The form on `V₀ ⊕ Z` -/

section Form

/-- `polar(z_i, z_j) = 2 δ_{i,−j}` for `i ≠ 0`. -/
theorem polar_zV_zV {i j : ℤ} (hi0 : i ≠ 0) (hi : |i| ≤ L.r) (hj : |j| ≤ L.r) :
    QuadraticMap.polar L.QV (L.zV i) (L.zV j) = if i + j = 0 then 2 else 0 := by
  rw [polar_eq_two_mul_bform, L.bform_zV, L.gram i j hi hj]
  split_ifs <;> simp_all

/-- `V₀ ⊥ z_k` for `k ≠ 0`. -/
theorem polar_V0sub_zV {x : L.V} (hx : x ∈ L.V0sub) {k : ℤ} (hk0 : k ≠ 0) (hk : |k| ≤ L.r) :
    QuadraticMap.polar L.QV x (L.zV k) = 0 := by
  rw [polar_eq_two_mul_bform, L.bform_V0sub_zV hx hk0 hk, mul_zero]

/-- The polar form of `V₀` is that of `V`. -/
theorem polar_V0 (x y : ↥L.V0sub) :
    QuadraticMap.polar (L.QV.comp L.V0sub.subtype) x y =
      QuadraticMap.polar L.QV (x : L.V) (y : L.V) := rfl

/-- **Coordinates in `V₀ ⊕ Z`**: `polar(x₀ + Σ a_i c_i z_i, z_{−k}) = 2 a_k c_k`. -/
theorem polar_latR_zV (x₀ : ↥L.V0sub) (a cZ : ℤ → F) {k : ℤ} (hk1 : 1 ≤ |k|) (hk : |k| ≤ L.r) :
    QuadraticMap.polar L.QV ((x₀ : L.V) +
      ∑ i ∈ (Finset.Icc (-(L.r : ℤ)) L.r).filter (· ≠ 0), a i • cZ i • L.zV i) (L.zV (-k)) =
      2 * a k * cZ k := by
  have hk0 : k ≠ 0 := abs_pos.1 (by omega)
  have hnk : |-k| ≤ L.r := by rwa [abs_neg]
  rw [QuadraticMap.polar_add_left, polar_V0sub_zV x₀.2 (neg_ne_zero.2 hk0) hnk, zero_add,
    ← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single k]
  · rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      QuadraticMap.polarBilin_apply_apply, polar_zV_zV hk0 hk hnk, ite_eq_left (add_neg_cancel k),
      smul_eq_mul, smul_eq_mul]
    ring
  · intro i hi hik
    have hi' := (Finset.mem_filter.1 hi)
    have hir : |i| ≤ L.r := abs_le.2 (Finset.mem_Icc.1 hi'.1)
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      QuadraticMap.polarBilin_apply_apply, polar_zV_zV hi'.2 hir hnk,
      ite_eq_right (by intro h; exact hik (by omega)), smul_zero, smul_zero]
  · intro hk'
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (abs_le.1 hk), hk0⟩) hk'

/-- `q(z_i) = 0` for `i ≠ 0`. -/
theorem QV_zV {i : ℤ} (hi0 : i ≠ 0) (hi : |i| ≤ L.r) : L.QV (L.zV i) = 0 := by
  have h := polar_zV_zV (L := L) hi0 hi hi
  rw [QuadraticMap.polar_self, ite_eq_right (by omega), two_nsmul, ← two_mul] at h
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

theorem absF_le_one_iff (a : F) : absF a ≤ 1 ↔ ‖a‖ ≤ 1 := by
  have := absF_le_absF_iff (a := a) (b := 1)
  rwa [absF_one, norm_one] at this

/-- `c_j z_j ∈ R₀ ⊕ R_Z`. -/
theorem smul_zV_mem_latR {R0 : Set ↥L.V0sub} (h0 : (0 : ↥L.V0sub) ∈ R0) (cZ : ℤ → F) {j : ℤ}
    (hj1 : 1 ≤ |j|) (hj : |j| ≤ L.r) : cZ j • L.zV j ∈ L.latR R0 cZ := by
  classical
  have hj0 : j ≠ 0 := abs_pos.1 (by omega)
  refine ⟨0, h0, fun i => if i = j then 1 else 0, fun i => ?_, ?_⟩
  · rw [absF_le_one_iff]; by_cases h : i = j <;> simp [h]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (abs_le.1 hj), hj0⟩) hj'

/-- The coordinate of `x ∈ R₀ ⊕ R_Z` on `c_k z_k` is integral. -/
theorem exists_polar_latR_zV {R0 : Set ↥L.V0sub} {cZ : ℤ → F} {x : L.V} (hx : x ∈ L.latR R0 cZ)
    {k : ℤ} (hk1 : 1 ≤ |k|) (hk : |k| ≤ L.r) :
    ∃ a : F, ‖a‖ ≤ 1 ∧ QuadraticMap.polar L.QV x (L.zV (-k)) = 2 * a * cZ k := by
  obtain ⟨x₀, -, a, ha, rfl⟩ := hx
  exact ⟨a k, (absF_le_one_iff _).1 (ha k), polar_latR_zV x₀ a cZ hk1 hk⟩

/-- In a discrete value group: `‖t‖ < ‖s‖` gives `‖t‖ ≤ ‖ϖ‖ ‖s‖`. -/
theorem IsUniformizer.norm_le_mul_of_lt {ϖ : F} (hϖ : IsUniformizer ϖ) {s t : F} (hs : s ≠ 0)
    (h : ‖t‖ < ‖s‖) : ‖t‖ ≤ ‖ϖ‖ * ‖s‖ := by
  have hs' := norm_pos_iff.2 hs
  have := hϖ.norm.2.2 (t / s) (by rw [norm_div]; exact (div_lt_one hs').2 h)
  rwa [norm_div, div_le_iff₀ hs'] at this

/-- **The constants of `R_Z` are forced**: if `R = R₀ ⊕ R_Z` is special (`S.R = R`), then
`‖2 c_i c_{−i}‖ = |ϖ^c|` for `1 ≤ i ≤ r`.  `≤`: `q(c_i z_i + c_{−i} z_{−i}) = 2 c_i c_{−i}`.
`≥`: otherwise `ϖ⁻¹ c_i z_i` is isotropic with `‖q(ϖ⁻¹ c_i z_i, R)‖ ≤ |ϖ^c|`, so lies in `R` by
maximality (`SpecialLattice.mem_R_of_norm_le`), but its coordinate on `c_i z_i` is `ϖ⁻¹`. -/
theorem norm_two_mul_cZ_eq {ϖ : F} (hϖ : IsUniformizer ϖ) {R0 : Set ↥L.V0sub}
    (h0 : (0 : ↥L.V0sub) ∈ R0) {cZ : ℤ → F} (hcZ : ∀ i, cZ i ≠ 0) (S : SpecialLattice L.QV)
    (hS : S.R = L.latR R0 cZ) {i : ℤ} (hi1 : 1 ≤ i) (hi : i ≤ L.r) :
    ‖2 * cZ i * cZ (-i)‖ = S.r := by
  have hi0 : i ≠ 0 := by omega
  have hai : |i| = i := abs_of_pos (by omega)
  have hai' : |-i| = i := by rw [abs_neg, hai]
  have hir : |i| ≤ L.r := by rw [hai]; exact_mod_cast hi
  have hnir : |-i| ≤ L.r := by rwa [abs_neg]
  have hpol : QuadraticMap.polar L.QV (cZ i • L.zV i) (cZ (-i) • L.zV (-i)) =
      2 * cZ i * cZ (-i) := by
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, polar_zV_zV hi0 hir hnir,
      ite_eq_left (add_neg_cancel i), smul_eq_mul, smul_eq_mul]
    ring
  have hx1 : cZ i • L.zV i ∈ S.R := hS ▸ smul_zV_mem_latR h0 cZ (by omega) hir
  refine le_antisymm ?_ ?_
  · have hx2 : cZ (-i) • L.zV (-i) ∈ S.R := hS ▸ smul_zV_mem_latR h0 cZ (by omega) hnir
    have h := S.norm_quadForm_le (S.add_mem_R hx1 hx2)
    rwa [QuadraticMap.map_add L.QV, QuadraticMap.map_smul, QuadraticMap.map_smul, QV_zV hi0 hir,
      QV_zV (neg_ne_zero.2 hi0) hnir, smul_zero, smul_zero, zero_add, zero_add, hpol] at h
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs0, hs⟩ := S.exists_norm_eq
    have hle := hϖ.norm_le_mul_of_lt hs0 (hs ▸ hlt)
    rw [hs] at hle
    have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
    have hϖn := hϖ.norm
    set x := ϖ⁻¹ • cZ i • L.zV i with hx
    have hxR : x ∈ S.R := by
      refine S.mem_R_of_norm_le ?_ fun y hy => ?_
      · rw [hx, QuadraticMap.map_smul, QuadraticMap.map_smul, QV_zV hi0 hir, smul_zero,
          smul_zero, norm_zero]
        exact S.r_nonneg
      · rw [hS] at hy
        obtain ⟨a, ha, hya⟩ := exists_polar_latR_zV hy (k := -i) (by omega) hnir
        rw [neg_neg] at hya
        rw [hx, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_comm, hya, smul_eq_mul, smul_eq_mul]
        have : ϖ⁻¹ * (cZ i * (2 * a * cZ (-i))) = a * (ϖ⁻¹ * (2 * cZ i * cZ (-i))) := by ring
        rw [this, norm_mul, norm_mul, norm_inv]
        refine (mul_le_of_le_one_left (by positivity) ha).trans ?_
        rw [inv_mul_le_iff₀ hϖn.1]
        exact hle
    rw [hS] at hxR
    obtain ⟨b, hb, hxb⟩ := exists_polar_latR_zV hxR (k := i) (by omega) hir
    rw [hx, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      polar_zV_zV hi0 hir hnir, ite_eq_left (add_neg_cancel i), smul_eq_mul, smul_eq_mul] at hxb
    have hb' : b = ϖ⁻¹ := by
      have h2c : (2 : F) * cZ i ≠ 0 := mul_ne_zero two_ne_zero (hcZ i)
      apply mul_right_cancel₀ h2c
      linear_combination -hxb
    rw [hb', norm_inv] at hb
    have := (one_le_inv₀ hϖn.1).2 hϖn.2.1.le
    have h1 : ‖ϖ‖⁻¹ = 1 := le_antisymm hb this
    rw [inv_eq_one] at h1
    exact absurd hϖn.2.1 (by rw [h1]; exact lt_irrefl 1)

/-- For `x ∈ V₀`: `polar(x, x₀ + Σ a_i c_i z_i) = polar(x, x₀)`. -/
theorem polar_V0sub_latR {x : L.V} (hx : x ∈ L.V0sub) (x₀ : L.V) (a cZ : ℤ → F) :
    QuadraticMap.polar L.QV x (x₀ +
      ∑ i ∈ (Finset.Icc (-(L.r : ℤ)) L.r).filter (· ≠ 0), a i • cZ i • L.zV i) =
      QuadraticMap.polar L.QV x x₀ := by
  rw [QuadraticMap.polar_add_right, add_eq_left, ← QuadraticMap.polarBilin_apply_apply,
    map_sum]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hi' := Finset.mem_filter.1 hi
  rw [map_smul, map_smul, QuadraticMap.polarBilin_apply_apply,
    polar_V0sub_zV hx hi'.2 (abs_le.2 (Finset.mem_Icc.1 hi'.1)), smul_zero, smul_zero]

/-- `R₀ ⊆ R₀ ⊕ R_Z`. -/
theorem coe_mem_latR {R0 : Set ↥L.V0sub} (cZ : ℤ → F) {x₀ : ↥L.V0sub} (hx₀ : x₀ ∈ R0) :
    (x₀ : L.V) ∈ L.latR R0 cZ :=
  ⟨x₀, hx₀, 0, fun i => by simp [absF_zero], by simp⟩

/-- `(R₀ ⊕ R_Z) ∩ V₀ = R₀`. -/
theorem mem_of_mem_latR {R0 : Set ↥L.V0sub} {cZ : ℤ → F} (hcZ : ∀ i, cZ i ≠ 0) {x : L.V}
    (hx : x ∈ L.V0sub) (hxR : x ∈ L.latR R0 cZ) : (⟨x, hx⟩ : ↥L.V0sub) ∈ R0 := by
  obtain ⟨x₀, hx₀, a, -, hxa⟩ := id hxR
  have ha : ∀ k ∈ (Finset.Icc (-(L.r : ℤ)) L.r).filter (· ≠ 0), a k = 0 := by
    intro k hk
    have hk' := Finset.mem_filter.1 hk
    have hkr : |k| ≤ L.r := abs_le.2 (Finset.mem_Icc.1 hk'.1)
    have h1 := polar_latR_zV x₀ a cZ (Int.one_le_abs hk'.2) hkr
    rw [← hxa, polar_V0sub_zV hx (neg_ne_zero.2 hk'.2) (by rwa [abs_neg])] at h1
    have h2 : (2 : F) * cZ k ≠ 0 := mul_ne_zero two_ne_zero (hcZ k)
    have : a k * (2 * cZ k) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_right h2
  have hsum : ∑ i ∈ (Finset.Icc (-(L.r : ℤ)) L.r).filter (· ≠ 0), a i • cZ i • L.zV i = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [ha k hk, zero_smul]
  rw [hsum, add_zero] at hxa
  convert hx₀

/-- `V₀ ≠ 0`: it contains `z₀`, with `q(z₀) ≠ 0`. -/
theorem exists_ne_zero_V0sub : ∃ x : ↥L.V0sub, x ≠ 0 := by
  refine ⟨⟨L.zV 0, L.zV_zero_mem_V0sub⟩, fun h => L.aniso ?_⟩
  have h' : L.zV 0 = 0 := congrArg Subtype.val h
  have : L.z 0 = 0 := congrArg Prod.snd h'
  rw [this, map_zero]

/-- **The orthogonal of `Z` is `V₀`**: if `polar(x, z_j) = 0` for `1 ≤ |j| ≤ r`, then
`x ∈ V₀`. -/
theorem mem_V0sub_of_polar_zV {x : L.V}
    (hx : ∀ j : ℤ, 1 ≤ |j| → |j| ≤ L.r → QuadraticMap.polar L.QV x (L.zV j) = 0) :
    x ∈ L.V0sub := by
  classical
  have hperp : ∀ j : ℤ, 1 ≤ |j| → |j| ≤ L.r → bform L.QZ (L.z j) x.2 = 0 := by
    intro j h1 h2
    have h := hx j h1 h2
    rw [QuadraticMap.polar_comm, polar_eq_two_mul_bform, mul_eq_zero, or_iff_right two_ne_zero,
      bform_prod] at h
    simpa [zV] using h
  obtain ⟨s1, hs1, s2, hs2, hs⟩ := Submodule.mem_sup.1 (L.mem_span_z x.2)
  have hgram : ∀ i j : ℤ, 1 ≤ |i| → |i| ≤ L.r → 1 ≤ |j| → |j| ≤ L.r →
      bform L.QZ (L.z i) (L.z j) = if i + j = 0 then 1 else 0 := by
    intro i j hi1 hi2 _ hj2
    rw [L.gram i j hi2 hj2]
    have : i ≠ 0 := abs_pos.1 (by omega)
    simp [this]
  have hs2' : s2 = 0 := by
    rw [eq_sum_bform_of_mem_span_hyp hgram hs2]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := mem_Icc_filter_ne_zero_iff.1 hj
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs1
    have h1 : bform L.QZ (L.z (-j)) s2 = bform L.QZ (L.z (-j)) x.2 -
        c * bform L.QZ (L.z (-j)) (L.z 0) := by
      rw [← hs, map_add, map_smul, smul_eq_mul]; ring
    rw [h1, hperp (-j) (by rw [abs_neg]; exact hj'.1) (by rw [abs_neg]; exact hj'.2),
      L.gram (-j) 0 (by rw [abs_neg]; exact hj'.2) (by simp),
      ite_eq_right (show -j + 0 ≠ 0 by have := abs_pos.1 (by omega : 0 < |j|); omega),
      mul_zero, sub_zero, zero_smul]
  have : x = (x.1, s1) := Prod.ext rfl (by rw [← hs, hs2', add_zero])
  rw [this]
  exact Submodule.mem_prod.2 ⟨Submodule.mem_top, hs1⟩

/-- **Witt**: if `V₀` is anisotropic, `|ϖ^c|` of any special lattice of `V` is a value of `‖q‖`
on `V₀`. -/
theorem exists_mem_V0sub_norm_eq (hV0 : ∀ x ∈ L.V0sub, L.QV x = 0 → x = 0)
    (S : SpecialLattice L.QV) : ∃ y ∈ L.V0sub, ‖L.QV y‖ = S.r := by
  classical
  set m := min S.n L.r with hm
  have hmS : m ≤ S.n := min_le_left _ _
  have hmr : m ≤ L.r := min_le_right _ _
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  let f : Fin m ⊕ Fin m → L.V :=
    Sum.elim (fun k => S.v ⟨k, by omega⟩) (fun k => S.v' ⟨k, by omega⟩)
  let g : Fin m ⊕ Fin m → L.V :=
    Sum.elim (fun k => L.zV ((k : ℕ) + 1)) (fun k => (2 : F)⁻¹ • L.zV (-((k : ℕ) + 1 : ℤ)))
  have hk1 : ∀ k : Fin m, |((k : ℕ) : ℤ) + 1| ≤ L.r := fun k => by
    rw [abs_of_pos (by omega)]; omega
  have hk2 : ∀ k : Fin m, |-(((k : ℕ) : ℤ) + 1)| ≤ L.r := fun k => by rw [abs_neg]; exact hk1 k
  have hf : ∀ i j, QuadraticMap.polar L.QV (f i) (f j) = if j = i.swap then 1 else 0 := by
    rintro (a | a) (b | b) <;>
      simp [f, S.polar_v_v, S.polar_v_v', S.polar_v'_v, S.polar_v'_v', Fin.ext_iff, eq_comm]
  have hg : ∀ i j, QuadraticMap.polar L.QV (g i) (g j) = if j = i.swap then 1 else 0 := by
    rintro (a | a) (b | b) <;> simp only [g, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl,
      Sum.swap_inr, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul,
      reduceCtorEq, ite_false, Sum.inl.injEq, Sum.inr.injEq]
    · rw [polar_zV_zV (by omega) (hk1 a) (hk1 b), ite_eq_right (by omega)]
    · rw [polar_zV_zV (by omega) (hk1 a) (hk2 b)]
      by_cases hab : b = a
      · subst hab; rw [ite_eq_left (by ring), ite_eq_left rfl, inv_mul_cancel₀ h2]
      · rw [ite_eq_right (fun h => hab (Fin.ext (by omega))), ite_eq_right hab, mul_zero]
    · rw [polar_zV_zV (by omega) (hk2 a) (hk1 b)]
      by_cases hab : b = a
      · subst hab; rw [ite_eq_left (by ring), ite_eq_left rfl, inv_mul_cancel₀ h2]
      · rw [ite_eq_right (fun h => hab (Fin.ext (by omega))), ite_eq_right hab, mul_zero]
    · rw [polar_zV_zV (by omega) (hk2 a) (hk2 b), ite_eq_right (by omega), mul_zero, mul_zero]
  obtain ⟨e, he⟩ := exists_isometryEquiv_of_hyp hf hg
  have hpol : ∀ x y, QuadraticMap.polar L.QV (e x) (e y) = QuadraticMap.polar L.QV x y := by
    intro x y
    simp only [QuadraticMap.polar, ← map_add e, e.map_app]
  have horth : ∀ x, (∀ i, QuadraticMap.polar L.QV x (f i) = 0) →
      ∀ i, QuadraticMap.polar L.QV (e x) (g i) = 0 := fun x hx i => by rw [← he i, hpol, hx]
  have horth' : ∀ x, (∀ i, QuadraticMap.polar L.QV x (g i) = 0) →
      ∀ i, QuadraticMap.polar L.QV (e.symm x) (f i) = 0 := fun x hx i => by
    rw [← hpol, e.apply_symm_apply, he, hx]
  have hinj : ∀ x, e x = 0 → x = 0 := fun x hx => by
    rw [← e.symm_apply_apply x, hx, map_zero]
  -- `⊥ g` with `m = r` means `∈ V₀`
  have hV0of : m = L.r → ∀ x, (∀ i, QuadraticMap.polar L.QV x (g i) = 0) → x ∈ L.V0sub := by
    intro hmr' x hx
    refine mem_V0sub_of_polar_zV fun j hj1 hj2 => ?_
    rcases lt_or_gt_of_ne (abs_pos.1 (by omega : 0 < |j|)) with hj | hj
    · have := hx (Sum.inr ⟨(-j).toNat - 1, by rw [abs_of_neg hj] at hj2; omega⟩)
      simp only [g, Sum.elim_inr, QuadraticMap.polar_smul_right, smul_eq_mul] at this
      rw [show -(((((-j).toNat - 1 : ℕ)) : ℤ) + 1) = j by omega] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero h2)
    · have := hx (Sum.inl ⟨j.toNat - 1, by rw [abs_of_pos hj] at hj2; omega⟩)
      simp only [g, Sum.elim_inl] at this
      rwa [show ((((j.toNat - 1 : ℕ)) : ℤ) + 1) = j by omega] at this
  -- `⊥ f` with `m = S.n` means `∈ V_an`
  have hVanof : m = S.n → ∀ x, (∀ i, QuadraticMap.polar L.QV x (f i) = 0) → x ∈ S.Van := by
    intro hmS' x hx
    refine mem_hypOrth.2 fun k => ⟨?_, ?_⟩ <;> rw [QuadraticMap.polar_comm]
    · exact hx (Sum.inl ⟨k, by omega⟩)
    · exact hx (Sum.inr ⟨k, by omega⟩)
  by_cases hr : L.r ≤ S.n
  · have hmr' : m = L.r := min_eq_right hr
    by_cases hlt : L.r < S.n
    · exfalso
      set x := S.v ⟨L.r, hlt⟩
      have hx : ∀ i, QuadraticMap.polar L.QV x (f i) = 0 := by
        rintro (a | a) <;> simp only [f, Sum.elim_inl, Sum.elim_inr, x, S.polar_v_v,
          S.polar_v_v']
        rw [ite_eq_right (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      have hex := hV0 _ (hV0of hmr' _ (horth x hx)) (by rw [e.map_app]; exact S.quadForm_v _)
      have h1 := S.polar_v_v' ⟨L.r, hlt⟩ ⟨L.r, hlt⟩
      have hx0 : S.v ⟨L.r, hlt⟩ = 0 := hinj x hex
      rw [hx0, QuadraticMap.polar_zero_left, ite_eq_left rfl] at h1
      exact zero_ne_one h1
    · have hmS' : m = S.n := by omega
      by_cases hVan : S.Van = ⊥
      · exfalso
        have hz : ∀ i, QuadraticMap.polar L.QV (L.zV 0) (g i) = 0 := by
          rintro (a | a) <;> simp only [g, Sum.elim_inl, Sum.elim_inr,
            QuadraticMap.polar_smul_right, smul_eq_mul]
          · exact polar_V0sub_zV L.zV_zero_mem_V0sub (by omega) (hk1 a)
          · rw [polar_V0sub_zV L.zV_zero_mem_V0sub (by omega) (hk2 a), mul_zero]
        have h1 := hVanof hmS' _ (horth' _ hz)
        rw [hVan, Submodule.mem_bot] at h1
        have h0 : L.zV 0 = 0 := by rw [← e.apply_symm_apply (L.zV 0), h1, map_zero]
        exact L.aniso (by rw [show L.z 0 = 0 from congrArg Prod.snd h0, map_zero])
      · obtain ⟨y, hy, hQy⟩ := S.attained hVan
        have hyf : ∀ i, QuadraticMap.polar L.QV y (f i) = 0 := by
          rintro (a | a) <;> simp only [f, Sum.elim_inl, Sum.elim_inr] <;>
            rw [QuadraticMap.polar_comm]
          · exact ((mem_hypOrth.1 hy) _).1
          · exact ((mem_hypOrth.1 hy) _).2
        exact ⟨e y, hV0of hmr' _ (horth y hyf), by rw [e.map_app]; exact hQy⟩
  · exfalso
    have hmS' : m = S.n := min_eq_left (by omega)
    have hr1 : 1 ≤ |(L.r : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
    have hrr : |(L.r : ℤ)| ≤ L.r := by rw [abs_of_nonneg (by omega)]
    have hz : ∀ i, QuadraticMap.polar L.QV (L.zV L.r) (g i) = 0 := by
      rintro (a | a) <;> simp only [g, Sum.elim_inl, Sum.elim_inr,
        QuadraticMap.polar_smul_right, smul_eq_mul]
      · rw [polar_zV_zV (by omega) hrr (hk1 a), ite_eq_right (by omega)]
      · rw [polar_zV_zV (by omega) hrr (hk2 a), ite_eq_right (by omega), mul_zero]
    have h1 := hVanof hmS' _ (horth' _ hz)
    have h0 := S.aniso _ h1 (by rw [e.symm.map_app]; exact QV_zV (by omega) hrr)
    exact zV_ne_zero hr1 hrr (by rw [← e.apply_symm_apply (L.zV L.r), h0, map_zero])

/-- **`R₀` and `R = R₀ ⊕ R_Z` have the same `|ϖ^c|`.**  `≤`: `|ϖ^c| = max_{R₀} ‖q‖`
(`SpecialLattice.exists_mem_R_norm_eq`) and `R₀ ⊆ R`.  `≥`: if `R₀` has a hyperbolic pair
`(v₀, v'₀)`, otherwise `ϖ⁻¹ s v'₀` (`‖s‖ = |ϖ^{c₀}|`) would lie in `R` by maximality, hence in
`R ∩ V₀ = R₀`, but `q(ϖ⁻¹ s v'₀, v₀) = ϖ⁻¹ s`; if `V₀` is anisotropic, a `y ∈ V₀` with
`‖q(y)‖ = |ϖ^c|` (`exists_mem_V0sub_norm_eq`) would lie in `R`, hence in `R₀`. -/
theorem r_eq_of_latR {ϖ : F} (hϖ : IsUniformizer ϖ) {R0 : Set ↥L.V0sub} {cZ : ℤ → F}
    (hcZ : ∀ i, cZ i ≠ 0) (S0 : SpecialLattice (L.QV.comp L.V0sub.subtype)) (hS0 : S0.R = R0)
    (S : SpecialLattice L.QV) (hS : S.R = L.latR R0 cZ) : S0.r = S.r := by
  have hϖn := hϖ.norm
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀, hQ⟩ := S0.exists_mem_R_norm_eq exists_ne_zero_V0sub
    rw [← hQ]
    refine S.norm_quadForm_le ?_
    rw [hS]; exact coe_mem_latR cZ (hS0 ▸ hx₀)
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs0, hs⟩ := S.exists_norm_eq
    obtain ⟨s₀, hs₀0, hs₀⟩ := S0.exists_norm_eq
    have hle := hϖ.norm_le_mul_of_lt hs0 (hs₀ ▸ hs ▸ hlt)
    rw [hs, hs₀] at hle
    have hr0 : 0 < S0.r := hs₀ ▸ norm_pos_iff.2 hs₀0
    by_cases hn : 0 < S0.n
    · set k : Fin S0.n := ⟨0, hn⟩
      set x : L.V := ϖ⁻¹ • s₀ • (S0.v' k : L.V) with hx
      have hxV : x ∈ L.V0sub := L.V0sub.smul_mem _ (L.V0sub.smul_mem _ (S0.v' k).2)
      have hxR : x ∈ S.R := by
        refine S.mem_R_of_norm_le ?_ fun y hy => ?_
        · have h0 : L.QV (S0.v' k : L.V) = 0 := S0.quadForm_v' k
          rw [hx, QuadraticMap.map_smul, QuadraticMap.map_smul, h0, smul_zero, smul_zero,
            norm_zero]
          exact S.r_nonneg
        · rw [hS] at hy
          obtain ⟨y₀, hy₀, a, -, rfl⟩ := hy
          rw [polar_V0sub_latR hxV, hx, QuadraticMap.polar_smul_left, smul_eq_mul, norm_mul,
            norm_inv]
          have h1 : ‖QuadraticMap.polar L.QV (s₀ • (S0.v' k : L.V)) (y₀ : L.V)‖ ≤ S0.r := by
            have h := S0.norm_polar_le (S0.smul_v'_mem_R hs₀.le k) (hS0 ▸ hy₀)
            rwa [polar_V0, Submodule.coe_smul] at h
          rw [inv_mul_le_iff₀ hϖn.1]
          exact h1.trans hle
      have hx0 := mem_of_mem_latR hcZ hxV (hS ▸ hxR)
      rw [← hS0] at hx0
      have h1 := S0.norm_polar_le hx0 (S0.v_mem_R k)
      have hvv : QuadraticMap.polar L.QV (S0.v' k : L.V) (S0.v k : L.V) = 1 := by
        rw [← polar_V0, S0.polar_v'_v, ite_eq_left rfl]
      rw [polar_V0] at h1
      change ‖QuadraticMap.polar L.QV x (S0.v k : L.V)‖ ≤ S0.r at h1
      rw [hx, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, hvv, smul_eq_mul,
        smul_eq_mul, mul_one, norm_mul, norm_inv, hs₀, inv_mul_le_iff₀ hϖn.1] at h1
      have : S0.r * 1 ≤ S0.r * ‖ϖ‖ := by linarith [h1, mul_comm S0.r ‖ϖ‖]
      have := le_of_mul_le_mul_left this hr0
      linarith [hϖn.2.1]
    · have hVan : ∀ y : ↥L.V0sub, y ∈ S0.Van := fun y =>
        mem_hypOrth.2 fun i => absurd i.2 (by omega)
      have hV0 : ∀ x ∈ L.V0sub, L.QV x = 0 → x = 0 := fun x hx h =>
        congrArg Subtype.val (S0.aniso ⟨x, hx⟩ (hVan _) h)
      obtain ⟨y, hy, hQy⟩ := exists_mem_V0sub_norm_eq hV0 S
      have hyR : y ∈ S.R := by
        refine S.mem_R_of_norm_le hQy.le fun z hz => ?_
        rw [hS] at hz
        obtain ⟨z₀, hz₀, a, -, rfl⟩ := hz
        rw [polar_V0sub_latR hy]
        have h := S0.norm_polar_Van_sq_le (hVan ⟨y, hy⟩) (hVan z₀)
        rw [polar_V0] at h
        change _ ≤ ‖L.QV y‖ * ‖L.QV (z₀ : L.V)‖ at h
        have hz0 : ‖L.QV (z₀ : L.V)‖ ≤ S0.r := S0.norm_quadForm_le (hS0 ▸ hz₀)
        have h2 : ‖L.QV y‖ * ‖L.QV (z₀ : L.V)‖ ≤ S.r ^ 2 := by
          rw [hQy, pow_two]
          exact mul_le_mul_of_nonneg_left (hz0.trans hlt.le) S.r_nonneg
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) S.r_nonneg two_ne_zero).1 (h.trans h2)
      have := S0.norm_quadForm_le (hS0 ▸ mem_of_mem_latR hcZ hy (hS ▸ hyR))
      change ‖L.QV y‖ ≤ S0.r at this
      linarith

end Form

/-! ## The adapted special structure of `R₀ ⊕ R_Z` -/

section Adapted

/-- **Gluing**: for a special lattice `S₀` of `V₀` and constants with `‖2 c_i c_{−i}‖ = |ϖ^{c₀}|`,
the system `(c_r z_r, …, c_1 z_1, v_0, …)`, `((2 c_r)⁻¹ z_{−r}, …, v'_0, …)` with the anisotropic
part of `S₀` is a special structure whose lattice contains `R₀ ⊕ R_Z`. -/
theorem exists_specialLattice_latR_of {R0 : Set ↥L.V0sub} {cZ : ℤ → F} (hcZ : ∀ i, cZ i ≠ 0)
    (S0 : SpecialLattice (L.QV.comp L.V0sub.subtype)) (hS0 : S0.R = R0)
    (hc : ∀ i : ℤ, 1 ≤ i → i ≤ L.r → ‖2 * cZ i * cZ (-i)‖ = S0.r) :
    ∃ S : SpecialLattice L.QV, S.r = S0.r ∧ L.latR R0 cZ ⊆ S.R ∧ L.r ≤ S.n ∧
      ∀ k : Fin S.n, (k : ℕ) < L.r →
        S.v k = cZ (L.r - k) • L.zV (L.r - k) ∧
        S.v' k = (2 * cZ (L.r - k))⁻¹ • L.zV (-(L.r - k)) := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hj : ∀ k : ℕ, k < L.r → 1 ≤ (L.r : ℤ) - k ∧ |(L.r : ℤ) - k| ≤ L.r ∧
      |-((L.r : ℤ) - k)| ≤ L.r ∧ (L.r : ℤ) - k ≠ 0 := fun k hk => by
    refine ⟨by omega, ?_, ?_, by omega⟩
    · rw [abs_of_pos (by omega)]; omega
    · rw [abs_neg, abs_of_pos (by omega)]; omega
  let v : Fin (L.r + S0.n) → L.V := fun k =>
    if h : (k : ℕ) < L.r then cZ (L.r - k) • L.zV (L.r - k)
    else (S0.v ⟨k - L.r, by omega⟩ : L.V)
  let v' : Fin (L.r + S0.n) → L.V := fun k =>
    if h : (k : ℕ) < L.r then (2 * cZ (L.r - k))⁻¹ • L.zV (-(L.r - k))
    else (S0.v' ⟨k - L.r, by omega⟩ : L.V)
  have hzV0 : ∀ {x : L.V}, x ∈ L.V0sub → ∀ k : ℕ, k < L.r → ∀ s : ℤ, s = 1 ∨ s = -1 →
      QuadraticMap.polar L.QV (L.zV (s * ((L.r : ℤ) - k))) x = 0 := by
    intro x hx k hk s hs
    obtain ⟨h1, h2', h3, h4⟩ := hj k hk
    rw [QuadraticMap.polar_comm]
    rcases hs with rfl | rfl
    · rw [one_mul]; exact polar_V0sub_zV hx h4 h2'
    · rw [neg_one_mul]; exact polar_V0sub_zV hx (neg_ne_zero.2 h4) h3
  have pvv' : ∀ k l, QuadraticMap.polar L.QV (v k) (v' l) = if k = l then 1 else 0 := by
    intro k l
    by_cases hk : (k : ℕ) < L.r <;> by_cases hl : (l : ℕ) < L.r <;>
      simp only [v, v', hk, hl, ↓reduceDIte]
    · obtain ⟨-, hk2, -, hk4⟩ := hj k hk
      obtain ⟨-, -, hl3, -⟩ := hj l hl
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, polar_zV_zV hk4 hk2 hl3,
        smul_eq_mul, smul_eq_mul]
      by_cases hkl : k = l
      · subst hkl
        rw [ite_eq_left (by ring), ite_eq_left rfl]
        field_simp [hcZ ((L.r : ℤ) - k)]
      · rw [ite_eq_right (fun h => hkl (Fin.ext (by omega))), ite_eq_right hkl, mul_zero,
          mul_zero]
    · rw [ite_eq_right (fun h : k = l => hl (h ▸ hk)), QuadraticMap.polar_smul_left,
        show L.zV ((L.r : ℤ) - k) = L.zV (1 * ((L.r : ℤ) - k)) by rw [one_mul],
        hzV0 (S0.v' _).2 k hk 1 (Or.inl rfl), smul_zero]
    · rw [ite_eq_right (fun h : k = l => hk (h ▸ hl)), QuadraticMap.polar_smul_right,
        QuadraticMap.polar_comm,
        show L.zV (-((L.r : ℤ) - l)) = L.zV (-1 * ((L.r : ℤ) - l)) by rw [neg_one_mul],
        hzV0 (S0.v _).2 l hl (-1) (Or.inr rfl), smul_zero]
    · rw [← polar_V0, S0.polar_v_v']
      by_cases hkl : k = l
      · subst hkl; simp
      · have hne : (⟨k - L.r, by omega⟩ : Fin S0.n) ≠ ⟨l - L.r, by omega⟩ := fun h =>
          hkl (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        rw [ite_eq_right hne, ite_eq_right hkl]
  have pvv : ∀ k l, QuadraticMap.polar L.QV (v k) (v l) = 0 := by
    intro k l
    by_cases hk : (k : ℕ) < L.r <;> by_cases hl : (l : ℕ) < L.r <;>
      simp only [v, hk, hl, ↓reduceDIte]
    · obtain ⟨hk1, hk2, -, hk4⟩ := hj k hk
      obtain ⟨hl1, hl2, -, -⟩ := hj l hl
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, polar_zV_zV hk4 hk2 hl2,
        ite_eq_right (by omega), smul_zero, smul_zero]
    · rw [QuadraticMap.polar_smul_left,
        show L.zV ((L.r : ℤ) - k) = L.zV (1 * ((L.r : ℤ) - k)) by rw [one_mul],
        hzV0 (S0.v _).2 k hk 1 (Or.inl rfl), smul_zero]
    · rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_comm,
        show L.zV ((L.r : ℤ) - l) = L.zV (1 * ((L.r : ℤ) - l)) by rw [one_mul],
        hzV0 (S0.v _).2 l hl 1 (Or.inl rfl), smul_zero]
    · rw [← polar_V0, S0.polar_v_v]
  have pv'v' : ∀ k l, QuadraticMap.polar L.QV (v' k) (v' l) = 0 := by
    intro k l
    by_cases hk : (k : ℕ) < L.r <;> by_cases hl : (l : ℕ) < L.r <;>
      simp only [v', hk, hl, ↓reduceDIte]
    · obtain ⟨hk1, -, hk3, hk4⟩ := hj k hk
      obtain ⟨hl1, -, hl3, -⟩ := hj l hl
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
        polar_zV_zV (neg_ne_zero.2 hk4) hk3 hl3, ite_eq_right (by omega), smul_zero, smul_zero]
    · rw [QuadraticMap.polar_smul_left,
        show L.zV (-((L.r : ℤ) - k)) = L.zV (-1 * ((L.r : ℤ) - k)) by rw [neg_one_mul],
        hzV0 (S0.v' _).2 k hk (-1) (Or.inr rfl), smul_zero]
    · rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_comm,
        show L.zV (-((L.r : ℤ) - l)) = L.zV (-1 * ((L.r : ℤ) - l)) by rw [neg_one_mul],
        hzV0 (S0.v' _).2 l hl (-1) (Or.inr rfl), smul_zero]
    · rw [← polar_V0, S0.polar_v'_v']
  have hvn : ∀ i : Fin S0.n, v ⟨L.r + i, by omega⟩ = S0.v i := fun i => by
    simp only [v, show ¬ (L.r + (i : ℕ) < L.r) by omega, ↓reduceDIte]
    congr 2; ext; simp
  have hv'n : ∀ i : Fin S0.n, v' ⟨L.r + i, by omega⟩ = S0.v' i := fun i => by
    simp only [v', show ¬ (L.r + (i : ℕ) < L.r) by omega, ↓reduceDIte]
    congr 2; ext; simp
  have hVanEq : ∀ x : L.V, x ∈ hypOrth L.QV v v' ↔ ∃ h : x ∈ L.V0sub, ⟨x, h⟩ ∈ S0.Van := by
    intro x
    constructor
    · intro hx
      have hxV : x ∈ L.V0sub := by
        refine mem_V0sub_of_polar_zV fun j hj1 hj2 => ?_
        rw [QuadraticMap.polar_comm]
        rcases lt_or_gt_of_ne (abs_pos.1 (by omega : 0 < |j|)) with hjn | hjp
        · rw [abs_of_neg hjn] at hj2
          have := ((mem_hypOrth.1 hx) ⟨L.r - (-j).toNat, by omega⟩).2
          simp only [v', show L.r - (-j).toNat < L.r by omega, ↓reduceDIte,
            QuadraticMap.polar_smul_left, smul_eq_mul] at this
          rw [show -((L.r : ℤ) - ((L.r - (-j).toNat : ℕ) : ℤ)) = j by omega] at this
          exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (mul_ne_zero h2 (hcZ _)))
        · rw [abs_of_pos hjp] at hj2
          have := ((mem_hypOrth.1 hx) ⟨L.r - j.toNat, by omega⟩).1
          simp only [v, show L.r - j.toNat < L.r by omega, ↓reduceDIte,
            QuadraticMap.polar_smul_left, smul_eq_mul] at this
          rw [show (L.r : ℤ) - ((L.r - j.toNat : ℕ) : ℤ) = j by omega] at this
          exact (mul_eq_zero.1 this).resolve_left (hcZ _)
      refine ⟨hxV, mem_hypOrth.2 fun i => ⟨?_, ?_⟩⟩
      · rw [polar_V0, ← hvn]; exact ((mem_hypOrth.1 hx) _).1
      · rw [polar_V0, ← hv'n]; exact ((mem_hypOrth.1 hx) _).2
    · rintro ⟨hxV, hy⟩
      refine mem_hypOrth.2 fun k => ?_
      by_cases hk : (k : ℕ) < L.r
      · simp only [v, v', hk, ↓reduceDIte, QuadraticMap.polar_smul_left]
        rw [show L.zV ((L.r : ℤ) - k) = L.zV (1 * ((L.r : ℤ) - k)) by rw [one_mul],
          show L.zV (-((L.r : ℤ) - k)) = L.zV (-1 * ((L.r : ℤ) - k)) by rw [neg_one_mul],
          hzV0 hxV k hk 1 (Or.inl rfl), hzV0 hxV k hk (-1) (Or.inr rfl), smul_zero, smul_zero]
        exact ⟨rfl, rfl⟩
      · have hk' : k = ⟨L.r + (k - L.r : ℕ), by omega⟩ := Fin.ext (by simp; omega)
        have e1 := hvn ⟨(k : ℕ) - L.r, by omega⟩
        have e2 := hv'n ⟨(k : ℕ) - L.r, by omega⟩
        simp only at e1 e2
        rw [hk', e1, e2]
        exact (mem_hypOrth.1 hy) _
  let S : SpecialLattice L.QV :=
    { n := L.r + S0.n, v := v, v' := v', polar_v_v' := pvv', polar_v_v := pvv,
      polar_v'_v' := pv'v'
      aniso := fun x hx hQ => by
        obtain ⟨h, hy⟩ := (hVanEq x).1 hx
        exact congrArg Subtype.val (S0.aniso ⟨x, h⟩ hy hQ)
      r := S0.r
      exists_norm_eq := S0.exists_norm_eq
      attained := fun hne => by
        have hne' : S0.Van ≠ ⊥ := fun h0 => hne (eq_bot_iff.2 fun x hx => by
          obtain ⟨h, hy⟩ := (hVanEq x).1 hx
          rw [h0, Submodule.mem_bot] at hy
          rw [Submodule.mem_bot]
          exact congrArg Subtype.val hy)
        obtain ⟨y, hy, hQy⟩ := S0.attained hne'
        exact ⟨y, (hVanEq y).2 ⟨y.2, hy⟩, hQy⟩ }
  have hSv : ∀ k, S.v k = v k := fun _ => rfl
  have hSv' : ∀ k, S.v' k = v' k := fun _ => rfl
  refine ⟨S, rfl, ?_, by change L.r ≤ L.r + S0.n; omega, fun k hk => ⟨?_, ?_⟩⟩
  · rintro x ⟨x0, hx0, a, ha, rfl⟩
    refine S.add_mem_R ?_ (S.sum_mem_R _ fun i hi => ?_)
    · obtain ⟨a0, b0, y, ha0, hb0, hy, hQy, rfl⟩ := hS0 ▸ hx0
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
      refine S.add_mem_R (S.add_mem_R (S.sum_mem_R _ fun i _ => ?_) (S.sum_mem_R _ fun i _ => ?_))
        ?_
      · rw [← hvn, ← hSv]; exact S.smul_mem_R (ha0 i) (S.v_mem_R _)
      · rw [← hv'n, ← hSv']; exact S.smul_v'_mem_R (hb0 i) _
      · exact ⟨0, 0, y, fun _ => by simp, fun _ => by simp [S.r_nonneg],
          (hVanEq y).2 ⟨y.2, hy⟩, hQy, by simp⟩
    · have hi' := Finset.mem_filter.1 hi
      have hir : |i| ≤ L.r := abs_le.2 (Finset.mem_Icc.1 hi'.1)
      refine S.smul_mem_R ((absF_le_one_iff _).1 (ha i)) ?_
      rcases lt_or_gt_of_ne hi'.2 with hin | hip
      · rw [abs_of_neg hin] at hir
        have hk : L.r - (-i).toNat < L.r := by omega
        have hkS : L.r - (-i).toNat < S.n := by change _ < L.r + S0.n; omega
        have h1 : S.v' ⟨L.r - (-i).toNat, hkS⟩ = (2 * cZ (-i))⁻¹ • L.zV i := by
          rw [hSv']
          simp only [v', hk, ↓reduceDIte]
          rw [show (L.r : ℤ) - ((L.r - (-i).toNat : ℕ) : ℤ) = -i by omega, neg_neg]
        have h2c : cZ i • L.zV i = (2 * cZ (-i) * cZ (-(-i))) • S.v' ⟨L.r - (-i).toNat, hkS⟩ := by
          rw [h1, smul_smul, neg_neg]
          congr 1
          field_simp [hcZ (-i)]
        rw [h2c]
        exact S.smul_v'_mem_R (hc (-i) (by omega) (by omega)).le _
      · rw [abs_of_pos hip] at hir
        have hk : L.r - i.toNat < L.r := by omega
        have hkS : L.r - i.toNat < S.n := by change _ < L.r + S0.n; omega
        have h1 : S.v ⟨L.r - i.toNat, hkS⟩ = cZ i • L.zV i := by
          rw [hSv]
          simp only [v, hk, ↓reduceDIte]
          rw [show (L.r : ℤ) - ((L.r - i.toNat : ℕ) : ℤ) = i by omega]
        rw [← h1]
        exact S.v_mem_R _
  · rw [hSv]; simp only [v, hk, ↓reduceDIte]
  · rw [hSv']; simp only [v', hk, ↓reduceDIte]

/-- **B0: the special lattice `R = R₀ ⊕ R_Z` of W1 §7.2 has a special structure adapted to the
`z_i`**: its hyperbolic system begins with `v_k = c_{r−k} z_{r−k}`,
`v'_k = (2 c_{r−k})⁻¹ z_{−(r−k)}` (`k < r`).  The constants are forced by `R` being special
(`norm_two_mul_cZ_eq`, `r_eq_of_latR`); the glued structure has a lattice containing `R` with the
same `|ϖ^c|`, hence equal to it (`SpecialLattice.R_eq_of_subset`). -/
theorem exists_specialLattice_latR {ψ : NontrivialAddChar F} (I : L.W1Input ψ) :
    ∃ S : SpecialLattice L.QV, S.R = L.latR I.R0 I.cZ ∧ L.r ≤ S.n ∧
      ∀ k : Fin S.n, (k : ℕ) < L.r →
        S.v k = I.cZ (L.r - k) • L.zV (L.r - k) ∧
        S.v' k = (2 * I.cZ (L.r - k))⁻¹ • L.zV (-(L.r - k)) := by
  obtain ⟨S0, hS0⟩ := I.hR0.exists_specialLattice I.hϖ.ne_zero
  obtain ⟨SR, hSR⟩ := I.hR.exists_specialLattice I.hϖ.ne_zero
  have h0 : (0 : ↥L.V0sub) ∈ I.R0 := hS0 ▸ S0.zero_mem_R
  have hr := r_eq_of_latR I.hϖ I.cZ_ne S0 hS0 SR hSR
  have hc : ∀ i : ℤ, 1 ≤ i → i ≤ L.r → ‖2 * I.cZ i * I.cZ (-i)‖ = S0.r := fun i hi1 hi => by
    rw [hr]; exact norm_two_mul_cZ_eq I.hϖ h0 I.cZ_ne SR hSR hi1 hi
  obtain ⟨S, hSr, hsub, hn, hv⟩ := exists_specialLattice_latR_of I.cZ_ne S0 hS0 hc
  refine ⟨S, ?_, hn, hv⟩
  rw [← hSR] at hsub ⊢
  exact SR.R_eq_of_subset S (hSr.trans hr) hsub

end Adapted

end LuoDatum

end GSpinGGP
