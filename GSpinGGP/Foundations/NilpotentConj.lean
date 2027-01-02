/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.Algebra.Lie.InnerAutomorphism

/-!
# Conjugation by exponentials of nilpotent elements, and filtrations

Pure algebra in an associative `ℚ`-algebra `A`, with the finite exponential `IsNilpotent.exp` and
the finite logarithm `IsNilpotent.log` (Tau Ceti).  Everything here is stated for an arbitrary
`ℚ`-algebra and does not depend on the rest of this project.

* `exp_mul_mul_exp_neg`: `e^a b e^{−a} = e^{ad a} b` for nilpotent `a` (from Tau Ceti's
  `TauCeti.expAd_apply_eq_exp_mul_exp_neg`).
* `exp_mul_mul_exp_neg_sub_mem`, `log_mul_sub_mul_log_mem`: the Lie-algebra / group dictionary
  for a pair of subspaces `S, S'` with `ad`, respectively conjugation minus the identity, mapping
  `S` and `S'` into `S'`.  For `S = S'` this is: `a` normalizes `S` (in the Lie sense) iff `e^a`
  normalizes `S`, and `u` normalizes `S` iff `log u` does.
* `add_pow_sub_pow_mem_of_filtration_one`, `exp_add_sub_exp_sub_mem_of_filtration`,
  `log_sub_log_sub_mem_of_filtration`, `log_exp_mul_exp_add_sub_mem_of_filtration`,
  `log_exp_add_mul_exp_add_sub_mem_of_filtration` (both factors vary): for a
  decreasing multiplicative filtration `I` and `M ∈ I c` (`c ≥ 1`), `e^{N+M} − e^N − M`,
  `log b − log a − (b − a)` and `log(e^{N₀} e^{N+M}) − log(e^{N₀} e^N) − M` lie in `I (c + 1)`
  (for `N, N₀`, `a − 1` of weight `≥ 1`): the changes of variables between a unipotent group and
  its Lie algebra are triangular for the filtration.
-/

noncomputable section

open Finset IsNilpotent

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-! ## Conjugation by exponentials -/

/-- `ad a = L_a − R_a` as a `ℚ`-linear endomorphism of `A`. -/
local notation "adQ" a => (LinearMap.mulLeft ℚ a - LinearMap.mulRight ℚ a : Module.End ℚ A)

/-- `ad a = L_a − R_a` is nilpotent for nilpotent `a` (Mathlib's
`LieAlgebra.ad_nilpotent_of_nilpotent`, in the form `L_a − R_a`). -/
theorem isNilpotent_mulLeft_sub_mulRight {a : A} (ha : IsNilpotent a) : IsNilpotent (adQ a) := by
  have h := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) ha
  rwa [LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply] at h

/-- **`e^a b e^{−a} = e^{ad a} b`** for a nilpotent element `a` of a `ℚ`-algebra (Tau Ceti's
`TauCeti.expAd_apply_eq_exp_mul_exp_neg` with `TauCeti.expAd_apply`, in the form `L_a − R_a`). -/
theorem exp_mul_mul_exp_neg {a : A} (ha : IsNilpotent a) (b : A) :
    exp a * b * exp (-a) = exp (adQ a) b := by
  have h := TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := ℚ) (y := b) ha
  rw [TauCeti.expAd_apply _ (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) ha),
    LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply] at h
  exact h.symm

/-- The inverse of a unit whose value is `e^N` is `e^{−N}` (`N` nilpotent; Tau Ceti's
`TauCeti.coe_inv_nilpotentExpUnit` for an arbitrary unit with that value). -/
theorem val_inv_eq_exp_neg_of_val_eq_exp {u : Aˣ} {N : A} (hN : IsNilpotent N)
    (hu : (u : A) = exp N) : ((u⁻¹ : Aˣ) : A) = exp (-N) := by
  have : u = TauCeti.nilpotentExpUnit hN := Units.ext (by rw [hu, TauCeti.coe_nilpotentExpUnit])
  rw [this, TauCeti.coe_inv_nilpotentExpUnit]

variable {R : Type*} [Semiring R] [SMul ℚ R] [Module R A] [IsScalarTower ℚ R A]

omit [SMul ℚ R] [IsScalarTower ℚ R A] in
/-- If `D` maps `S` into `S'` and `S'` into itself, so does `D^{i+1}` on `S`. -/
theorem pow_succ_apply_mem {S S' : Submodule R A} {D : Module.End ℚ A}
    (h1 : ∀ s ∈ S, D s ∈ S') (h2 : ∀ s ∈ S', D s ∈ S') (i : ℕ) {s : A} (hs : s ∈ S) :
    (D ^ (i + 1)) s ∈ S' := by
  induction i with
  | zero => simpa using h1 s hs
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact h2 _ ih

/-- `e^D − 1` maps `S` into `S'` when the nilpotent `D` maps `S` into `S'` and `S'` into itself. -/
theorem exp_sub_one_apply_mem {S S' : Submodule R A} {D : Module.End ℚ A} (hD : IsNilpotent D)
    (h1 : ∀ s ∈ S, D s ∈ S') (h2 : ∀ s ∈ S', D s ∈ S') {s : A} (hs : s ∈ S) :
    exp D s - s ∈ S' := by
  obtain ⟨k, hk⟩ := hD
  rw [exp_eq_sum (pow_eq_zero_of_le k.le_succ hk), sum_range_succ']
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_apply_eq_self,
    add_sub_cancel_right]
  exact sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (pow_succ_apply_mem h1 h2 i hs)

/-- `log T` maps `S` into `S'` when `T − 1` (nilpotent) maps `S` into `S'` and `S'` into itself. -/
theorem log_apply_mem {S S' : Submodule R A} {T : Module.End ℚ A} (hT : IsNilpotent (T - 1))
    (h1 : ∀ s ∈ S, (T - 1) s ∈ S') (h2 : ∀ s ∈ S', (T - 1) s ∈ S') {s : A} (hs : s ∈ S) :
    log T s ∈ S' := by
  obtain ⟨k, hk⟩ := hT
  rw [log_eq_sum (pow_eq_zero_of_le k.le_succ hk), sum_range_succ']
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    pow_zero, Nat.cast_zero, div_zero, zero_smul, add_zero]
  exact sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (pow_succ_apply_mem h1 h2 i hs)

/-- **Exponentials of a Lie normalizer** (pure algebra, for an arbitrary `ℚ`-algebra; independent of the rest of this project): for nilpotent `a` with `[a, S] ⊆ S'` and
`[a, S'] ⊆ S'`, `e^a s e^{−a} − s ∈ S'` for `s ∈ S`.  For `S = S'`: `e^a` normalizes `S`. -/
theorem exp_mul_mul_exp_neg_sub_mem {S S' : Submodule R A} {a : A} (ha : IsNilpotent a)
    (h1 : ∀ s ∈ S, a * s - s * a ∈ S') (h2 : ∀ s ∈ S', a * s - s * a ∈ S') {s : A}
    (hs : s ∈ S) : exp a * s * exp (-a) - s ∈ S' := by
  rw [exp_mul_mul_exp_neg ha]
  exact exp_sub_one_apply_mem (isNilpotent_mulLeft_sub_mulRight ha) (fun s hs => h1 s hs)
    (fun s hs => h2 s hs) hs

/-- **Logarithms of a normalizer** (pure algebra, for an arbitrary `ℚ`-algebra; independent of the rest of this project): for a unit `u` with `u − 1` nilpotent,
`u s u⁻¹ − s ∈ S'` for `s ∈ S` and for `s ∈ S'` imply `[log u, s] ∈ S'` for `s ∈ S`.  Conjugation
by `u = e^{log u}` is `e^{ad log u}`, so `ad log u = log(conj u)` is a polynomial without constant
term in `conj u − 1`. -/
theorem log_mul_sub_mul_log_mem {S S' : Submodule R A} {u : Aˣ} (hu : IsNilpotent ((u : A) - 1))
    (h1 : ∀ s ∈ S, (u : A) * s * ((u⁻¹ : Aˣ) : A) - s ∈ S')
    (h2 : ∀ s ∈ S', (u : A) * s * ((u⁻¹ : Aˣ) : A) - s ∈ S') {s : A} (hs : s ∈ S) :
    log (u : A) * s - s * log (u : A) ∈ S' := by
  set X := log (u : A)
  have hX : IsNilpotent X := isNilpotent_log hu
  have hexp : exp X = u := exp_log hu
  have hinv : ((u⁻¹ : Aˣ) : A) = exp (-X) := val_inv_eq_exp_neg_of_val_eq_exp hX hexp.symm
  have hconj : ∀ b, exp (adQ X) b = (u : A) * b * ((u⁻¹ : Aˣ) : A) := fun b => by
    rw [← exp_mul_mul_exp_neg hX, hexp, hinv]
  have hD := isNilpotent_mulLeft_sub_mulRight hX
  have key := log_apply_mem (T := exp (adQ X)) (isNilpotent_exp_sub_one hD)
    (S := S) (S' := S') (fun s hs => by simpa [hconj] using h1 s hs)
    (fun s hs => by simpa [hconj] using h2 s hs) hs
  rw [log_exp hD] at key
  simpa using key

/-! ## Filtrations -/

section Filtration

variable (I : ℤ → Submodule R A) (hanti : Antitone I)
  (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
include hanti hmul hone

omit [Algebra ℚ A] [SMul ℚ R] [IsScalarTower ℚ R A] hanti in
/-- `Zⁿ ∈ I n` for `Z ∈ I 1`. -/
theorem pow_mem_of_filtration_one {Z : A} (hZ : Z ∈ I 1) (n : ℕ) : Z ^ n ∈ I n := by
  induction n with
  | zero => simpa using hone
  | succ n ih => rw [_root_.pow_succ]; exact_mod_cast hmul _ _ _ _ ih hZ

omit [Algebra ℚ A] [SMul ℚ R] [IsScalarTower ℚ R A] in
/-- For `Z ∈ I 1`, `W ∈ I c` (`c ≥ 1`): `(Z + W)^{n+2} − Z^{n+2} ∈ I (c + 1)` (the words with at
least one `W` and at least two letters). -/
theorem add_pow_sub_pow_mem_of_filtration_one {c : ℤ} (hc : 1 ≤ c) {Z W : A} (hZ : Z ∈ I 1)
    (hW : W ∈ I c) (n : ℕ) : (Z + W) ^ (n + 2) - Z ^ (n + 2) ∈ I (c + 1) := by
  have hZW : Z + W ∈ I 1 := add_mem hZ (hanti hc hW)
  have hZ0 : Z ∈ I 0 := hanti (by norm_num) hZ
  induction n with
  | zero =>
    have e : (Z + W) ^ (0 + 2) - Z ^ (0 + 2) = (Z + W) * W + W * Z := by noncomm_ring
    rw [e]
    refine add_mem ?_ ?_
    · simpa [add_comm] using hmul _ _ _ _ hZW hW
    · exact hmul _ _ _ _ hW hZ
  | succ n ih =>
    have e : (Z + W) ^ (n + 1 + 2) - Z ^ (n + 1 + 2) =
        (Z + W) * ((Z + W) ^ (n + 2) - Z ^ (n + 2)) + W * Z ^ (n + 2) := by
      rw [pow_succ' (Z + W), pow_succ' Z]; noncomm_ring
    rw [e]
    refine add_mem (hanti (by omega) (hmul _ _ _ _ hZW ih)) ?_
    exact hanti (by push_cast; omega)
      (hmul _ _ _ _ hW (pow_mem_of_filtration_one I hmul hone hZ (n + 2)))

/-- `e^N − 1 ∈ I 1` for nilpotent `N ∈ I 1`. -/
theorem exp_sub_one_mem_of_filtration {N : A} (hN : N ∈ I 1) (hnil : IsNilpotent N) :
    exp N - 1 ∈ I 1 := by
  obtain ⟨k, hk⟩ := hnil
  rw [exp_eq_sum (pow_eq_zero_of_le k.le_succ hk), sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  refine sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ ?_
  exact hanti (by omega) (pow_mem_of_filtration_one I hmul hone hN (i + 1))

/-- **The exponential is triangular for the filtration**: for nilpotent `N, N + M` with `N ∈ I 1`
and `M ∈ I c` (`c ≥ 1`), `e^{N+M} − e^N − M ∈ I (c + 1)`. -/
theorem exp_add_sub_exp_sub_mem_of_filtration {c : ℤ} (hc : 1 ≤ c) {N M : A} (hN : N ∈ I 1)
    (hM : M ∈ I c) (hnN : IsNilpotent N) (hnNM : IsNilpotent (N + M)) :
    exp (N + M) - exp N - M ∈ I (c + 1) := by
  obtain ⟨k, hk⟩ := hnN
  obtain ⟨l, hl⟩ := hnNM
  have h1 : N ^ (k + l + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  have h2 : (N + M) ^ (k + l + 2) = 0 := pow_eq_zero_of_le (by omega) hl
  rw [exp_eq_sum h1, exp_eq_sum h2, ← sum_sub_distrib, sum_range_succ', sum_range_succ']
  simp only [← smul_sub, pow_zero, sub_self, add_zero, zero_add, pow_one,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, add_sub_cancel_left, add_sub_cancel_right]
  refine sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ ?_
  exact add_pow_sub_pow_mem_of_filtration_one I hanti hmul hone hc hN hM i

/-- **The logarithm is triangular for the filtration**: for `a − 1 ∈ I 1`, `b − a ∈ I c`
(`c ≥ 1`), `a − 1` and `b − 1` nilpotent: `log b − log a − (b − a) ∈ I (c + 1)`. -/
theorem log_sub_log_sub_mem_of_filtration {c : ℤ} (hc : 1 ≤ c) {a b : A} (ha : a - 1 ∈ I 1)
    (hab : b - a ∈ I c) (hna : IsNilpotent (a - 1)) (hnb : IsNilpotent (b - 1)) :
    log b - log a - (b - a) ∈ I (c + 1) := by
  obtain ⟨k, hk⟩ := hna
  obtain ⟨l, hl⟩ := hnb
  have h1 : (a - 1) ^ (k + l + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  have h2 : (b - 1) ^ (k + l + 2) = 0 := pow_eq_zero_of_le (by omega) hl
  have hb : b - 1 = (a - 1) + (b - a) := by abel
  rw [log_eq_sum h1, log_eq_sum h2, ← sum_sub_distrib, sum_range_succ', sum_range_succ']
  simp only [← smul_sub, pow_zero, sub_self, add_zero, pow_one, Nat.cast_zero,
    Nat.cast_one, zero_add, div_one]
  rw [show ((-1 : ℚ) ^ (1 + 1)) = 1 by norm_num, one_smul,
    show b - 1 - (a - 1) = b - a by abel, add_sub_cancel_right]
  refine sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ ?_
  rw [hb]
  exact add_pow_sub_pow_mem_of_filtration_one I hanti hmul hone hc ha hab i

/-- **Left translation in exponential coordinates is triangular**: for nilpotent `N₀, N, N + M`
of weight `≥ 1` and `M ∈ I c` (`c ≥ 1`), with `e^{N₀} e^N − 1`, `e^{N₀} e^{N+M} − 1` nilpotent,
`log(e^{N₀} e^{N+M}) − log(e^{N₀} e^N) − M ∈ I (c + 1)`. -/
theorem log_exp_mul_exp_add_sub_mem_of_filtration {c : ℤ} (hc : 1 ≤ c) {N₀ N M : A}
    (hN₀ : N₀ ∈ I 1) (hN : N ∈ I 1) (hM : M ∈ I c) (hn₀ : IsNilpotent N₀) (hnN : IsNilpotent N)
    (hnNM : IsNilpotent (N + M)) (ha : IsNilpotent (exp N₀ * exp N - 1))
    (hb : IsNilpotent (exp N₀ * exp (N + M) - 1)) :
    log (exp N₀ * exp (N + M)) - log (exp N₀ * exp N) - M ∈ I (c + 1) := by
  have hy := exp_sub_one_mem_of_filtration I hanti hmul hone hN₀ hn₀
  have hz := exp_sub_one_mem_of_filtration I hanti hmul hone hN hnN
  have hr := exp_add_sub_exp_sub_mem_of_filtration I hanti hmul hone hc hN hM hnN hnNM
  set y := exp N₀ - 1
  set r := exp (N + M) - exp N - M
  have hc0 : (0 : ℤ) ≤ c := by omega
  -- `b − a = M + y M + (1 + y) r`
  have hdiff : exp N₀ * exp (N + M) - exp N₀ * exp N - M = y * M + (1 + y) * r := by
    simp only [y, r]; noncomm_ring
  have hrest : exp N₀ * exp (N + M) - exp N₀ * exp N - M ∈ I (c + 1) := by
    rw [hdiff]
    refine add_mem (by simpa [add_comm] using hmul _ _ _ _ hy hM) ?_
    have h1y : 1 + y ∈ I 0 := add_mem hone (hanti (by norm_num) hy)
    simpa using hmul _ _ _ _ h1y hr
  have hab : exp N₀ * exp (N + M) - exp N₀ * exp N ∈ I c := by
    have := add_mem (hanti (by omega : c ≤ c + 1) hrest) hM
    simpa using this
  have ha1 : exp N₀ * exp N - 1 ∈ I 1 := by
    have e : exp N₀ * exp N - 1 = y + (exp N - 1) + y * (exp N - 1) := by
      simp only [y]; noncomm_ring
    rw [e]
    exact add_mem (add_mem hy hz) (hanti (by norm_num) (hmul _ _ _ _ hy hz))
  have hlog := log_sub_log_sub_mem_of_filtration I hanti hmul hone hc ha1 hab ha hb
  have e : log (exp N₀ * exp (N + M)) - log (exp N₀ * exp N) - M =
      (log (exp N₀ * exp (N + M)) - log (exp N₀ * exp N) -
        (exp N₀ * exp (N + M) - exp N₀ * exp N)) +
      (exp N₀ * exp (N + M) - exp N₀ * exp N - M) := by abel
  rw [e]
  exact add_mem hlog hrest

/-- **Products of exponentials in exponential coordinates are triangular in both factors**: for
nilpotent `N', N' + M', N, N + M` of weight `≥ 1` with `M', M ∈ I c` (`c ≥ 1`), and `e^{N'} e^N`,
`e^{N'+M'} e^{N+M}` unipotent,
`log(e^{N'+M'} e^{N+M}) − log(e^{N'} e^N) − (M' + M) ∈ I (c + 1)`. -/
theorem log_exp_add_mul_exp_add_sub_mem_of_filtration {c : ℤ} (hc : 1 ≤ c) {N' M' N M : A}
    (hN' : N' ∈ I 1) (hM' : M' ∈ I c) (hN : N ∈ I 1) (hM : M ∈ I c) (hnN' : IsNilpotent N')
    (hnNM' : IsNilpotent (N' + M')) (hnN : IsNilpotent N) (hnNM : IsNilpotent (N + M))
    (ha : IsNilpotent (exp N' * exp N - 1))
    (hb : IsNilpotent (exp (N' + M') * exp (N + M) - 1)) :
    log (exp (N' + M') * exp (N + M)) - log (exp N' * exp N) - (M' + M) ∈ I (c + 1) := by
  have hc' : c ≤ c + 1 := by omega
  have hr' := exp_add_sub_exp_sub_mem_of_filtration I hanti hmul hone hc hN' hM' hnN' hnNM'
  have hr := exp_add_sub_exp_sub_mem_of_filtration I hanti hmul hone hc hN hM hnN hnNM
  have hy' := exp_sub_one_mem_of_filtration I hanti hmul hone hN' hnN'
  have hy := exp_sub_one_mem_of_filtration I hanti hmul hone hN hnN
  have hz := exp_sub_one_mem_of_filtration I hanti hmul hone (add_mem hN (hanti hc hM)) hnNM
  set r' := exp (N' + M') - exp N' - M'
  set r := exp (N + M) - exp N - M
  set y' := exp N' - 1
  set y := exp N - 1
  set z := exp (N + M) - 1
  -- `b − a − (M' + M)` as a sum of terms of weight `≥ c + 1`
  have e : exp (N' + M') * exp (N + M) - exp N' * exp N - (M' + M) =
      M' * z + r' * (1 + z) + y' * M + (1 + y') * r := by
    simp only [r', r, y', z]; noncomm_ring
  have h1z : 1 + z ∈ I 0 := add_mem hone (hanti (by norm_num) hz)
  have h1y' : 1 + y' ∈ I 0 := add_mem hone (hanti (by norm_num) hy')
  have hrest : exp (N' + M') * exp (N + M) - exp N' * exp N - (M' + M) ∈ I (c + 1) := by
    rw [e]
    refine add_mem (add_mem (add_mem (hmul _ _ _ _ hM' hz) ?_) ?_) ?_
    · simpa using hmul _ _ _ _ hr' h1z
    · simpa [add_comm] using hmul _ _ _ _ hy' hM
    · simpa using hmul _ _ _ _ h1y' hr
  have hab : exp (N' + M') * exp (N + M) - exp N' * exp N ∈ I c := by
    simpa using add_mem (hanti hc' hrest) (add_mem hM' hM)
  have ha1 : exp N' * exp N - 1 ∈ I 1 := by
    have e1 : exp N' * exp N - 1 = y' + (1 + y') * y := by simp only [y', y]; noncomm_ring
    rw [e1]
    exact add_mem hy' (by simpa using hmul _ _ _ _ h1y' hy)
  have hlog := log_sub_log_sub_mem_of_filtration I hanti hmul hone hc ha1 hab ha hb
  simpa using add_mem hlog hrest

end Filtration

end GSpinGGP
