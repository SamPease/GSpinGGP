/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpHaar
import GSpinGGP.Foundations.ExpFiltration

/-!
# The exponential away from `0`: conjugation, powers and injectivity modulo scalars

On a finite-dimensional algebra `A` over a `p`-adic field, `expA` is defined everywhere (as `0`
where its series diverges), and most of its algebraic identities are only available near `0`.
This file extends what is needed to elements that are *conjugate* to small elements, or whose
exponential series converges:

* `map_expA_of_ne_zero`: a linear map preserving powers commutes with `exp` wherever `e^X ≠ 0`;
* `expA_mul_eq_sum_mul_expA`: if `(ad a)^{K+1} b = 0` and `e^a ≠ 0`, then
  `e^a b = (∑_{k ≤ K} (ad a)^k b / k!) e^a` (no smallness of `a`);
* `exists_nhds_expA_nsmul`, `exists_nhds_expA_nsmul_conj`: `e^{nX} = (e^X)^n` for `X` conjugate (by
  a unit) to an element of a fixed neighbourhood of `0`;
* `exists_nhds_eq_of_expA_eq_algebraMap_mul`: near `0`, `e^W = c e^{W'}` with `c` a scalar and
  `W, W'` in a subspace meeting the scalars only in `0` forces `W = W'`;
* `eq_of_expA_eq_algebraMap_mul_of_nsmul`: the same for all `X, X'` satisfying the power law, by
  passing to `m^k`-th powers (`‖m‖ < 1`), which are small.
-/

noncomputable section

open Topology Filter

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace GSpinGGP

variable (F : Type) [NontriviallyNormedField F] [PAdicField F] {A : Type*} [Ring A] [Algebra F A]
  [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]

/-! ## Linear maps preserving powers -/

/-- **`φ(e^X) = e^{φ X}` wherever `e^X ≠ 0`**, for a linear map `φ` preserving the powers of `X`:
the series of `X` converges (`hasSum_expA_of_ne_zero`), `φ` is continuous, and its image is the
series of `φ X`. -/
theorem map_expA_of_ne_zero {B : Type*} [Ring B] [Algebra F B] [Module.Finite F B]
    [TopologicalSpace B] [IsModuleTopology F B] (φ : A →ₗ[F] B) {X : A}
    (hφ : ∀ n : ℕ, φ (X ^ n) = φ X ^ n) (hX : expA F X ≠ 0) :
    φ (expA F X) = expA F (φ X) := by
  letI := isTopologicalRing_of_moduleTopology F B
  haveI := t2Space_of_moduleTopology F B
  have hφc : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  have h1 := (hasSum_expA_of_ne_zero F hX).map φ hφc
  have e : (φ ∘ fun n : ℕ => ((n.factorial : F)⁻¹) • X ^ n) =
      fun n : ℕ => ((n.factorial : F)⁻¹) • φ X ^ n := by
    funext n; simp [map_smul, hφ]
  rw [e] at h1
  letI := isTopologicalRing_of_moduleTopology F A
  have e2 : expA F (φ X) = ∑' n : ℕ, ((n.factorial : F)⁻¹) • φ X ^ n := by
    rw [expA, NormedSpace.exp_eq_tsum F]
  rw [e2, h1.tsum_eq]

/-! ## `e^a b = (e^{ad a} b) e^a` when `ad a` is nilpotent on `b` -/

/-- `ad a = L_a − R_a` on `A`. -/
private abbrev adL (a : A) : Module.End F A := LinearMap.mulLeft F a - LinearMap.mulRight F a

private theorem commute_adL_mulRight (a : A) :
    Commute (adL F a) (LinearMap.mulRight F a) := by
  have h : Commute (LinearMap.mulLeft F a) (LinearMap.mulRight F a) :=
    LinearMap.commute_mulLeft_right a a
  exact h.sub_left (Commute.refl _)

/-- `aⁿ b = ∑_{k ≤ n} C(n,k) (ad a)^k b · a^{n-k}` (`L_a = ad a + R_a`, commuting). -/
private theorem pow_mul_eq_sum (a b : A) (n : ℕ) :
    a ^ n * b = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : F) • (((adL F a) ^ k) b * a ^ (n - k)) := by
  have hL : LinearMap.mulLeft F a = adL F a + LinearMap.mulRight F a := by simp
  have h1 : a ^ n * b = (LinearMap.mulLeft F a ^ n) b := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, pow_succ', mul_apply_eq_comp, ← ih]; rfl
  rw [h1, hL, (commute_adL_mulRight F a).add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul F]
  congr 1
  have hc : Commute ((adL F a) ^ k) (LinearMap.mulRight F a ^ (n - k)) :=
    ((commute_adL_mulRight F a).pow_left k).pow_right _
  rw [hc.eq, mul_apply_eq_comp]
  have hR : ∀ (m : ℕ) (x : A), (LinearMap.mulRight F a ^ m) x = x * a ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.mulRight_apply, mul_assoc, ← pow_succ']
  exact hR _ _

/-- **`e^a b = (∑_{k ≤ K} (ad a)^k b / k!) e^a`** whenever `(ad a)^{K+1} b = 0` and the series of
`a` converges (`e^a ≠ 0`); no smallness of `a` is needed: the series of `e^a b` is a finite sum of
shifted copies of the series of `e^a`. -/
theorem expA_mul_eq_sum_mul_expA {a : A} (ha : expA F a ≠ 0) (b : A) {K : ℕ}
    (hK : ((LinearMap.mulLeft F a - LinearMap.mulRight F a) ^ (K + 1)) b = 0) :
    expA F a * b = (∑ k ∈ Finset.range (K + 1), ((k.factorial : F)⁻¹) •
      ((LinearMap.mulLeft F a - LinearMap.mulRight F a) ^ k) b) * expA F a := by
  letI := isTopologicalRing_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A
  set D := adL F a with hD
  have hDk : ∀ k, K + 1 ≤ k → (D ^ k) b = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show K + 1 + j = j + (K + 1) by omega, pow_add, mul_apply_eq_comp]
    change (D ^ j) (((LinearMap.mulLeft F a - LinearMap.mulRight F a) ^ (K + 1)) b) = 0
    rw [hK, map_zero]
  have hS := hasSum_expA_of_ne_zero F ha
  -- the left side
  have hL : HasSum (fun n : ℕ => (((n.factorial : F)⁻¹) • a ^ n) * b) (expA F a * b) :=
    hS.mul_right b
  -- the right side, one shifted series for each `k ≤ K`
  set c : ℕ → A := fun k => ((k.factorial : F)⁻¹) • (D ^ k) b with hc
  set g : ℕ → ℕ → A := fun k n =>
    if k ≤ n then c k * (((n - k).factorial : F)⁻¹ • a ^ (n - k)) else 0 with hg
  have hgk : ∀ k, HasSum (g k) (c k * expA F a) := by
    intro k
    have h1 : HasSum (fun m : ℕ => c k * (((m.factorial : F)⁻¹) • a ^ m)) (c k * expA F a) :=
      hS.mul_left (c k)
    have hinj : Function.Injective (fun m : ℕ => m + k) := add_left_injective k
    rw [← hinj.hasSum_iff]
    · convert h1 using 1
      funext m
      simp [hg]
    · intro n hn
      have hlt : ¬ k ≤ n := by
        rintro hkn
        exact hn ⟨n - k, Nat.sub_add_cancel hkn⟩
      simp [hg, hlt]
  have hR : HasSum (fun n => ∑ k ∈ Finset.range (K + 1), g k n)
      ((∑ k ∈ Finset.range (K + 1), c k) * expA F a) := by
    rw [Finset.sum_mul]
    exact hasSum_sum fun k _ => hgk k
  refine hL.unique ?_
  convert hR using 1
  funext n
  rw [smul_mul_assoc, pow_mul_eq_sum F a b n, Finset.smul_sum]
  -- both sides are sums over `k ≤ min n K`
  have hfac : ∀ k ∈ Finset.range (n + 1), ((n.factorial : F)⁻¹) • ((n.choose k : F) •
      ((D ^ k) b * a ^ (n - k))) = if k ≤ n then c k * (((n - k).factorial : F)⁻¹ • a ^ (n - k))
        else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ite_eq_left_iff.mpr (fun h => absurd hkn h), hc, smul_smul, smul_mul_smul_comm]
    congr 1
    have e := Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn0 : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have e' : (n.choose k : F) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast e
    field_simp
    exact e'
  rw [Finset.sum_congr rfl hfac]
  -- extend both sums to `range (max n K + 1)`
  have hext : ∀ M, n + 1 ≤ M → K + 1 ≤ M →
      ∑ k ∈ Finset.range M, g k n = ∑ k ∈ Finset.range (n + 1), g k n ∧
      ∑ k ∈ Finset.range M, g k n = ∑ k ∈ Finset.range (K + 1), g k n := by
    intro M hM1 hM2
    constructor
    · refine (Finset.sum_subset (Finset.range_subset_range.mpr hM1) fun k _ hk => ?_).symm
      have : ¬ k ≤ n := by simp at hk; omega
      simp [hg, this]
    · refine (Finset.sum_subset (Finset.range_subset_range.mpr hM2) fun k _ hk => ?_).symm
      have hk' : K + 1 ≤ k := by simp at hk; omega
      by_cases hkn : k ≤ n
      · simp [hg, hkn, hc, hDk k hk']
      · simp [hg, hkn]
  obtain ⟨h1, h2⟩ := hext (max (n + 1) (K + 1)) (le_max_left _ _) (le_max_right _ _)
  change ∑ k ∈ Finset.range (n + 1), g k n = ∑ k ∈ Finset.range (K + 1), g k n
  rw [← h1, h2]

/-! ## Powers and conjugates of small elements -/

/-- **`e^{nY} = (e^Y)^n` near `0`**, for every `n : ℕ`: on a small ball `‖Y‖ ≤ s` (for the norm
`‖lmulPi ·‖`), which contains every `kY` since `‖k‖ ≤ 1`, `exp` is additive on commuting elements
(`expA_add_of_commute`). -/
theorem exists_nhds_expA_nsmul :
    ∃ U ∈ 𝓝 (0 : A), ∀ Y ∈ U, ∀ n : ℕ, expA F (n • Y) = expA F Y ^ n := by
  obtain ⟨U₀, hU₀, hadd⟩ := expA_add_of_commute F (A := A)
  obtain ⟨s, hs, hsU⟩ := exists_lmulPi_ball_subset F hU₀
  refine ⟨{a : A | ‖lmulPi F a‖ ≤ s}, lmulPi_ball_mem_nhds F hs, fun Y hY n => ?_⟩
  have hk : ∀ k : ℕ, ‖lmulPi F (k • Y)‖ ≤ s := by
    intro k
    rw [← Nat.cast_smul_eq_nsmul F, norm_lmulPi_smul]
    calc ‖(k : F)‖ * ‖lmulPi F Y‖ ≤ 1 * ‖lmulPi F Y‖ := by
          gcongr; exact IsUltrametricDist.norm_natCast_le_one F k
      _ ≤ s := by rw [one_mul]; exact hY
  induction n with
  | zero => simp [expA_zero_eq_one]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, hadd _ (hsU _ (hk n)) _ (hsU _ (hk 1 |>.trans_eq' (by simp)))
      ((Commute.refl Y).smul_left n), ih]

/-- **`e^{nX} = (e^X)^n` for `X` conjugate to a small element**: `X = u Y u⁻¹` with `Y` in a fixed
neighbourhood of `0` (`exists_nhds_expA_nsmul`, transported by `expA_units_conj`). -/
theorem exists_nhds_expA_nsmul_conj :
    ∃ U ∈ 𝓝 (0 : A), ∀ (u : Aˣ), ∀ Y ∈ U, ∀ n : ℕ,
      expA F (n • ((u : A) * Y * ((u⁻¹ : Aˣ) : A))) =
        expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) ^ n := by
  obtain ⟨U, hU, h⟩ := exists_nhds_expA_nsmul F (A := A)
  refine ⟨U, hU, fun u Y hY n => ?_⟩
  rw [show n • ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) = (u : A) * (n • Y) * ((u⁻¹ : Aˣ) : A) by
      rw [mul_smul_comm, smul_mul_assoc], expA_units_conj, expA_units_conj, h Y hY n,
    Units.conj_pow]

/-! ## Injectivity modulo scalars -/

/-- **`exp` is injective modulo scalars near `0` on a subspace meeting the scalars in `0`**: if
`W, W' ∈ 𝔤` are small and `e^W = c e^{W'}` with `c ∈ F`, then `W = W'`.  Here `c = p(e^W e^{-W'})`
for a linear form `p` with `p(1) = 1`, so `c` is close to `1`, `c = e^t` with `t` small, and
`e^W = e^{t + W'}`; `exp` is injective near `0` (`exists_expA_isometry`), so `t = W − W' ∈ 𝔤`, hence
`t = 0`. -/
theorem exists_nhds_eq_of_expA_eq_algebraMap_mul (𝔤 : Submodule F A)
    (h𝔤 : ∀ t : F, algebraMap F A t ∈ 𝔤 → t = 0) :
    ∃ U ∈ 𝓝 (0 : A), ∀ W ∈ U, ∀ W' ∈ U, W ∈ 𝔤 → W' ∈ 𝔤 → ∀ c : F,
      expA F W = algebraMap F A c * expA F W' → W = W' := by
  letI := isTopologicalRing_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A
  by_cases hA : Subsingleton A
  · exact ⟨Set.univ, univ_mem, fun W _ W' _ _ _ _ _ => Subsingleton.elim _ _⟩
  rw [not_subsingleton_iff_nontrivial] at hA
  -- a linear form with `p 1 = 1`
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual F A, f 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff F (1 : A)).mp h)
  set p : A →ₗ[F] F := (f 1)⁻¹ • f with hp
  have hp1 : p 1 = 1 := by simp [hp, hf]
  have hpc : ∀ c : F, p (algebraMap F A c) = c := by
    intro c; rw [Algebra.algebraMap_eq_smul_one, map_smul, hp1, smul_eq_mul, mul_one]
  have hpcont : Continuous p := IsModuleTopology.continuous_of_linearMap p
  -- the isometry ball, additivity and the inverse near `0`
  obtain ⟨Uadd, hUadd, hadd⟩ := expA_add_of_commute F (A := A)
  obtain ⟨Uinv, hUinv, hinv⟩ := expA_mul_expA_neg F (A := A)
  obtain ⟨r, hr0, -, hrU, hiso, -⟩ := exists_expA_isometry F (inter_mem hUadd hUinv)
  -- scalars: `e^{t·1} = (e^t)·1` near `0`, and a logarithm on `F` near `1`
  have hmapF := eventually_map_expA (F := F) (A := F) (B := A) (Algebra.linearMap F A)
    (fun X n => map_pow (algebraMap F A) X n)
  obtain ⟨logF, hlc, hl1, hlog⟩ := exists_logA F (A := F)
  have halg : Continuous (algebraMap F A) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F A)
  have hball := lmulPi_ball_mem_nhds F (A := A) hr0
  -- `t` small: `algebraMap t` in the ball, in `Uadd`, and `e^{t·1} = (e^t)·1`
  have hT : ∀ᶠ t in 𝓝 (0 : F), algebraMap F A t ∈ {a : A | ‖lmulPi F a‖ ≤ r} ∧
      algebraMap F A t ∈ Uadd ∧ Algebra.linearMap F A (expA F t) =
        expA F (Algebra.linearMap F A t) := by
    have h0 : Tendsto (algebraMap F A) (𝓝 0) (𝓝 0) := by
      simpa using halg.tendsto (0 : F)
    filter_upwards [h0 hball, h0 hUadd, hmapF] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hC : ∀ᶠ c in 𝓝 (1 : F), expA F (logF c) = c ∧ (logF c ∈ {t | algebraMap F A t ∈
      {a : A | ‖lmulPi F a‖ ≤ r} ∧ algebraMap F A t ∈ Uadd ∧ Algebra.linearMap F A (expA F t) =
        expA F (Algebra.linearMap F A t)}) :=
    hlog.and (hlc.preimage_mem_nhds (by rw [hl1]; exact hT))
  -- `(W, W') ↦ p(e^W e^{-W'})` tends to `1`
  have hE : Tendsto (fun W : A × A => p (expA F W.1 * expA F (-W.2))) (𝓝 (0, 0)) (𝓝 1) := by
    have he := continuousAt_expA_at_zero F (A := A)
    have h1 : Tendsto (fun W : A × A => expA F W.1) (𝓝 (0, 0)) (𝓝 1) := by
      have h := he.tendsto.comp (continuous_fst.tendsto' ((0 : A), (0 : A)) 0 rfl)
      rw [expA_zero_eq_one] at h
      exact h
    have h2 : Tendsto (fun W : A × A => expA F (-W.2)) (𝓝 (0, 0)) (𝓝 1) := by
      have h := he.tendsto.comp ((continuous_snd.neg).tendsto' ((0 : A), (0 : A)) 0 (by simp))
      rw [expA_zero_eq_one] at h
      exact h
    have h3 := (hpcont.tendsto (1 * 1 : A)).comp (h1.mul h2)
    rw [mul_one, hp1] at h3
    exact h3
  have h4 := hE hC
  rw [Filter.mem_map, nhds_prod_eq] at h4
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_prod_self_iff.mp h4
  refine ⟨V ∩ {a : A | ‖lmulPi F a‖ ≤ r}, inter_mem hV hball, fun W hW W' hW' hW𝔤 hW'𝔤 c hc => ?_⟩
  have hWU := hrU W hW.2
  have hW'U := hrU W' hW'.2
  -- `c = p(e^W e^{-W'})`
  have hcp : p (expA F W * expA F (-W')) = c := by
    rw [hc, mul_assoc, hinv W' hW'U.2, mul_one, hpc]
  have hmem := hVsub (Set.mk_mem_prod hW.1 hW'.1)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
  rw [hcp] at hmem
  obtain ⟨hce, ht1, ht2, ht3⟩ := hmem
  set t := logF c
  have het : algebraMap F A c = expA F (algebraMap F A t) := by
    rw [← hce]; exact ht3
  have hsum : expA F W = expA F (algebraMap F A t + W') := by
    rw [hc, het, hadd _ ht2 _ hW'U.1 (Algebra.commutes t W')]
  -- `t·1 + W'` is in the isometry ball
  have hnorm : ‖lmulPi F (algebraMap F A t + W')‖ ≤ r :=
    (norm_lmulPi_add_le F _ _).trans (max_le ht1 hW'.2)
  have hiW := hiso W (algebraMap F A t + W') hW.2 hnorm
  rw [hsum, sub_self, lmulPi_zero, norm_zero, eq_comm, norm_eq_zero] at hiW
  have hWt : W = algebraMap F A t + W' :=
    sub_eq_zero.mp (lmulPi_injective F (by rw [hiW, lmulPi_zero]))
  have ht0 : t = 0 := h𝔤 t (by
    have : algebraMap F A t = W - W' := by rw [hWt]; abel
    rw [this]; exact sub_mem hW𝔤 hW'𝔤)
  rw [hWt, ht0, map_zero, zero_add]

/-- **`exp` is injective modulo scalars on elements satisfying the power law**: if `X, X' ∈ 𝔤`
(a subspace meeting the scalars in `0`), `e^{nX} = (e^X)^n` and `e^{nX'} = (e^{X'})^n` for all `n`,
and `e^X = c e^{X'}` with `c ∈ F`, then `X = X'`.  With `‖m‖ < 1`, `m^k X, m^k X' → 0`, and
`e^{m^k X} = c^{m^k} e^{m^k X'}`; the version near `0` gives `m^k X = m^k X'`. -/
theorem eq_of_expA_eq_algebraMap_mul_of_nsmul (𝔤 : Submodule F A)
    (h𝔤 : ∀ t : F, algebraMap F A t ∈ 𝔤 → t = 0) {X X' : A} (hX : X ∈ 𝔤) (hX' : X' ∈ 𝔤)
    (hpX : ∀ n : ℕ, expA F (n • X) = expA F X ^ n)
    (hpX' : ∀ n : ℕ, expA F (n • X') = expA F X' ^ n) {c : F}
    (hc : expA F X = algebraMap F A c * expA F X') : X = X' := by
  obtain ⟨U, hU, hinj⟩ := exists_nhds_eq_of_expA_eq_algebraMap_mul F 𝔤 h𝔤
  obtain ⟨m, hm0, hm1⟩ := exists_natCast_norm_lt_one F
  have ht : Tendsto (fun k : ℕ => ((m : F) ^ k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm1
  have hcs : ∀ Y : A, Tendsto (fun k : ℕ => ((m : F) ^ k) • Y) atTop (𝓝 0) := by
    intro Y
    have := (ht.smul_const Y)
    rwa [zero_smul] at this
  obtain ⟨k, hk1, hk2⟩ := ((hcs X).eventually_mem hU).and ((hcs X').eventually_mem hU) |>.exists
  have hn : ∀ Y : A, ((m : F) ^ k) • Y = (m ^ k : ℕ) • Y := by
    intro Y; rw [← Nat.cast_smul_eq_nsmul F, Nat.cast_pow]
  rw [hn] at hk1 hk2
  have hcomm : Commute (algebraMap F A c) (expA F X') := Algebra.commutes c _
  have heq : expA F ((m ^ k : ℕ) • X) =
      algebraMap F A (c ^ (m ^ k)) * expA F ((m ^ k : ℕ) • X') := by
    rw [hpX, hpX', hc, hcomm.mul_pow, map_pow]
  have h := hinj _ hk1 _ hk2 (𝔤.smul_of_tower_mem _ hX) (𝔤.smul_of_tower_mem _ hX') _ heq
  rw [← hn, ← hn] at h
  have hne : ((m : F) ^ k) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hm0)
  exact smul_right_injective A hne h

end GSpinGGP
