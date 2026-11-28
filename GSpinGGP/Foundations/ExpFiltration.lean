/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups

/-!
# Exponential series and multiplicative filtrations

* `add_pow_sub_pow_mem_of_filtration`, `add_add_pow_sub_mem_of_filtration`,
  `add_smul_pow_sub_mem_of_filtration`: for a decreasing multiplicative filtration `I` of a ring
  (`I a · I b ⊆ I (a + b)`, `1 ∈ I 0`), first and second differences of powers and their failure of
  homogeneity raise the filtration.
* `val_inv_mem_subalgebra`: a finite-dimensional subalgebra contains the inverses of its units.
* `summable_expA_of_ne_zero`, `hasSum_expA_of_ne_zero`: where `e^X ≠ 0` the exponential series
  converges (`expA` is `0` where it diverges).
* `expA_sub_expA_mem_of_ne_zero`, `expA_second_diff_mem_of_filtration`,
  `expA_smul_sub_mem_of_filtration`: the corresponding statements for `exp`, wherever the
  exponentials involved are nonzero (no smallness and no convergence of the derivative of `exp`).
-/

noncomputable section

open Filter Topology

namespace GSpinGGP

section Filtration

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- For a multiplicative filtration `I` (`I a · I b ⊆ I (a + b)`, `1 ∈ I 0`, decreasing), `Z ∈ I 0`
and `W ∈ I c` (`c ≥ 0`): `(Z + W)ⁿ − Zⁿ ∈ I c`. -/
theorem add_pow_sub_pow_mem_of_filtration (I : ℤ → Submodule R A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    {c : ℤ} (hc : 0 ≤ c) {Z W : A} (hZ : Z ∈ I 0) (hW : W ∈ I c) (n : ℕ) :
    (Z + W) ^ n - Z ^ n ∈ I c := by
  have hZW : Z + W ∈ I 0 := add_mem hZ (hanti hc hW)
  have hpowZ : ∀ m : ℕ, Z ^ m ∈ I 0 := by
    intro m
    induction m with
    | zero => simpa using hone
    | succ m ih => rw [pow_succ']; simpa using hmul 0 0 _ _ hZ ih
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (Z + W) ^ (n + 1) - Z ^ (n + 1) = (Z + W) * ((Z + W) ^ n - Z ^ n) + W * Z ^ n := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    exact add_mem (by simpa using hmul 0 c _ _ hZW ih) (by simpa using hmul c 0 _ _ hW (hpowZ n))

/-- **Second differences of powers raise a multiplicative filtration**: for `Y ∈ I 0`, `δ ∈ I a`,
`M ∈ I b` (`a, b ≥ 0`), `(Y+δ+M)ⁿ − (Y+δ)ⁿ − (Y+M)ⁿ + Yⁿ ∈ I (a + b)` (only words containing both
`δ` and `M` survive). -/
theorem add_add_pow_sub_mem_of_filtration (I : ℤ → Submodule R A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {Y δ M : A} (hY : Y ∈ I 0) (hδ : δ ∈ I a)
    (hM : M ∈ I b) (n : ℕ) :
    (Y + δ + M) ^ n - (Y + δ) ^ n - (Y + M) ^ n + Y ^ n ∈ I (a + b) := by
  have hYδ : Y + δ ∈ I 0 := add_mem hY (hanti ha hδ)
  have hYM : Y + M ∈ I 0 := add_mem hY (hanti hb hM)
  induction n with
  | zero => simp
  | succ n ih =>
    have hPQ := add_pow_sub_pow_mem_of_filtration I hanti hmul hone hb hYδ hM n
    have hPR : (Y + δ + M) ^ n - (Y + M) ^ n ∈ I a := by
      have := add_pow_sub_pow_mem_of_filtration I hanti hmul hone ha hYM hδ n
      rwa [show Y + M + δ = Y + δ + M by abel] at this
    have e : (Y + δ + M) ^ (n + 1) - (Y + δ) ^ (n + 1) - (Y + M) ^ (n + 1) + Y ^ (n + 1) =
        Y * ((Y + δ + M) ^ n - (Y + δ) ^ n - (Y + M) ^ n + Y ^ n) +
          δ * ((Y + δ + M) ^ n - (Y + δ) ^ n) + M * ((Y + δ + M) ^ n - (Y + M) ^ n) := by
      simp only [pow_succ']; noncomm_ring
    rw [e]
    refine add_mem (add_mem (by simpa using hmul 0 _ _ _ hY ih) (hmul a b _ _ hδ hPQ)) ?_
    rw [add_comm a b]
    exact hmul b a _ _ hM hPR

/-- **Powers are homogeneous modulo a multiplicative filtration**: for `Y ∈ I 0`, `M ∈ I b`
(`b ≥ 0`) and a scalar `c`, `(Y + c M)ⁿ − Yⁿ − c ((Y + M)ⁿ − Yⁿ) ∈ I (b + b)` (only words with at
least two letters `M` survive). -/
theorem add_smul_pow_sub_mem_of_filtration (I : ℤ → Submodule R A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    {b : ℤ} (hb : 0 ≤ b) {Y M : A} (hY : Y ∈ I 0) (hM : M ∈ I b) (c : R) (n : ℕ) :
    (Y + c • M) ^ n - Y ^ n - c • ((Y + M) ^ n - Y ^ n) ∈ I (b + b) := by
  have hcM : c • M ∈ I b := (I b).smul_mem c hM
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (Y + c • M) ^ n - (Y + M) ^ n ∈ I b := by
      have h1 := add_pow_sub_pow_mem_of_filtration I hanti hmul hone hb hY hcM n
      have h2 := add_pow_sub_pow_mem_of_filtration I hanti hmul hone hb hY hM n
      simpa using sub_mem h1 h2
    have e : (Y + c • M) ^ (n + 1) - Y ^ (n + 1) - c • ((Y + M) ^ (n + 1) - Y ^ (n + 1)) =
        Y * ((Y + c • M) ^ n - Y ^ n - c • ((Y + M) ^ n - Y ^ n)) +
          (c • M) * ((Y + c • M) ^ n - (Y + M) ^ n) := by
      simp only [pow_succ', add_mul, mul_sub, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
      abel
    rw [e]
    exact add_mem (by simpa using hmul 0 _ _ _ hY ih) (hmul b b _ _ hcM hd)

end Filtration

/-- The inverse of a unit lying in a finite-dimensional subalgebra lies in it (left multiplication
by the unit is injective on the subalgebra, hence surjective). -/
theorem val_inv_mem_subalgebra {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (S : Subalgebra K A) [FiniteDimensional K S] (u : Aˣ) (hu : (u : A) ∈ S) :
    ((u⁻¹ : Aˣ) : A) ∈ S := by
  let L : S →ₗ[K] S := LinearMap.mulLeft K (⟨u, hu⟩ : S)
  have hinj : Function.Injective L := by
    intro x y hxy
    have h : (u : A) * x = u * y := congrArg Subtype.val hxy
    apply Subtype.ext
    simpa using congrArg (fun z => ((u⁻¹ : Aˣ) : A) * z) h
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  have h1 : (u : A) * t = 1 := congrArg Subtype.val ht
  rw [Units.inv_eq_of_mul_eq_one_right h1]
  exact t.property

section ExpSum

variable (F : Type) [NontriviallyNormedField F] [PAdicField F]
variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- Where `e^X ≠ 0`, the exponential series of `X` converges (`expA` is `0` where it diverges). -/
theorem summable_expA_of_ne_zero {X : A} (h : expA F X ≠ 0) :
    Summable fun n : ℕ => ((n.factorial : F)⁻¹) • X ^ n := by
  have := isTopologicalRing_of_moduleTopology F A
  by_contra hs
  refine h ?_
  rw [expA, NormedSpace.exp_eq_tsum F]
  exact tsum_eq_zero_of_not_summable hs

/-- Where `e^X ≠ 0`, `e^X = ∑ Xⁿ/n!` as a convergent series. -/
theorem hasSum_expA_of_ne_zero {X : A} (h : expA F X ≠ 0) :
    HasSum (fun n : ℕ => ((n.factorial : F)⁻¹) • X ^ n) (expA F X) := by
  have := isTopologicalRing_of_moduleTopology F A
  have e : expA F X = ∑' n : ℕ, ((n.factorial : F)⁻¹) • X ^ n := by
    rw [expA, NormedSpace.exp_eq_tsum F]
  rw [e]
  exact (summable_expA_of_ne_zero F h).hasSum

/-- **`e^Y − e^X ∈ I`** for a subspace `I` with `Yⁿ − Xⁿ ∈ I` for all `n`, wherever `e^X, e^Y ≠ 0`
(both series converge; the version near `0` is `exists_nhds_expA_sub_expA_mem`). -/
theorem expA_sub_expA_mem_of_ne_zero (I : Submodule F A) {X Y : A} (hX : expA F X ≠ 0)
    (hY : expA F Y ≠ 0) (hI : ∀ n : ℕ, Y ^ n - X ^ n ∈ I) : expA F Y - expA F X ∈ I := by
  have := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  have hs := ((hasSum_expA_of_ne_zero F hY).sub (hasSum_expA_of_ne_zero F hX)).tendsto_sum_nat
  refine I.isClosed_of_finiteDimensional.mem_of_tendsto hs (Eventually.of_forall fun n => ?_)
  refine I.sum_mem fun k _ => ?_
  rw [← smul_sub]
  exact I.smul_mem _ (hI k)

/-- **Second differences of `exp` raise the filtration**: for a multiplicative filtration `I`,
`Y ∈ I 0`, `δ ∈ I a`, `M ∈ I b` (`a, b ≥ 0`), wherever the four exponentials are nonzero
(so their series converge), `e^{Y+δ+M} − e^{Y+δ} − e^{Y+M} + e^Y ∈ I (a + b)`
(`add_add_pow_sub_mem_of_filtration` termwise).  No convergence of the derivative of `exp` is
needed. -/
theorem expA_second_diff_mem_of_filtration (I : ℤ → Submodule F A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {Y δ M : A} (hY : Y ∈ I 0) (hδ : δ ∈ I a)
    (hM : M ∈ I b) (h1 : expA F (Y + δ + M) ≠ 0) (h2 : expA F (Y + δ) ≠ 0)
    (h3 : expA F (Y + M) ≠ 0) (h4 : expA F Y ≠ 0) :
    expA F (Y + δ + M) - expA F (Y + δ) - expA F (Y + M) + expA F Y ∈ I (a + b) := by
  have := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  have hs := ((((hasSum_expA_of_ne_zero F h1).sub (hasSum_expA_of_ne_zero F h2)).sub
    (hasSum_expA_of_ne_zero F h3)).add (hasSum_expA_of_ne_zero F h4)).tendsto_sum_nat
  refine (I (a + b)).isClosed_of_finiteDimensional.mem_of_tendsto hs
    (Eventually.of_forall fun n => ?_)
  refine (I (a + b)).sum_mem fun k _ => ?_
  rw [← smul_sub, ← smul_sub, ← smul_add]
  exact (I (a + b)).smul_mem _
    (add_add_pow_sub_mem_of_filtration I hanti hmul hone ha hb hY hδ hM k)

/-- **`exp` is homogeneous modulo the filtration**: for a multiplicative filtration `I`, `Y ∈ I 0`,
`M ∈ I b` (`b ≥ 0`) and `c ∈ F`, wherever the three exponentials are nonzero,
`e^{Y + c M} − e^Y − c (e^{Y+M} − e^Y) ∈ I (b + b)` (`add_smul_pow_sub_mem_of_filtration`
termwise). -/
theorem expA_smul_sub_mem_of_filtration (I : ℤ → Submodule F A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    {b : ℤ} (hb : 0 ≤ b) {Y M : A} (hY : Y ∈ I 0) (hM : M ∈ I b) (c : F)
    (h1 : expA F (Y + c • M) ≠ 0) (h2 : expA F (Y + M) ≠ 0) (h3 : expA F Y ≠ 0) :
    expA F (Y + c • M) - expA F Y - c • (expA F (Y + M) - expA F Y) ∈ I (b + b) := by
  have := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  have hs := (((hasSum_expA_of_ne_zero F h1).sub (hasSum_expA_of_ne_zero F h3)).sub
    (((hasSum_expA_of_ne_zero F h2).sub
      (hasSum_expA_of_ne_zero F h3)).const_smul c)).tendsto_sum_nat
  refine (I (b + b)).isClosed_of_finiteDimensional.mem_of_tendsto hs
    (Eventually.of_forall fun n => ?_)
  refine (I (b + b)).sum_mem fun k _ => ?_
  rw [← smul_sub, ← smul_sub, smul_comm c, ← smul_sub]
  exact (I (b + b)).smul_mem _ (add_smul_pow_sub_mem_of_filtration I hanti hmul hone hb hY hM c k)

end ExpSum

end GSpinGGP
