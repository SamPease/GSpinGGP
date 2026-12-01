/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SoSplit

/-!
# Single-block nilpotent skew maps

Let `(V, q)` be a quadratic space over a field of characteristic `≠ 2`, and `N ∈ so(V)` nilpotent
with `N^{2k} ≠ 0` on a space of dimension `2k + 1` (one Jordan block).

* `bform_pow_pow`, `bform_pow_odd`: `b(N^i v, N^j v) = (-1)^i b(v, N^{i+j} v)`, and
  `b(v, N^j v) = 0` for `j` odd.
* `exists_normal_vector`: a cyclic vector `v` with `b(v, N^j v) = 0` for `j < 2k`;
  `bform_chain_normal`: then the Gram matrix of `v, N v, …, N^{2k} v` is anti-diagonal.
* `bform_top_ne_zero`: `b(v, N^{2k} v) ≠ 0` for a nondegenerate form.
* `eq_zero_of_finrank_le_two`: a nilpotent skew map in dimension `≤ 2` is `0`.
* `pow_two_mul_add_one_eq_zero`, `exists_bform_pow_ne_zero`, `exists_orbitNu_data`: in a
  nondegenerate space of dimension `2k + 2`, a nilpotent skew `M` has `M^{2k+1} = 0`, and if
  `M^{2k} ≠ 0` it has the data of a regular nilpotent orbit `O_ν` (an anisotropic line `F d₀`
  killed by `M`, `U₁ = d₀^⊥` with one Jordan block, an anisotropic `e ∈ U₁`, and a totally
  isotropic `k`-dimensional subspace of `U₁ ∩ e^⊥`).
-/

noncomputable section

open Module

namespace GSpinGGP

namespace SingleBlock

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

section Gram

variable {Q : QuadraticForm K V} {N : Module.End K V}

/-- `b(N^i v, N^j v) = (-1)^i b(v, N^{i+j} v)` for `N` skew. -/
theorem bform_pow_pow (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (v : V) (i j : ℕ) :
    bform Q ((N ^ i) v) ((N ^ j) v) = (-1) ^ i * bform Q v ((N ^ (i + j)) v) := by
  have h := bform_pow_skew hN i v ((N ^ j) v)
  rw [← mul_apply_eq_comp, ← pow_add] at h
  rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- `b(v, N^j v) = 0` for `j` odd and `N` skew. -/
theorem bform_pow_odd (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (v : V) {j : ℕ}
    (hj : Odd j) : bform Q v ((N ^ j) v) = 0 := by
  have h := bform_pow_skew hN j v v
  rw [hj.neg_one_pow, QuadraticMap.associated_isSymm K Q ((N ^ j) v) v] at h
  have h2 : (2 : K) * bform Q v ((N ^ j) v) = 0 := by
    change bform Q v ((N ^ j) v) = -1 * bform Q v ((N ^ j) v) at h
    linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left (two_ne_zero' K)

/-- The effect of `v ↦ v + c N^{2m} v` on `β_l = b(v, N^l v)`. -/
theorem bform_shift (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (v : V) (c : K)
    (m l : ℕ) :
    bform Q (v + c • (N ^ (2 * m)) v) ((N ^ l) (v + c • (N ^ (2 * m)) v)) =
      bform Q v ((N ^ l) v) + 2 * c * bform Q v ((N ^ (l + 2 * m)) v) +
        c ^ 2 * bform Q v ((N ^ (l + 4 * m)) v) := by
  have e1 : (N ^ l) ((N ^ (2 * m)) v) = (N ^ (l + 2 * m)) v := by
    rw [← mul_apply_eq_comp, ← pow_add]
  have h1 := bform_pow_pow hN v (2 * m) l
  have h2 := bform_pow_pow hN v (2 * m) (l + 2 * m)
  have hs : ((-1 : K)) ^ (2 * m) = 1 := by rw [pow_mul]; simp
  rw [hs, one_mul] at h1 h2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, e1, smul_eq_mul]
  rw [h1, h2, show 2 * m + l = l + 2 * m by ring, show 2 * m + (l + 2 * m) = l + 4 * m by ring]
  ring

end Gram


section Normal

variable {Q : QuadraticForm K V} {N : Module.End K V}

/-- **Normal form of a cyclic vector**: if `N` is skew, `N^{2k+1} = 0` and `b(v, N^{2k} v) ≠ 0`,
some `v'` has `b(v', N^l v') = 0` for all `l < 2k`, with `N^{2k} v'` and `b(v', N^{2k} v')`
unchanged (`v'` is `p(N) v` with `p(0) = 1`).  Kill `b(v, N^{2k-2m} v)`, `m = 1, …, k`, by `v ↦ v + c N^{2m} v`
(`bform_shift`), which leaves the higher `b(v, N^l v)` alone. -/
theorem exists_normal_vector (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) {k : ℕ}
    (hk : N ^ (2 * k + 1) = 0) (v : V) (hv : bform Q v ((N ^ (2 * k)) v) ≠ 0) :
    ∃ v' : V, (N ^ (2 * k)) v' = (N ^ (2 * k)) v ∧
      bform Q v' ((N ^ (2 * k)) v') = bform Q v ((N ^ (2 * k)) v) ∧
      ∀ l < 2 * k, bform Q v' ((N ^ l) v') = 0 := by
  have hz : ∀ l, 2 * k + 1 ≤ l → ∀ x, (N ^ l) x = 0 := fun l hl x => by
    rw [← Nat.add_sub_cancel' hl, pow_add, hk, zero_mul, LinearMap.zero_apply]
  suffices H : ∀ t ≤ k, ∃ v' : V, (N ^ (2 * k)) v' = (N ^ (2 * k)) v ∧
      bform Q v' ((N ^ (2 * k)) v') = bform Q v ((N ^ (2 * k)) v) ∧
      ∀ l, 2 * k - 2 * t ≤ l → l < 2 * k → bform Q v' ((N ^ l) v') = 0 by
    obtain ⟨v', h1, h2, h3⟩ := H k le_rfl
    exact ⟨v', h1, h2, fun l hl => h3 l (by omega) hl⟩
  intro t
  induction t with
  | zero => intro _; exact ⟨v, rfl, rfl, fun l h1 h2 => by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨v', h1, h2, h3⟩ := ih (by omega)
    set β := bform Q v ((N ^ (2 * k)) v) with hβ
    set c : K := -bform Q v' ((N ^ (2 * k - 2 * (t + 1))) v') / (2 * β) with hc
    refine ⟨v' + c • (N ^ (2 * (t + 1))) v', ?_, ?_, ?_⟩
    · rw [map_add, map_smul, ← mul_apply_eq_comp, ← pow_add,
        hz (2 * k + 2 * (t + 1)) (by omega), smul_zero, add_zero, h1]
    · rw [bform_shift hN, hz (2 * k + 2 * (t + 1)) (by omega),
        hz (2 * k + 4 * (t + 1)) (by omega), map_zero, h2]
      ring
    · intro l hl1 hl2
      rcases Nat.even_or_odd l with he | ho
      · rw [bform_shift hN, hz (l + 4 * (t + 1)) (by omega), map_zero, mul_zero, add_zero]
        by_cases hl : l = 2 * k - 2 * (t + 1)
        · rw [show l + 2 * (t + 1) = 2 * k by omega, h2, hl, hc]
          field_simp
          ring
        · obtain ⟨r, hr⟩ := he
          rw [h3 l (by omega) hl2, hz (l + 2 * (t + 1)) (by omega), map_zero]
          ring
      · exact bform_pow_odd hN _ ho

end Normal

section Chain

variable [FiniteDimensional K V] {Q : QuadraticForm K V} {N : Module.End K V}

omit [Invertible (2 : K)] in
/-- A nilpotent `N` on a space of dimension `2k + 1` has `N^{2k+1} = 0` (Cayley–Hamilton). -/
theorem pow_eq_zero_of_finrank_eq {k : ℕ} (hdim : finrank K V = 2 * k + 1) (hn : IsNilpotent N) :
    N ^ (2 * k + 1) = 0 := by
  have := LinearMap.aeval_self_charpoly N
  rwa [hn.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X, hdim] at this

/-- The chain basis `v, N v, …, N^{2k} v`. -/
def chainBasis {k : ℕ} (hdim : finrank K V = 2 * k + 1) (N : Module.End K V) {v : V}
    (hv : (N ^ (2 * k)) v ≠ 0) (hv' : (N ^ (2 * k + 1)) v = 0) : Basis (Fin (2 * k + 1)) K V :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pow_apply hv hv')
    (by rw [Fintype.card_fin, hdim])

omit [Invertible (2 : K)] [FiniteDimensional K V] in
theorem chainBasis_apply {k : ℕ} (hdim : finrank K V = 2 * k + 1) {v : V}
    (hv : (N ^ (2 * k)) v ≠ 0) (hv' : (N ^ (2 * k + 1)) v = 0) (i : Fin (2 * k + 1)) :
    chainBasis hdim N hv hv' i = (N ^ (i : ℕ)) v := by
  simp [chainBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

omit [FiniteDimensional K V] in
/-- `b(v, N^{2k} v) ≠ 0` when `N^{2k} v ≠ 0` (nondegeneracy: `N^{2k} v` is orthogonal to
`N v, …, N^{2k} v`). -/
theorem bform_top_ne_zero (hQ : IsNondeg Q) (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w))
    {k : ℕ} (hdim : finrank K V = 2 * k + 1) (hk : N ^ (2 * k + 1) = 0) {v : V}
    (hv : (N ^ (2 * k)) v ≠ 0) : bform Q v ((N ^ (2 * k)) v) ≠ 0 := by
  intro h0
  have hv' : (N ^ (2 * k + 1)) v = 0 := by rw [hk, LinearMap.zero_apply]
  apply hv
  refine (isNondeg_iff Q).1 hQ _ fun y => ?_
  have : bform Q ((N ^ (2 * k)) v) = 0 := by
    refine (chainBasis hdim N hv hv').ext fun i => ?_
    rw [chainBasis_apply, bform_pow_pow hN, LinearMap.zero_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi, add_zero, h0, mul_zero]
    · rw [← Nat.add_sub_cancel' (show 2 * k + 1 ≤ 2 * k + i by omega), pow_add, hk, zero_mul,
        LinearMap.zero_apply, map_zero, mul_zero]
  rw [this, LinearMap.zero_apply]

omit [FiniteDimensional K V] in
/-- Gram matrix of a normalized chain: `b(N^i v, N^j v) = (-1)^i β δ_{i+j, 2k}`. -/
theorem bform_chain_normal (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) {k : ℕ}
    (hk : N ^ (2 * k + 1) = 0) {v : V} (hnorm : ∀ l < 2 * k, bform Q v ((N ^ l) v) = 0)
    (i j : ℕ) :
    bform Q ((N ^ i) v) ((N ^ j) v) =
      if i + j = 2 * k then (-1) ^ i * bform Q v ((N ^ (2 * k)) v) else 0 := by
  rw [bform_pow_pow hN]
  split_ifs with h
  · rw [h]
  · rcases Nat.lt_or_gt_of_ne h with h' | h'
    · rw [hnorm _ h', mul_zero]
    · rw [← Nat.add_sub_cancel' (show 2 * k + 1 ≤ i + j by omega), pow_add, hk, zero_mul,
        LinearMap.zero_apply, map_zero, mul_zero]

/-- The anti-diagonal sign matrix `M₀ i j = (-1)^i δ_{i+j, 2k}`. -/
def antiDiag (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K :=
  Matrix.of fun i j => if (i : ℕ) + j = 2 * k then (-1) ^ (i : ℕ) else 0


end Chain

section Small

variable [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- **A nilpotent skew map in dimension `≤ 2` is `0`** (`so(V)` is `0` or a torus): if `N v ≠ 0`
then `v, N v` is a basis, `N² v = 0`, and `N v` is orthogonal to both. -/
theorem eq_zero_of_finrank_le_two (hQ : IsNondeg Q) (hdim : finrank K V ≤ 2)
    {N : Module.End K V} (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (hn : IsNilpotent N) :
    N = 0 := by
  by_contra h0
  obtain ⟨v, hv⟩ : ∃ v, N v ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (LinearMap.ext h)
  have hv1 : (N ^ 1) v ≠ 0 := by rwa [pow_one]
  obtain ⟨m, hm, h1, h2⟩ := exists_pow_apply_ne_zero_of_isNilpotent hn hv1
  have hli := linearIndependent_pow_apply h1 h2
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  have hm1 : m = 1 := by omega
  subst hm1
  have hcard : Fintype.card (Fin 2) = finrank K V := by rw [Fintype.card_fin]; omega
  set b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  apply hv
  refine (isNondeg_iff Q).1 hQ _ fun y => ?_
  have : bform Q (N v) = 0 := by
    refine b.ext fun i => ?_
    rw [show b i = (N ^ (i : ℕ)) v by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank],
      LinearMap.zero_apply]
    have := bform_pow_pow hN v 1 i
    rw [pow_one] at this
    rw [this]
    obtain ⟨i, hi⟩ := i
    interval_cases i
    · show (-1) ^ 1 * bform Q v ((N ^ (1 + 0)) v) = 0
      rw [bform_pow_odd hN v (by decide : Odd (1 + 0)), mul_zero]
    · show (-1) ^ 1 * bform Q v ((N ^ (1 + 1)) v) = 0
      rw [h2, map_zero, mul_zero]
  rw [this, LinearMap.zero_apply]

end Small

end SingleBlock

/-! ## A regular nilpotent of an even space lies in some `O_ν` -/

section EvenRegular

open SingleBlock

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A nilpotent skew `M` on a nondegenerate space of dimension `2k + 2` has `M^{2k+1} = 0`: a Jordan
chain of length `2k + 2` would be a basis whose last vector `M^{2k+1} w` is orthogonal to all of it
(`bform_pow_pow`, `bform_pow_odd`). -/
theorem pow_two_mul_add_one_eq_zero {Q : QuadraticForm K E} (hQ : IsNondeg Q)
    {M : Module.End K E} (hM : ∀ u w, bform Q (M u) w = -bform Q u (M w)) (hMn : IsNilpotent M)
    {k : ℕ} (hdim : finrank K E = 2 * k + 2) : M ^ (2 * k + 1) = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, (M ^ (2 * k + 1)) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  obtain ⟨j, hj, hjw, hjw'⟩ := exists_pow_apply_ne_zero_of_isNilpotent hMn hw
  have hli := linearIndependent_pow_apply hjw hjw'
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hdim] at hcard
  obtain rfl : j = 2 * k + 1 := by omega
  have hspan : Submodule.span K (Set.range fun i : Fin (2 * k + 2) => (M ^ (i : ℕ)) w) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim])
  refine hjw ((isNondeg_iff Q).1 hQ _ fun u => ?_)
  have hu : u ∈ Submodule.span K (Set.range fun i : Fin (2 * k + 2) => (M ^ (i : ℕ)) w) :=
    hspan ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    rw [bform_pow_pow hM]
    by_cases hi : (i : ℕ) = 0
    · rw [hi, add_zero, bform_pow_odd hM w ⟨k, rfl⟩, mul_zero]
    · rw [show (M ^ (2 * k + 1 + (i : ℕ))) w = 0 by
        rw [show 2 * k + 1 + (i : ℕ) = (i - 1) + (2 * k + 1 + 1) by omega, pow_add,
          mul_apply_eq_comp, hjw', map_zero], map_zero, mul_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

omit [FiniteDimensional K E] in
/-- For skew `M` with `M^n ≠ 0`, `n` even, some `v` has `b(v, M^n v) ≠ 0` (the form
`(u, w) ↦ b(u, M^n w)` is symmetric and nonzero). -/
theorem exists_bform_pow_ne_zero {Q : QuadraticForm K E} (hQ : IsNondeg Q)
    {M : Module.End K E} (hM : ∀ u w, bform Q (M u) w = -bform Q u (M w)) {n : ℕ}
    (hn : M ^ n ≠ 0) (he : Even n) : ∃ v, bform Q v ((M ^ n) v) ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, (M ^ n) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (LinearMap.ext h)
  obtain ⟨u, hu⟩ : ∃ u, bform Q u ((M ^ n) w) ≠ 0 := by
    by_contra h
    push Not at h
    exact hw ((isNondeg_iff Q).1 hQ _ fun y => by rw [bform_comm]; exact h y)
  have hsym : ∀ a b, bform Q a ((M ^ n) b) = bform Q b ((M ^ n) a) := fun a b => by
    rw [bform_pow_skew hM, he.neg_one_pow, one_mul, bform_comm]
  by_cases h1 : bform Q u ((M ^ n) u) ≠ 0
  · exact ⟨u, h1⟩
  by_cases h2 : bform Q w ((M ^ n) w) ≠ 0
  · exact ⟨w, h2⟩
  push Not at h1 h2
  refine ⟨u + w, ?_⟩
  simp only [map_add, LinearMap.add_apply]
  rw [h1, h2, hsym w u]
  intro h
  have h2' : (2 : K) * bform Q u ((M ^ n) w) = 0 := by linear_combination h
  exact hu ((mul_eq_zero.mp h2').resolve_left two_ne_zero)

/-- **The data of `O_ν` for a nilpotent skew `M` with `M^{2k} ≠ 0` on a nondegenerate space of
dimension `2k + 2`**: for `v` with `b(v, M^{2k} v) ≠ 0`, `U₁ = span(M^i v)_{i ≤ 2k}` is
nondegenerate, `F d₀ = U₁^⊥` is an anisotropic line killed by `M`, `e = M^k v` is anisotropic, and
`L = span(M^{k+1+i} v)_{i < k}` is a totally isotropic `k`-dimensional subspace of `U₁ ∩ e^⊥`. -/
theorem exists_orbitNu_data {Q : QuadraticForm K E} (hQ : IsNondeg Q)
    {M : Module.End K E} (hM : ∀ u w, bform Q (M u) w = -bform Q u (M w)) (hMn : IsNilpotent M)
    {k : ℕ} (hdim : finrank K E = 2 * k + 2) (hp : M ^ (2 * k) ≠ 0) :
    ∃ (d₀ : E) (U₁ : Submodule K E) (e : E) (L : Submodule K E),
      Q d₀ ≠ 0 ∧ (∀ u ∈ U₁, bform Q d₀ u = 0) ∧ Submodule.span K {d₀} ⊔ U₁ = ⊤ ∧ M d₀ = 0 ∧
      (∀ u ∈ U₁, M u ∈ U₁) ∧ (∃ u ∈ U₁, (M ^ (2 * k)) u ≠ 0) ∧ finrank K U₁ = 2 * k + 1 ∧
      e ∈ U₁ ∧ Q e ≠ 0 ∧ (∀ l ∈ L, l ∈ U₁ ∧ bform Q e l = 0) ∧ IsTotallyIsotropic Q L ∧
      finrank K L = k := by
  have hz := pow_two_mul_add_one_eq_zero hQ hM hMn hdim
  obtain ⟨v, hv⟩ := exists_bform_pow_ne_zero hQ hM hp (even_two_mul k)
  have hv0 : (M ^ (2 * k)) v ≠ 0 := fun h => hv (by rw [h, map_zero])
  have hv1 : (M ^ (2 * k + 1)) v = 0 := by rw [hz, LinearMap.zero_apply]
  have hzero : ∀ l, 2 * k + 1 ≤ l → (M ^ l) v = 0 := fun l hl => by
    rw [show l = (l - (2 * k + 1)) + (2 * k + 1) by omega, pow_add, mul_apply_eq_comp, hv1,
      map_zero]
  set f : Fin (2 * k + 1) → E := fun i => (M ^ (i : ℕ)) v with hf
  have hli : LinearIndependent K f := linearIndependent_pow_apply hv0 hv1
  set U₁ := Submodule.span K (Set.range f) with hU₁
  have hfU : ∀ i, i ≤ 2 * k → (M ^ i) v ∈ U₁ := fun i hi =>
    Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
  have hdimU : finrank K U₁ = 2 * k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hMU : ∀ u ∈ U₁, M u ∈ U₁ := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      change M ((M ^ (i : ℕ)) v) ∈ U₁
      rw [← mul_apply_eq_comp, ← pow_succ']
      by_cases hi : (i : ℕ) + 1 ≤ 2 * k
      · exact hfU _ hi
      · rw [hzero _ (by omega)]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact U₁.smul_mem c ha
  set β := bform Q v ((M ^ (2 * k)) v)
  -- `U₁` is nondegenerate
  have hnd : ∀ y ∈ U₁, (∀ u ∈ U₁, bform Q y u = 0) → y = 0 := by
    intro y hy hyo
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hy
    have hc : ∀ n (hn : n < 2 * k + 1), c ⟨n, hn⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have h0 := hyo _ (hfU (2 * k - n) (by omega))
        rw [LinearMap.BilinForm.sum_left, Finset.sum_eq_single (⟨n, hn⟩ : Fin (2 * k + 1))]
          at h0
        · simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, bform_pow_pow hM,
            show n + (2 * k - n) = 2 * k by omega] at h0
          rcases mul_eq_zero.mp h0 with h | h
          · exact h
          · exfalso
            rcases mul_eq_zero.mp h with h' | h'
            · exact absurd h' (pow_ne_zero _ (by norm_num))
            · exact hv h'
        · intro i _ hi
          by_cases hlt : (i : ℕ) < n
          · rw [ih i hlt i.2, zero_smul, map_zero, LinearMap.zero_apply]
          · simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, bform_pow_pow hM]
            rw [hzero _ (by have : (i : ℕ) ≠ n := fun h => hi (Fin.ext h); omega), map_zero,
              mul_zero, mul_zero]
        · simp
    rw [Finset.sum_eq_zero fun i _ => by rw [hc i i.2, zero_smul]]
  -- `U₁^⊥` is a line
  set B := (bform Q).orthogonal U₁
  have hdimB : finrank K B = 1 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hQ, hdim, hdimU]; omega
  have hdisj : U₁ ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    exact (Submodule.mem_bot K).2 (hnd y hy1 fun u hu => by rw [bform_comm]; exact hy2 u hu)
  obtain ⟨d₀, hd₀B, hd₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := B)
    (fun h => by rw [h, finrank_bot] at hdimB; exact zero_ne_one hdimB)
  have hBspan : Submodule.span K {d₀} = B :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hd₀B)
      (by rw [finrank_span_singleton hd₀, hdimB])
  have hsup : Submodule.span K {d₀} ⊔ U₁ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq U₁ B
    rw [hdisj, finrank_bot, hdimU, hdimB] at this
    rw [hBspan, sup_comm, hdim]; omega
  have hd₀o : ∀ u ∈ U₁, bform Q d₀ u = 0 := fun u hu => by rw [bform_comm]; exact hd₀B u hu
  -- `M d₀ = 0`
  have hMB := mapsTo_orthogonal_of_skew hM (U := U₁) hMU
  have hMd : M d₀ = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hBspan ▸ hMB hd₀B : M d₀ ∈ Submodule.span K {d₀})
    obtain ⟨n, hn⟩ := hMn
    have hpow : ∀ j : ℕ, (M ^ j) d₀ = c ^ j • d₀ := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ← hc, smul_smul, pow_succ', mul_comm]
    have h0 := hpow n
    rw [hn, LinearMap.zero_apply] at h0
    have hc0 : c ^ n = 0 := by
      by_contra h
      exact hd₀ ((smul_eq_zero.mp h0.symm).resolve_left h)
    rw [← hc, eq_zero_of_pow_eq_zero hc0, zero_smul]
  -- `Q d₀ ≠ 0`
  have hQd : Q d₀ ≠ 0 := by
    intro h0
    apply hd₀
    refine (isNondeg_iff Q).1 hQ _ fun y => ?_
    have hy : y ∈ Submodule.span K {d₀} ⊔ U₁ := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [map_add, map_smul, hd₀o b hb, QuadraticMap.associated_eq_self_apply, h0, smul_zero,
      add_zero]
  -- `e = M^k v` and `L`
  have hQe : Q ((M ^ k) v) ≠ 0 := by
    rw [← QuadraticMap.associated_eq_self_apply K Q ((M ^ k) v)]
    change bform Q ((M ^ k) v) ((M ^ k) v) ≠ 0
    rw [bform_pow_pow hM, ← two_mul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hv
  set g : Fin k → E := fun i => (M ^ (k + 1 + (i : ℕ))) v
  have hgli : LinearIndependent K g := by
    have := hli.comp (fun i : Fin k => (⟨k + 1 + (i : ℕ), by omega⟩ : Fin (2 * k + 1)))
      fun i j hij => Fin.ext (by have := congrArg Fin.val hij; simp only at this; omega)
    exact this
  refine ⟨d₀, U₁, (M ^ k) v, Submodule.span K (Set.range g), hQd, hd₀o, hsup, hMd, hMU,
    ⟨v, by simpa using hfU 0 (by omega), hv0⟩, hdimU, hfU k (by omega), hQe,
    fun l hl => ?_, isTotallyIsotropic_span_pow hM hv1 (by omega) k, ?_⟩
  · induction hl using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      refine ⟨hfU _ (by omega), ?_⟩
      change bform Q ((M ^ k) v) ((M ^ (k + 1 + (i : ℕ))) v) = 0
      rw [bform_pow_pow hM, hzero _ (by omega), map_zero, mul_zero]
    | zero => exact ⟨zero_mem _, map_zero _⟩
    | add a b _ _ ha hb => exact ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
    | smul c a _ ha => exact ⟨U₁.smul_mem c ha.1, by rw [map_smul, ha.2, smul_zero]⟩
  · rw [finrank_span_eq_card hgli, Fintype.card_fin]

end EvenRegular

end GSpinGGP
