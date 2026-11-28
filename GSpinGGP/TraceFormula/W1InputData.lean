/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SpecialLatticeBridge

/-!
# Existence of the data of Waldspurger 2010, §7.2 (`W1Input`), in part

Waldspurger (*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compositio
Math. 146 (2010), arXiv:0902.1875v1, §7.2, p. 35) fixes a special lattice `R₀` of `V₀ = W ⊕ D`
and a lattice `R_Z` of `Z` with basis `(c_i z_i)_{1 ≤ |i| ≤ r}` such that `R = R₀ ⊕ R_Z` is a
special lattice of `V` ("on peut fixer…").  This file proves that such data exist, for every
`LuoDatum` over a `p`-adic field and every uniformizer (`exists_lattice_data`):

* `isNondeg_QZ`, `isNondeg_QV`, `isNondeg_QV0`: `D ⊕ Z`, `V` and `V₀ = W ⊕ D` are nondegenerate
  (Luo's vectors `z_{-r}, …, z_r` form a basis with invertible Gram matrix, `linearIndependent_z`);
* `exists_isUniformizer`: a uniformizer exists;
* `exists_isSpecialLattice_V0`: a special lattice of `V₀` exists (`SpecialLattice.exists_isAdapted`
  and the bridge `SpecialLattice.isSpecialLattice`);
* `isSpecialLattice_latR`: for a special lattice `R₀` of `V₀` with hyperbolic system `(w_i)` and
  integer `c`, the lattice `R₀ ⊕ R_Z` with `c_i = 1` for `i > 0` and `c_i = ϖ^c` for `i < 0` is
  special: its hyperbolic system is `(w_i)` followed by `(z_i)`, with the same anisotropic part and
  the same `c`.
* `isClosed_SOV`, `exists_isHaarMeasure_SOV`: `G(F) = SO(V)(F)` is closed in `GL(V)`, hence
  locally compact, and carries a Haar measure (the field `μG`).

The measures `ν(T) dY` when `W` is a hyperbolic plane are in `TraceFormula/LieHypW.lean`
(`exists_muT_of_isHypPlane`).
-/

noncomputable section

open Module

namespace GSpinGGP

namespace LuoDatum

/-! ## `D ⊕ Z`, `V` and `V₀` are nondegenerate -/

section Nondeg

variable {K : Type*} [Field K] [Invertible (2 : K)] (L : LuoDatum K)

/-- The index `k − r ∈ [−r, r]` of the `k`-th vector of Luo's basis `z_{-r}, …, z_r`. -/
def zIdx (k : Fin (2 * L.r + 1)) : ℤ := (k : ℤ) - L.r

theorem abs_zIdx_le (k : Fin (2 * L.r + 1)) : |L.zIdx k| ≤ L.r := by
  unfold zIdx
  have := k.2
  rw [abs_le]
  constructor <;> omega

theorem bform_z_neg {i j : ℤ} (hi : |i| ≤ L.r) (hj : |j| ≤ L.r) :
    bform L.QZ (L.z i) (L.z (-j)) = if i = j then (if i = 0 then L.QZ (L.z 0) else 1) else 0 := by
  rw [L.gram i (-j) hi (by rwa [abs_neg])]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- Pairing with `z_{-i}` reads off the coefficient of `z_i` (the Gram matrix of Luo's basis is
antidiagonal with nonzero entries). -/
theorem coeff_eq_zero_of_bform_sum (c : Fin (2 * L.r + 1) → K)
    (h : ∀ k, bform L.QZ (∑ j, c j • L.z (L.zIdx j)) (L.z (-L.zIdx k)) = 0)
    (k : Fin (2 * L.r + 1)) : c k = 0 := by
  have hk := h k
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single k] at hk
  · rw [map_smul, LinearMap.smul_apply, L.bform_z_neg (L.abs_zIdx_le k) (L.abs_zIdx_le k),
      ite_eq_left rfl, smul_eq_mul] at hk
    split_ifs at hk with h0
    · exact (mul_eq_zero.1 hk).resolve_right L.aniso
    · simpa using hk
  · intro j _ hjk
    rw [map_smul, LinearMap.smul_apply, L.bform_z_neg (L.abs_zIdx_le j) (L.abs_zIdx_le k),
      ite_eq_right, smul_zero]
    intro he
    apply hjk
    unfold zIdx at he
    exact Fin.ext (by omega)
  · simp

/-- Luo's vectors `z_{-r}, …, z_r` are linearly independent. -/
theorem linearIndependent_z : LinearIndependent K (fun k => L.z (L.zIdx k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  exact L.coeff_eq_zero_of_bform_sum c (fun k => by rw [hc, map_zero, LinearMap.zero_apply]) k

/-- Luo's vectors `z_{-r}, …, z_r` as a basis of `D ⊕ Z`. -/
def zBasis : Basis (Fin (2 * L.r + 1)) K L.Zs :=
  basisOfLinearIndependentOfCardEqFinrank L.linearIndependent_z (by simp)

theorem zBasis_apply (k : Fin (2 * L.r + 1)) : L.zBasis k = L.z (L.zIdx k) := by
  simp [zBasis]

/-- **`D ⊕ Z` is nondegenerate**: Luo's vectors form a basis with invertible Gram matrix. -/
theorem isNondeg_QZ : IsNondeg L.QZ := by
  rw [isNondeg_iff]
  intro x hx
  have hx' : x = ∑ j, L.zBasis.repr x j • L.z (L.zIdx j) := by
    conv_lhs => rw [← L.zBasis.sum_repr x]
    simp only [zBasis_apply]
  have h0 := L.coeff_eq_zero_of_bform_sum (L.zBasis.repr x) (fun k => by rw [← hx']; exact hx _)
  rw [hx']
  simp [h0]

/-- `V = W ⊕ D ⊕ Z` is nondegenerate. -/
theorem isNondeg_QV : IsNondeg L.QV := isNondeg_prod L.nondeg L.isNondeg_QZ

/-- `bform(z_i, z_j)` in `V`. -/
theorem bform_zV (i j : ℤ) : bform L.QV (L.zV i) (L.zV j) = bform L.QZ (L.z i) (L.z j) := by
  simp [zV]

/-- `V₀ = W ⊕ D` is orthogonal to `z_k`, `k ≠ 0`. -/
theorem bform_V0sub_zV {x : L.V} (hx : x ∈ L.V0sub) {k : ℤ} (hk0 : k ≠ 0) (hk : |k| ≤ L.r) :
    bform L.QV x (L.zV k) = 0 := by
  obtain ⟨-, hx2⟩ := Submodule.mem_prod.1 hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx2
  rw [bform_prod]
  simp only [zV, map_zero, add_zero, ← hc, map_smul, LinearMap.smul_apply,
    L.gram 0 k (by simp) hk, ite_eq_right (show (0 : ℤ) + k ≠ 0 by omega), smul_zero]

theorem bform_zV_V0sub {x : L.V} (hx : x ∈ L.V0sub) {k : ℤ} (hk0 : k ≠ 0) (hk : |k| ≤ L.r) :
    bform L.QV (L.zV k) x = 0 := by
  rw [← QuadraticMap.associated_isSymm K L.QV x (L.zV k)]
  exact L.bform_V0sub_zV hx hk0 hk

/-- **`V₀ = W ⊕ D` is nondegenerate**: `W` is, `D = F z₀` is an anisotropic line, and they are
orthogonal. -/
theorem isNondeg_QV0 : IsNondeg (L.QV.comp L.V0sub.subtype) := by
  rw [isNondeg_iff]
  intro x hx
  have hb : ∀ y : L.V0sub, bform L.QV x y = 0 := fun y => by
    have := hx y
    simpa [bform, QuadraticMap.associated_comp] using this
  obtain ⟨-, hx2⟩ := Submodule.mem_prod.1 x.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx2
  have h1 : (x : L.V).1 = 0 := by
    refine (isNondeg_iff _).1 L.nondeg _ fun w => ?_
    have := hb ⟨(w, 0), Submodule.mem_prod.2 ⟨Submodule.mem_top, zero_mem _⟩⟩
    simpa [bform_prod] using this
  have h2 : c = 0 := by
    have := hb ⟨(0, L.z 0), Submodule.mem_prod.2 ⟨Submodule.mem_top,
      Submodule.mem_span_singleton_self _⟩⟩
    rw [bform_prod, ← hc] at this
    simp only [map_zero, zero_add, map_smul, LinearMap.smul_apply,
      L.gram 0 0 (by simp) (by simp), smul_eq_mul] at this
    exact (mul_eq_zero.1 (by simpa using this)).resolve_right L.aniso
  refine Subtype.ext (Prod.ext h1 ?_)
  rw [← hc, h2, zero_smul]
  rfl

/-- Every vector of `D ⊕ Z` is a combination of `z_0` and the `z_k`, `1 ≤ |k| ≤ r`. -/
theorem mem_span_z (x : L.Zs) :
    x ∈ Submodule.span K {L.z 0} ⊔
      Submodule.span K (L.z '' {k : ℤ | 1 ≤ |k| ∧ |k| ≤ L.r}) := by
  rw [← L.zBasis.sum_repr x]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ ?_
  rw [zBasis_apply]
  by_cases hk : L.zIdx k = 0
  · rw [hk]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_sup_right (Submodule.subset_span ⟨_, ⟨?_, L.abs_zIdx_le k⟩, rfl⟩)
    have := abs_pos.2 hk
    omega

end Nondeg

/-! ## Uniformizers and special lattices of `V₀` -/

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

omit [PAdicField F] in
theorem absF_lt_one_iff [LocallyCompactSpace F] [IsUltrametricDist F] {x : F} :
    absF x < 1 ↔ ‖x‖ < 1 := by
  constructor
  · intro h
    by_contra h'
    have := absF_le_absF_iff.2 (show ‖(1 : F)‖ ≤ ‖x‖ by rw [norm_one]; linarith)
    rw [absF_one] at this
    linarith
  · intro h
    by_contra h'
    have := absF_le_absF_iff.1 (show absF (1 : F) ≤ absF x by rw [absF_one]; linarith)
    rw [norm_one] at this
    linarith

/-- **A uniformizer exists** (`exists_norm_lt_one_isGreatest`). -/
theorem exists_isUniformizer : ∃ ϖ : F, IsUniformizer ϖ := by
  obtain ⟨ϖ, h0, h1, hmax⟩ := exists_norm_lt_one_isGreatest (F := F)
  exact ⟨ϖ, absF_pos (norm_pos_iff.1 h0), absF_lt_one_iff.2 h1,
    fun x hx => absF_le_absF_iff.2 (hmax x (absF_lt_one_iff.1 hx))⟩

variable (L : LuoDatum F)

/-- **A special lattice of `V₀` exists** (W1 §7.1): a special lattice for any basis with all
weights `0` (`SpecialLattice.exists_isAdapted`), transported by the bridge
`SpecialLattice.isSpecialLattice`. -/
theorem exists_isSpecialLattice_V0 {ϖ : F} (hϖ : IsUniformizer ϖ) :
    ∃ R0 : Set ↥L.V0sub, IsSpecialLattice (L.QV.comp L.V0sub.subtype) ϖ R0 := by
  obtain ⟨S, -⟩ := SpecialLattice.exists_isAdapted L.isNondeg_QV0 (Module.finBasis F L.V0sub)
    (fun _ => 0) (fun i j h => absurd (by simp) h)
  exact ⟨S.R, S.isSpecialLattice hϖ⟩

/-- A sum over `{i ∈ [−r, r] : i ≠ 0}` splits into the sums over `i = k + 1` and `i = −(k + 1)`,
`k < r`. -/
theorem _root_.GSpinGGP.sum_filter_Icc_ne_zero {M : Type*} [AddCommMonoid M] (r : ℕ)
    (g : ℤ → M) :
    ∑ i ∈ (Finset.Icc (-(r : ℤ)) r).filter (· ≠ 0), g i =
      ∑ k : Fin r, g ((k : ℕ) + 1) + ∑ k : Fin r, g (-((k : ℕ) + 1 : ℤ)) := by
  rw [show ∑ k : Fin r, g ((k : ℕ) + 1) + ∑ k : Fin r, g (-((k : ℕ) + 1 : ℤ)) =
      ∑ x : Fin r ⊕ Fin r, Sum.elim (fun k : Fin r => g ((k : ℕ) + 1))
        (fun k : Fin r => g (-((k : ℕ) + 1 : ℤ))) x by rw [Fintype.sum_sum_type]; rfl]
  symm
  refine Finset.sum_bij (fun x _ => Sum.elim (fun k : Fin r => ((k : ℕ) : ℤ) + 1)
    (fun k : Fin r => -(((k : ℕ) : ℤ) + 1)) x) ?_ ?_ ?_ ?_
  · rintro (k | k) _ <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_filter,
      Finset.mem_Icc] <;> omega
  · rintro (a | a) _ (b | b) _ h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨k, rfl | rfl⟩ := exists_fin_of_one_le_abs (n := r) (i := i)
      (by rcases abs_cases i with h | h <;> omega) (by rcases abs_cases i with h | h <;> omega)
    · exact ⟨Sum.inl k, Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr k, Finset.mem_univ _, rfl⟩
  · rintro (k | k) _ <;> rfl

/-- **The lattice `R = R₀ ⊕ R_Z` of W1 §7.2 can be chosen special**: for a special lattice `R₀` of
`V₀` (with integer `c`), take `c_i = 1` for `i > 0` and `c_i = ϖ^c` for `i < 0`.  The hyperbolic
system of `R` is that of `R₀` (`w_i`, `1 ≤ |i| ≤ n`) followed by Luo's `z_i` (`w_{±(n + k)} =
z_{±k}`), the anisotropic part and `c` are those of `R₀`; `V₀ ⊥ Z` and `V = V₀ ⊕ Z`. -/
theorem isSpecialLattice_latR {ϖ : F} (hϖ : IsUniformizer ϖ) {R0 : Set ↥L.V0sub}
    (hR0 : IsSpecialLattice (L.QV.comp L.V0sub.subtype) ϖ R0) :
    ∃ cZ : ℤ → F, (∀ i, cZ i ≠ 0) ∧ IsSpecialLattice L.QV ϖ (L.latR R0 cZ) := by
  classical
  obtain ⟨Uan0, n, w0, c, han, hgram, horth, hspan, hatt, rfl⟩ := hR0
  have hϖ0 : ϖ ≠ 0 := norm_pos_iff.1 hϖ.norm.1
  set ι := L.V0sub.subtype with hι_def
  have hι : ∀ a b : ↥L.V0sub, bform L.QV (ι a) (ι b) =
      bform (L.QV.comp L.V0sub.subtype) a b := fun a b => by
    simp [ι, bform, QuadraticMap.associated_comp]
  let cZ : ℤ → F := fun i => if 0 < i then 1 else ϖ ^ c
  let w : ℤ → L.V := fun i =>
    if |i| ≤ n then ι (w0 i) else if 0 < i then L.zV (i - n) else L.zV (i + n)
  have hw_small : ∀ i : ℤ, |i| ≤ n → w i = ι (w0 i) := fun i hi => ite_eq_left hi
  have hw_pos : ∀ k : ℤ, 1 ≤ k → w (k + n) = L.zV k := fun k hk => by
    simp only [w]
    rw [ite_eq_right (by rw [abs_of_pos (by omega)]; omega), ite_eq_left (by omega), add_sub_cancel_right]
  have hw_neg : ∀ k : ℤ, k ≤ -1 → w (k - n) = L.zV k := fun k hk => by
    simp only [w]
    rw [ite_eq_right (by rw [abs_of_neg (by omega)]; omega), ite_eq_right (by omega), sub_add_cancel]
  -- `w i` for `|i| > n` is some `z_k`, `1 ≤ |k| ≤ r`
  have hw_big : ∀ i : ℤ, ¬ |i| ≤ n → |i| ≤ (n + L.r : ℕ) →
      ∃ k : ℤ, k ≠ 0 ∧ |k| ≤ L.r ∧ w i = L.zV k ∧
        ((0 < k ∧ i = k + n) ∨ (k < 0 ∧ i = k - n)) := by
    intro i hi hi'
    push_cast at hi'
    rcases abs_cases i with ⟨ha, h0⟩ | ⟨ha, h0⟩ <;> rw [ha] at hi hi'
    · refine ⟨i - n, by omega, by rw [abs_le]; constructor <;> omega, ?_,
        Or.inl ⟨by omega, by ring⟩⟩
      have := hw_pos (i - n) (by omega)
      rwa [sub_add_cancel] at this
    · refine ⟨i + n, by omega, by rw [abs_le]; constructor <;> omega, ?_,
        Or.inr ⟨by omega, by ring⟩⟩
      have := hw_neg (i + n) (by omega)
      rwa [add_sub_cancel_right] at this
  refine ⟨cZ, fun i => by simp only [cZ]; split_ifs; exacts [one_ne_zero, zpow_ne_zero c hϖ0],
    Uan0.map ι, n + L.r, w, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- anisotropic
    intro v hv hQ
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    rw [han u hu hQ, map_zero]
  · -- the Gram matrix
    intro i j hi1 hi2 hj1 hj2
    by_cases hi : |i| ≤ n <;> by_cases hj : |j| ≤ n
    · rw [hw_small i hi, hw_small j hj, hι]
      exact hgram i j hi1 hi hj1 hj
    · obtain ⟨k, hk0, hk, hwk, -⟩ := hw_big j hj hj2
      rw [hw_small i hi, hwk, L.bform_V0sub_zV (x := ι (w0 i)) (w0 i).2 hk0 hk, ite_eq_right]
      rcases abs_cases i with h | h <;> rcases abs_cases j with h' | h' <;> omega
    · obtain ⟨k, hk0, hk, hwk, -⟩ := hw_big i hi hi2
      rw [hw_small j hj, hwk, L.bform_zV_V0sub (x := ι (w0 j)) (w0 j).2 hk0 hk, ite_eq_right]
      rcases abs_cases i with h | h <;> rcases abs_cases j with h' | h' <;> omega
    · obtain ⟨k, hk0, hk, hwk, hik⟩ := hw_big i hi hi2
      obtain ⟨l, hl0, hl, hwl, hjl⟩ := hw_big j hj hj2
      rw [hwk, hwl, bform_zV, L.gram k l hk hl]
      rcases hik with ⟨hk', rfl⟩ | ⟨hk', rfl⟩ <;> rcases hjl with ⟨hl', rfl⟩ | ⟨hl', rfl⟩ <;>
        split_ifs <;> first | rfl | omega
  · -- orthogonality to `V_an`
    intro i hi1 hi2 v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    by_cases hi : |i| ≤ n
    · rw [hw_small i hi, hι]
      exact horth i hi1 hi u hu
    · obtain ⟨k, hk0, hk, hwk, -⟩ := hw_big i hi hi2
      rw [hwk]
      exact L.bform_zV_V0sub u.2 hk0 hk
  · -- `V = Z' ⊕ V_an`
    set S := Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ (n + L.r : ℕ)}) ⊔ Uan0.map ι
    have hV0 : ∀ y ∈ L.V0sub, y ∈ S := by
      intro y hy
      have hy' : y ∈ Submodule.map ι ⊤ := ⟨⟨y, hy⟩, Submodule.mem_top, rfl⟩
      rw [← hspan, Submodule.map_sup, Submodule.map_span, Set.image_image] at hy'
      refine (sup_le_sup_right (Submodule.span_mono ?_) _ : _ ≤ S) hy'
      rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact ⟨i, ⟨hi1, by push_cast; omega⟩, hw_small i hi2⟩
    have hZ : ∀ k : ℤ, 1 ≤ |k| → |k| ≤ L.r → L.zV k ∈ S := by
      intro k hk1 hk2
      refine Submodule.mem_sup_left (Submodule.subset_span ?_)
      rcases abs_cases k with ⟨ha, h0⟩ | ⟨ha, h0⟩ <;> rw [ha] at hk1 hk2
      · refine ⟨k + n, ⟨?_, ?_⟩, hw_pos k (by omega)⟩ <;> rw [abs_of_pos (by omega)] <;>
          push_cast <;> omega
      · refine ⟨k - n, ⟨?_, ?_⟩, hw_neg k (by omega)⟩ <;> rw [abs_of_neg (by omega)] <;>
          push_cast <;> omega
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (L.mem_span_z x.2)
    have hx : x = (x.1, a) + LinearMap.inr F L.W L.Zs b := by
      ext <;> simp [hab]
    rw [hx]
    refine add_mem (hV0 _ (Submodule.mem_prod.2 ⟨Submodule.mem_top, ha⟩)) ?_
    have hb' := Submodule.mem_map_of_mem (f := LinearMap.inr F L.W L.Zs) hb
    rw [Submodule.map_span, Set.image_image] at hb'
    refine (Submodule.span_le.2 ?_) hb'
    rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
    exact hZ k hk1 hk2
  · -- `c` is attained on `V_an`
    intro hne
    have hne' : Uan0 ≠ ⊥ := fun h => hne (by rw [h, Submodule.map_bot])
    obtain ⟨v, hv, hval⟩ := hatt hne'
    exact ⟨ι v, Submodule.mem_map_of_mem hv, hval⟩
  · -- the lattice
    have hcZp : ∀ k : Fin L.r, cZ ((k : ℕ) + 1) = 1 := fun k => ite_eq_left (by omega)
    have hcZn : ∀ k : Fin L.r, cZ (-((k : ℕ) + 1 : ℤ)) = ϖ ^ c := fun k => ite_eq_right (by omega)
    have hwc : ∀ k : Fin n, w ((((Fin.castAdd L.r k : Fin (n + L.r)) : ℕ) : ℤ) + 1) =
        ι (w0 ((k : ℕ) + 1)) := fun k => by
      rw [Fin.val_castAdd]; exact hw_small _ (by rw [abs_of_pos (by omega)]; omega)
    have hwc' : ∀ k : Fin n, w (-((((Fin.castAdd L.r k : Fin (n + L.r)) : ℕ) : ℤ) + 1)) =
        ι (w0 (-((k : ℕ) + 1 : ℤ))) := fun k => by
      rw [Fin.val_castAdd]; exact hw_small _ (by rw [abs_neg, abs_of_pos (by omega)]; omega)
    have hwn : ∀ k : Fin L.r, w ((((Fin.natAdd n k : Fin (n + L.r)) : ℕ) : ℤ) + 1) =
        L.zV ((k : ℕ) + 1) := fun k => by
      rw [Fin.val_natAdd, ← hw_pos ((k : ℕ) + 1) (by omega)]; congr 1; push_cast; ring
    have hwn' : ∀ k : Fin L.r, w (-((((Fin.natAdd n k : Fin (n + L.r)) : ℕ) : ℤ) + 1)) =
        L.zV (-((k : ℕ) + 1 : ℤ)) := fun k => by
      rw [Fin.val_natAdd, ← hw_neg (-((k : ℕ) + 1 : ℤ)) (by omega)]; congr 1; push_cast; ring
    have hsplit : ∀ a : ℤ → F,
        ∑ i ∈ (Finset.Icc (-(L.r : ℤ)) L.r).filter (· ≠ 0), a i • cZ i • L.zV i =
          ∑ k : Fin L.r, a ((k : ℕ) + 1) • L.zV ((k : ℕ) + 1) +
            ∑ k : Fin L.r, a (-((k : ℕ) + 1 : ℤ)) • ϖ ^ c • L.zV (-((k : ℕ) + 1 : ℤ)) :=
      fun a => by rw [sum_filter_Icc_ne_zero]; simp only [hcZp, hcZn, one_smul]
    ext x
    constructor
    · rintro ⟨x0, ⟨a0, b0, v0, ha0, hb0, hv0, hQ0, rfl⟩, a, ha, rfl⟩
      refine ⟨Fin.append a0 (fun k => a ((k : ℕ) + 1)),
        Fin.append b0 (fun k => a (-((k : ℕ) + 1 : ℤ))), ι v0, fun i => ?_, fun i => ?_,
        Submodule.mem_map_of_mem hv0, hQ0, ?_⟩
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
          simp only [Fin.append_left, Fin.append_right]
        exacts [ha0 k, ha _]
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
          simp only [Fin.append_left, Fin.append_right]
        exacts [hb0 k, ha _]
      · rw [hsplit, Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, hwc, hwc', hwn, hwn', hι_def,
          Submodule.subtype_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
        abel
    · rintro ⟨A, B, v, hA, hB, hv, hQ, rfl⟩
      obtain ⟨v0, hv0, rfl⟩ := Submodule.mem_map.1 hv
      let a : ℤ → F := fun i =>
        if h : 0 < i ∧ i.toNat - 1 < L.r then A (Fin.natAdd n ⟨i.toNat - 1, h.2⟩)
        else if h' : i < 0 ∧ (-i).toNat - 1 < L.r then B (Fin.natAdd n ⟨(-i).toNat - 1, h'.2⟩)
        else 0
      have hap : ∀ k : Fin L.r, a ((k : ℕ) + 1) = A (Fin.natAdd n k) := fun k => by
        have h : 0 < ((k : ℕ) + 1 : ℤ) ∧ (((k : ℕ) + 1 : ℤ)).toNat - 1 < L.r := by omega
        simp only [a, dite_eq_left h]
        congr 2
      have hbn : ∀ k : Fin L.r, a (-((k : ℕ) + 1 : ℤ)) = B (Fin.natAdd n k) := fun k => by
        have h : ¬ (0 < -((k : ℕ) + 1 : ℤ) ∧ (-((k : ℕ) + 1 : ℤ)).toNat - 1 < L.r) := by omega
        have h' : -((k : ℕ) + 1 : ℤ) < 0 ∧ (-(-((k : ℕ) + 1 : ℤ))).toNat - 1 < L.r := by omega
        simp only [a, dite_eq_right h, dite_eq_left h']
        congr 2
      refine ⟨∑ k : Fin n, A (Fin.castAdd L.r k) • w0 ((k : ℕ) + 1) +
          ∑ k : Fin n, B (Fin.castAdd L.r k) • (ϖ ^ c • w0 (-((k : ℕ) + 1 : ℤ))) + v0,
        ⟨fun k => A (Fin.castAdd L.r k), fun k => B (Fin.castAdd L.r k), v0, fun k => hA _,
          fun k => hB _, hv0, hQ, rfl⟩, a, fun i => ?_, ?_⟩
      · simp only [a]
        split_ifs
        exacts [hA _, hB _, by simp]
      · rw [hsplit, Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [hap, hbn, hwc, hwc', hwn, hwn', hι_def, Submodule.subtype_apply,
          Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
        abel

/-- **The lattice data of W1 §7.2 exist**: a uniformizer `ϖ`, a special lattice `R₀` of `V₀` and
nonzero `c_i` such that `R₀ ⊕ R_Z` is a special lattice of `V` (the fields `ϖ`, `R0`, `cZ` of
`W1Input`). -/
theorem exists_lattice_data :
    ∃ (ϖ : F) (R0 : Set ↥L.V0sub) (cZ : ℤ → F), IsUniformizer ϖ ∧
      IsSpecialLattice (L.QV.comp L.V0sub.subtype) ϖ R0 ∧ (∀ i, cZ i ≠ 0) ∧
      IsSpecialLattice L.QV ϖ (L.latR R0 cZ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (F := F)
  obtain ⟨R0, hR0⟩ := L.exists_isSpecialLattice_V0 hϖ
  obtain ⟨cZ, hcZ, hR⟩ := L.isSpecialLattice_latR hϖ hR0
  exact ⟨ϖ, R0, cZ, hϖ, hR0, hcZ, hR⟩

/-! ## `G(F) = SO(V)(F)` and its Haar measure -/

/-- **`G(F) = SO(V)(F)` is closed in `GL(V)`**: the preimage of the closed `SO(V)`
(`isClosed_SOGrp`) under the homeomorphism `GL(V) ≅ Aut(V)`. -/
theorem isClosed_SOV : IsClosed (L.SOV : Set L.EndVˣ) := by
  have hV : Continuous fun u : L.EndVˣ =>
      LinearMap.GeneralLinearGroup.generalLinearEquiv F L.V u := by
    rw [TauCeti.continuous_linearEquiv_iff]
    exact ⟨Units.continuous_val, Units.continuous_coe_inv⟩
  exact (isClosed_SOGrp L.QV).preimage hV

instance instLocallyCompactSpaceSOV : LocallyCompactSpace ↥L.SOV :=
  subgroup_locallyCompactSpace_of_isClosed F L.EndV L.SOV L.isClosed_SOV

instance instT2SpaceSOV : T2Space ↥L.SOV := subgroup_t2Space F L.EndV L.SOV

/-- **A Haar measure on `G(F)` exists** (the field `μG` of `W1Input`). -/
theorem exists_isHaarMeasure_SOV : ∃ μ : MeasureTheory.Measure ↥L.SOV, μ.IsHaarMeasure :=
  ⟨MeasureTheory.Measure.haar, inferInstance⟩

end LuoDatum

end GSpinGGP
