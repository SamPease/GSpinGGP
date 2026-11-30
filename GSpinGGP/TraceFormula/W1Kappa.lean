/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieFacts
import GSpinGGP.TraceFormula.W1InputData

/-!
# The truncation function `κ_N` of Waldspurger 2010, §7.2

Waldspurger (*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compositio
Math. 146 (2010), §7.2, Compositio p. 1212) defines `κ_N` on `G(F) = SO(V)(F)`: left `U(F)`-invariant, right
`K`-invariant (`K` the stabilizer of the special lattice `R = R₀ ⊕ R_Z`), with restriction to
`M(F) = A(F) G₀(F)` the characteristic function of the `a g₀` with `|val_F(a_i)| ≤ N` and
`val_{R₀}(g₀⁻¹ v₀) ≥ −N` (`LuoDatum.kappa`).

* `IsSpecialLattice.exists_specialLattice`: a special lattice in the sense of
  `LuoDatum.IsSpecialLattice` is the lattice `S.R` of a `SpecialLattice` (the converse of
  `SpecialLattice.isSpecialLattice`).
* `LuoDatum.isOpen_stabKbar`: `K` is open in `G(F)` (a special lattice is a coordinate lattice,
  `SpecialLattice.exists_basis_R_eq`).
* `LuoDatum.kappa_mul_left`, `LuoDatum.kappa_mul_right`: `κ_N` is left `U(F)H(F)`-invariant and
  right `K`-invariant (W1 §7.2: `H` fixes `v₀`, commutes with `A` and normalizes `U`).
* `LuoDatum.measurable_kappa_out`: `q ↦ κ_N(g_q)` is measurable on `U(F)H(F)\G(F)`.
* `LuoDatum.eventually_kappa_eq_one_of_decomp`: if `g = u a g₀ k` with `u ∈ U(F)`, `a ∈ A(F)`,
  `g₀ ∈ G₀(F)`, `k ∈ K` (no bounds), then `κ_N(g) = 1` for `N` large.
-/

noncomputable section

open MeasureTheory Topology Filter Module

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## Special lattices: from `IsSpecialLattice` to `SpecialLattice` -/

section Converse

variable {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}

/-- `i ∈ {j ∈ [−n, n] : j ≠ 0}` iff `1 ≤ |i| ≤ n`. -/
theorem mem_Icc_filter_ne_zero_iff {n : ℕ} {j : ℤ} :
    j ∈ (Finset.Icc (-(n : ℤ)) n).filter (· ≠ 0) ↔ 1 ≤ |j| ∧ |j| ≤ n := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Int.one_le_abs h3, abs_le.2 ⟨h1, h2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨abs_le.1 h2, fun h => by rw [h, abs_zero] at h1; omega⟩

/-- **Coordinates in a hyperbolic system**: if `bform(w_i, w_j) = δ_{i,−j}` for
`1 ≤ |i|, |j| ≤ n`, every `z` in the span of the `w_i` is `Σ_j bform(w_{−j}, z) w_j`. -/
theorem eq_sum_bform_of_mem_span_hyp {n : ℕ} {w : ℤ → U}
    (hgram : ∀ i j : ℤ, 1 ≤ |i| → |i| ≤ n → 1 ≤ |j| → |j| ≤ n →
      bform Q (w i) (w j) = if i + j = 0 then 1 else 0)
    {z : U} (hz : z ∈ Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ n})) :
    z = ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (· ≠ 0), bform Q (w (-j)) z • w j := by
  classical
  have hgram' : ∀ i j : ℤ, 1 ≤ |i| → |i| ≤ n → 1 ≤ |j| → |j| ≤ n →
      bform Q (w (-j)) (w i) = if i = j then 1 else 0 := by
    intro i j hi1 hi2' hj1 hj2
    rw [hgram _ _ (by rwa [abs_neg]) (by rwa [abs_neg]) hi1 hi2']
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    rw [Finset.sum_eq_single i]
    · rw [hgram' i i hi.1 hi.2 hi.1 hi.2]; simp
    · intro j hj hji
      have hj' := mem_Icc_filter_ne_zero_iff.1 hj
      rw [hgram' i j hi.1 hi.2 hj'.1 hj'.2, ite_eq_right (Ne.symm hji), zero_smul]
    · intro hi'; exact absurd (mem_Icc_filter_ne_zero_iff.2 hi) hi'
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul]
  | smul a x _ hx =>
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_smul]

open LuoDatum in
/-- **A special lattice in the sense of `LuoDatum.IsSpecialLattice` is a `SpecialLattice`**
(W1 §7.1, with `q(·,·) = bform Q` versus `q(·,·) = polar Q`): for a hyperbolic system `(w_i)`, an
anisotropic `U_an` and `c`, take `v_i = w_{i+1}`, `v'_i = ½ w_{-(i+1)}`, and `r = ‖2 ϖ^c‖`.  The
polar-orthogonal of the system is `U_an` (`U = Z ⊕ U_an`).  Converse of
`SpecialLattice.isSpecialLattice`. -/
theorem IsSpecialLattice.exists_specialLattice {ϖ : F} (hϖ : ϖ ≠ 0) {R : Set U}
    (h : IsSpecialLattice Q ϖ R) : ∃ S : SpecialLattice Q, S.R = R := by
  classical
  obtain ⟨Uan, n, w, c, hUan, hgram, horth, hspan, hatt, rfl⟩ := h
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hpol : ∀ x y : U, QuadraticMap.polar Q x y = 2 * bform Q x y :=
    fun x y => polar_eq_two_mul_bform Q x y
  have hi2 : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
  set v : Fin n → U := fun i => w ((i : ℕ) + 1) with hv
  set v' : Fin n → U := fun i => ⅟(2 : F) • w (-((i : ℕ) + 1 : ℤ)) with hv'
  have habs : ∀ k : Fin n, |((k : ℕ) : ℤ) + 1| = (k : ℕ) + 1 := fun k => abs_of_pos (by omega)
  have hS1 : ∀ k : Fin n, 1 ≤ |((k : ℕ) : ℤ) + 1| ∧ |((k : ℕ) : ℤ) + 1| ≤ n := fun k => by
    rw [habs]; omega
  have hS2 : ∀ k : Fin n, 1 ≤ |-(((k : ℕ) : ℤ) + 1)| ∧ |-(((k : ℕ) : ℤ) + 1)| ≤ n := fun k => by
    rw [abs_neg, habs]; omega
  have pvv' : ∀ i j, QuadraticMap.polar Q (v i) (v' j) = if i = j then 1 else 0 := by
    intro i j
    simp only [hv, hv', hpol, map_smul, smul_eq_mul]
    rw [hgram _ _ (hS1 i).1 (hS1 i).2 (hS2 j).1 (hS2 j).2, ← mul_assoc, hi2, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right]; intro h; exact hij (Fin.ext (by omega))
  have pvv : ∀ i j, QuadraticMap.polar Q (v i) (v j) = 0 := by
    intro i j
    simp only [hv, hpol]
    rw [hgram _ _ (hS1 i).1 (hS1 i).2 (hS1 j).1 (hS1 j).2, ite_eq_right (by omega), mul_zero]
  have pv'v' : ∀ i j, QuadraticMap.polar Q (v' i) (v' j) = 0 := by
    intro i j
    simp only [hv', hpol, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hgram _ _ (hS2 i).1 (hS2 i).2 (hS2 j).1 (hS2 j).2, ite_eq_right (by omega)]
    simp
  -- `x ∈ hypOrth` iff `bform(w_j, x) = 0` for all `j`
  have hmem : ∀ x : U, x ∈ hypOrth Q v v' ↔
      ∀ j : ℤ, 1 ≤ |j| → |j| ≤ n → bform Q (w j) x = 0 := by
    intro x
    rw [mem_hypOrth]
    constructor
    · intro hx j hj1 hj2
      obtain ⟨k, rfl | rfl⟩ := exists_fin_of_one_le_abs hj1 hj2
      · have := (hx k).1
        simp only [hv, hpol, mul_eq_zero, h2, false_or] at this
        exact this
      · have := (hx k).2
        simp only [hv', hpol, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, h2,
          false_or] at this
        exact this.resolve_left (by rw [invOf_eq_inv]; exact inv_ne_zero h2)
    · intro hx k
      refine ⟨?_, ?_⟩
      · simp only [hv, hpol]; rw [hx _ (hS1 k).1 (hS1 k).2, mul_zero]
      · simp only [hv', hpol, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hx _ (hS2 k).1 (hS2 k).2]; simp
  set T : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter (· ≠ 0) with hT
  have hTmem : ∀ j, j ∈ T ↔ 1 ≤ |j| ∧ |j| ≤ n := fun j => mem_Icc_filter_ne_zero_iff
  have hexp : ∀ z ∈ Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ n}),
      z = ∑ j ∈ T, bform Q (w (-j)) z • w j := fun z hz => eq_sum_bform_of_mem_span_hyp hgram hz
  have hVan : hypOrth Q v v' = Uan := by
    ext x
    rw [hmem]
    constructor
    · intro hx
      have hx' : x ∈ Submodule.span F (w '' {i : ℤ | 1 ≤ |i| ∧ |i| ≤ n}) ⊔ Uan := by
        rw [hspan]; trivial
      obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.1 hx'
      have hz0 : z = 0 := by
        rw [hexp z hz]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := (hTmem j).1 hj
        have h1 := hx (-j) (by rw [abs_neg]; exact hj'.1) (by rw [abs_neg]; exact hj'.2)
        rw [map_add, horth (-j) (by rw [abs_neg]; exact hj'.1) (by rw [abs_neg]; exact hj'.2) u hu,
          add_zero] at h1
        rw [h1, zero_smul]
      rw [hz0, zero_add]; exact hu
    · intro hx j hj1 hj2
      exact horth j hj1 hj2 x hx
  -- the norms
  have hc0 : ϖ ^ c * 2 ≠ 0 := mul_ne_zero (zpow_ne_zero c hϖ) h2
  have hn2 : ‖⅟(2 : F)‖ * ‖(2 : F)‖ = 1 := by rw [← norm_mul, invOf_mul_self, norm_one]
  have hn2pos : 0 < ‖(2 : F)‖ := norm_pos_iff.2 h2
  have hQle : ∀ y : U, absF (⅟(2 : F) * Q y) ≤ absF ϖ ^ c ↔ ‖Q y‖ ≤ ‖ϖ ^ c * 2‖ := by
    intro y
    rw [← absF_zpow, absF_le_absF_iff, norm_mul, norm_mul]
    constructor
    · intro hle
      have := mul_le_mul_of_nonneg_right hle hn2pos.le
      rwa [mul_comm ‖⅟(2 : F)‖, mul_assoc, hn2, mul_one] at this
    · intro hle
      have := mul_le_mul_of_nonneg_left hle (norm_nonneg (⅟(2 : F)))
      rw [mul_comm ‖ϖ ^ c‖, ← mul_assoc, hn2, one_mul] at this
      exact this
  have hQeq : ∀ y : U, absF (⅟(2 : F) * Q y) = absF ϖ ^ c → ‖Q y‖ = ‖ϖ ^ c * 2‖ := by
    intro y hy
    have h1 : ‖⅟(2 : F) * Q y‖ = ‖ϖ ^ c‖ := by
      rw [← absF_zpow] at hy
      exact le_antisymm (absF_le_absF_iff.1 hy.le) (absF_le_absF_iff.1 hy.ge)
    rw [norm_mul] at h1
    rw [norm_mul, ← h1, mul_comm ‖⅟(2 : F)‖, mul_assoc, hn2, mul_one]
  have hone : ∀ a : F, absF a ≤ 1 ↔ ‖a‖ ≤ 1 := fun a => by
    have := absF_le_absF_iff (a := a) (b := 1)
    rwa [absF_one, norm_one] at this
  refine ⟨⟨n, v, v', pvv', pvv, pv'v', fun x hx => hUan x (hVan ▸ hx), ‖ϖ ^ c * 2‖,
    ⟨_, hc0, rfl⟩, fun hne => ?_⟩, ?_⟩
  · rw [hVan] at hne ⊢
    obtain ⟨y, hy, hQy⟩ := hatt hne
    exact ⟨y, hy, hQeq y hQy⟩
  · have hsum : ∀ b : Fin n → F, ∑ i, b i • (ϖ ^ c • w (-((i : ℕ) + 1 : ℤ))) =
        ∑ i, (b i * (ϖ ^ c * 2)) • v' i := by
      intro b
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hv', smul_smul]
      congr 1
      rw [mul_assoc, mul_assoc, hi2, mul_one]
    ext x
    simp only [SpecialLattice.R, SpecialLattice.Van, hVan, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
      refine ⟨a, fun i => b i * (ϖ ^ c * 2)⁻¹, y, fun i => (hone _).2 (ha i), fun i => ?_, hy,
        (hQle y).2 hQy, ?_⟩
      · rw [hone, norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.2 hc0), one_mul]
        exact hb i
      · rw [hsum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [inv_mul_cancel_right₀ hc0]
    · rintro ⟨a, b, y, ha, hb, hy, hQy, rfl⟩
      refine ⟨a, fun i => b i * (ϖ ^ c * 2), y, fun i => (hone _).1 (ha i), fun i => ?_, hy,
        (hQle y).1 hQy, ?_⟩
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((hone _).1 (hb i))
      · rw [hsum]

end Converse

namespace LuoDatum

variable {L : LuoDatum F}

/-! ## Elementary facts on `G(F)`, `K`, `A(F)`, `G₀(F)` -/

section Basic

theorem asV_mul (x y : L.EndVˣ) (v : L.V) :
    L.asV ((x * y : L.EndVˣ) : L.EndV) v = L.asV (x : L.EndV) (L.asV (y : L.EndV) v) := rfl

theorem asV_inv_asV (x : L.EndVˣ) (v : L.V) :
    L.asV ((x⁻¹ : L.EndVˣ) : L.EndV) (L.asV (x : L.EndV) v) = v := by
  rw [← asV_mul, inv_mul_cancel]; rfl

theorem asV_asV_inv (x : L.EndVˣ) (v : L.V) :
    L.asV (x : L.EndV) (L.asV ((x⁻¹ : L.EndVˣ) : L.EndV) v) = v := by
  rw [← asV_mul, mul_inv_cancel]; rfl

/-- An element of `G(F) = SO(V)(F)` preserves W1's bilinear form. -/
theorem bform_asV_of_mem_SOV {u : L.EndVˣ} (hu : u ∈ L.SOV) (x y : L.V) :
    bform L.QV (L.asV (u : L.EndV) x) (L.asV (u : L.EndV) y) = bform L.QV x y :=
  bform_isometry (Q₁ := L.QV) (Q₂ := L.QV) ⟨L.asV (u : L.EndV), fun v => hu.1 v⟩ x y

theorem one_mem_stabK (R : Set L.V) : (1 : L.EndVˣ) ∈ L.stabK R :=
  ⟨L.SOV.one_mem, by simp only [Units.val_one]; exact Set.image_id' R⟩

theorem mul_mem_stabK {R : Set L.V} {k k' : L.EndVˣ} (hk : k ∈ L.stabK R)
    (hk' : k' ∈ L.stabK R) : k * k' ∈ L.stabK R := by
  refine ⟨L.SOV.mul_mem hk.1 hk'.1, ?_⟩
  have : (fun v => L.asV ((k * k' : L.EndVˣ) : L.EndV) v) =
      (fun v => L.asV (k : L.EndV) v) ∘ (fun v => L.asV (k' : L.EndV) v) := rfl
  rw [this, Set.image_comp, hk'.2, hk.2]

theorem inv_mem_stabK {R : Set L.V} {k : L.EndVˣ} (hk : k ∈ L.stabK R) : k⁻¹ ∈ L.stabK R := by
  refine ⟨L.SOV.inv_mem hk.1, ?_⟩
  calc (fun v => L.asV ((k⁻¹ : L.EndVˣ) : L.EndV) v) '' R
      = (fun v => L.asV ((k⁻¹ : L.EndVˣ) : L.EndV) v) '' ((fun v => L.asV (k : L.EndV) v) '' R) := by
        rw [hk.2]
    _ = R := by
        rw [Set.image_image]
        simp only [asV_inv_asV]
        exact Set.image_id' R

/-- `z_i ≠ 0` for `1 ≤ |i| ≤ r`. -/
theorem zV_ne_zero {i : ℤ} (hi1 : 1 ≤ |i|) (hi : |i| ≤ L.r) : L.zV i ≠ 0 := by
  intro h
  have hne : i ≠ 0 := abs_pos.1 (by omega)
  have := L.gram i (-i) hi (by rwa [abs_neg])
  simp only [add_neg_cancel, ite_true, hne, ite_false] at this
  have h' : bform L.QZ (L.z i) (L.z (-i)) = bform L.QV (L.zV i) (L.zV (-i)) := by simp [zV]
  rw [h', h, map_zero, LinearMap.zero_apply] at this
  exact zero_ne_one this

/-- `z_0 ∈ V₀`. -/
theorem zV_zero_mem_V0sub : L.zV 0 ∈ L.V0sub :=
  Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.mem_span_singleton_self _⟩

/-- `(w, 0) ∈ V₀`. -/
theorem inl_mem_V0sub (w : L.W) : ((w, 0) : L.V) ∈ L.V0sub :=
  Submodule.mem_prod.2 ⟨Submodule.mem_top, zero_mem _⟩

/-- A vector of `Z` has zero `W`-component. -/
theorem fst_eq_zero_of_mem_Zsub {v : L.V} (hv : v ∈ L.Zsub) : v.1 = 0 :=
  (Submodule.mem_bot F).1 (Submodule.mem_prod.1 hv).1

/-- An element of `A(F)` (fixing `V₀`, with eigenvectors the `z_i`) maps `0 × (D ⊕ Z)` into
itself. -/
theorem fst_asV_inr_of_torus {a : L.EndVˣ} (ha0 : ∀ v ∈ L.V0sub, L.asV (a : L.EndV) v = v)
    (ha : ∀ i : ℤ, 1 ≤ |i| → |i| ≤ L.r → ∃ t : F, L.asV (a : L.EndV) (L.zV i) = t • L.zV i)
    (z : L.Zs) : (L.asV (a : L.EndV) (0, z)).1 = 0 := by
  let f : L.Zs →ₗ[F] L.W :=
    LinearMap.fst F L.W L.Zs ∘ₗ L.asV (a : L.EndV) ∘ₗ LinearMap.inr F L.W L.Zs
  have hle : Submodule.span F {L.z 0} ⊔ Submodule.span F (L.z '' {k : ℤ | 1 ≤ |k| ∧ |k| ≤ L.r})
      ≤ LinearMap.ker f := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ rfl
      change (L.asV (a : L.EndV) (L.zV 0)).1 = 0
      rw [ha0 _ L.zV_zero_mem_V0sub]; rfl
    · rintro _ ⟨k, hk, rfl⟩
      obtain ⟨t, ht⟩ := ha k hk.1 hk.2
      change (L.asV (a : L.EndV) (L.zV k)).1 = 0
      rw [ht]; simp [zV]
  exact hle (L.mem_span_z z)

/-- `h ∈ H(F)` acts by `(w, z) ↦ (h w, z)`. -/
theorem asV_extU (g : L.EndWˣ) (v : L.V) :
    L.asV ((L.extU g : L.EndVˣ) : L.EndV) v = (L.asW (g : L.EndW) v.1, v.2) := rfl

/-- **`A(F)` commutes with `H(F)`**: `h ∈ H` acts on `W` and trivially on `D ⊕ Z`, `a ∈ A`
trivially on `V₀ = W ⊕ D` and preserves `D ⊕ Z`. -/
theorem commute_extU_torus (g : L.EndWˣ) {a : L.EndVˣ}
    (ha0 : ∀ v ∈ L.V0sub, L.asV (a : L.EndV) v = v)
    (ha : ∀ i : ℤ, 1 ≤ |i| → |i| ≤ L.r → ∃ t : F, L.asV (a : L.EndV) (L.zV i) = t • L.zV i) :
    L.extU g * a = a * L.extU g := by
  have hsplit : ∀ (w : L.W) (z : L.Zs),
      L.asV (a : L.EndV) (w, z) = (w, (L.asV (a : L.EndV) (0, z)).2) := by
    intro w z
    have e : ((w, z) : L.V) = (w, 0) + (0, z) := by simp
    rw [e, map_add, ha0 _ (L.inl_mem_V0sub w)]
    exact Prod.ext (by simp [fst_asV_inr_of_torus ha0 ha z]) (by simp)
  refine Units.ext (LinearMap.ext fun v => ?_)
  obtain ⟨w, z⟩ := v
  change L.asV ((L.extU g : L.EndVˣ) : L.EndV) (L.asV (a : L.EndV) (w, z)) =
    L.asV (a : L.EndV) (L.asV ((L.extU g : L.EndVˣ) : L.EndV) (w, z))
  rw [hsplit w z, asV_extU, asV_extU]
  dsimp only
  rw [hsplit (L.asW (g : L.EndW) w) z]

end Basic

/-! ## Invariance and continuity of `κ_N` -/

section Invariance

variable (ϖ : F) (R0 : Set ↥L.V0sub) (cZ : ℤ → F) (N : ℕ)

/-- The set of the `g = u a g₀ k` (`u ∈ U(F)`, `a g₀` as in `κ_N`, `k ∈ K`) on which `κ_N = 1`. -/
def kappaSet : Set L.EndVˣ :=
  {g | ∃ u : L.EndVˣ, u ∈ L.Nset ∧ ∃ a ∈ L.AN ϖ N, ∃ g₀ ∈ L.G0N ϖ R0 N,
    ∃ k ∈ L.stabK (L.latR R0 cZ), g = u * a * g₀ * k}

open Classical in
theorem kappa_eq_ite (g : ↥L.SOV) :
    L.kappa ϖ R0 cZ N g = if (g : L.EndVˣ) ∈ L.kappaSet ϖ R0 cZ N then 1 else 0 := rfl

variable {ϖ R0 cZ N}

open Classical in
theorem kappa_congr {g g' : ↥L.SOV}
    (h : (g : L.EndVˣ) ∈ L.kappaSet ϖ R0 cZ N ↔ (g' : L.EndVˣ) ∈ L.kappaSet ϖ R0 cZ N) :
    L.kappa ϖ R0 cZ N g = L.kappa ϖ R0 cZ N g' := by
  rw [kappa_eq_ite, kappa_eq_ite]
  exact if_congr h rfl rfl

theorem mul_mem_kappaSet_right {g k : L.EndVˣ} (hg : g ∈ L.kappaSet ϖ R0 cZ N)
    (hk : k ∈ L.stabK (L.latR R0 cZ)) : g * k ∈ L.kappaSet ϖ R0 cZ N := by
  obtain ⟨u, hu, a, ha, g₀, hg₀, k', hk', rfl⟩ := hg
  exact ⟨u, hu, a, ha, g₀, hg₀, k' * k, mul_mem_stabK hk' hk, by simp only [mul_assoc]⟩

/-- **`κ_N` is left `H(F)`-invariant** (one inclusion):
`h u a g₀ k = (h u h⁻¹) a (h g₀) k`, since `h` normalizes `U`, commutes with `A` and fixes `v₀`
and `Z`. -/
theorem extU_mul_mem_kappaSet {h : L.EndWˣ} (hh : h ∈ L.SOW) {g : L.EndVˣ}
    (hg : g ∈ L.kappaSet ϖ R0 cZ N) : L.extU h * g ∈ L.kappaSet ϖ R0 cZ N := by
  obtain ⟨u, hu, a, ha, g₀, hg₀, k, hk, rfl⟩ := hg
  set e := L.extU h with he
  have heSO : e ∈ L.SOV := L.extU_mem_SOu hh
  have hez : ∀ z : L.Zs, L.asV ((e⁻¹ : L.EndVˣ) : L.EndV) (0, z) = (0, z) := fun z => by
    rw [he, ← map_inv, asV_extU]; simp
  have hcomm : e * a * e⁻¹ = a := by
    rw [he, commute_extU_torus h ha.2.1 fun i hi1 hi2 => (ha.2.2 i hi1 hi2).imp fun t ht => ht.1,
      mul_inv_cancel_right]
  refine ⟨e * u * e⁻¹, L.extU_conj_mem_Nset hh hu, a, ha, e * g₀,
    ⟨L.SOV.mul_mem heSO hg₀.1, fun v hv => ?_, ?_⟩, k, hk, ?_⟩
  · rw [asV_mul, hg₀.2.1 v hv, he, asV_extU]
    exact Prod.ext (by simp [fst_eq_zero_of_mem_Zsub hv]) rfl
  · obtain ⟨y, hy, hy'⟩ := hg₀.2.2
    refine ⟨y, hy, ?_⟩
    rw [mul_inv_rev, asV_mul, show L.zV 0 = (0, L.z 0) from rfl, hez]
    exact hy'
  · calc e * (u * a * g₀ * k) = (e * u * e⁻¹) * (e * a * e⁻¹) * (e * g₀) * k := by group
      _ = (e * u * e⁻¹) * a * (e * g₀) * k := by rw [hcomm]

/-- **`κ_N` is left `U(F)`-invariant** (one inclusion). -/
theorem mul_mem_kappaSet_of_mem_Nset {n : L.EndVˣ} (hn : n ∈ L.Nset) {g : L.EndVˣ}
    (hg : g ∈ L.kappaSet ϖ R0 cZ N) : n * g ∈ L.kappaSet ϖ R0 cZ N := by
  obtain ⟨u, hu, a, ha, g₀, hg₀, k, hk, rfl⟩ := hg
  exact ⟨n * u, L.NsetSub.mul_mem hn hu, a, ha, g₀, hg₀, k, hk, by simp only [mul_assoc]⟩

/-- **`κ_N` is left `U(F)H(F)`-invariant**: `U H` is generated by `H` and `U`. -/
theorem mem_kappaSet_iff_mul_left {x : L.EndVˣ} (hx : x ∈ L.UHV) (g : L.EndVˣ) :
    g ∈ L.kappaSet ϖ R0 cZ N ↔ x * g ∈ L.kappaSet ϖ R0 cZ N := by
  induction hx using Subgroup.closure_induction generalizing g with
  | mem x hx =>
    rcases hx with ⟨h, hh, rfl⟩ | hn
    · refine ⟨extU_mul_mem_kappaSet hh, fun h' => ?_⟩
      have := extU_mul_mem_kappaSet (L.SOW.inv_mem hh) h'
      rwa [map_inv, inv_mul_cancel_left] at this
    · refine ⟨mul_mem_kappaSet_of_mem_Nset hn, fun h' => ?_⟩
      have := mul_mem_kappaSet_of_mem_Nset (L.NsetSub.inv_mem hn) h'
      convert this using 1
      exact (inv_mul_cancel_left _ _).symm
  | one => rw [one_mul]
  | mul x y _ _ hx hy => rw [hy, hx, mul_assoc]
  | inv x _ hx => rw [hx (x⁻¹ * g), mul_inv_cancel_left]

/-- **`κ_N` is right `K`-invariant.** -/
theorem kappa_mul_right (g k : ↥L.SOV) (hk : (k : L.EndVˣ) ∈ L.stabK (L.latR R0 cZ)) :
    L.kappa ϖ R0 cZ N (g * k) = L.kappa ϖ R0 cZ N g := by
  refine kappa_congr ⟨fun h => ?_, fun h => mul_mem_kappaSet_right h hk⟩
  have := mul_mem_kappaSet_right h (inv_mem_stabK hk)
  rwa [Subgroup.coe_mul, mul_inv_cancel_right] at this

/-- **`κ_N` is left `U(F)H(F)`-invariant.** -/
theorem kappa_mul_left (x g : ↥L.SOV) (hx : x ∈ L.UHbar) :
    L.kappa ϖ R0 cZ N (x * g) = L.kappa ϖ R0 cZ N g := by
  have hx' : (x : L.EndVˣ) ∈ L.UHV := Subgroup.mem_subgroupOf.1 hx
  exact kappa_congr (by rw [Subgroup.coe_mul, ← mem_kappaSet_iff_mul_left hx'])

/-- **`κ_N` is locally constant**, hence continuous, when `K` is open in `G(F)`. -/
theorem continuous_kappa
    (hK : IsOpen {k : ↥L.SOV | (k : L.EndVˣ) ∈ L.stabK (L.latR R0 cZ)}) :
    Continuous (L.kappa ϖ R0 cZ N) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have h1 : g⁻¹ * g ∈ {k : ↥L.SOV | (k : L.EndVˣ) ∈ L.stabK (L.latR R0 cZ)} := by
    rw [inv_mul_cancel]; exact one_mem_stabK _
  have hc : Continuous fun x : ↥L.SOV => g⁻¹ * x := continuous_const.mul continuous_id
  have hmem : (fun x : ↥L.SOV => g⁻¹ * x) ⁻¹'
      {k : ↥L.SOV | (k : L.EndVˣ) ∈ L.stabK (L.latR R0 cZ)} ∈ 𝓝 g := (hK.preimage hc).mem_nhds h1
  refine (continuousAt_const (y := L.kappa ϖ R0 cZ N g)).congr ?_
  filter_upwards [hmem] with x hx
  rw [show x = g * (g⁻¹ * x) by group, kappa_mul_right g _ hx]

/-- **`q ↦ κ_N(g_q)` is measurable on `U(F)H(F)\G(F)`** when `K` is open: `κ_N` is continuous
and left `U(F)H(F)`-invariant, so it descends to a continuous function on the quotient. -/
theorem measurable_kappa_out
    (hK : IsOpen {k : ↥L.SOV | (k : L.EndVˣ) ∈ L.stabK (L.latR R0 cZ)}) :
    Measurable fun q => L.kappa ϖ R0 cZ N (CosetSpace.out L.UHbar.subtype q) := by
  refine (CosetSpace.continuous_of_comp_mk _ ?_).measurable
  have : (fun q => L.kappa ϖ R0 cZ N (CosetSpace.out L.UHbar.subtype q)) ∘
      CosetSpace.mk L.UHbar.subtype = L.kappa ϖ R0 cZ N := by
    funext g
    obtain ⟨s, hs⟩ := CosetSpace.exists_out_mk L.UHbar.subtype g
    simp only [Function.comp]
    conv_rhs => rw [hs]
    exact (kappa_mul_left _ _ s.2).symm
  rw [this]
  exact continuous_kappa hK

end Invariance

/-! ## `K` is open -/

section Open

/-- **The stabilizer in `G(F)` of a coordinate lattice `Λ_e` is open** (matrix entries are
continuous and closed balls are open in an ultrametric field). -/
theorem isOpen_stabK_of_basis {ι : Type*} [Finite ι] (e : Basis ι F L.V) {R : Set L.V}
    (hR : R = {x | ∀ i, ‖e.repr x i‖ ≤ 1}) :
    IsOpen {k : ↥L.SOV | (k : L.EndVˣ) ∈ L.stabK R} := by
  classical
  have hmaps : ∀ u : L.EndVˣ, Set.MapsTo (fun v => L.asV (u : L.EndV) v) R R ↔
      ∀ i j, ‖e.repr (L.asV (u : L.EndV) (e j)) i‖ ≤ 1 := by
    intro u
    subst hR
    exact mapsLattice_iff e (L.asV (u : L.EndV))
  have key : ∀ k : ↥L.SOV, (k : L.EndVˣ) ∈ L.stabK R ↔
      (∀ i j, ‖e.repr (L.asV ((k : L.EndVˣ) : L.EndV) (e j)) i‖ ≤ 1) ∧
        ∀ i j, ‖e.repr (L.asV (((k : L.EndVˣ)⁻¹ : L.EndVˣ) : L.EndV) (e j)) i‖ ≤ 1 := by
    intro k
    rw [← hmaps, ← hmaps]
    constructor
    · intro hk
      refine ⟨fun x hx => hk.2 ▸ Set.mem_image_of_mem _ hx,
        fun x hx => (inv_mem_stabK hk).2 ▸ Set.mem_image_of_mem _ hx⟩
    · rintro ⟨h1, h2⟩
      refine ⟨k.2, Set.Subset.antisymm h1.image_subset fun x hx => ?_⟩
      exact ⟨_, h2 hx, asV_asV_inv _ x⟩
  have hcont : ∀ (f : ↥L.SOV → L.EndVˣ), Continuous f → ∀ i j,
      Continuous fun k => e.repr (L.asV ((f k : L.EndVˣ) : L.EndV) (e j)) i := by
    intro f hf i j
    exact (LinearMap.continuous_of_finiteDimensional (e.coord i)).comp
      (((IsModuleTopology.continuous_of_linearMap
        (LinearMap.applyₗ (e j) : Module.End F L.V →ₗ[F] L.V)).comp Units.continuous_val).comp hf)
  have hball : IsOpen (Metric.closedBall (0 : F) 1) :=
    (IsUltrametricDist.isClopen_closedBall (0 : F) one_ne_zero).isOpen
  have hset : {k : ↥L.SOV | (k : L.EndVˣ) ∈ L.stabK R} = ⋂ i, ⋂ j,
      ((fun k : ↥L.SOV => e.repr (L.asV ((k : L.EndVˣ) : L.EndV) (e j)) i) ⁻¹'
          Metric.closedBall 0 1 ∩
        (fun k : ↥L.SOV => e.repr (L.asV (((k : L.EndVˣ)⁻¹ : L.EndVˣ) : L.EndV) (e j)) i) ⁻¹'
          Metric.closedBall 0 1) := by
    ext k
    rw [Set.mem_ofPred_eq, key]
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, forall_and]
  rw [hset]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (hball.preimage (hcont _ continuous_subtypeVal i j)).inter
      (hball.preimage (hcont _ (continuous_inv.comp continuous_subtypeVal) i j))

omit [PAdicField F] in
/-- For a basis `b` with all weights `0`, every subspace lies in the weight-`0` space. -/
theorem wtSpan_zero_eq_top {U : Type*} [AddCommGroup U] [Module F U] {ι : Type*}
    (b : Basis ι F U) : wtSpan b (fun _ => (0 : ℤ)) 0 = ⊤ := by
  simp [wtSpan, b.span_eq]

/-- **A special lattice is a coordinate lattice** `Λ_e` (W1 §7.1, "C'est un `𝒪_F`-réseau"):
`IsSpecialLattice.exists_specialLattice` and `SpecialLattice.exists_basis_R_eq`. -/
theorem IsSpecialLattice.exists_basis {U : Type*} [AddCommGroup U] [Module F U]
    [Module.Finite F U] {Q : QuadraticForm F U} {ϖ : F} (hϖ : ϖ ≠ 0) {R : Set U}
    (h : IsSpecialLattice Q ϖ R) :
    ∃ (k : ℕ) (e : Basis (Fin k) F U), R = {x | ∀ i, ‖e.repr x i‖ ≤ 1} := by
  obtain ⟨S, rfl⟩ := GSpinGGP.IsSpecialLattice.exists_specialLattice hϖ h
  let b := Module.finBasis F U
  have hA : S.IsAdapted b (fun _ => (0 : ℤ)) := by
    refine ⟨fun i => ⟨0, ?_⟩, fun i => ⟨0, ?_⟩, ?_⟩ <;> rw [wtSpan_zero_eq_top]
    · trivial
    · trivial
    · exact le_top
  obtain ⟨k, e, -, he⟩ := S.exists_basis_R_eq hA
  exact ⟨k, e, he⟩

theorem IsUniformizer.ne_zero {ϖ : F} (hϖ : IsUniformizer ϖ) : ϖ ≠ 0 := by
  rintro rfl
  have h := hϖ.1
  rw [absF_zero] at h
  exact lt_irrefl _ h

/-- **`K` is open in `G(F)`** for the data of W1 §7.2. -/
theorem isOpen_stabKbar {ψ : NontrivialAddChar F} (I : L.W1Input ψ) :
    IsOpen {k : ↥L.SOV | (k : L.EndVˣ) ∈ L.stabK (L.latR I.R0 I.cZ)} := by
  obtain ⟨_, e, he⟩ := IsSpecialLattice.exists_basis I.hϖ.ne_zero I.hR
  exact isOpen_stabK_of_basis e he

end Open

/-! ## `κ_N(g) = 1` for `N` large, given `g = u a g₀ k` -/

section Eventually

omit [PAdicField F] in
/-- `ϖ^N v ∈ Λ_e` for `N` large. -/
theorem eventually_smul_mem_of_basis {U : Type*} [AddCommGroup U] [Module F U] {ι : Type*}
    [Finite ι] (e : Basis ι F U) {ϖ : F} (hϖ : ‖ϖ‖ < 1) (v : U) :
    ∀ᶠ N : ℕ in atTop, ϖ ^ N • v ∈ {x | ∀ i, ‖e.repr x i‖ ≤ 1} := by
  refine Filter.eventually_all.2 fun i => ?_
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ϖ) hϖ).mul_const ‖e.repr v i‖
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with N hN
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact hN.le

/-- **`G₀(F)` fixes the orthogonal of `Z`**: for `g ∈ SO(V)` acting trivially on `Z`,
`g⁻¹ v₀ ∈ V₀` (`g⁻¹ v₀ ⊥ z_j` for all `j ≠ 0`, and `V = V₀ ⊕ Z`). -/
theorem asV_inv_zV_zero_mem_V0sub {g : L.EndVˣ} (hg : g ∈ L.SOV)
    (hZ : ∀ v ∈ L.Zsub, L.asV (g : L.EndV) v = v) :
    L.asV ((g⁻¹ : L.EndVˣ) : L.EndV) (L.zV 0) ∈ L.V0sub := by
  classical
  set y := L.asV ((g⁻¹ : L.EndVˣ) : L.EndV) (L.zV 0) with hy
  have hzZ : ∀ j : ℤ, 1 ≤ |j| → |j| ≤ L.r → L.zV j ∈ L.Zsub := fun j h1 h2 =>
    Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, ⟨h1, h2⟩, rfl⟩⟩
  have hperp : ∀ j : ℤ, 1 ≤ |j| → |j| ≤ L.r → bform L.QZ (L.z j) y.2 = 0 := by
    intro j h1 h2
    have hgj : L.asV ((g⁻¹ : L.EndVˣ) : L.EndV) (L.zV j) = L.zV j := by
      conv_lhs => rw [← hZ _ (hzZ j h1 h2)]
      exact asV_inv_asV g _
    have := bform_asV_of_mem_SOV (L.SOV.inv_mem hg) (L.zV j) (L.zV 0)
    rw [hgj, ← hy, L.bform_zV, L.gram j 0 h2 (by simp),
      ite_eq_right (show j + 0 ≠ 0 by have := abs_pos.1 (by omega : 0 < |j|); omega),
      bform_prod] at this
    simpa [zV] using this
  obtain ⟨s1, hs1, s2, hs2, hs⟩ := Submodule.mem_sup.1 (L.mem_span_z y.2)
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
    have h1 : bform L.QZ (L.z (-j)) s2 = bform L.QZ (L.z (-j)) y.2 -
        c * bform L.QZ (L.z (-j)) (L.z 0) := by
      rw [← hs, map_add, map_smul, smul_eq_mul]; ring
    rw [h1, hperp (-j) (by rw [abs_neg]; exact hj'.1) (by rw [abs_neg]; exact hj'.2),
      L.gram (-j) 0 (by rw [abs_neg]; exact hj'.2)
      (by simp), ite_eq_right (show -j + 0 ≠ 0 by have := abs_pos.1 (by omega : 0 < |j|); omega),
      mul_zero, sub_zero, zero_smul]
  have : y = (y.1, s1) := Prod.ext rfl (by rw [← hs, hs2', add_zero])
  rw [this]
  exact Submodule.mem_prod.2 ⟨Submodule.mem_top, hs1⟩

/-- `g₀ ∈ G₀(F)` satisfies `val_{R₀}(g₀⁻¹ v₀) ≥ −N` for `N` large. -/
theorem eventually_mem_G0N {ϖ : F} (hϖ : IsUniformizer ϖ) {R0 : Set ↥L.V0sub}
    (hR0 : IsSpecialLattice (L.QV.comp L.V0sub.subtype) ϖ R0) {g : L.EndVˣ} (hg : g ∈ L.SOV)
    (hZ : ∀ v ∈ L.Zsub, L.asV (g : L.EndV) v = v) :
    ∀ᶠ N : ℕ in atTop, g ∈ L.G0N ϖ R0 N := by
  obtain ⟨_, e, he⟩ := IsSpecialLattice.exists_basis hϖ.ne_zero hR0
  set y : ↥L.V0sub := ⟨_, asV_inv_zV_zero_mem_V0sub hg hZ⟩
  filter_upwards [eventually_smul_mem_of_basis e (IsUniformizer.norm hϖ).2.1 y] with N hN
  refine ⟨hg, hZ, ϖ ^ N • y, he ▸ hN, ?_⟩
  rw [Submodule.coe_smul, smul_smul, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero N hϖ.ne_zero), one_smul]

/-- `a ∈ A(F)` satisfies `|val_F(a_i)| ≤ N` for `N` large. -/
theorem eventually_mem_AN {ϖ : F} (hϖ : IsUniformizer ϖ) {a : L.EndVˣ} (haSO : a ∈ L.SOV)
    (ha0 : ∀ v ∈ L.V0sub, L.asV (a : L.EndV) v = v)
    (ha : ∀ i : ℤ, 1 ≤ |i| → |i| ≤ L.r → ∃ t : F, L.asV (a : L.EndV) (L.zV i) = t • L.zV i) :
    ∀ᶠ N : ℕ in atTop, a ∈ L.AN ϖ N := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hϖ.1.le hϖ.2.1
  have key : ∀ i ∈ Finset.Icc (-(L.r : ℤ)) L.r, ∀ᶠ N : ℕ in atTop, 1 ≤ |i| →
      ∃ t : F, L.asV (a : L.EndV) (L.zV i) = t • L.zV i ∧
        (0 < i → absF ϖ ^ N ≤ absF t ∧ absF t ≤ absF ϖ ^ (-(N : ℤ))) := by
    intro i hi
    have hir : |i| ≤ L.r := abs_le.2 (Finset.mem_Icc.1 hi)
    by_cases h1 : 1 ≤ |i|
    · obtain ⟨t, ht⟩ := ha i h1 hir
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ht
        have := congrArg (L.asV ((a⁻¹ : L.EndVˣ) : L.EndV)) ht
        rw [asV_inv_asV, map_zero] at this
        exact zV_ne_zero h1 hir this
      have hpos := absF_pos ht0
      have hm : 0 < min (absF t) (absF t)⁻¹ := lt_min hpos (inv_pos.2 hpos)
      filter_upwards [hlim.eventually (gt_mem_nhds hm)] with N hN
      refine fun _ => ⟨t, ht, fun _ => ⟨(hN.trans_le (min_le_left _ _)).le, ?_⟩⟩
      have hp : 0 < absF ϖ ^ N := pow_pos hϖ.1 N
      rw [zpow_neg, zpow_natCast]
      exact (le_inv_comm₀ hpos hp).2 (hN.trans_le (min_le_right _ _)).le
    · exact Filter.Eventually.of_forall fun _ h => absurd h h1
  filter_upwards [(Filter.eventually_all_finset _).2 key] with N hN
  refine ⟨haSO, ha0, fun i h1 h2 => hN i (Finset.mem_Icc.2 (abs_le.1 h2)) h1⟩

/-- **`κ_N(g) = 1` for `N` large**, for `g = u a g₀ k` with `u ∈ U(F)`, `a ∈ A(F)`,
`g₀ ∈ G₀(F)`, `k ∈ K` and no bounds on `a`, `g₀`. -/
theorem eventually_kappa_eq_one_of_decomp {ψ : NontrivialAddChar F} (I : L.W1Input ψ)
    (g : ↥L.SOV) {u a g₀ k : L.EndVˣ} (hu : u ∈ L.Nset) (haSO : a ∈ L.SOV)
    (ha0 : ∀ v ∈ L.V0sub, L.asV (a : L.EndV) v = v)
    (ha : ∀ i : ℤ, 1 ≤ |i| → |i| ≤ L.r → ∃ t : F, L.asV (a : L.EndV) (L.zV i) = t • L.zV i)
    (hg₀ : g₀ ∈ L.SOV) (hg₀Z : ∀ v ∈ L.Zsub, L.asV (g₀ : L.EndV) v = v)
    (hk : k ∈ L.stabK (L.latR I.R0 I.cZ)) (hg : (g : L.EndVˣ) = u * a * g₀ * k) :
    ∀ᶠ N : ℕ in atTop, L.kappa I.ϖ I.R0 I.cZ N g = 1 := by
  classical
  filter_upwards [eventually_mem_AN I.hϖ haSO ha0 ha, eventually_mem_G0N I.hϖ I.hR0 hg₀ hg₀Z]
    with N hA hG
  rw [kappa_eq_ite, ite_eq_left ⟨u, hu, a, hA, g₀, hG, k, hk, hg⟩]

/-- **`kappa_spec` from the decomposition `G(F) = U(F) A(F) G₀(F) K`**: the Iwasawa decomposition
for `P = M U`, `M = A G₀`, and `K` (W1 §7.2, Compositio p. 1212: "Le groupe `K` est en bonne position
relativement à `M`", with Tits, Corvallis, 3.3.2).  Measurability holds unconditionally (`K` is
open), and the decomposition gives `κ_N(g) = 1` for `N` large. -/
theorem kappa_spec_of_decomp {ψ : NontrivialAddChar F} (I : L.W1Input ψ)
    (hdec : ∀ g : ↥L.SOV, ∃ u : L.EndVˣ, u ∈ L.Nset ∧ ∃ a : L.EndVˣ, a ∈ L.SOV ∧
      (∀ v ∈ L.V0sub, L.asV (a : L.EndV) v = v) ∧
      (∀ i : ℤ, 1 ≤ |i| → |i| ≤ L.r → ∃ t : F, L.asV (a : L.EndV) (L.zV i) = t • L.zV i) ∧
      ∃ g₀ : L.EndVˣ, g₀ ∈ L.SOV ∧ (∀ v ∈ L.Zsub, L.asV (g₀ : L.EndV) v = v) ∧
      ∃ k ∈ L.stabK (L.latR I.R0 I.cZ), (g : L.EndVˣ) = u * a * g₀ * k) :
    (∀ N, Measurable fun q => L.kappa I.ϖ I.R0 I.cZ N (CosetSpace.out L.UHbar.subtype q)) ∧
      ∀ q, ∀ᶠ N in atTop, L.kappa I.ϖ I.R0 I.cZ N (CosetSpace.out L.UHbar.subtype q) = 1 := by
  refine ⟨fun N => measurable_kappa_out (isOpen_stabKbar I), fun q => ?_⟩
  obtain ⟨u, hu, a, haSO, ha0, ha, g₀, hg₀, hg₀Z, k, hk, hg⟩ :=
    hdec (CosetSpace.out L.UHbar.subtype q)
  exact eventually_kappa_eq_one_of_decomp I _ hu haSO ha0 ha hg₀ hg₀Z hk hg

end Eventually

end LuoDatum

end GSpinGGP
