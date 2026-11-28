/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Contraction
import GSpinGGP.Foundations.WtFilLie

/-!
# Contraction and the weight filtration

* `mem_iff_of_tendsto_of_isClopen`: an open, closed set invariant under maps `φ k` contains `x` iff
  it contains `y` when `φ k x` and `φ k y` have the same limit.
* `exists_tendsto_gConj_pow_bMonSpan_zero`: conjugation by the powers of the lift of a contracting
  cocharacter converges on the span of the monomials of weight `≥ 0` (the counterpart
  of `tendsto_gConj_pow_bMonSpan` for weight `≥ 1`).
* `mem_flagStab_of_mem_wtFil`, `mem_flagUnip_of_sub_one_mem_wtFil`: membership in `P_F` and `N_F`
  read off from weights in `C(V)`.
-/

noncomputable section

open CliffordAlgebra Module Filter Topology

namespace GSpinGGP

/-- If `S` is open and closed, invariant under maps `φ k` (`φ k x ∈ S ↔ x ∈ S`), and
`φ k x`, `φ k y` tend to the same limit, then `x ∈ S ↔ y ∈ S`. -/
theorem mem_iff_of_tendsto_of_isClopen {X : Type*} [TopologicalSpace X] {S : Set X}
    (ho : IsOpen S) (hc : IsClosed S) {φ : ℕ → X → X} (hφ : ∀ k x, φ k x ∈ S ↔ x ∈ S)
    {x y L : X} (hx : Tendsto (fun k => φ k x) atTop (𝓝 L))
    (hy : Tendsto (fun k => φ k y) atTop (𝓝 L)) : x ∈ S ↔ y ∈ S := by
  have key : ∀ {x y : X}, Tendsto (fun k => φ k x) atTop (𝓝 L) →
      Tendsto (fun k => φ k y) atTop (𝓝 L) → x ∈ S → y ∈ S := by
    intro x y hx hy hxS
    have hL : L ∈ S := hc.mem_of_tendsto hx (Eventually.of_forall fun k => (hφ k x).2 hxS)
    obtain ⟨k, hk⟩ := (hy.eventually (ho.mem_nhds hL)).exists
    exact (hφ k y).1 hk
  exact ⟨key hx hy, key hy hx⟩

section Normed

variable {K : Type*} [NontriviallyNormedField K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
variable {n : Type*} {b : Basis n K V} {wt : n → ℤ}

/-- If `T` acts on `bᵢ` by `τ^{wtᵢ}` with `|τ| < 1`, then `T^k x T^{-k}` converges for every `x`
in the span of the monomials of weight `≥ 0` (to its weight-`0` part). -/
theorem exists_tendsto_gConj_pow_bMonSpan_zero {τ : K} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1)
    {T : GSpin Q} (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i) {x : CliffordAlgebra Q}
    (hx : x ∈ bMonSpan b wt 0) : ∃ L, Tendsto (fun k : ℕ => gConj (T ^ k) x) atTop (𝓝 L) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    have hk : ∀ k : ℕ, gConj (T ^ k) (bMon (Q := Q) b l) =
        (τ ^ (l.map wt).sum) ^ k • bMon b l := by
      intro k
      rw [gConj_bMon b (specP_pow_basis b hT k)]
      congr 1
      rw [← list_prod_zpow hτ0 wt l, list_prod_map_pow]
    simp only [hk]
    rcases hl.eq_or_lt with h0 | hpos
    · exact ⟨bMon b l, by simp [← h0]⟩
    · refine ⟨0, ?_⟩
      have hs : (l.map wt).sum = (((l.map wt).sum).toNat : ℤ) := by omega
      have hlt : ‖τ ^ (l.map wt).sum‖ < 1 := by
        rw [hs, zpow_natCast, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hτ (by omega)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).smul_const (bMon (Q := Q) b l)
  | zero => exact ⟨0, by simp [gConj_zero]⟩
  | add x y _ _ hx hy =>
    have := IsModuleTopology.toContinuousAdd K (CliffordAlgebra Q)
    obtain ⟨L, hL⟩ := hx
    obtain ⟨L', hL'⟩ := hy
    exact ⟨L + L', by simpa [gConj_add] using hL.add hL'⟩
  | smul r x _ hx =>
    obtain ⟨L, hL⟩ := hx
    exact ⟨r • L, by simpa [gConj_smul] using hL.const_smul r⟩

end Normed

section GSpinWt

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- An element `g ∈ GSpin(V)` with `g, g⁻¹` of weight `≥ 0` lies in the parabolic `P_F`. -/
theorem mem_flagStab_of_mem_wtFil {Fl : IsotropicFlag Q} {g : GSpin Q}
    (h1 : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ wtFil Q (flagWt Fl) 0)
    (h2 : (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      wtFil Q (flagWt Fl) 0) :
    g ∈ flagStab Fl := by
  refine mem_flagStab_iff.2 fun i v hv => ?_
  rw [Fl.sub_eq_flagWt] at hv ⊢
  exact presFil_specP_of_mem_wtFil Fl.isWtFil h1 h2 _ v hv

/-- An element `u ∈ GSpin(V)` with `u − 1` of weight `≥ 1` and `u⁻¹` of weight `≥ 0` lies in the
unipotent radical `N_F` (`u − 1` is then nilpotent). -/
theorem mem_flagUnip_of_sub_one_mem_wtFil {Fl : IsotropicFlag Q} {u : GSpin Q}
    (h1 : ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - 1 ∈ wtFil Q (flagWt Fl) 1)
    (h2 : (((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      wtFil Q (flagWt Fl) 0) :
    u ∈ flagUnip Fl := by
  set a := ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set b := (((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  have hba : b * a = 1 := Units.inv_mul _
  have ha0 : a ∈ wtFil Q (flagWt Fl) 0 := by
    simpa using add_mem (wtFil_anti (show (0 : ℤ) ≤ 1 by norm_num) h1)
      (algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : K) le_rfl)
  have hb1 : b - 1 ∈ wtFil Q (flagWt Fl) 1 := by
    have e : b - 1 = -(b * (a - 1)) := by rw [mul_sub, hba, mul_one]; abel
    rw [e]
    exact neg_mem (by simpa using mul_mem_wtFil h2 h1)
  have hA := raisesFil_specP_sub_of_mem_wtFil Fl.isWtFil h1 h2
  have hB := raisesFil_specP_sub_of_mem_wtFil (g := u⁻¹) Fl.isWtFil
    (by simpa using hb1) (by simpa using ha0)
  obtain ⟨h0, h1', h2'⟩ := mem_flagUnipSO_of_raisesFil hA hB
  exact ⟨h0, h1', h2', isNilpotent_of_mem_wtFil_one Fl.isWtFil h1⟩

end GSpinWt

end GSpinGGP
