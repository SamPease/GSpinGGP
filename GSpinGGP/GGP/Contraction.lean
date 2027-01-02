/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Cocharacter
import TauCeti.Algebra.Group.Action.SemiconjBy
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Contraction of a flag stabilizer by a cocharacter

Let `F` be an isotropic flag of a nondegenerate quadratic space `V` over a nontrivially normed
field `K`, with parabolic subgroup `P_F` and unipotent radical `N_F` in `GSpin(V)`
(Thesis §5.1.2, §5.2).  With a splitting `bᵢ`, `wtᵢ` of the weight filtration of the flag, the
lift `T` of the cocharacter `λ(τ) : bᵢ ↦ τ^{wtᵢ} bᵢ` (`0 < |τ| < 1`) and the Levi decomposition
`p = m y` of `GGP/Cocharacter.lean`:

1. conjugation by `T^k` multiplies a monomial `ι(b_{i₁})⋯ι(b_{iₘ})` by `τ^{k(wt_{i₁}+⋯+wt_{iₘ})}`,
   so it contracts every element of positive weight to `0` (`tendsto_gConj_pow_bMonSpan`);
2. an element `y ∈ K^× · N_F` is a scalar `c` plus positive weight
   (`exists_sub_algebraMap_mem_wtFil_of_raisesFil`, in `Foundations/GSpin.lean`), with `c = 1` on
   `N_F` (`sub_one_mem_wtFil_of_mem_flagUnip`: this uses that `u − 1` is nilpotent, a condition in
   the definition of `N_F` in `GSpin(V)`), so `T^k y T^{-k} → c`
   (`tendsto_gConj_pow_of_sub_mem_wtFil`);
3. consequently (`exists_tendsto_conj_flagStab`): up to central scalars, `T^k (p u) T^{-k}`
   converges in `GSpin(V)` for every `p ∈ P_F`, to a limit independent of `u ∈ N_F`
   (Borel–Tits: `P = M N`, and the split centre of `M` contracts `N`);
4. the central scalars are roots of unity: `T m = s m T` forces `s ^ dim C(V) = 1`
   (`pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul`, by the norm of `C(V)`), so conjugation by the
   powers of `T ^ dim C(V)` contracts `P_F` with no central correction
   (`IsFlagSplitting.exists_tendsto_conj_pow`, `exists_tendsto_conj_pow_flagStab`); for a GGP
   triple, their product contracts `P_{F_W} × P_{F_V}` (`GGPData.exists_tendsto_conj_whittB`).
-/

noncomputable section

open CliffordAlgebra Module Filter Topology

namespace GSpinGGP

/-! ## 1. Conjugation and monomials -/

section Conj

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- Conjugation `x ↦ g x g⁻¹` by `g ∈ GSpin(V)` on `C(V)`. -/
def gConj (g : GSpin Q) (x : CliffordAlgebra Q) : CliffordAlgebra Q :=
  ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
    (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)

theorem gConj_mul (g : GSpin Q) (x y : CliffordAlgebra Q) :
    gConj g (x * y) = gConj g x * gConj g y := by
  simp only [gConj, mul_assoc, Units.inv_mul_cancel_left]

theorem gConj_one (g : GSpin Q) : gConj g 1 = 1 := by
  simp [gConj]

theorem gConj_add (g : GSpin Q) (x y : CliffordAlgebra Q) :
    gConj g (x + y) = gConj g x + gConj g y := by
  simp only [gConj, mul_add, add_mul]

theorem gConj_sub (g : GSpin Q) (x y : CliffordAlgebra Q) :
    gConj g (x - y) = gConj g x - gConj g y := by
  simp only [gConj, mul_sub, sub_mul]

theorem gConj_zero (g : GSpin Q) : gConj g 0 = 0 := by
  simp [gConj]

theorem gConj_smul (g : GSpin Q) (r : K) (x : CliffordAlgebra Q) :
    gConj g (r • x) = r • gConj g x := by
  simp only [gConj, mul_smul_comm, smul_mul_assoc]

theorem gConj_algebraMap (g : GSpin Q) (r : K) :
    gConj g (algebraMap K _ r) = algebraMap K _ r := by
  rw [Algebra.algebraMap_eq_smul_one, gConj_smul, gConj_one]

theorem gConj_gmul (g h : GSpin Q) (x : CliffordAlgebra Q) :
    gConj (g * h) x = gConj g (gConj h x) := by
  simp only [gConj, Subgroup.coe_mul, mul_inv_rev, Units.val_mul, mul_assoc]

theorem gConj_ι (g : GSpin Q) (v : V) : gConj g (ι Q v) = ι Q (specP Q g v) :=
  (ι_specP g v).symm

/-- **`Ad(g)` preserves the weight filtration of `C(V)`** attached to an isotropic flag, for `g` in
the stabilizer of the flag: `g ι(v) g⁻¹ = ι(P(g) v)`, and `P(g)` preserves the steps of the
filtration of `V`. -/
theorem gConj_mem_wtFil {Fl : IsotropicFlag Q} {g : GSpin Q} (hg : g ∈ flagStab Fl) {j : ℤ}
    {X : CliffordAlgebra Q} (hX : X ∈ wtFil Q (flagWt Fl) j) :
    gConj g X ∈ wtFil Q (flagWt Fl) j := by
  induction hX using Submodule.span_induction with
  | zero => rw [gConj_zero]; exact zero_mem _
  | add X Y _ _ hX hY => rw [gConj_add]; exact add_mem hX hY
  | smul r X _ hX => rw [gConj_smul]; exact Submodule.smul_mem _ r hX
  | mem X hX =>
    obtain ⟨l, hl, hj, rfl⟩ := hX
    have h : ∀ l : List (ℤ × V), (∀ p ∈ l, p.2 ∈ flagWt Fl p.1) →
        gConj g (l.map fun p => ι Q p.2).prod ∈
          wtFil Q (flagWt Fl) (l.map Prod.fst).sum := by
      intro l hl
      induction l with
      | nil => simpa [gConj_one] using algebraMap_mem_wtFil (Q := Q) (1 : K) le_rfl
      | cons p l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, gConj_mul, gConj_ι]
        exact ι_mul_mem_wtFil (flagStab_mapsTo_flagWt hg _ (hl p (by simp)))
          (ih fun q hq => hl q (by simp [hq]))
    exact wtFil_anti hj (h l hl)

variable {n : Type*} (b : Basis n K V)

/-- The monomial `ι(b_{i₁}) ⋯ ι(b_{iₘ})`. -/
def bMon (l : List n) : CliffordAlgebra Q := (l.map fun i => ι Q (b i)).prod

theorem gConj_bMon {g : GSpin Q} {c : n → K} (hg : ∀ i, specP Q g (b i) = c i • b i)
    (l : List n) : gConj g (bMon (Q := Q) b l) = (l.map c).prod • bMon b l := by
  induction l with
  | nil => simp [bMon, gConj_one]
  | cons i l ih =>
    simp only [bMon, List.map_cons, List.prod_cons] at ih ⊢
    rw [gConj_mul, gConj_ι, hg, map_smul, ih, smul_mul_smul_comm]

theorem specP_pow_basis {g : GSpin Q} {c : n → K} (hg : ∀ i, specP Q g (b i) = c i • b i)
    (k : ℕ) (i : n) : specP Q (g ^ k) (b i) = c i ^ k • b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, specP_mul_apply, hg, map_smul, ih, smul_smul, pow_succ, mul_comm (c i)]

theorem list_prod_map_pow {M : Type*} [CommMonoid M] (c : n → M) (k : ℕ) (l : List n) :
    (l.map fun i => c i ^ k).prod = (l.map c).prod ^ k := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow]

theorem list_prod_zpow {τ : K} (hτ : τ ≠ 0) (wt : n → ℤ) (l : List n) :
    (l.map fun i => τ ^ wt i).prod = τ ^ (l.map wt).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add₀ hτ]

/-- The span of the monomials `ι(b_{i₁}) ⋯ ι(b_{iₘ})` of total weight `≥ j`. -/
def bMonSpan (wt : n → ℤ) (j : ℤ) : Submodule K (CliffordAlgebra Q) :=
  Submodule.span K {y | ∃ l : List n, j ≤ (l.map wt).sum ∧ y = bMon (Q := Q) b l}

variable {b}

theorem bMonSpan_anti {wt : n → ℤ} {j j' : ℤ} (h : j ≤ j') :
    bMonSpan (Q := Q) b wt j' ≤ bMonSpan b wt j :=
  Submodule.span_mono fun _ ⟨l, hl, hy⟩ => ⟨l, h.trans hl, hy⟩

theorem ι_b_mul_mem_bMonSpan {wt : n → ℤ} (i : n) {j : ℤ} {y : CliffordAlgebra Q}
    (hy : y ∈ bMonSpan b wt j) : ι Q (b i) * y ∈ bMonSpan b wt (wt i + j) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    refine Submodule.subset_span ⟨i :: l, by simp; omega, ?_⟩
    simp [bMon]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem gConj_mem_bMonSpan {wt : n → ℤ} {g : GSpin Q} {c : n → K}
    (hg : ∀ i, specP Q g (b i) = c i • b i) {j : ℤ} {x : CliffordAlgebra Q}
    (hx : x ∈ bMonSpan b wt j) : gConj g x ∈ bMonSpan b wt j := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [gConj_bMon b hg]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  | zero => rw [gConj_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [gConj_add]; exact add_mem hx hy
  | smul r x _ hx => rw [gConj_smul]; exact Submodule.smul_mem _ r hx

variable [Fintype n]

/-- The weight filtration of `C(V)` is spanned by the monomials in a splitting basis. -/
theorem wtFil_le_bMonSpan {F : IsotropicFlag Q} {wt : n → ℤ} (hs : IsFlagSplitting F b wt)
    (j : ℤ) : wtFil Q (flagWt F) j ≤ bMonSpan b wt j := by
  rw [wtFil, Submodule.span_le]
  rintro _ ⟨l, hl, hj, rfl⟩
  induction l generalizing j with
  | nil =>
    refine Submodule.subset_span ⟨[], by simpa using hj, by simp [bMon]⟩
  | cons p l ih =>
    obtain ⟨w, v⟩ := p
    have hv : v ∈ flagWt F w := hl _ List.mem_cons_self
    have hrest := ih (j - w) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (by simp only [List.map_cons, List.sum_cons] at hj; omega)
    simp only [List.map_cons, List.prod_cons]
    rw [← b.sum_repr v, map_sum, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    by_cases hi : wt i < w
    · rw [hs.repr_eq_zero w v hv i hi, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ (bMonSpan_anti ?_ (ι_b_mul_mem_bMonSpan i hrest))
      omega

end Conj

section Normed

variable {K : Type*} [NontriviallyNormedField K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
variable {n : Type*} {b : Basis n K V} {wt : n → ℤ}

/-- **Contraction of positive weights**: if `T` acts on `bᵢ` by `τ^{wtᵢ}` with `|τ| < 1`, then
`T^k x T^{-k} → 0` for every `x` in the span of the monomials of weight `≥ 1`. -/
theorem tendsto_gConj_pow_bMonSpan {τ : K} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1) {T : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i) {x : CliffordAlgebra Q}
    (hx : x ∈ bMonSpan b wt 1) : Tendsto (fun k : ℕ => gConj (T ^ k) x) atTop (𝓝 0) := by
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
    have hs : (l.map wt).sum = (((l.map wt).sum).toNat : ℤ) := by omega
    have hlt : ‖τ ^ (l.map wt).sum‖ < 1 := by
      rw [hs, zpow_natCast, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hτ (by omega)
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).smul_const (bMon (Q := Q) b l)
  | zero => simpa [gConj_zero] using tendsto_const_nhds
  | add x y _ _ hx hy =>
    haveI := IsModuleTopology.toContinuousAdd K (CliffordAlgebra Q)
    simpa [gConj_add] using hx.add hy
  | smul r x _ hx => simpa [gConj_smul] using hx.const_smul r

end Normed

/-- A sequence of units whose values and inverses converge converges in `Mˣ`. -/
theorem _root_.Units.exists_tendsto_of_tendsto_val_of_tendsto_inv {M : Type*} [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] [T2Space M] {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Mˣ} {a b : M}
    (ha : Tendsto (fun k => (f k : M)) l (𝓝 a))
    (hb : Tendsto (fun k => (((f k)⁻¹ : Mˣ) : M)) l (𝓝 b)) :
    ∃ L : Mˣ, (L : M) = a ∧ Tendsto f l (𝓝 L) := by
  have h1 : a * b = 1 := tendsto_nhds_unique (ha.mul hb) (by simp)
  have h2 : b * a = 1 := tendsto_nhds_unique (hb.mul ha) (by simp)
  refine ⟨⟨a, b, h1, h2⟩, rfl, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  exact ha.prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp hb)

section Scalar

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
/-- `T m = s m T` gives `T^k m = s^k m T^k` (`TauCeti.zpow_mul_eq_smul_of_mul_eq_smul_left`). -/
theorem pow_mul_eq_scalarGSpin_mul {T m : GSpin Q} {s : Kˣ}
    (h : T * m = scalarGSpin Q s * (m * T)) (k : ℕ) :
    T ^ k * m = scalarGSpin Q (s ^ k) * (m * T ^ k) := by
  have h1 : (((T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
      ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      s • (((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
    rw [Units.smul_def]
    simpa using (congrArg (fun z : GSpin Q => ((z : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
      h).trans (coe_scalarGSpin_mul s (m * T))
  have hk := TauCeti.zpow_mul_eq_smul_of_mul_eq_smul_left h1 (k : ℤ)
  rw [zpow_natCast, zpow_natCast] at hk
  apply Subtype.ext; apply Units.ext
  rw [coe_scalarGSpin_mul, ← Units.smul_def]
  simpa using hk

/-- **The drift scalar is a root of unity**: `T m = s m T` in `GSpin(V)` forces
`s ^ dim C(V) = 1`, by applying the norm `N_{C(V)/K}` (`pow_finrank_eq_one_of_conj_eq_smul`). -/
theorem pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul {T m : GSpin Q} {s : Kˣ}
    (h : T * m = scalarGSpin Q s * (m * T)) : s ^ finrank K (CliffordAlgebra Q) = 1 := by
  refine Units.ext ((Units.val_pow_eq_pow_val s _).trans <|
    pow_finrank_eq_one_of_conj_eq_smul (u := (m : (CliffordAlgebra Q)ˣ))
      (g := (T : (CliffordAlgebra Q)ˣ)) ?_)
  have h1 : T * m * T⁻¹ = scalarGSpin Q s * m := by rw [h, mul_assoc, mul_inv_cancel_right]
  exact (congrArg (fun z : GSpin Q => ((z : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) h1).trans
    (coe_scalarGSpin_mul s m)

/-- **`T ^ dim C(V)` commutes with `m`** when `T m = s m T` for a scalar `s`. -/
theorem pow_finrank_mul_eq_of_mul_eq_scalarGSpin_mul {T m : GSpin Q} {s : Kˣ}
    (h : T * m = scalarGSpin Q s * (m * T)) :
    T ^ finrank K (CliffordAlgebra Q) * m = m * T ^ finrank K (CliffordAlgebra Q) := by
  rw [pow_mul_eq_scalarGSpin_mul h, pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul h, map_one,
    one_mul]

end Scalar

section Limit

variable {K : Type*} [NontriviallyNormedField K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
/-- If `x − c` has weight `≥ 1`, then `T^k x T^{-k} → c`. -/
theorem tendsto_gConj_pow_of_sub_mem_wtFil {F : IsotropicFlag Q} {n : Type*} [Fintype n]
    {b : Basis n K V} {wt : n → ℤ} (hs : IsFlagSplitting F b wt) {τ : K} (hτ0 : τ ≠ 0)
    (hτ : ‖τ‖ < 1) {T : GSpin Q} (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i)
    {x : CliffordAlgebra Q} {c : K} (hx : x - algebraMap K _ c ∈ wtFil Q (flagWt F) 1) :
    Tendsto (fun k : ℕ => gConj (T ^ k) x) atTop (𝓝 (algebraMap K _ c)) := by
  have := IsModuleTopology.toContinuousAdd K (CliffordAlgebra Q)
  have h := (tendsto_gConj_pow_bMonSpan hτ0 hτ hT (wtFil_le_bMonSpan hs 1 hx)).add_const
    (algebraMap K (CliffordAlgebra Q) c)
  simpa [gConj_sub, gConj_algebraMap] using h

section

variable {F : IsotropicFlag Q} {n : Type*} [Fintype n] {b : Basis n K V} {wt : n → ℤ}

/-- **Contraction of `P_F` by a given cocharacter lift**: for a splitting `(b, wt)` of the flag and
`T` acting by `bᵢ ↦ τ^{wtᵢ} bᵢ` (`0 < |τ| < 1`), every `p ∈ P_F` has a scalar `s` with
`s ^ dim C(V) = 1` and a limit `L` with `s^{-k} T^k (p u) T^{-k} → L` for all `u ∈ N_F`. -/
theorem IsFlagSplitting.exists_tendsto_conj (hQ : IsNondeg Q) (hs : IsFlagSplitting F b wt)
    {τ : K} (hτ : τ ≠ 0) (hτ1 : ‖τ‖ < 1) {T : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i) {p : GSpin Q} (hp : p ∈ flagStab F) :
    ∃ (s : Kˣ) (L : GSpin Q), s ^ finrank K (CliffordAlgebra Q) = 1 ∧ ∀ u ∈ flagUnip F,
      Tendsto (fun k : ℕ => scalarGSpin Q (s ^ k)⁻¹ * (T ^ k * (p * u) * (T ^ k)⁻¹)) atTop
        (𝓝 L) := by
  classical
  obtain ⟨m, y, rfl, hm, hy, hy'⟩ := hs.exists_levi_decomp hQ hp
  obtain ⟨s, hsm⟩ := exists_mul_eq_scalarGSpin_mul_of_isHomog hQ hT hm
  have hTk := pow_mul_eq_scalarGSpin_mul hsm
  -- the conjugates, rewritten through the Levi decomposition
  have hq : ∀ (u : GSpin Q) (k : ℕ),
      scalarGSpin Q (s ^ k)⁻¹ * (T ^ k * (m * y * u) * (T ^ k)⁻¹) =
        m * (T ^ k * (y * u) * (T ^ k)⁻¹) := by
    intro u k
    rw [show T ^ k * (m * y * u) = T ^ k * m * (y * u) by group, hTk, map_inv]
    group
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_wtFil_of_raisesFil hQ hy
  obtain ⟨c', hc'⟩ := exists_sub_algebraMap_mem_wtFil_of_raisesFil hQ hy'
  set C := CliffordAlgebra Q
  have : T2Space C := TauCeti.ModuleTopology.t2Space (Module.finBasis K C)
  -- weight `≥ 0` membership of the factors
  have h0 : ∀ {x : C} {a : K}, x - algebraMap K C a ∈ wtFil Q (flagWt F) 1 →
      x ∈ wtFil Q (flagWt F) 0 := fun {x a} h => by
    rw [← sub_add_cancel x (algebraMap K C a)]
    exact add_mem (wtFil_anti (by norm_num) h) (algebraMap_mem_wtFil a le_rfl)
  have hlim : ∀ u ∈ flagUnip F, ∃ L : Cˣ, (L : C) = (m : Cˣ) * algebraMap K C c ∧
      Tendsto (fun k : ℕ => ((scalarGSpin Q (s ^ k)⁻¹ * (T ^ k * (m * y * u) * (T ^ k)⁻¹) :
        GSpin Q) : Cˣ)) atTop (𝓝 L) := by
    intro u hu
    have hu1 := sub_one_mem_wtFil_of_mem_flagUnip hQ hu
    have hu1' := sub_one_mem_wtFil_of_mem_flagUnip hQ ((flagUnip F).inv_mem hu)
    -- `y u = c + (positive weight)`, `u⁻¹ y⁻¹ = c' + (positive weight)`
    have hyu : ((y : Cˣ) : C) * ((u : Cˣ) : C) - algebraMap K C c ∈ wtFil Q (flagWt F) 1 := by
      have : ((y : Cˣ) : C) * ((u : Cˣ) : C) - algebraMap K C c =
          (((y : Cˣ) : C) - algebraMap K C c) * ((u : Cˣ) : C) +
            algebraMap K C c * (((u : Cˣ) : C) - 1) := by noncomm_ring
      rw [this]
      exact add_mem
        (wtFil_anti (by norm_num) (mul_mem_wtFil hc (h0 (a := 1) (by simpa using hu1))))
        (wtFil_anti (by norm_num) (mul_mem_wtFil (algebraMap_mem_wtFil c le_rfl) hu1))
    have huy : (((u⁻¹ : GSpin Q) : Cˣ) : C) * (((y⁻¹ : GSpin Q) : Cˣ) : C) - algebraMap K C c' ∈
        wtFil Q (flagWt F) 1 := by
      have : (((u⁻¹ : GSpin Q) : Cˣ) : C) * (((y⁻¹ : GSpin Q) : Cˣ) : C) - algebraMap K C c' =
          ((((u⁻¹ : GSpin Q) : Cˣ) : C) - 1) * (((y⁻¹ : GSpin Q) : Cˣ) : C) +
            ((((y⁻¹ : GSpin Q) : Cˣ) : C) - algebraMap K C c') := by noncomm_ring
      rw [this]
      exact add_mem (wtFil_anti (by norm_num) (mul_mem_wtFil hu1' (h0 hc'))) hc'
    have hA := tendsto_gConj_pow_of_sub_mem_wtFil hs hτ hτ1 hT hyu
    have hB := tendsto_gConj_pow_of_sub_mem_wtFil hs hτ hτ1 hT huy
    refine Units.exists_tendsto_of_tendsto_val_of_tendsto_inv
      (b := algebraMap K C c' * (((m⁻¹ : GSpin Q) : Cˣ) : C)) ?_ ?_
    · simp_rw [hq]
      exact (hA.const_mul _).congr fun k => by
        simp [gConj, mul_assoc]
    · simp_rw [hq]
      exact (hB.mul_const _).congr fun k => by
        simp [gConj, mul_assoc]
  obtain ⟨L₁, hL₁, hT₁⟩ := hlim 1 (flagUnip F).one_mem
  have hL₁mem : L₁ ∈ GSpin Q :=
    (isClosed_GSpin Q).mem_of_tendsto hT₁ (Eventually.of_forall fun k => SetLike.coe_mem _)
  refine ⟨s, ⟨L₁, hL₁mem⟩, pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul hsm, fun u hu => ?_⟩
  obtain ⟨L, hL, hTL⟩ := hlim u hu
  have : L = L₁ := Units.ext (hL.trans hL₁.symm)
  subst this
  exact tendsto_subtype_rng.2 hTL

/-- **Contraction of `P_F` without central correction**: with `N = dim C(V)`, conjugation by
`(T^N)^k` sends `p u` (`p ∈ P_F`, `u ∈ N_F`) to a limit independent of `u` (the scalars of
`IsFlagSplitting.exists_tendsto_conj` are `N`-th roots of unity). -/
theorem IsFlagSplitting.exists_tendsto_conj_pow (hQ : IsNondeg Q) (hs : IsFlagSplitting F b wt)
    {τ : K} (hτ : τ ≠ 0) (hτ1 : ‖τ‖ < 1) {T : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i) {p : GSpin Q} (hp : p ∈ flagStab F) :
    ∃ L : GSpin Q, ∀ u ∈ flagUnip F,
      Tendsto (fun k : ℕ => (T ^ finrank K (CliffordAlgebra Q)) ^ k * (p * u) *
        ((T ^ finrank K (CliffordAlgebra Q)) ^ k)⁻¹) atTop (𝓝 L) := by
  obtain ⟨s, L, hsN, hL⟩ := hs.exists_tendsto_conj hQ hτ hτ1 hT hp
  set N := finrank K (CliffordAlgebra Q)
  have hN : 0 < N := Module.finrank_pos
  refine ⟨L, fun u hu => ((hL u hu).comp (tendsto_id.const_mul_atTop' hN)).congr fun k => ?_⟩
  simp only [Function.comp_apply, id, ← pow_mul, pow_mul s, hsN, one_pow, inv_one, map_one,
    one_mul]

end

/-- **Contraction of `P_F` by a cocharacter** (Thesis §5.1.2: `P = M N`, and the split centre of `M`
contracts `N`).  There is `T ∈ GSpin(V)` such that for every `p ∈ P_F`, after correction by central
scalars, `T^k (p u) T^{-k}` converges in `GSpin(V)` to a limit independent of `u ∈ N_F`. -/
theorem exists_tendsto_conj_flagStab (hQ : IsNondeg Q) (F : IsotropicFlag Q) :
    ∃ T : GSpin Q, ∀ p ∈ flagStab F, ∃ (s : Kˣ) (L : GSpin Q), ∀ u ∈ flagUnip F,
      Tendsto (fun k : ℕ => scalarGSpin Q (s ^ k)⁻¹ * (T ^ k * (p * u) * (T ^ k)⁻¹)) atTop
        (𝓝 L) := by
  obtain ⟨n, _, _, b, wt, hs⟩ := exists_flagSplitting hQ F
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one K
  have hτ : τ ≠ 0 := norm_pos_iff.1 hτ0
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift hQ hτ
  refine ⟨T, fun p hp => ?_⟩
  obtain ⟨s, L, -, hL⟩ := hs.exists_tendsto_conj hQ hτ hτ1 hT hp
  exact ⟨s, L, hL⟩

/-- **A contractor of `P_F` without central correction**: some `T ∈ GSpin(V)` has, for every
`p ∈ P_F`, `T^k (p u) T^{-k} → L` for all `u ∈ N_F`, with `L` independent of `u`. -/
theorem exists_tendsto_conj_pow_flagStab (hQ : IsNondeg Q) (F : IsotropicFlag Q) :
    ∃ T : GSpin Q, ∀ p ∈ flagStab F, ∃ L : GSpin Q, ∀ u ∈ flagUnip F,
      Tendsto (fun k : ℕ => T ^ k * (p * u) * (T ^ k)⁻¹) atTop (𝓝 L) := by
  obtain ⟨n, _, _, b, wt, hs⟩ := exists_flagSplitting hQ F
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift hQ (norm_pos_iff.1 hτ0)
  exact ⟨_, fun p hp => hs.exists_tendsto_conj_pow hQ (norm_pos_iff.1 hτ0) hτ1 hT hp⟩

/-- **`N_F` contracts to `1`**: if `T ∈ GSpin(V)` acts on a splitting basis of the flag by
`bᵢ ↦ τ^{wtᵢ} bᵢ` with `0 < |τ| < 1`, then `T^k u T^{-k} → 1` in `GSpin(V)` for every `u ∈ N_F`
(`u − 1` and `u⁻¹ − 1` have weight `≥ 1`, `sub_one_mem_wtFil_of_mem_flagUnip`). -/
theorem tendsto_conj_pow_of_mem_flagUnip (hQ : IsNondeg Q) {F : IsotropicFlag Q} {n : Type*}
    [Fintype n] {b : Basis n K V} {wt : n → ℤ} (hs : IsFlagSplitting F b wt) {τ : K}
    (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1) {T : GSpin Q} (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i)
    {u : GSpin Q} (hu : u ∈ flagUnip F) :
    Tendsto (fun k : ℕ => T ^ k * u * (T ^ k)⁻¹) atTop (𝓝 1) := by
  set C := CliffordAlgebra Q
  have : T2Space C := TauCeti.ModuleTopology.t2Space (Module.finBasis K C)
  have hA := tendsto_gConj_pow_of_sub_mem_wtFil hs hτ0 hτ hT (c := 1)
    (by simpa using sub_one_mem_wtFil_of_mem_flagUnip hQ hu)
  have hB := tendsto_gConj_pow_of_sub_mem_wtFil hs hτ0 hτ hT (c := 1)
    (by simpa using sub_one_mem_wtFil_of_mem_flagUnip hQ ((flagUnip F).inv_mem hu))
  obtain ⟨L, hL, hTL⟩ := Units.exists_tendsto_of_tendsto_val_of_tendsto_inv
    (f := fun k : ℕ => ((T ^ k * u * (T ^ k)⁻¹ : GSpin Q) : Cˣ)) (b := algebraMap K C 1)
    (hA.congr fun k => by simp [gConj, mul_assoc])
    (hB.congr fun k => by simp [gConj, mul_assoc])
  have hL1 : L = 1 := Units.ext (by rw [hL, map_one]; rfl)
  subst hL1
  exact tendsto_subtype_rng.2 hTL

/-- **A contractor of `P = P_{F_W} × P_{F_V}`** in `G = GSpin(W) × GSpin(V)`: some `c ∈ G` has,
for every `p ∈ P`, `c^k (p u) c^{-k} → L` for all `u ∈ U`, with `L` independent of `u`
(`exists_tendsto_conj_pow_flagStab` in each factor). -/
theorem GGPData.exists_tendsto_conj_whittB (d : GGPData K) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) :
    ∃ c : ↥d.G, ∀ p ∈ d.whittB FW FV, ∃ L : ↥d.G, ∀ u ∈ d.whittU FW FV,
      Tendsto (fun k : ℕ => c ^ k * (p * u) * (c ^ k)⁻¹) atTop (𝓝 L) := by
  obtain ⟨TW, hTW⟩ := exists_tendsto_conj_pow_flagStab d.nondeg FW
  obtain ⟨TV, hTV⟩ := exists_tendsto_conj_pow_flagStab d.nondeg_QV FV
  refine ⟨d.pair (TW, TV), fun p hp => ?_⟩
  obtain ⟨LW, hW⟩ := hTW _ hp.1
  obtain ⟨LV, hV⟩ := hTV _ hp.2
  refine ⟨d.pair (LW, LV), fun u hu => ?_⟩
  refine ((d.continuous_pair.tendsto _).comp ((hW _ hu.1).prodMk_nhds (hV _ hu.2))).congr
    fun k => d.G_ext ?_ ?_ <;>
  simp [d.fst_pair, d.snd_pair]

end Limit

end GSpinGGP
