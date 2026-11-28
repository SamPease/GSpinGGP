/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieDescent
import GSpinGGP.TraceFormula.ExpIntertwine
import GSpinGGP.GGP.Contraction
import GSpinGGP.Foundations.WtFilLie

/-!
# Steps towards the strong cuspidality of `f_ω` (Waldspurger 2010 §8.2)

`isLieScusp_liftLie` is reduced (`isLieScusp_liftLie_of_integral_eq_zero`) to
`∫_{𝔲(F)} f_ω(X + N) dN = 0` for every proper parabolic `P = MU` and every `X ∈ ω ∩ 𝔭⁰(F)`.  This
file proves steps of Waldspurger's argument (2010, §8.2, p. 47) for it.

* `mem_wtFil_zero_of_mem_lieFlagStab`: `𝔭⁰_F ⊆ C(V)_{≥0}`, the Lie-algebra form of "the parabolic
  subalgebra has weight `≥ 0`" (the counterpart of `mem_wtFil_one_of_mem_lieFlagUnip`).
* `exists_contract_lieFlag`, `GGPData.exists_tendsto_conj_liePar`: a cocharacter of the centre of
  the Levi subgroup, lifted to `T ∈ G(F)`, contracts `𝔲` (`T^k N T^{-k} → 0`) and
  `T^k X T^{-k}` converges for every `X ∈ 𝔭⁰` (to the Levi component of `X`).
* `GGPData.IsLieDescentNbhd.add_lieUnip_mem_iff` (**all-or-nothing fibres**): for a descent
  neighbourhood `ω` (open, closed, `G(F)`-invariant), `X ∈ 𝔭⁰` and `N ∈ 𝔲`:
  `X + N ∈ ω ↔ X ∈ ω`.  So `X + 𝔲(F)` meets `ω` only if it lies in `ω`: both points have the same
  limit under conjugation by `T^k`.
* `GGPData.mem_parabolicP_of_expA`, `GGPData.inv_mul_mem_parabolicU_of_expA`: for `X ∈ 𝔭⁰`,
  `N ∈ 𝔲` and `g, g' ∈ G(F)` with values `e^X`, `e^{X+N}`: `g ∈ P(F)` and `g⁻¹ g' ∈ U(F)`.  The
  weight `≥ 0` part of `C(W) × C(V)` is a closed subalgebra containing `𝔭⁰`, with the weight `≥ 1`
  part as an ideal containing `𝔲`; exponential series converge wherever `e^X ≠ 0`
  (`expA_sub_expA_mem_of_ne_zero`), and an element of `GSpin` with `g − 1` of weight `≥ 1` lies in
  `N_F` (`mem_flagUnip_of_sub_one_mem_wtFil`).  No smallness of `X` is needed.
* `GGPData.inv_mul_expA_increment_mem`: for `u(N) = e^{−X} e^{X+N}` and `M ∈ 𝔲` of weight `≥ k`,
  `u(N + M) − u(N) − (u(M) − 1)` has weight `≥ k + 1` (second differences of `exp` raise the
  filtration, `expA_second_diff_mem_of_filtration`): the triangularity of the change of variables
  `N ↦ u(N)` for the weight filtration of `𝔲`.
-/

noncomputable section

open MeasureTheory Topology Filter CliffordAlgebra Module

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-! ## 1. A clopen invariant set -/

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

/-! ## 2. Convergence of `T^k x T^{-k}` in weight `≥ 0` -/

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

/-! ## 3. Exponential series, inverses in subalgebras, parabolic membership from weights -/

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

/-- For a multiplicative filtration `I` (`I a · I b ⊆ I (a + b)`, `1 ∈ I 0`, decreasing), `Z ∈ I 0`
and `W ∈ I c` (`c ≥ 0`): `(Z + W)ⁿ − Zⁿ ∈ I c`. -/
theorem add_pow_sub_pow_mem_of_filtration (I : ℤ → Submodule F A) (hanti : Antitone I)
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

/-- **Second differences of `exp` raise the filtration**: for a multiplicative filtration `I`,
`Y ∈ I 0`, `δ ∈ I a`, `M ∈ I b` (`a, b ≥ 0`), wherever the four exponentials are nonzero
(so their series converge), `e^{Y+δ+M} − e^{Y+δ} − e^{Y+M} + e^Y ∈ I (a + b)`: in
`(Y+δ+M)ⁿ − (Y+δ)ⁿ − (Y+M)ⁿ + Yⁿ` only words containing both `δ` and `M` survive.  No
convergence of the derivative of `exp` is needed. -/
theorem expA_second_diff_mem_of_filtration (I : ℤ → Submodule F A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {Y δ M : A} (hY : Y ∈ I 0) (hδ : δ ∈ I a)
    (hM : M ∈ I b) (h1 : expA F (Y + δ + M) ≠ 0) (h2 : expA F (Y + δ) ≠ 0)
    (h3 : expA F (Y + M) ≠ 0) (h4 : expA F Y ≠ 0) :
    expA F (Y + δ + M) - expA F (Y + δ) - expA F (Y + M) + expA F Y ∈ I (a + b) := by
  have := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  have hYδ : Y + δ ∈ I 0 := add_mem hY (hanti ha hδ)
  have hYM : Y + M ∈ I 0 := add_mem hY (hanti hb hM)
  have hterm : ∀ n : ℕ, (Y + δ + M) ^ n - (Y + δ) ^ n - (Y + M) ^ n + Y ^ n ∈ I (a + b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hPQ := add_pow_sub_pow_mem_of_filtration F I hanti hmul hone hb hYδ hM n
      have hPR : (Y + δ + M) ^ n - (Y + M) ^ n ∈ I a := by
        have := add_pow_sub_pow_mem_of_filtration F I hanti hmul hone ha hYM hδ n
        rwa [show Y + M + δ = Y + δ + M by abel] at this
      have e : (Y + δ + M) ^ (n + 1) - (Y + δ) ^ (n + 1) - (Y + M) ^ (n + 1) + Y ^ (n + 1) =
          Y * ((Y + δ + M) ^ n - (Y + δ) ^ n - (Y + M) ^ n + Y ^ n) +
            δ * ((Y + δ + M) ^ n - (Y + δ) ^ n) + M * ((Y + δ + M) ^ n - (Y + M) ^ n) := by
        simp only [pow_succ']; noncomm_ring
      rw [e]
      refine add_mem (add_mem (by simpa using hmul 0 _ _ _ hY ih) (hmul a b _ _ hδ hPQ)) ?_
      rw [add_comm a b]
      exact hmul b a _ _ hM hPR
  have hs := ((((hasSum_expA_of_ne_zero F h1).sub (hasSum_expA_of_ne_zero F h2)).sub
    (hasSum_expA_of_ne_zero F h3)).add (hasSum_expA_of_ne_zero F h4)).tendsto_sum_nat
  refine (I (a + b)).isClosed_of_finiteDimensional.mem_of_tendsto hs
    (Eventually.of_forall fun n => ?_)
  refine (I (a + b)).sum_mem fun k _ => ?_
  rw [← smul_sub, ← smul_sub, ← smul_add]
  exact (I (a + b)).smul_mem _ (hterm k)

end ExpSum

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

/-! ## 4. `𝔭⁰ ⊆ C(V)_{≥0}` and the contracting cocharacter -/

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Flag

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] {Q : QuadraticForm F V}

/-- An element of `𝔭⁰_F` preserves every step `V_{≥w}` of the weight filtration of the flag (for
`w ≤ 0`, `V_{≥w}` is an orthogonal and `ad X` is skew). -/
theorem presFil_adV_of_mem_lieFlagStab {Fl : IsotropicFlag Q} {X : CliffordAlgebra Q}
    (hX : X ∈ lieFlagStab Fl) : PresFil (flagWt Fl) (adV Q X) := by
  intro w v hv
  by_cases hw : 1 ≤ w
  · rw [Fl.flagWt_of_pos hw] at hv ⊢
    exact hX.2 _ v hv
  · rw [Fl.flagWt_of_nonpos (by omega)] at hv ⊢
    intro t ht
    have h1 := hv _ (hX.2 _ t ht)
    change bform Q t (adV Q X v) = 0
    change bform Q (adV Q X t) v = 0 at h1
    rw [← neg_eq_zero, ← bform_adV hX.1.1]
    exact h1

/-- **`𝔭⁰_F ⊆ C(V)_{≥0}`**: an element of the parabolic subalgebra of an isotropic flag has
weight `≥ 0` for the weight filtration of `C(V)` attached to the flag
(`mem_wtFil_zero_of_mem_gspin`). -/
theorem mem_wtFil_zero_of_mem_lieFlagStab (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {X : CliffordAlgebra Q} (hX : X ∈ lieFlagStab Fl) : X ∈ wtFil Q (flagWt Fl) 0 :=
  mem_wtFil_zero_of_mem_gspin hQ Fl.isWtFil (Fl.orthogonal_flagWt_le hQ) hX.1.1
    (presFil_adV_of_mem_lieFlagStab hX)

/-- **The contracting cocharacter on the Lie algebra** (Thesis §5.1.2; Borel–Tits): there is
`T ∈ GSpin(V)` (a lift of a cocharacter of the centre of the Levi subgroup of `P_F`) such that
`T^k X T^{-k}` converges for every `X ∈ 𝔭⁰_F` and `T^k N T^{-k} → 0` for every `N ∈ 𝔫_F`. -/
theorem exists_contract_lieFlag (hQ : IsNondeg Q) (Fl : IsotropicFlag Q) :
    ∃ T : GSpin Q,
      (∀ X ∈ lieFlagStab Fl, ∃ L, Tendsto (fun k : ℕ => gConj (T ^ k) X) atTop (𝓝 L)) ∧
      ∀ N ∈ lieFlagUnip Fl, Tendsto (fun k : ℕ => gConj (T ^ k) N) atTop (𝓝 0) := by
  obtain ⟨ι, _, _, b, wt, hs⟩ := exists_flagSplitting hQ Fl
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  have hτ : τ ≠ 0 := norm_pos_iff.1 hτ0
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift hQ hτ
  exact ⟨T, fun X hX => exists_tendsto_gConj_pow_bMonSpan_zero hτ hτ1 hT
      (wtFil_le_bMonSpan hs 0 (mem_wtFil_zero_of_mem_lieFlagStab hQ hX)),
    fun N hN => tendsto_gConj_pow_bMonSpan hτ hτ1 hT
      (wtFil_le_bMonSpan hs 1 (mem_wtFil_one_of_mem_lieFlagUnip hQ hN))⟩

end Flag

namespace GGPData

/-! ## 5. The contracting element and all-or-nothing fibres -/

variable (d : GGPData F)

/-- **The contracting element of `G(F)`**: there is `T ∈ G(F)` such that `T^k X T^{-k}` converges
for every `X ∈ 𝔭⁰` and `T^k N T^{-k} → 0` for every `N ∈ 𝔲` (`exists_contract_lieFlag` on each
factor). -/
theorem exists_tendsto_conj_liePar (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ∃ T : ↥d.G,
      (∀ X ∈ d.liePar FW FV, ∃ L : d.ambient, Tendsto (fun k : ℕ =>
        (((T ^ k : ↥d.G) : d.ambientˣ) : d.ambient) * X *
          ((((T ^ k : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) atTop (𝓝 L)) ∧
      ∀ N ∈ d.lieUnip FW FV, Tendsto (fun k : ℕ =>
        (((T ^ k : ↥d.G) : d.ambientˣ) : d.ambient) * N *
          ((((T ^ k : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) atTop (𝓝 0) := by
  obtain ⟨TW, hW1, hW2⟩ := exists_contract_lieFlag d.nondeg FW
  obtain ⟨TV, hV1, hV2⟩ := exists_contract_lieFlag d.nondeg_QV FV
  refine ⟨d.pair (TW, TV), ?_⟩
  have hc : ∀ (k : ℕ) (Y : d.ambient),
      (((d.pair (TW, TV) ^ k : ↥d.G) : d.ambientˣ) : d.ambient) * Y *
        ((((d.pair (TW, TV) ^ k : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      (gConj (TW ^ k) Y.1, gConj (TV ^ k) Y.2) := by
    intro k Y
    rw [← map_pow]
    rfl
  refine ⟨fun X hX => ?_, fun N hN => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hX
    obtain ⟨L1, hL1⟩ := hW1 _ h1
    obtain ⟨L2, hL2⟩ := hV1 _ h2
    refine ⟨(L1, L2), ?_⟩
    simp only [hc]
    exact hL1.prodMk_nhds hL2
  · obtain ⟨-, h1, h2⟩ := hN
    simp only [hc]
    rw [show (0 : d.ambient) = (0, 0) from rfl]
    exact (hW2 _ h1).prodMk_nhds (hV2 _ h2)

/-- `ω` is invariant under `Ad(g)` in both directions. -/
theorem IsLieDescentNbhd.adLie0_mem_iff {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) (g : ↥d.G) (X : ↥d.lieZero) :
    d.adLie0 g X ∈ ω ↔ X ∈ ω := by
  refine ⟨fun h => ?_, hω.adLie0_mem g X⟩
  have e : d.adLie0 g⁻¹ (d.adLie0 g X) = X := by
    apply Subtype.ext
    simp only [coe_adLie0, Subgroup.coe_inv, inv_inv]
    simp [mul_assoc]
  rw [← e]
  exact hω.adLie0_mem _ _ h

/-- **All-or-nothing fibres** (Waldspurger 2010 §8.2): for a descent neighbourhood `ω`, a parabolic
`P = MU`, `X ∈ 𝔭⁰` and `N ∈ 𝔲`, `X + N ∈ ω ↔ X ∈ ω`.  So the fibre `X + 𝔲(F)` meets `ω` only if it
lies in `ω`.  Conjugation by the powers of a contracting `T ∈ G(F)`
(`exists_tendsto_conj_liePar`) sends `X + N` and `X` to the same limit (the Levi component of `X`),
and `ω` is open, closed and invariant (`mem_iff_of_tendsto_of_isClopen`).  Only the topology and
the invariance of `ω` are used: no smallness, and `P` need not be proper. -/
theorem IsLieDescentNbhd.add_lieUnip_mem_iff {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    {X : ↥d.lieZero} (hX : (X : d.ambient) ∈ d.liePar FW FV) (N : ↥(d.lieUnip FW FV)) :
    (⟨(X : d.ambient) + N, d.lie0.add_mem X.property
      (d.lieUnip_le_lie0 FW FV N.property)⟩ : ↥d.lieZero) ∈ ω ↔ X ∈ ω := by
  obtain ⟨T, hT1, hT2⟩ := d.exists_tendsto_conj_liePar FW FV
  obtain ⟨L, hL⟩ := hT1 _ hX
  have hLmem : L ∈ d.lieZero :=
    d.isClosed_lieZero.mem_of_tendsto hL
      (Eventually.of_forall fun k => (d.adLie0 (T ^ k) X).property)
  have hX' : Tendsto (fun k : ℕ => d.adLie0 (T ^ k) X) atTop (𝓝 ⟨L, hLmem⟩) := by
    rw [tendsto_subtype_rng]
    exact hL
  have hXN : Tendsto (fun k : ℕ => d.adLie0 (T ^ k)
      ⟨(X : d.ambient) + N, d.lie0.add_mem X.property
        (d.lieUnip_le_lie0 FW FV N.property)⟩) atTop (𝓝 ⟨L, hLmem⟩) := by
    rw [tendsto_subtype_rng]
    have := isTopologicalRing_of_moduleTopology F d.ambient
    have h := hL.add (hT2 _ N.property)
    rw [add_zero] at h
    refine h.congr fun k => ?_
    simp only [coe_adLie0, mul_add, add_mul]
  exact mem_iff_of_tendsto_of_isClopen hω.isOpen hω.isClosed
    (fun k => IsLieDescentNbhd.adLie0_mem_iff d hω (T ^ k)) hXN hX'


/-! ## 6. `e^X ∈ P(F)` and `e^{−X} e^{X+N} ∈ U(F)` -/

theorem fst_mem_wtFil_zero_of_mem_liePar {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X : d.ambient} (hX : X ∈ d.liePar FW FV) :
    X.1 ∈ wtFil d.QW (flagWt FW) 0 ∧ X.2 ∈ wtFil d.QV (flagWt FV) 0 :=
  ⟨mem_wtFil_zero_of_mem_lieFlagStab d.nondeg hX.2.1,
    mem_wtFil_zero_of_mem_lieFlagStab d.nondeg_QV hX.2.2⟩

theorem fst_mem_wtFil_one_of_mem_lieUnip {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {N : d.ambient} (hN : N ∈ d.lieUnip FW FV) :
    N.1 ∈ wtFil d.QW (flagWt FW) 1 ∧ N.2 ∈ wtFil d.QV (flagWt FV) 1 :=
  ⟨mem_wtFil_one_of_mem_lieFlagUnip d.nondeg hN.2.1,
    mem_wtFil_one_of_mem_lieFlagUnip d.nondeg_QV hN.2.2⟩

/-- The subalgebra `C(W)_{≥0} × C(V)_{≥0}` of the ambient algebra. -/
private abbrev wtSub (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    Subalgebra F d.ambient :=
  (wtFilZeroSubalgebra d.QW (flagWt FW)).prod (wtFilZeroSubalgebra d.QV (flagWt FV))

/-- **`e^X ∈ P(F)` for `X ∈ 𝔭⁰`** (Waldspurger 2010 §8.2), wherever `e^X` is defined and lies in
`G(F)`: `𝔭⁰` has weight `≥ 0` on both factors (`mem_wtFil_zero_of_mem_lieFlagStab`), the weight
`≥ 0` part is a closed subalgebra, so it contains `e^X` and (finite dimension) its inverse, and
such elements stabilize the flags (`mem_flagStab_of_mem_wtFil`).  No smallness of `X` is used. -/
theorem mem_parabolicP_of_expA {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X : d.ambient} (hX : X ∈ d.liePar FW FV) {g : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X) :
    g ∈ d.parabolicP FW FV := by
  have hXS : X ∈ wtSub d FW FV := d.fst_mem_wtFil_zero_of_mem_liePar hX
  have ha : (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV := by
    rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb := val_inv_mem_subalgebra (wtSub d FW FV) (g : d.ambientˣ) ha
  exact ⟨mem_flagStab_of_mem_wtFil (g := d.fst g) ha.1 hb.1,
    mem_flagStab_of_mem_wtFil (g := d.snd g) ha.2 hb.2⟩

/-- **`e^{−X} e^{X+N} ∈ U(F)` for `X ∈ 𝔭⁰`, `N ∈ 𝔲`** (Waldspurger 2010 §8.2), stated without
`e^{−X}`: if `g, g' ∈ G(F)` are `e^X` and `e^{X+N}`, then `g⁻¹ g' ∈ U(F)`.  Both exponential series
converge (`e^X, e^{X+N}` are units), `(X + N)ⁿ − Xⁿ` has weight `≥ 1` on both factors (`𝔲` has
weight `≥ 1`, an ideal of the weight `≥ 0` subalgebra containing `𝔭⁰`), so
`g' − g ∈ C_{≥1}` (`expA_sub_expA_mem_of_ne_zero`) and `g⁻¹ g' − 1 = g⁻¹ (g' − g) ∈ C_{≥1}`; then
`mem_flagUnip_of_sub_one_mem_wtFil` on each factor.  No smallness of `X` is used. -/
theorem inv_mul_mem_parabolicU_of_expA {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X N : d.ambient} (hX : X ∈ d.liePar FW FV) (hN : N ∈ d.lieUnip FW FV) {g g' : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hg' : (((g' : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + N)) :
    g⁻¹ * g' ∈ d.parabolicU FW FV := by
  set S := wtSub d FW FV
  let I : Submodule F d.ambient :=
    (wtFil d.QW (flagWt FW) 1).prod (wtFil d.QV (flagWt FV) 1)
  have hXS : X ∈ S := d.fst_mem_wtFil_zero_of_mem_liePar hX
  have hNI : N ∈ I := d.fst_mem_wtFil_one_of_mem_lieUnip hN
  have hIS : ∀ y ∈ I, y ∈ S := fun y hy =>
    ⟨wtFil_anti (show (0 : ℤ) ≤ 1 by norm_num) hy.1,
      wtFil_anti (show (0 : ℤ) ≤ 1 by norm_num) hy.2⟩
  have hSI : ∀ s ∈ S, ∀ y ∈ I, s * y ∈ I := fun s hs y hy =>
    ⟨by simpa using mul_mem_wtFil hs.1 hy.1, by simpa using mul_mem_wtFil hs.2 hy.2⟩
  have hIS' : ∀ y ∈ I, ∀ s ∈ S, y * s ∈ I := fun y hy s hs =>
    ⟨by simpa using mul_mem_wtFil hy.1 hs.1, by simpa using mul_mem_wtFil hy.2 hs.2⟩
  have hpow : ∀ n : ℕ, (X + N) ^ n - X ^ n ∈ I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (X + N) ^ (n + 1) - X ^ (n + 1) = (X + N) * ((X + N) ^ n - X ^ n) + N * X ^ n := by
        rw [pow_succ', pow_succ']; noncomm_ring
      rw [e]
      exact add_mem (hSI _ (S.add_mem hXS (hIS N hNI)) _ ih) (hIS' N hNI _ (S.pow_mem hXS n))
  set a := (((g : ↥d.G) : d.ambientˣ) : d.ambient)
  set a' := (((g' : ↥d.G) : d.ambientˣ) : d.ambient)
  set b := ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)
  have hba : b * a = 1 := Units.inv_mul _
  have hdiff : a' - a ∈ I := by
    rw [hg, hg']
    exact expA_sub_expA_mem_of_ne_zero F I (hg ▸ Units.ne_zero _) (hg' ▸ Units.ne_zero _) hpow
  have ha' : a' ∈ S := by rw [hg']; exact expA_mem_subalgebra _ (S.add_mem hXS (hIS N hNI))
  have ha : a ∈ S := by rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb : b ∈ S := val_inv_mem_subalgebra S (g : d.ambientˣ) ha
  have hb' := val_inv_mem_subalgebra S (g' : d.ambientˣ) ha'
  -- `u = g⁻¹ g'`: `u − 1 = b (a' − a)` and `u⁻¹ = g'⁻¹ g`
  have hu1 : ((((g⁻¹ * g' : ↥d.G) : d.ambientˣ) : d.ambient)) - 1 ∈ I := by
    have e : ((((g⁻¹ * g' : ↥d.G) : d.ambientˣ) : d.ambient)) - 1 = b * (a' - a) := by
      rw [mul_sub, hba]; simp [a', b]
    rw [e]; exact hSI _ hb _ hdiff
  have hu2 : (((((g⁻¹ * g' : ↥d.G) : d.ambientˣ))⁻¹ : d.ambientˣ) : d.ambient) ∈ S := by
    have e : (((((g⁻¹ * g' : ↥d.G) : d.ambientˣ))⁻¹ : d.ambientˣ) : d.ambient) =
        ((((g' : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * a := by
      simp [a]
    rw [e]; exact S.mul_mem hb' ha
  exact ⟨mem_flagUnip_of_sub_one_mem_wtFil (u := d.fst (g⁻¹ * g')) hu1.1 hu2.1,
    mem_flagUnip_of_sub_one_mem_wtFil (u := d.snd (g⁻¹ * g')) hu1.2 hu2.2⟩


/-! ## 7. The increment of `N ↦ e^{−X} e^{X+N}` (towards the change of variables) -/

/-- The weight filtration `C(W)_{≥k} × C(V)_{≥k}` of the ambient algebra attached to a pair of
flags. -/
def wtFilAmb (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (k : ℤ) :
    Submodule F d.ambient :=
  (wtFil d.QW (flagWt FW) k).prod (wtFil d.QV (flagWt FV) k)

theorem wtFilAmb_anti (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    Antitone (d.wtFilAmb FW FV) := fun _ _ h _ hx => ⟨wtFil_anti h hx.1, wtFil_anti h hx.2⟩

theorem mul_mem_wtFilAmb (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (a b : ℤ)
    (x y : d.ambient) (hx : x ∈ d.wtFilAmb FW FV a) (hy : y ∈ d.wtFilAmb FW FV b) :
    x * y ∈ d.wtFilAmb FW FV (a + b) :=
  ⟨mul_mem_wtFil hx.1 hy.1, mul_mem_wtFil hx.2 hy.2⟩

theorem one_mem_wtFilAmb (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    (1 : d.ambient) ∈ d.wtFilAmb FW FV 0 :=
  ⟨by simpa using algebraMap_mem_wtFil (Q := d.QW) (Vf := flagWt FW) (1 : F) le_rfl,
    by simpa using algebraMap_mem_wtFil (Q := d.QV) (Vf := flagWt FV) (1 : F) le_rfl⟩

/-- **The increment of `u(N) = e^{−X} e^{X+N}` raises the weight** (the filtration property behind
Waldspurger 2010 §8.2, "préserve les mesures"): for `X ∈ 𝔭⁰`, `N, M ∈ 𝔲` with `M` of weight `≥ k`,
and `g, g_N, g_M, g_{N+M} ∈ G(F)` equal to `e^X, e^{X+N}, e^{X+M}, e^{X+N+M}`,
`u(N + M) − u(N) − (u(M) − 1)` has weight `≥ k + 1`, where `u(·) = g⁻¹ g_·`
(`expA_second_diff_mem_of_filtration` with `Y = X`, `δ = N` of weight `≥ 1`).  So `u` is triangular
for the weight filtration of `𝔲`, with "diagonal part" `M ↦ u(M) − 1` on the graded pieces; the
linear part `(1 − e^{−ad X})/ad X` is not the identity, and the logarithm on `U(F)` is not used. -/
theorem inv_mul_expA_increment_mem {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X N M : d.ambient} (hX : X ∈ d.liePar FW FV) (hN : N ∈ d.lieUnip FW FV) {k : ℤ}
    (hk : 0 ≤ k) (hMk : M ∈ d.wtFilAmb FW FV k) {g gN gM gNM : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hgN : (((gN : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + N))
    (hgM : (((gM : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + M))
    (hgNM : (((gNM : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + N + M)) :
    (((g⁻¹ * gNM : ↥d.G) : d.ambientˣ) : d.ambient) -
        (((g⁻¹ * gN : ↥d.G) : d.ambientˣ) : d.ambient) -
        ((((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1) ∈ d.wtFilAmb FW FV (k + 1) := by
  have hXS : X ∈ wtSub d FW FV := d.fst_mem_wtFil_zero_of_mem_liePar hX
  have hX0 : X ∈ d.wtFilAmb FW FV 0 := hXS
  have hN1 : N ∈ d.wtFilAmb FW FV 1 := d.fst_mem_wtFil_one_of_mem_lieUnip hN
  have h4 := expA_second_diff_mem_of_filtration F (d.wtFilAmb FW FV) (d.wtFilAmb_anti FW FV)
    (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV) (show (0 : ℤ) ≤ 1 by norm_num) hk
    hX0 hN1 hMk (hgNM ▸ Units.ne_zero _) (hgN ▸ Units.ne_zero _) (hgM ▸ Units.ne_zero _)
    (hg ▸ Units.ne_zero _)
  have ha : (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV := by
    rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb : ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) ∈ d.wtFilAmb FW FV 0 :=
    val_inv_mem_subalgebra (wtSub d FW FV) (g : d.ambientˣ) ha
  have hba : ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
      (((g : ↥d.G) : d.ambientˣ) : d.ambient) = 1 := Units.inv_mul _
  have e : (((g⁻¹ * gNM : ↥d.G) : d.ambientˣ) : d.ambient) -
        (((g⁻¹ * gN : ↥d.G) : d.ambientˣ) : d.ambient) -
        ((((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1) =
      ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
        (expA F (X + N + M) - expA F (X + N) - expA F (X + M) + expA F X) := by
    rw [← hg, ← hgN, ← hgM, ← hgNM, mul_add, mul_sub, mul_sub, hba]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    abel
  rw [e]
  simpa [add_comm] using d.mul_mem_wtFilAmb FW FV 0 (1 + k) _ _ hb h4

end GGPData

end GSpinGGP
