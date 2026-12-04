/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.TorusIntegrability

/-!
# Products of powers of gauges near the critical exponent (BP Lemma B.1.2(ii), limit part)

BP Astérisque 418, Lemma B.1.2(ii), p. 281 (stated there without proof) says that for linearly
independent forms `λ_1, …, λ_n` (over `F̄`) and a compact `K`,
`lim_{s → 0⁺} s^d ∫_K ∏ |λ_i(v)|^{s−1} dv = 0` for every `d > n`.  This file proves a general
quantitative form for products of gauges of linear maps, in the setting of
`locallyIntegrable_prod_gauge_rpow`:

* `exists_lintegral_prod_gauge_rpow_le`: if `∑_{j∈J} e_j α_j ≥ −rank (π_j)_{j∈J}` for every
  nonempty `J ⊆ s` (the critical, non-strict condition) and `β_i > 0`, then for every compact `K`
  there is `C` with `∫_K ∏_{i∈s} N_i(π_i v)^{α_i + σβ_i} dv ≤ C σ^{−|s|}` for `σ ∈ (0, 1]`;
* `tendsto_rpow_mul_setIntegral_prod_gauge_rpow`: hence `σ^d ∫_K φ ∏ N_i(π_i v)^{α_i+σβ_i} → 0`
  as `σ → 0⁺` for `d > |s|` and `φ` bounded on `K`.

For the statement of B.1.2(ii) itself (`∏ |λ_i|^{s−1}`, `σ = s`), `N_i = |·|` on a finite
extension of `F` (`e_i` the degree of the normalised absolute value extending `|·|_F`),
`α_i = −1`, `β_i = 1`; in BP's application in §11.2 (p. 245) the exponents are `α_i = −1`,
`β_i = 2`, with `e_i` matching the normalised absolute value.

Proof: as for `locallyIntegrable_prod_gauge_rpow`, by strong induction on `s`, keeping track of
the constants.  With trivial common kernel the function is homogeneous of degree `κ_σ` with
`dim V + κ_σ ≥ σ ∑ e_i β_i`, so the geometric series over the shells `ϖ^k R` contributes
`(1 − q^{σB})⁻¹ ≤ A/σ` (`one_sub_rpow_inv_le`), and on the compact shell `R` the induction
hypothesis gives `C σ^{−(|s|−1)}`.
-/

noncomputable section

open MeasureTheory Topology Filter Metric Set
open scoped Pointwise ENNReal NNReal

set_option linter.style.haveILetI false

namespace GSpinGGP

/-- **`(1 − q^{σB})⁻¹ ≤ (e^{BL}/(BL)) / σ`** for `0 < q < 1`, `B > 0`, `σ ∈ (0, 1]`,
`L = −log q` (from `e^y ≥ 1 + y`). -/
theorem one_sub_rpow_inv_le {q B σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) :
    (1 - q ^ (σ * B))⁻¹ ≤ Real.exp (B * -Real.log q) / (B * -Real.log q) / σ := by
  set L := -Real.log q with hLdef
  have hL : 0 < L := by
    have := Real.log_neg hq0 hq1
    linarith
  have hq : q ^ (σ * B) = Real.exp (-(σ * B * L)) := by
    rw [Real.rpow_def_of_pos hq0, hLdef]
    ring_nf
  set y := σ * B * L with hydef
  have hy : 0 < y := by positivity
  have hyle : y ≤ B * L := by
    have : y = σ * (B * L) := by rw [hydef]; ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hσ1
  have h1 : y * Real.exp (-(B * L)) ≤ 1 - Real.exp (-y) := by
    have h := Real.add_one_le_exp y
    have e1 : 1 - Real.exp (-y) = Real.exp (-y) * (Real.exp y - 1) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have e2 : Real.exp (-(B * L)) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    rw [e1]
    nlinarith [Real.exp_pos (-(B * L)), Real.exp_pos (-y)]
  have hpos : 0 < y * Real.exp (-(B * L)) := by positivity
  rw [hq]
  calc (1 - Real.exp (-y))⁻¹ ≤ (y * Real.exp (-(B * L)))⁻¹ := inv_anti₀ hpos h1
    _ = Real.exp (B * L) / (B * L) / σ := by
      rw [hydef, Real.exp_neg]
      field_simp

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]

section Shells

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace F V]

omit [LocallyCompactSpace F] in
/-- The closed ball of radius `ρ` is covered by `0` and the shells
`ϖ^k (B(0,ρ) \ B°(0, |ϖ|ρ))`. -/
theorem closedBall_subset_shells {ϖ : F} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    closedBall (0 : V) ρ ⊆ {0} ∪ ⋃ k : ℕ, ϖ ^ k • (closedBall 0 ρ \ ball 0 (‖ϖ‖ * ρ)) := by
  intro x hx
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  right
  have hϖ : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  set r := ‖ϖ‖
  have hxpos : 0 < ‖x‖ / ρ := div_pos (norm_pos_iff.mpr hx0) hρ
  have hx1 : ‖x‖ / ρ ≤ 1 := by
    rw [div_le_one hρ]
    simpa using hx
  have hex : ∃ k : ℕ, r ^ (k + 1) ≤ ‖x‖ / ρ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxpos hϖ1
    exact ⟨n, ((pow_le_pow_of_le_one hϖ0.le hϖ1.le (Nat.le_succ n)).trans hn.le)⟩
  classical
  set k := Nat.find hex
  have hk1 : r ^ (k + 1) ≤ ‖x‖ / ρ := Nat.find_spec hex
  have hk2 : ‖x‖ / ρ ≤ r ^ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero]; exact hx1
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have := Nat.find_min hex (show j < k by omega)
      rw [hj]; exact (not_le.mp this).le
  refine mem_iUnion.mpr ⟨k, ?_⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ (pow_ne_zero k hϖ)]
  have hrk : 0 < r ^ k := pow_pos hϖ0 k
  have hn : ‖(ϖ ^ k)⁻¹ • x‖ = ‖x‖ / r ^ k := by
    rw [norm_smul, norm_inv, norm_pow, inv_mul_eq_div]
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, hn, div_le_iff₀ hrk]
    rw [div_le_iff₀ hρ] at hk2
    linarith
  · rw [mem_ball, dist_zero_right, hn, not_lt, le_div_iff₀ hrk]
    rw [le_div_iff₀ hρ, pow_succ] at hk1
    nlinarith

variable [FiniteDimensional F V] [MeasurableSpace V] [BorelSpace V]

/-- **The integral over a ball of a homogeneous function, by shells** (quantitative form of
`locallyIntegrable_of_homogeneous`): if `f(c • x) = |c|_F^κ f(x)`, then
`∫_{B(0,ρ)} f ≤ (1 − |ϖ|_F^{dim V + κ})⁻¹ ∫_R f`, `R = B(0,ρ) \ B°(0,|ϖ|ρ)` (informative when
`dim V + κ > 0`). -/
theorem lintegral_closedBall_le_of_homogeneous [Nontrivial V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {f : V → ℝ≥0∞} {κ : ℝ}
    (hhom : ∀ c : F, c ≠ 0 → ∀ x, f (c • x) = ENNReal.ofReal (absF c ^ κ) * f x)
    {ϖ : F} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ x in closedBall 0 ρ, f x ∂μ ≤
      (1 - ENNReal.ofReal (absF ϖ ^ ((Module.finrank F V : ℝ) + κ)))⁻¹ *
        ∫⁻ x in closedBall 0 ρ \ ball 0 (‖ϖ‖ * ρ), f x ∂μ := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : CompleteSpace F := complete_of_proper
  haveI : ProperSpace V := FiniteDimensional.proper F V
  haveI := Module.punctured_nhds_neBot F V (0 : V)
  have h0 : μ {0} = 0 := measure_singleton 0
  have hϖ : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  set d := Module.finrank F V
  set q := absF ϖ
  have hq0 : 0 < q := absF_pos hϖ
  set ρq := q ^ ((d : ℝ) + κ)
  have hρ0 : 0 ≤ ρq := (Real.rpow_pos_of_pos hq0 _).le
  set R : Set V := closedBall 0 ρ \ ball 0 (‖ϖ‖ * ρ)
  have hRm : MeasurableSet R := measurableSet_closedBall.diff measurableSet_ball
  set M := ∫⁻ y in R, f y ∂μ
  have hshell : ∀ k : ℕ, ∫⁻ x in ϖ ^ k • R, f x ∂μ = ENNReal.ofReal ρq ^ k * M := by
    intro k
    have hk : ϖ ^ k ≠ 0 := pow_ne_zero k hϖ
    rw [setLIntegral_smul_set μ hk _ hRm]
    simp_rw [hhom _ hk]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg (absF_nonneg _) _), ← ENNReal.ofReal_pow hρ0]
    congr 2
    rw [absF_pow, ← Real.rpow_natCast (absF ϖ ^ k) d, ← Real.rpow_add (pow_pos hq0 k),
      ← Real.rpow_natCast (absF ϖ) k, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast ρq k,
      Real.rpow_natCast, ← Real.rpow_mul_natCast hq0.le, mul_comm]
  calc ∫⁻ x in closedBall 0 ρ, f x ∂μ
      ≤ ∫⁻ x in {0} ∪ ⋃ k : ℕ, ϖ ^ k • R, f x ∂μ :=
        lintegral_mono_set (closedBall_subset_shells hϖ0 hϖ1 hρ)
    _ ≤ ∫⁻ x in {0}, f x ∂μ + ∫⁻ x in ⋃ k : ℕ, ϖ ^ k • R, f x ∂μ := lintegral_union_le _ _ _
    _ ≤ 0 + ∑' k : ℕ, ∫⁻ x in ϖ ^ k • R, f x ∂μ := by
        gcongr
        · rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
        · exact lintegral_iUnion_le _ _
    _ = (1 - ENNReal.ofReal ρq)⁻¹ * M := by
        simp_rw [hshell, zero_add]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

end Shells

section Gauge

universe u

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace F (E i)]

/-- For `0 < σ ≤ 1`, `m ≤ n` and `C ≥ 0`, `C / σ^m ≤ C / σ^n`. -/
theorem div_pow_le_div_pow_of_le {C σ : ℝ} (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {m n : ℕ}
    (hmn : m ≤ n) : C / σ ^ m ≤ C / σ ^ n :=
  div_le_div_of_nonneg_left hC (pow_pos hσ0 n) (pow_le_pow_of_le_one hσ0.le hσ1 hmn)

/-- **Products of powers of gauges near the critical exponent** (quantitative form of BP
Astérisque 418, Lemma B.1.2(ii), p. 281; setting of `locallyIntegrable_prod_gauge_rpow`).
Let `π_i : V → E_i` (`i ∈ s`) be linear and `N_i` continuous gauges of degree `e_i > 0`.  If
`∑_{j∈J} e_j α_j ≥ −rank (π_j)_{j∈J}` for every nonempty `J ⊆ s` and `β_i > 0`, then for every
compact `K` there is `C` with
`∫_K ∏_{i∈s} N_i(π_i v)^{α_i + σ β_i} dμ(v) ≤ C / σ^{|s|}` for all `σ ∈ (0, 1]`. -/
theorem exists_lintegral_prod_gauge_rpow_le (N : ∀ i, E i → ℝ) (hNc : ∀ i, Continuous (N i))
    (hNpos : ∀ i y, y ≠ 0 → 0 < N i y) (e : ι → ℝ) (he : ∀ i, 0 < e i)
    (hNhom : ∀ i (c : F) y, N i (c • y) = absF c ^ e i * N i y) (α β : ι → ℝ)
    (hβ : ∀ i, 0 < β i) (s : Finset ι) {V : Type u} [NormedAddCommGroup V] [NormedSpace F V]
    [FiniteDimensional F V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (π : ∀ i, V →ₗ[F] E i)
    (hcond : ∀ J ⊆ s, J.Nonempty →
      -(Module.finrank F (LinearMap.range (LinearMap.pi fun j : J => π j)) : ℝ) ≤
        ∑ j ∈ J, e j * α j)
    {K : Set V} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∫⁻ v in K, ENNReal.ofReal (∏ i ∈ s, N i (π i v) ^ (α i + σ * β i)) ∂μ ≤
        ENNReal.ofReal (C / σ ^ s.card) := by
  classical
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : CompleteSpace F := complete_of_proper
  have hN0 : ∀ i y, 0 ≤ N i y := by
    intro i y
    by_cases hy : y = 0
    · have := hNhom i 0 y
      rw [zero_smul, absF_zero, Real.zero_rpow (he i).ne', zero_mul, ← hy] at this
      rw [this]
    · exact (hNpos i y hy).le
  have hNz : ∀ i, N i 0 = 0 := fun i => by
    have := hNhom i 0 0
    rwa [zero_smul, absF_zero, Real.zero_rpow (he i).ne', zero_mul] at this
  induction s using Finset.strongInduction generalizing V with
  | H s ih =>
  -- the case of trivial common kernel
  have caseA : ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace F W] [FiniteDimensional F W]
      [MeasurableSpace W] [BorelSpace W] (μW : Measure W) [μW.IsAddHaarMeasure]
      (ρ : ∀ i, W →ₗ[F] E i), (∀ J ⊆ s, J.Nonempty →
        -(Module.finrank F (LinearMap.range (LinearMap.pi fun j : J => ρ j)) : ℝ) ≤
          ∑ j ∈ J, e j * α j) →
      (∀ w, (∀ i ∈ s, ρ i w = 0) → w = 0) → ∀ {K : Set W}, IsCompact K →
      ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
        ∫⁻ w in K, ENNReal.ofReal (∏ i ∈ s, N i (ρ i w) ^ (α i + σ * β i)) ∂μW ≤
          ENNReal.ofReal (C / σ ^ s.card) := by
    intro W _ _ _ _ _ μW _ ρ hc hker K hK
    haveI : ProperSpace W := FiniteDimensional.proper F W
    have hNcont : ∀ i, Continuous fun w => N i (ρ i w) := fun i =>
      (hNc i).comp (ρ i).continuous_of_finiteDimensional
    have hKfin : μW K < ∞ := hK.measure_lt_top
    -- the trivial cases: `s = ∅`, or `W = 0`; then the integrand is at most `1`
    have htriv : (∀ σ : ℝ, ∀ w ∈ K, ∏ i ∈ s, N i (ρ i w) ^ (α i + σ * β i) ≤ 1) →
        ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
          ∫⁻ w in K, ENNReal.ofReal (∏ i ∈ s, N i (ρ i w) ^ (α i + σ * β i)) ∂μW ≤
            ENNReal.ofReal (C / σ ^ s.card) := by
      intro h1
      refine ⟨(μW K).toReal, fun σ hσ0 hσ1 => ?_⟩
      calc ∫⁻ w in K, ENNReal.ofReal (∏ i ∈ s, N i (ρ i w) ^ (α i + σ * β i)) ∂μW
          ≤ ∫⁻ _ in K, 1 ∂μW := by
            refine setLIntegral_mono' hK.measurableSet fun w hw => ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (h1 σ w hw)
        _ = ENNReal.ofReal ((μW K).toReal) := by
            rw [setLIntegral_const, one_mul, ENNReal.ofReal_toReal hKfin.ne]
        _ ≤ ENNReal.ofReal ((μW K).toReal / σ ^ s.card) := by
            refine ENNReal.ofReal_le_ofReal ?_
            simpa using div_pow_le_div_pow_of_le ENNReal.toReal_nonneg hσ0 hσ1
              (Nat.zero_le s.card)
    rcases s.eq_empty_or_nonempty with hs | hs
    · exact htriv fun σ w _ => by simp [hs]
    rcases subsingleton_or_nontrivial W with hW | hW
    · refine htriv fun σ w _ => ?_
      rw [Subsingleton.elim w 0]
      refine Finset.prod_le_one₀ (fun i _ => ?_) fun i _ => ?_
      · rw [map_zero, hNz]; exact Real.rpow_nonneg le_rfl _
      · rw [map_zero, hNz]; exact Real.zero_rpow_le_one _
    -- the main case
    set f : ℝ → W → ℝ := fun σ w => ∏ i ∈ s, N i (ρ i w) ^ (α i + σ * β i) with hfdef
    have hf0 : ∀ σ w, 0 ≤ f σ w := fun σ w =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hN0 _ _) _
    -- (a) bounds on compact sets avoiding `0`, from the induction hypothesis
    have hloc : ∀ v₀ : W, v₀ ≠ 0 → ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
        ∫⁻ w in closedBall v₀ ε, ENNReal.ofReal (f σ w) ∂μW ≤
          ENNReal.ofReal (C / σ ^ (s.card - 1)) := by
      intro v₀ hv₀
      set t := s.filter (fun i => ρ i v₀ = 0)
      set S' := s.filter (fun i => ¬ ρ i v₀ = 0)
      have hts : t ⊂ s := by
        rw [Finset.filter_ssubset]
        by_contra h
        push Not at h
        exact hv₀ (hker v₀ h)
      have htcard : t.card ≤ s.card - 1 := by
        have := Finset.card_lt_card hts
        omega
      set U : Set W := ⋂ i ∈ S', {w | ρ i w ≠ 0}
      have hUo : IsOpen U := isOpen_biInter_finset fun i _ =>
        isOpen_ne_fun (ρ i).continuous_of_finiteDimensional continuous_const
      have hv₀U : v₀ ∈ U := by
        simp only [U, mem_iInter, mem_ofPred_eq]
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo v₀ hv₀U
      set K₀ := closedBall v₀ (ε / 2)
      have hK₀U : K₀ ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hball
      obtain ⟨C₁, hC₁⟩ := ih t hts μW ρ (fun J hJ hJne =>
        hc J (hJ.trans (Finset.filter_subset _ _)) hJne) (isCompact_closedBall v₀ (ε / 2))
      set g : ℝ × W → ℝ := fun p => ∏ i ∈ S', N i (ρ i p.2) ^ (α i + p.1 * β i)
      have hgc : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ K₀) := by
        refine continuousOn_finsetProd _ fun i hi p hp => ?_
        have hwU := hK₀U hp.2
        simp only [U, mem_iInter, mem_ofPred_eq] at hwU
        refine ContinuousAt.continuousWithinAt ?_
        exact ContinuousAt.rpow ((hNcont i).continuousAt.comp continuous_snd.continuousAt)
          ((continuous_const.add (continuous_fst.mul continuous_const)).continuousAt)
          (Or.inl (hNpos i _ (hwU i hi)).ne')
      obtain ⟨B, hB⟩ :=
        (isCompact_Icc.prod (isCompact_closedBall v₀ (ε / 2))).exists_bound_of_continuousOn hgc
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, v₀) ⟨⟨le_rfl, zero_le_one⟩,
        mem_closedBall_self (half_pos hε).le⟩)
      refine ⟨ε / 2, half_pos hε, B * max C₁ 0, mul_nonneg hB0 (le_max_right _ _),
        fun σ hσ0 hσ1 => ?_⟩
      have hpt : ∀ w ∈ K₀, ENNReal.ofReal (f σ w) ≤
          ENNReal.ofReal B * ENNReal.ofReal (∏ i ∈ t, N i (ρ i w) ^ (α i + σ * β i)) := by
        intro w hw
        have hsplit : f σ w = (∏ i ∈ t, N i (ρ i w) ^ (α i + σ * β i)) * g (σ, w) :=
          (Finset.prod_filter_mul_prod_filter_not s (fun i => ρ i v₀ = 0) _).symm
        have hg : g (σ, w) ≤ B := (le_abs_self _).trans
          (by simpa using hB (σ, w) ⟨⟨hσ0.le, hσ1⟩, hw⟩)
        rw [hsplit, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
          Real.rpow_nonneg (hN0 _ _) _), mul_comm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hg) _
      calc ∫⁻ w in K₀, ENNReal.ofReal (f σ w) ∂μW
          ≤ ∫⁻ w in K₀, ENNReal.ofReal B *
              ENNReal.ofReal (∏ i ∈ t, N i (ρ i w) ^ (α i + σ * β i)) ∂μW :=
            setLIntegral_mono' measurableSet_closedBall hpt
        _ = ENNReal.ofReal B * ∫⁻ w in K₀,
              ENNReal.ofReal (∏ i ∈ t, N i (ρ i w) ^ (α i + σ * β i)) ∂μW :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal (max C₁ 0 / σ ^ t.card) := by
            gcongr
            exact (hC₁ σ hσ0 hσ1).trans (ENNReal.ofReal_le_ofReal
              (div_le_div_of_nonneg_right (le_max_left _ _) (pow_pos hσ0 _).le))
        _ ≤ ENNReal.ofReal (B * max C₁ 0 / σ ^ (s.card - 1)) := by
            rw [← ENNReal.ofReal_mul hB0, mul_div_assoc]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (div_pow_le_div_pow_of_le (le_max_right _ _) hσ0 hσ1 htcard) hB0)
    have hshellB : ∀ L : Set W, IsCompact L → L ⊆ {0}ᶜ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
          ∫⁻ w in L, ENNReal.ofReal (f σ w) ∂μW ≤ ENNReal.ofReal (C / σ ^ (s.card - 1)) := by
      intro L hL hL0
      choose! ε hε C hC0 hC using hloc
      obtain ⟨T, hTL, hcov⟩ := hL.elim_nhds_subcover (fun v => closedBall v (ε v))
        fun v hv => closedBall_mem_nhds v (hε v (hL0 hv))
      refine ⟨∑ v ∈ T, C v, Finset.sum_nonneg fun v hv => hC0 v (hL0 (hTL v hv)),
        fun σ hσ0 hσ1 => ?_⟩
      calc ∫⁻ w in L, ENNReal.ofReal (f σ w) ∂μW
          ≤ ∫⁻ w in ⋃ v : T, closedBall (v : W) (ε v), ENNReal.ofReal (f σ w) ∂μW :=
            lintegral_mono_set (by simpa [Set.iUnion_subtype] using hcov)
        _ ≤ ∑' v : T, ∫⁻ w in closedBall (v : W) (ε v), ENNReal.ofReal (f σ w) ∂μW :=
            lintegral_iUnion_le _ _
        _ = ∑ v ∈ T, ∫⁻ w in closedBall v (ε v), ENNReal.ofReal (f σ w) ∂μW := by
            rw [tsum_fintype, Finset.sum_coe_sort T
              (fun v => ∫⁻ w in closedBall v (ε v), ENNReal.ofReal (f σ w) ∂μW)]
        _ ≤ ∑ v ∈ T, ENNReal.ofReal (C v / σ ^ (s.card - 1)) :=
            Finset.sum_le_sum fun v hv => hC v (hL0 (hTL v hv)) σ hσ0 hσ1
        _ = ENNReal.ofReal ((∑ v ∈ T, C v) / σ ^ (s.card - 1)) := by
            rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun v hv =>
              div_nonneg (hC0 v (hL0 (hTL v hv))) (pow_pos hσ0 _).le]
    -- (b) homogeneity and the shells
    set Bs := ∑ i ∈ s, e i * β i with hBs
    have hBpos : 0 < Bs := Finset.sum_pos (fun i _ => mul_pos (he i) (hβ i)) hs
    set κ : ℝ → ℝ := fun σ => ∑ i ∈ s, e i * (α i + σ * β i) with hκdef
    have hhom : ∀ σ (c : F), c ≠ 0 → ∀ w, ENNReal.ofReal (f σ (c • w)) =
        ENNReal.ofReal (absF c ^ κ σ) * ENNReal.ofReal (f σ w) := by
      intro σ c hc w
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (absF_nonneg _) _)]
      congr 1
      simp only [hfdef, hκdef, map_smul, hNhom]
      rw [Real.rpow_sum_of_pos (absF_pos hc), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (absF_nonneg _) _) (hN0 _ _),
        ← Real.rpow_mul (absF_nonneg _)]
    have hdim : (Module.finrank F W : ℝ) =
        Module.finrank F (LinearMap.range (LinearMap.pi fun j : s => ρ j)) := by
      have hk : LinearMap.ker (LinearMap.pi fun j : s => ρ j) = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker] at hw
        rw [Submodule.mem_bot]
        exact hker w fun i hi => congrFun hw ⟨i, hi⟩
      have := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi fun j : s => ρ j)
      rw [hk, finrank_bot, add_zero] at this
      rw [this]
    have hexp : ∀ σ, σ * Bs ≤ (Module.finrank F W : ℝ) + κ σ := by
      intro σ
      have h := hc s subset_rfl hs
      have : κ σ = ∑ i ∈ s, e i * α i + σ * Bs := by
        simp only [hκdef, hBs, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [this, hdim]
      linarith
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one F
    have hϖ : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
    set q := absF ϖ
    have hq0 : 0 < q := absF_pos hϖ
    have hq1 : q < 1 := absF_lt_one_of_norm_lt_one hϖ1
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    set ρ₀ := max r 1
    have hρ₀ : 0 < ρ₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hKρ : K ⊆ closedBall 0 ρ₀ := hr.trans (closedBall_subset_closedBall (le_max_left _ _))
    set R : Set W := closedBall 0 ρ₀ \ ball 0 (‖ϖ‖ * ρ₀)
    have hRc : IsCompact R := (isCompact_closedBall 0 ρ₀).diff isOpen_ball
    have hR0 : R ⊆ {0}ᶜ := by
      intro x hx h
      rw [mem_singleton_iff] at h
      exact hx.2 (by rw [h]; exact mem_ball_self (mul_pos hϖ0 hρ₀))
    obtain ⟨CR, hCR0, hCR⟩ := hshellB R hRc hR0
    set L := -Real.log q
    set A := Real.exp (Bs * L) / (Bs * L)
    have hL : 0 < L := by
      have := Real.log_neg hq0 hq1
      simp only [L]
      linarith
    have hA : 0 ≤ A := div_nonneg (Real.exp_pos _).le (mul_pos hBpos hL).le
    refine ⟨A * CR, fun σ hσ0 hσ1 => ?_⟩
    have hqσ : q ^ ((Module.finrank F W : ℝ) + κ σ) ≤ q ^ (σ * Bs) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (hexp σ)
    have hqσ1 : q ^ (σ * Bs) < 1 := Real.rpow_lt_one hq0.le hq1 (mul_pos hσ0 hBpos)
    have hinv : (1 - ENNReal.ofReal (q ^ ((Module.finrank F W : ℝ) + κ σ)))⁻¹ ≤
        ENNReal.ofReal (A / σ) := by
      calc (1 - ENNReal.ofReal (q ^ ((Module.finrank F W : ℝ) + κ σ)))⁻¹
          ≤ (1 - ENNReal.ofReal (q ^ (σ * Bs)))⁻¹ := by
            gcongr
        _ = ENNReal.ofReal ((1 - q ^ (σ * Bs))⁻¹) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.rpow_nonneg hq0.le _),
              ENNReal.ofReal_inv_of_pos (by linarith)]
        _ ≤ ENNReal.ofReal (A / σ) :=
            ENNReal.ofReal_le_ofReal (one_sub_rpow_inv_le hq0 hq1 hBpos hσ0 hσ1)
    have hcard : σ * σ ^ (s.card - 1) = σ ^ s.card := by
      rw [← pow_succ']
      congr 1
      have := hs.card_pos
      omega
    calc ∫⁻ w in K, ENNReal.ofReal (f σ w) ∂μW
        ≤ ∫⁻ w in closedBall 0 ρ₀, ENNReal.ofReal (f σ w) ∂μW := lintegral_mono_set hKρ
      _ ≤ (1 - ENNReal.ofReal (q ^ ((Module.finrank F W : ℝ) + κ σ)))⁻¹ *
            ∫⁻ w in R, ENNReal.ofReal (f σ w) ∂μW :=
          lintegral_closedBall_le_of_homogeneous μW (hhom σ) hϖ0 hϖ1 hρ₀
      _ ≤ ENNReal.ofReal (A / σ) * ENNReal.ofReal (CR / σ ^ (s.card - 1)) :=
          mul_le_mul' hinv (hCR σ hσ0 hσ1)
      _ = ENNReal.ofReal (A * CR / σ ^ s.card) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hA hσ0.le), ← hcard]
          congr 1
          field_simp
  -- (c) reduction to a complement of the common kernel
  haveI : ProperSpace V := FiniteDimensional.proper F V
  set Kr : Submodule F V := ⨅ i ∈ s, LinearMap.ker (π i)
  have hKr : ∀ k ∈ Kr, ∀ i ∈ s, π i k = 0 := by
    intro k hk i hi
    simp only [Kr, Submodule.mem_iInf, LinearMap.mem_ker] at hk
    exact hk i hi
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Kr
  letI : MeasurableSpace C := borel C
  haveI : BorelSpace C := ⟨rfl⟩
  letI : MeasurableSpace Kr := borel Kr
  haveI : BorelSpace Kr := ⟨rfl⟩
  haveI : ProperSpace C := FiniteDimensional.proper F C
  haveI : ProperSpace Kr := FiniteDimensional.proper F Kr
  set ρ : ∀ i, C →ₗ[F] E i := fun i => (π i).comp C.subtype
  have hcondC : ∀ J ⊆ s, J.Nonempty →
      -(Module.finrank F (LinearMap.range (LinearMap.pi fun j : J => ρ j)) : ℝ) ≤
        ∑ j ∈ J, e j * α j := by
    intro J hJ hJne
    have hrange : LinearMap.range (LinearMap.pi fun j : J => ρ j) =
        LinearMap.range (LinearMap.pi fun j : J => π j) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      · rintro _ ⟨v, rfl⟩
        have hv : v ∈ Kr ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
        obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
        refine ⟨⟨c, hc⟩, ?_⟩
        funext j
        simp [ρ, hKr k hk j (hJ j.2)]
    rw [hrange]
    exact hcond J hJ hJne
  have hkerC : ∀ c : C, (∀ i ∈ s, ρ i c = 0) → c = 0 := by
    intro c hc
    have h1 : (c : V) ∈ Kr := by
      simp only [Kr, Submodule.mem_iInf, LinearMap.mem_ker]
      exact hc
    have h2 : (c : V) ∈ Kr ⊓ C := ⟨h1, c.2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  set P : V ≃L[F] C × Kr :=
    (Submodule.prodEquivOfIsCompl C Kr hC.symm).symm.toContinuousLinearEquiv
  have hP : ∀ v, v = ((P v).1 : V) + ((P v).2 : V) := by
    intro v
    have := (Submodule.prodEquivOfIsCompl C Kr hC.symm).apply_symm_apply v
    rw [Submodule.coe_prodEquivOfIsCompl'] at this
    exact this.symm
  have hfP : ∀ σ v, ∏ i ∈ s, N i (π i v) ^ (α i + σ * β i) =
      ∏ i ∈ s, N i (ρ i (P v).1) ^ (α i + σ * β i) := by
    intro σ v
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [ρ, LinearMap.comp_apply, Submodule.subtype_apply]
    conv_lhs => rw [hP v]
    rw [map_add, hKr _ (P v).2.2 i hi, add_zero]
  have hK' : IsCompact (P '' K) := hK.image P.continuous
  set K₁ : Set C := Prod.fst '' (P '' K)
  set K₂ : Set Kr := Prod.snd '' (P '' K)
  have hK₁ : IsCompact K₁ := hK'.image continuous_fst
  have hK₂ : IsCompact K₂ := hK'.image continuous_snd
  set μC : Measure C := Measure.addHaar
  set μK : Measure Kr := Measure.addHaar
  obtain ⟨C₁, hC₁⟩ := caseA μC ρ hcondC hkerC hK₁
  haveI : (μ.map P).IsAddHaarMeasure := P.isAddHaarMeasure_map μ
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, μ.map P = a • μC.prod μK :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hK₂fin : μK K₂ < ∞ := hK₂.measure_lt_top
  refine ⟨a * max C₁ 0 * (μK K₂).toReal, fun σ hσ0 hσ1 => ?_⟩
  set g : C → ℝ≥0∞ := fun c => ENNReal.ofReal (∏ i ∈ s, N i (ρ i c) ^ (α i + σ * β i))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (Finset.measurable_prod s fun i _ =>
    ((hNc i).comp (ρ i).continuous_of_finiteDimensional).measurable.pow_const _)
  have hsub : K ⊆ P ⁻¹' (K₁ ×ˢ K₂) := fun v hv =>
    ⟨⟨P v, mem_image_of_mem P hv, rfl⟩, ⟨P v, mem_image_of_mem P hv, rfl⟩⟩
  calc ∫⁻ v in K, ENNReal.ofReal (∏ i ∈ s, N i (π i v) ^ (α i + σ * β i)) ∂μ
      ≤ ∫⁻ v in P ⁻¹' (K₁ ×ˢ K₂), (fun z : C × Kr => g z.1) (P v) ∂μ := by
        simp_rw [hfP σ]
        exact lintegral_mono_set hsub
    _ = ∫⁻ z in K₁ ×ˢ K₂, g z.1 ∂(μ.map P) :=
        (setLIntegral_map (hK₁.measurableSet.prod hK₂.measurableSet) (hgm.comp measurable_fst)
          P.continuous.measurable).symm
    _ = (a : ℝ≥0∞) * ∫⁻ z in K₁ ×ˢ K₂, g z.1 ∂(μC.prod μK) := by
        rw [ha, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    _ = (a : ℝ≥0∞) * ((∫⁻ c in K₁, g c ∂μC) * μK K₂) := by
        rw [← Measure.prod_restrict]
        have h := lintegral_prod_mul (μ := μC.restrict K₁) (ν := μK.restrict K₂)
          hgm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
        simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
        rw [h]
    _ ≤ (a : ℝ≥0∞) * (ENNReal.ofReal (max C₁ 0 / σ ^ s.card) *
          ENNReal.ofReal (μK K₂).toReal) := by
        rw [ENNReal.ofReal_toReal hK₂fin.ne]
        gcongr
        exact (hC₁ σ hσ0 hσ1).trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (le_max_left _ _) (pow_pos hσ0 _).le))
    _ = ENNReal.ofReal (a * max C₁ 0 * (μK K₂).toReal / σ ^ s.card) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (div_nonneg (le_max_right _ _)
          (pow_pos hσ0 _).le), ← ENNReal.ofReal_mul a.coe_nonneg]
        congr 1
        ring

/-- **BP Astérisque 418, Lemma B.1.2(ii), limit form** (p. 281, there stated without proof; in
the setting of `exists_lintegral_prod_gauge_rpow_le`): for `φ` bounded on a compact `K` and
`d > |s|`, `σ^d ∫_K φ(v) ∏_{i∈s} N_i(π_i v)^{α_i + σβ_i} dμ(v) → 0` as `σ → 0⁺`. -/
theorem tendsto_rpow_mul_setIntegral_prod_gauge_rpow (N : ∀ i, E i → ℝ)
    (hNc : ∀ i, Continuous (N i)) (hNpos : ∀ i y, y ≠ 0 → 0 < N i y) (e : ι → ℝ)
    (he : ∀ i, 0 < e i) (hNhom : ∀ i (c : F) y, N i (c • y) = absF c ^ e i * N i y)
    (α β : ι → ℝ) (hβ : ∀ i, 0 < β i) (s : Finset ι) {V : Type u} [NormedAddCommGroup V]
    [NormedSpace F V] [FiniteDimensional F V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (π : ∀ i, V →ₗ[F] E i)
    (hcond : ∀ J ⊆ s, J.Nonempty →
      -(Module.finrank F (LinearMap.range (LinearMap.pi fun j : J => π j)) : ℝ) ≤
        ∑ j ∈ J, e j * α j)
    {K : Set V} (hK : IsCompact K) {φ : V → ℂ} {B : ℝ} (hφ : ∀ v ∈ K, ‖φ v‖ ≤ B) {d : ℝ}
    (hd : (s.card : ℝ) < d) :
    Tendsto (fun σ : ℝ => ((σ ^ d : ℝ) : ℂ) *
        ∫ v in K, φ v * ((∏ i ∈ s, N i (π i v) ^ (α i + σ * β i) : ℝ) : ℂ) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_lintegral_prod_gauge_rpow_le N hNc hNpos e he hNhom α β hβ s μ π
    hcond hK
  have hN0 : ∀ i y, 0 ≤ N i y := by
    intro i y
    by_cases hy : y = 0
    · have := hNhom i 0 y
      rw [zero_smul, absF_zero, Real.zero_rpow (he i).ne', zero_mul, ← hy] at this
      rw [this]
    · exact (hNpos i y hy).le
  set B' := max B 0
  set C' := max C 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hC' : 0 ≤ C' := le_max_right _ _
  have hlim : Tendsto (fun σ : ℝ => B' * C' * σ ^ (d - s.card)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (d - s.card) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h
    simpa using (h.const_mul (B' * C')).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT one_pos] with σ ⟨hσ0, hσ1⟩
  have hint : ‖∫ v in K, φ v * ((∏ i ∈ s, N i (π i v) ^ (α i + σ * β i) : ℝ) : ℂ) ∂μ‖ ≤
      B' * C' / σ ^ s.card := by
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (mul_nonneg hB' hC') (pow_pos hσ0 _).le) ?_)
    calc ∫⁻ v in K, ENNReal.ofReal
          ‖φ v * ((∏ i ∈ s, N i (π i v) ^ (α i + σ * β i) : ℝ) : ℂ)‖ ∂μ
        ≤ ∫⁻ v in K, ENNReal.ofReal B' *
            ENNReal.ofReal (∏ i ∈ s, N i (π i v) ^ (α i + σ * β i)) ∂μ := by
          refine setLIntegral_mono' hK.measurableSet fun v hv => ?_
          have hprod : 0 ≤ ∏ i ∈ s, N i (π i v) ^ (α i + σ * β i) :=
            Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hN0 _ _) _
          rw [← ENNReal.ofReal_mul hB', norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hprod]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            ((hφ v hv).trans (le_max_left _ _)) hprod)
      _ = ENNReal.ofReal B' * ∫⁻ v in K,
            ENNReal.ofReal (∏ i ∈ s, N i (π i v) ^ (α i + σ * β i)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal B' * ENNReal.ofReal (C' / σ ^ s.card) := by
          gcongr
          exact (hC σ hσ0 hσ1).trans (ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right (le_max_left _ _) (pow_pos hσ0 _).le))
      _ = ENNReal.ofReal (B' * C' / σ ^ s.card) := by
          rw [← ENNReal.ofReal_mul hB', mul_div_assoc]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hσ0.le _)]
  calc σ ^ d * ‖∫ v in K, φ v * ((∏ i ∈ s, N i (π i v) ^ (α i + σ * β i) : ℝ) : ℂ) ∂μ‖
      ≤ σ ^ d * (B' * C' / σ ^ s.card) :=
        mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hσ0.le _)
    _ = B' * C' * σ ^ (d - s.card) := by
        rw [Real.rpow_sub hσ0, Real.rpow_natCast]
        ring

end Gauge

end GSpinGGP
