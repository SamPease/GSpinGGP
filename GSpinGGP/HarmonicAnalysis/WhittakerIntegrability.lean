/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceTopology
import GSpinGGP.Foundations.GLIwasawa
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.Foundations.UnitriangularHaar
import GSpinGGP.Foundations.ValueGroup
import GSpinGGP.Foundations.WeilQuotient
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import GSpinGGP.Literature.GLWhittaker
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Algebra.InfiniteSum.PiProd
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

/-!
# Convergence of integrals of Whittaker functions over `N_n \ GL_n`

Let `μ` be a tempered representation of `GL_{n+1}(F)`, `F` a `p`-adic field, and `W` a function in
its Whittaker model.  If `Θ` is a function on `N_n(F)\GL_n(F)` with
`|Θ(ak)| ≤ C δ_B(a)^{1/2} (1 + ∑ |log |a_i||)^N` for `a` diagonal and `k` in a compact subgroup `K`
with `GL_n(F) = B(F) K`, then `∫ |W(γ) Θ(γ)| dγ < ∞` over `N_n(F)\GL_n(F)`
(`lintegral_whittakerFn_mul_lt_top_of_iwasawa`; `lintegral_whittakerFn_mul_lt_top` is the case
`K = GL_n(𝒪)`).

This is the usual majorization (Waldspurger, arXiv:0904.0314, Lemme 3.6 and its proof): by
Lemme 3.7(i) the integrand at `ak` is at most
`δ_B(a) |det a|^{1/2} (1 + ∑ |log |a_i||)^{N'}`, supported on `|a_i| ≤ B`; the factor `δ_B(a)`
cancels the modulus of the quotient measure, and the sum over `a` modulo units is a product of
geometric series with polynomial factors.

* `exists_measure_mk_diagonal_mul_le`: the image of `aΩ` in `N_n(F)\GL_n(F)` has volume at most
  `D δ_B(a)⁻¹`, for `Ω` compact.  Valid over every local field.
* `exists_norm_whittakerFn_leftCornerGL_le`: Lemme 3.7(i) on `GL_n(F)`, uniformly in `k ∈ K`.
* `lintegral_out_lt_top_of_diagonal_mul_le`: the integration step, for an arbitrary invariant
  function with the resulting bound on `T K`.

*The three cases.*  Non-archimedean, because Lemme 3.7(i) of the source is; the volume bound is
stated for every local field.  Real counterpart of the convergence theorem: R. Beuzart-Plessis,
Astérisque 418 (2020), (7.4.17), pp. 177–178, by his Lemma B.2.1, p. 282, in place of Lemme 3.7(i).
-/

noncomputable section

open MeasureTheory TauCeti Matrix Topology
open scoped ENNReal Pointwise

namespace GSpinGGP

/-! ## Volumes in the quotient by the upper unitriangular group -/

section Volume

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {n : ℕ}
  [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]

/-- **Volumes in `N_n(F)\GL_n(F)`**: for `Ω` compact, the image of `aΩ` has measure at most
`D δ_B(a)⁻¹`, with `D` finite and independent of the diagonal matrix `a`. -/
theorem exists_measure_mk_diagonal_mul_le {ν : Measure (GL (Fin n) F)} [ν.IsHaarMeasure]
    (μU : Measure ↥(upperUnitriangularGroup (Fin n) F)) [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin n) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin n) F).subtype ν μU m)
    {Ω : Set (GL (Fin n) F)} (hΩ : IsCompact Ω) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ a : Fin n → Fˣ,
      m (CosetSpace.mk _ '' ((GeneralLinearGroup.diagonal a * ·) '' Ω)) ≤
        D * ENNReal.ofReal (diagModulus a)⁻¹ := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hemb : IsClosedEmbedding (upperUnitriangularGroup (Fin n) F).subtype :=
    (isClosed_upperUnitriangularGroup _ _).isClosedEmbedding_subtypeVal
  have := isMulRightInvariant_unitriangular μU
  have := hemb.locallyCompactSpace
  have := secondCountableTopology_GL F (Fin n)
  have := hemb.isEmbedding.secondCountableTopology
  -- `S` is a compact neighbourhood of `1` in `N_n(F)`; then `D = ν(SΩ) / μU(S)`
  obtain ⟨S, hS, hS1⟩ := exists_compact_mem_nhds (1 : ↥(upperUnitriangularGroup (Fin n) F))
  have hS0 : μU S ≠ 0 := (Measure.measure_pos_of_mem_nhds μU hS1).ne'
  have hSΩ : IsCompact ((upperUnitriangularGroup (Fin n) F).subtype '' S * Ω) :=
    (hS.image hemb.continuous).mul hΩ
  refine ⟨ν ((upperUnitriangularGroup (Fin n) F).subtype '' S * Ω) * (μU S)⁻¹,
    ENNReal.mul_ne_top hSΩ.measure_lt_top.ne (ENNReal.inv_ne_top.2 hS0), fun a => ?_⟩
  set E := (GeneralLinearGroup.diagonal a * ·) ''
    ((upperUnitriangularGroup (Fin n) F).subtype '' S * Ω) with hE
  have hEc : IsCompact E := hSΩ.image (continuous_const_mul _)
  have hν : ν E = ν ((upperUnitriangularGroup (Fin n) F).subtype '' S * Ω) := by
    rw [hE, Set.image_mul_left, measure_preimage_mul]
  set f := E.indicator (1 : GL (Fin n) F → ℝ≥0∞) with hf
  have hfm : Measurable f := measurable_one.indicator hEc.measurableSet
  set Φ : CosetSpace (upperUnitriangularGroup (Fin n) F).subtype → ℝ≥0∞ := fun q =>
    ∫⁻ s, f ((upperUnitriangularGroup (Fin n) F).subtype s * CosetSpace.out _ q) ∂μU with hΦ
  -- over the image of `aΩ`, the fibre of `E = a S Ω` contains `a S a⁻¹`
  have hfib : CosetSpace.mk _ '' ((GeneralLinearGroup.diagonal a * ·) '' Ω) ⊆
      {q | ENNReal.ofReal (diagModulus a) * μU S ≤ Φ q} := by
    rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    have hc : IsCompact (UpperUnitriangularGroup.diagGLConj (R := F) a '' S) :=
      hS.image (continuous_diagGLConj a)
    refine Set.mem_ofPred_eq.mpr (le_of_le_of_eq ?_ (lintegral_fibre_out_mk _ μU f _).symm)
    rw [← haar_diagGLConj_image μU a S, ← lintegral_indicator_one hc.measurableSet]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ UpperUnitriangularGroup.diagGLConj (R := F) a '' S
    · obtain ⟨s₀, hs₀, rfl⟩ := hs
      have hmem : (upperUnitriangularGroup (Fin n) F).subtype
          (UpperUnitriangularGroup.diagGLConj a s₀) * (GeneralLinearGroup.diagonal a * ω) ∈ E := by
        refine ⟨s₀ * ω, Set.mul_mem_mul ⟨s₀, hs₀, rfl⟩ hω, ?_⟩
        rw [Subgroup.subtype_apply, UpperUnitriangularGroup.coe_diagGLConj_apply]
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [hf, Set.indicator_of_mem hmem, Pi.one_apply]
      exact Set.indicator_le_self' (fun _ _ => zero_le) _
    · rw [Set.indicator_of_notMem hs]
      exact zero_le
  have hδ := diagModulus_pos a
  -- hence `δ_B(a) μU(S) m(image of aΩ) ≤ ν(E) = ν(SΩ)` by Markov and the Weil formula
  have key : ENNReal.ofReal (diagModulus a) * μU S *
      m (CosetSpace.mk _ '' ((GeneralLinearGroup.diagonal a * ·) '' Ω)) ≤ ν E := by
    refine (mul_le_mul_right (measure_mono hfib) _).trans
      ((mul_meas_ge_le_lintegral (measurable_lintegral_fibre hemb hfm) _).trans_eq ?_)
    rw [← hm.lintegral_eq_of_measurable hemb hfm, hf, lintegral_indicator_one hEc.measurableSet]
  -- divide by `δ_B(a) μU(S)`, which is neither `0` nor `∞`
  rw [ENNReal.ofReal_inv_of_pos hδ, ← hν, mul_assoc, ← ENNReal.mul_inv (Or.inl hS0)
    (Or.inl hS.measure_lt_top.ne), ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le]
  · rwa [mul_comm, mul_comm (μU S)]
  · exact Or.inl (mul_ne_zero hS0 (ENNReal.ofReal_pos.2 hδ).ne')
  · exact Or.inl (ENNReal.mul_ne_top hS.measure_lt_top.ne ENNReal.ofReal_ne_top)

omit [LocalField F] [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] in
/-- The image of a compact set in `N_n(F)\GL_n(F)` is measurable. -/
private theorem measurableSet_mk_image {Ω : Set (GL (Fin n) F)} (hΩ : IsCompact Ω) :
    MeasurableSet (CosetSpace.mk (upperUnitriangularGroup (Fin n) F).subtype '' Ω) :=
  (hΩ.image (CosetSpace.continuous_mk _)).measurableSet

end Volume

/-! ## The series -/

private theorem one_add_abs_log_pow_le (ρ : ℝ) (k : ℕ) :
    1 + |Real.log (ρ ^ k)| ≤ (1 + |Real.log ρ|) * ((k + 1 : ℕ) : ℝ) := by
  rw [Real.log_pow, abs_mul, Nat.abs_cast]
  push_cast
  nlinarith [abs_nonneg (Real.log ρ), Nat.cast_nonneg (α := ℝ) k]

/-- The series `∑_k ρ^{k/2} (1 + |log ρ^k|)^M` converges for `0 < ρ < 1`. -/
private theorem summable_sqrt_pow_mul_log {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (M : ℕ) :
    Summable fun k : ℕ => √(ρ ^ k) * (1 + |Real.log (ρ ^ k)|) ^ M := by
  have hr0 : 0 < √ρ := Real.sqrt_pos.2 h0
  have hr1 : ‖√ρ‖ < 1 := by
    rw [Real.norm_of_nonneg hr0.le, Real.sqrt_lt' one_pos, one_pow]
    exact h1
  have hs0 := summable_pow_mul_geometric_of_norm_lt_one M hr1
  have hs := ((summable_nat_add_iff 1).2 hs0).mul_left ((1 + |Real.log ρ|) ^ M * (√ρ)⁻¹)
  refine hs.of_nonneg_of_le
    (fun k => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) _)) fun k => ?_
  rw [Real.sqrt_pow h0.le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (one_add_abs_log_pow_le ρ k) M) (pow_nonneg hr0.le k)).trans_eq ?_
  rw [mul_pow, pow_succ (√ρ)]
  field_simp

/-- The value `f(l) = ρ^{l/2} (1 + |log ρ^l|)^M` if `ρ^l ≤ B`, and `0` otherwise. -/
private def seriesTerm (ρ B : ℝ) (M : ℕ) (l : ℤ) : ℝ :=
  if ρ ^ l ≤ B then √(ρ ^ l) * (1 + |Real.log (ρ ^ l)|) ^ M else 0

private theorem seriesTerm_nonneg {ρ : ℝ} (B : ℝ) (M : ℕ) (l : ℤ) : 0 ≤ seriesTerm ρ B M l := by
  unfold seriesTerm; positivity

/-- `∑_{l ∈ ℤ, ρ^l ≤ B} ρ^{l/2} (1 + |log ρ^l|)^M` converges for `0 < ρ < 1`. -/
private theorem summable_seriesTerm {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (B : ℝ) (M : ℕ) :
    Summable (seriesTerm ρ B M) := by
  refine Summable.of_nat_of_neg ((summable_sqrt_pow_mul_log h0 h1 M).of_nonneg_of_le
    (fun k => seriesTerm_nonneg B M k) fun k => ?_) ?_
  · simp only [seriesTerm, zpow_natCast]
    split_ifs
    exacts [le_rfl, by positivity]
  · -- only finitely many `l < 0` satisfy `ρ ^ l ≤ B`
    have h := (one_lt_inv₀ h0).2 h1
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B h
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ite_eq_right ?_
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, not_le]
    exact hN.trans_le (pow_le_pow_right₀ h.le (by simpa using hk))
/-- The summation step: a cover by sets `A l`, `l ∈ ℤ^n`, of measure at most `D δ(l)⁻¹`, on which
`f ≤ δ(l) c ∏ f(l_i)`. -/
private theorem lintegral_lt_top_of_cover {X : Type*} [MeasurableSpace X] {m : Measure X} {n : ℕ}
    {ρ B c : ℝ} {M : ℕ} (h0 : 0 < ρ) (h1 : ρ < 1) {A : (Fin n → ℤ) → Set X}
    (hA : ∀ l, MeasurableSet (A l)) (hcover : ⋃ l, A l = Set.univ) {D : ℝ≥0∞} (hD : D ≠ ∞)
    {δ : (Fin n → ℤ) → ℝ} (hδ : ∀ l, 0 < δ l) (hvol : ∀ l, m (A l) ≤ D * ENNReal.ofReal (δ l)⁻¹)
    {f : X → ℝ≥0∞} (hf : ∀ l, ∀ q ∈ A l, f q ≤
      ENNReal.ofReal (δ l) * ENNReal.ofReal (c * ∏ i, seriesTerm ρ B M (l i))) :
    ∫⁻ q, f q ∂m < ∞ := by
  have hint : ∀ l, ∫⁻ q in A l, f q ∂m ≤
      ENNReal.ofReal (c * ∏ i, seriesTerm ρ B M (l i)) * D := fun l => by
    refine (setLIntegral_mono' (hA l) (hf l)).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right (hvol l) _).trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (hδ l), mul_comm D, mul_comm (ENNReal.ofReal (δ l)),
      mul_assoc, ← mul_assoc (ENNReal.ofReal (δ l)),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (hδ l)).ne' ENNReal.ofReal_ne_top, one_mul]
  have hsum : Summable fun l : Fin n → ℤ => c * ∏ i, seriesTerm ρ B M (l i) :=
    (Summable.prod_pi_of_nonneg (fun _ => summable_seriesTerm h0 h1 B M) fun _ l =>
      seriesTerm_nonneg B M l).mul_left _
  have h2 := lintegral_iUnion_le (μ := m) A f
  have h3 : ∑' l : Fin n → ℤ, ∫⁻ q in A l, f q ∂m ≤
      ∑' l : Fin n → ℤ, ENNReal.ofReal (c * ∏ i, seriesTerm ρ B M (l i)) * D := tsum_le_tsum hint
  rw [hcover, Measure.restrict_univ] at h2
  rw [ENNReal.tsum_mul_right] at h3
  exact (h2.trans h3).trans_lt (ENNReal.mul_lt_top hsum.tsum_ofReal_lt_top hD.lt_top)

/-! ## Whittaker functions on `GL_n` -/

section Whittaker

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F] {n : ℕ}

omit [LocalField F] [IsUltrametricDist F] in
/-- `a ⊕ 1` for a diagonal matrix `a`. -/
private theorem leftCornerGL_diagonal (a : Fin n → Fˣ) :
    leftCornerGL (GeneralLinearGroup.diagonal a) 0 =
      GeneralLinearGroup.diagonal (Fin.snoc (α := fun _ => Fˣ) a 1) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

omit [LocalField F] [IsUltrametricDist F] in
/-- `u ⊕ 1` is upper unitriangular if and only if `u` is. -/
theorem leftCornerGL_mem_upperUnitriangularGroup_iff {u : GL (Fin n) F} :
    leftCornerGL u 0 ∈ upperUnitriangularGroup (Fin (n + 1)) F ↔
      u ∈ upperUnitriangularGroup (Fin n) F := by
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [UpperUnitriangularGroup.mem_iff] at hu ⊢
  · exact ⟨fun i j hij => (coe_leftCornerGL_castSucc_castSucc u 0 i j).symm.trans
      (hu.1 (Fin.castSucc_lt_castSucc_iff.2 hij)),
      fun i => (coe_leftCornerGL_castSucc_castSucc u 0 i i).symm.trans (hu.2 i.castSucc)⟩
  · refine ⟨fun i j hij => ?_, Fin.lastCases (by simp) fun i => by simpa using hu.2 i⟩
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    case cast.cast i j => simpa using hu.1 (Fin.castSucc_lt_castSucc_iff.1 hij)
    all_goals simp_all [Fin.le_last, not_lt_of_ge]

variable {ψ : NontrivialAddChar F} {μ : UnitaryRep (GL (Fin (n + 1)) F)}

omit [LocalField F] in
private theorem smoothAction_leftCornerGL_mul (g h : GL (Fin n) F) (e : ↥(smoothVectors μ)) :
    smoothAction μ (leftCornerGL (g * h) 0) e =
      smoothAction μ (leftCornerGL g 0) (smoothAction μ (leftCornerGL h 0) e) := by
  simp only [leftCornerGL_zero, map_mul, mul_apply_eq_comp]

omit [LocalField F] in
/-- The orbit map `g ↦ g e` of a smooth vector is locally constant. -/
theorem isLocallyConstant_smoothAction {n : ℕ} {μ : UnitaryRep (GL (Fin n) F)}
    (e : ↥(smoothVectors μ)) : IsLocallyConstant fun g => smoothAction μ g e := by
  obtain ⟨V, hV, hVe⟩ := (mem_smoothVectors_iff μ).1 e.property
  refine isLocallyConstant_of_mul_right_invariant hV fun x k hk => ?_
  rw [smoothAction, map_mul, mul_apply_eq_comp]
  exact congrArg _ (Subtype.ext (hVe k hk))

omit [LocalField F] in
/-- Whittaker functions are locally constant on `GL_{n+1}`. -/
theorem isLocallyConstant_whittakerFn (φ : Module.Dual ℂ ↥(smoothVectors μ))
    (e : ↥(smoothVectors μ)) : IsLocallyConstant (whittakerFn φ e) :=
  (isLocallyConstant_smoothAction e).comp φ

omit [LocalField F] in
/-- The restriction `g ↦ W(g ⊕ 1)` of a Whittaker function to `GL_n` is continuous. -/
theorem continuous_whittakerFn_leftCornerGL (φ : Module.Dual ℂ ↥(smoothVectors μ))
    (e : ↥(smoothVectors μ)) :
    Continuous fun g : GL (Fin n) F => whittakerFn φ e (leftCornerGL g 0) := by
  simpa only [Function.comp_def, leftCornerGL_zero] using
    (isLocallyConstant_whittakerFn φ e).continuous.comp (continuous_stabilizeGL (Nat.le_succ n))

omit [LocalField F] in
/-- `W(ug ⊕ 1) = ψ_n(u) W(g ⊕ 1)` for `u` upper unitriangular, `ψ_n` the generic character. -/
theorem whittakerFn_leftCornerGL_mul {φ : Module.Dual ℂ ↥(smoothVectors μ)}
    (hφ : φ ∈ whittakerForms ψ μ) (e : ↥(smoothVectors μ)) {u : GL (Fin n) F}
    (hu : leftCornerGL u 0 ∈ upperUnitriangularGroup (Fin (n + 1)) F) (g : GL (Fin n) F) :
    whittakerFn φ e (leftCornerGL (u * g) 0) =
      (glWhittakerChar ψ n ⟨_, hu⟩ : ℂ) * whittakerFn φ e (leftCornerGL g 0) := by
  rw [whittakerFn, smoothAction_leftCornerGL_mul]
  exact hφ ⟨_, hu⟩ _

omit [LocalField F] in
/-- `|W|` is left invariant under the upper unitriangular group. -/
private theorem norm_whittakerFn_leftCornerGL_mul {φ : Module.Dual ℂ ↥(smoothVectors μ)}
    (hφ : φ ∈ whittakerForms ψ μ) (e : ↥(smoothVectors μ)) {u : GL (Fin n) F}
    (hu : u ∈ upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    ‖whittakerFn φ e (leftCornerGL (u * g) 0)‖ = ‖whittakerFn φ e (leftCornerGL g 0)‖ := by
  rw [whittakerFn_leftCornerGL_mul hφ e (leftCornerGL_mem_upperUnitriangularGroup_iff.2 hu),
    norm_mul, Circle.norm_coe, one_mul]

omit [LocalField F] in
/-- The vectors `(k ⊕ 1) e`, `k ∈ K` compact, form a finite set. -/
private theorem exists_finset_smoothAction_mem {K : Subgroup (GL (Fin n) F)}
    (hK : IsCompact (K : Set (GL (Fin n) F))) (e : ↥(smoothVectors μ)) :
    ∃ s : Finset ↥(smoothVectors μ), ∀ k ∈ K, smoothAction μ (leftCornerGL k 0) e ∈ s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hfin := ((isLocallyConstant_smoothAction e).comp_continuous
    ((continuous_stabilizeGL (Nat.le_succ n)).comp
      (continuous_subtypeVal (p := (· ∈ K))))).range_finite
  exact ⟨hfin.toFinset, fun k hk => hfin.mem_toFinset.2
    ⟨⟨k, hk⟩, by simp only [Function.comp_apply, leftCornerGL_zero]⟩⟩

omit [IsUltrametricDist F] in
/-- If `|b_i| ≤ c |b_{i+1}|` for all `i` and `b_n = 1`, then `|b_i| ≤ c^n` (`c ≥ 1`). -/
private theorem absF_le_pow_of_ratio_le {c : ℝ} (hc : 1 ≤ c) {b : Fin (n + 1) → Fˣ}
    (hb : b (Fin.last n) = 1)
    (h : ∀ i : Fin n, absF (b i.castSucc : F) ≤ c * absF (b i.succ : F)) (i : Fin (n + 1)) :
    absF (b i : F) ≤ c ^ n := by
  have key : absF (b i : F) ≤ c ^ (n - i : ℕ) := by
    induction i using Fin.reverseInduction with
    | last => simp [hb, absF_one]
    | cast i ih =>
      refine (h i).trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq ?_)
      rw [← pow_succ']
      congr 1
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  exact key.trans (pow_le_pow_right₀ hc (Nat.sub_le _ _))

variable [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]

/-- **Lemme 3.7(i) on `GL_n(F)`, uniformly over a compact subgroup `K`**: for `a` diagonal and
`k ∈ K`, `|W(ak)| ≤ C (δ_B(a) |det a|)^{1/2} (1 + ∑ |log |a_i||)^R`, and `W(ak) = 0` unless
`|a_i| ≤ B` for all `i`. -/
theorem exists_norm_whittakerFn_leftCornerGL_le (hμ : IsTempered μ)
    {φ : Module.Dual ℂ ↥(smoothVectors μ)} (hφ : φ ∈ whittakerForms ψ μ)
    {K : Subgroup (GL (Fin n) F)} (hK : IsCompact (K : Set (GL (Fin n) F)))
    (e : ↥(smoothVectors μ)) :
    ∃ (R : ℕ) (B C : ℝ), 0 ≤ C ∧ ∀ a : Fin n → Fˣ, ∀ k ∈ K,
      ‖whittakerFn φ e (leftCornerGL (GeneralLinearGroup.diagonal a * k) 0)‖ ≤
        (if ∀ i, absF (a i : F) ≤ B then 1 else 0) * C *
          √(diagModulus a * ∏ i, absF (a i : F)) * diagLogNorm a ^ R := by
  by_cases hφ0 : φ = 0
  · exact ⟨0, 0, 0, le_rfl, fun a k _ => by simp [whittakerFn, hφ0]⟩
  obtain ⟨R, hR⟩ := waldspurger2010_lemme_3_7_i ψ hμ hφ hφ0
  choose c C hc hC hbd using hR
  obtain ⟨s, hs⟩ := exists_finset_smoothAction_mem hK e
  obtain ⟨c', hc'⟩ := (s.image c).exists_le
  obtain ⟨C', hC'⟩ := (s.image C).exists_le
  refine ⟨R, max c' 1 ^ n, max C' 0, le_max_right _ _, fun a k hk => ?_⟩
  set e' := smoothAction μ (leftCornerGL k 0) e
  have hW : whittakerFn φ e (leftCornerGL (GeneralLinearGroup.diagonal a * k) 0) =
      whittakerFn φ e' (GeneralLinearGroup.diagonal (Fin.snoc (α := fun _ => Fˣ) a 1)) := by
    rw [whittakerFn, smoothAction_leftCornerGL_mul, leftCornerGL_diagonal, whittakerFn]
  have h := hbd e' (Fin.snoc (α := fun _ => Fˣ) a 1)
  rw [← hW, diagModulus_snoc_one, diagLogNorm_snoc_one] at h
  refine h.trans ?_
  have hL : 0 ≤ diagLogNorm a := zero_le_one.trans (one_le_diagLogNorm a)
  have hCC : C e' ≤ max C' 0 :=
    (hC' _ (Finset.mem_image_of_mem C (hs k hk))).trans (le_max_left _ _)
  by_cases hcond : ∀ i : Fin n, absF (Fin.snoc (α := fun _ => Fˣ) a 1 i.castSucc : F) ≤
      c e' * absF (Fin.snoc (α := fun _ => Fˣ) a 1 i.succ : F)
  · have hB : ∀ i, absF (a i : F) ≤ max c' 1 ^ n := fun i => by
      have := absF_le_pow_of_ratio_le (le_max_right c' 1) (Fin.snoc_last (α := fun _ => Fˣ) 1 a)
        (fun i => (hcond i).trans (mul_le_mul_of_nonneg_right
          ((hc' _ (Finset.mem_image_of_mem c (hs k hk))).trans (le_max_left _ _))
          (absF_nonneg _))) i.castSucc
      rwa [Fin.snoc_castSucc] at this
    rw [ite_eq_left hcond, ite_eq_left hB]
    gcongr
  · rw [ite_eq_right hcond, zero_mul, zero_mul, zero_mul]
    split_ifs <;> positivity

omit [LocalField F] [IsUltrametricDist F] [MeasurableSpace (GL (Fin (n + 1)) F)]
  [BorelSpace (GL (Fin (n + 1)) F)] in
/-- `GL_n(F)` is covered by the sets `N_n(F) ϖ^λ Ω`, `λ ∈ ℤ^n`, with `Ω = T(𝒪) K`. -/
private theorem exists_eq_mul_diagonal_zpow_mul {K : Subgroup (GL (Fin n) F)}
    (hBK : ∀ g : GL (Fin n) F, ∃ b ∈ upperTriangularGroup (Fin n) F, ∃ k ∈ K, g = b * k)
    {ϖ : Fˣ} (h1 : ‖(ϖ : F)‖ < 1) (hmax : ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ ‖(ϖ : F)‖) (g : GL (Fin n) F) :
    ∃ u ∈ upperUnitriangularGroup (Fin n) F, ∃ l : Fin n → ℤ, ∃ τ : Fin n → Fˣ,
      (∀ i, ‖(τ i : F)‖ = 1) ∧ ∃ k ∈ K, g = u * (GeneralLinearGroup.diagonal (fun i => ϖ ^ l i) *
        (GeneralLinearGroup.diagonal τ * k)) := by
  obtain ⟨b, hb, k, hk, rfl⟩ := hBK g
  set t := UpperTriangularGroup.diag ⟨b, hb⟩ with ht
  have hϖ : 0 < ‖(ϖ : F)‖ := norm_pos_iff.2 ϖ.ne_zero
  choose l hl using fun i => exists_norm_eq_zpow hϖ h1 hmax (t i).ne_zero
  refine ⟨b * (GeneralLinearGroup.diagonal t)⁻¹,
    (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b, hb⟩ t).2 rfl, l,
    fun i => (ϖ ^ l i)⁻¹ * t i, fun i => ?_, k, hk, ?_⟩
  · rw [Units.val_mul, norm_mul, hl, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, norm_inv,
      norm_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hϖ.ne')]
  · have : GeneralLinearGroup.diagonal t = GeneralLinearGroup.diagonal (fun i => ϖ ^ l i) *
        GeneralLinearGroup.diagonal fun i => (ϖ ^ l i)⁻¹ * t i := by
      rw [← map_mul]
      congr 1
      funext i
      simp
    rw [← mul_assoc (GeneralLinearGroup.diagonal _), ← this]
    group

omit [IsUltrametricDist F] [MeasurableSpace (GL (Fin (n + 1)) F)]
  [BorelSpace (GL (Fin (n + 1)) F)] in
/-- `1_{|a_i| ≤ B} |det a|^{1/2} (1 + ∑ |log |a_i||)^M ≤ ∏ f(l_i)` if `|a_i| = ρ^{l_i}`. -/
private theorem indicator_mul_sqrt_mul_pow_le {ρ B : ℝ} (M : ℕ) {a : Fin n → Fˣ}
    {l : Fin n → ℤ} (ha : ∀ i, absF (a i : F) = ρ ^ l i) :
    (if ∀ i, absF (a i : F) ≤ B then 1 else 0) * √(∏ i, absF (a i : F)) * diagLogNorm a ^ M ≤
      ∏ i, seriesTerm ρ B M (l i) := by
  by_cases h : ∀ i, absF (a i : F) ≤ B
  · have h1 : ∀ i, seriesTerm ρ B M (l i) =
        √(absF (a i : F)) * (1 + |Real.log (absF (a i : F))|) ^ M := fun i => by
      rw [seriesTerm, ← ha, ite_eq_left (h i)]
    simp only [h1]
    rw [ite_eq_left h, one_mul, Finset.prod_mul_distrib, Finset.prod_pow,
      Real.sqrt_prod _ fun i _ => absF_nonneg _]
    have hL : diagLogNorm a ≤ ∏ i, (1 + |Real.log (absF (a i : F))|) :=
      Finset.one_add_sum_le_prod Finset.univ _ fun i _ => abs_nonneg _
    have := zero_le_one.trans (one_le_diagLogNorm a)
    gcongr
  · rw [ite_eq_right h, zero_mul, zero_mul]
    exact Finset.prod_nonneg fun i _ => seriesTerm_nonneg B M _

omit [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)] in
/-- **Integrability over `N_n(F)\GL_n(F)` from a bound on `T K`**: let `GL_n(F) = B(F) K` with `K`
compact and let `f ≥ 0` be left `N_n(F)`-invariant with
`f(ak) ≤ c δ_B(a) |det a|^{1/2} (1 + ∑ |log |a_i||)^M` for `a` diagonal and `k ∈ K`, and
`f(ak) = 0` unless `|a_i| ≤ B` for all `i`.  Then `∫ f < ∞`. -/
theorem lintegral_out_lt_top_of_diagonal_mul_le
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (μU : Measure ↥(upperUnitriangularGroup (Fin n) F)) [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin n) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin n) F).subtype Measure.haar μU m)
    {K : Subgroup (GL (Fin n) F)} (hK : IsCompact (K : Set (GL (Fin n) F)))
    (hBK : ∀ g : GL (Fin n) F, ∃ b ∈ upperTriangularGroup (Fin n) F, ∃ k ∈ K, g = b * k)
    {f : GL (Fin n) F → ℝ≥0∞} (hfU : ∀ u ∈ upperUnitriangularGroup (Fin n) F, ∀ g, f (u * g) = f g)
    {c B : ℝ} (hc : 0 ≤ c) {M : ℕ} (hf : ∀ a : Fin n → Fˣ, ∀ k ∈ K,
      f (GeneralLinearGroup.diagonal a * k) ≤ ENNReal.ofReal (diagModulus a) *
        ENNReal.ofReal (c * ((if ∀ i, absF (a i : F) ≤ B then 1 else 0) *
          √(∏ i, absF (a i : F)) * diagLogNorm a ^ M))) :
    ∫⁻ q, f (CosetSpace.out _ q) ∂m < ∞ := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨ϖ₀, hϖ0, hϖ1, hmax⟩ := exists_norm_lt_one_isGreatest (F := F)
  set ϖ : Fˣ := Units.mk0 ϖ₀ (norm_pos_iff.1 hϖ0) with hϖ
  set ρ := absF (ϖ : F) with hρ
  -- the compact set `Ω = T(𝒪) K`
  set T : Set (Fin n → Fˣ) := Set.univ.pi fun _ => {x : Fˣ | ‖(x : F)‖ = 1} with hT
  have hTc : IsCompact T := isCompact_univ_pi fun _ => isCompact_unitSphere
  set Ω : Set (GL (Fin n) F) := GeneralLinearGroup.diagonal '' T * (K : Set (GL (Fin n) F))
  have hΩ : IsCompact Ω := (hTc.image continuous_diagGL).mul hK
  obtain ⟨D, hD, hvol⟩ := exists_measure_mk_diagonal_mul_le μU hm hΩ
  set A : (Fin n → ℤ) → Set (CosetSpace (upperUnitriangularGroup (Fin n) F).subtype) := fun l =>
    CosetSpace.mk _ '' ((GeneralLinearGroup.diagonal (fun i => ϖ ^ l i) * ·) '' Ω) with hA
  have hcover : ⋃ l, A l = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨u, hu, l, τ, hτ, k, hk, hq⟩ :=
      exists_eq_mul_diagonal_zpow_mul hBK (ϖ := ϖ) hϖ1 hmax (CosetSpace.out _ q)
    refine Set.mem_iUnion.2 ⟨l, _, ⟨GeneralLinearGroup.diagonal τ * k,
      Set.mul_mem_mul ⟨τ, fun i _ => hτ i, rfl⟩ hk, rfl⟩, ?_⟩
    rw [← CosetSpace.mk_out _ q, hq, CosetSpace.mk_eq_mk_iff, CosetSpace.rel_iff]
    exact ⟨⟨u, hu⟩, rfl⟩
  -- the bound of `f` on `A l`
  have hbound : ∀ l, ∀ q ∈ A l, f (CosetSpace.out _ q) ≤
      ENNReal.ofReal (diagModulus (fun i => ϖ ^ l i)) *
        ENNReal.ofReal (c * ∏ i, seriesTerm ρ B M (l i)) := by
    rintro l _ ⟨_, ⟨_, ⟨_, ⟨τ, hτ, rfl⟩, k, hk, rfl⟩, rfl⟩, rfl⟩
    have habs : ∀ i, absF ((ϖ ^ l i * τ i : Fˣ) : F) = ρ ^ l i := fun i => by
      rw [Units.val_mul, absF_mul, Units.val_zpow_eq_zpow_val, absF_zpow,
        absF_eq_one_of_norm_eq_one (hτ i trivial), mul_one]
    have hδ : diagModulus (fun i => ϖ ^ l i * τ i) = diagModulus (fun i => ϖ ^ l i) := by
      simp only [diagModulus, habs, Units.val_zpow_eq_zpow_val, absF_zpow, hρ]
    refine (CosetSpace.apply_out_mk (upperUnitriangularGroup (Fin n) F).subtype
      (Φ := f) (fun s x => hfU s s.property x) _).trans_le ?_
    beta_reduce
    rw [← mul_assoc, ← map_mul]
    refine (hf _ k hk).trans ?_
    rw [Pi.mul_def, hδ]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (indicator_mul_sqrt_mul_pow_le M habs) hc)) _
  exact lintegral_lt_top_of_cover (absF_pos ϖ.ne_zero) (absF_lt_one_of_norm_lt_one hϖ1)
    (fun l => measurableSet_mk_image (hΩ.image (continuous_const_mul _))) hcover hD
    (fun _ => diagModulus_pos _) (fun l => hvol _) hbound

/-- **Absolute convergence of `∫ W(γ) Θ(γ) dγ` over `N_n(F)\GL_n(F)`**, for `W` in the Whittaker
model of a tempered representation of `GL_{n+1}(F)` and `Θ` a left `N_n(F)`-invariant function
with `|Θ(ak)| ≤ C δ_B(a)^{1/2} (1 + ∑ |log |a_i||)^N`, where `GL_n(F) = B(F) K` with `K` compact.
(Majorization as in Waldspurger, arXiv:0904.0314, Lemme 3.6.) -/
theorem lintegral_whittakerFn_mul_lt_top_of_iwasawa (hμ : IsTempered μ)
    {φ : Module.Dual ℂ ↥(smoothVectors μ)} (hφ : φ ∈ whittakerForms ψ μ)
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (μU : Measure ↥(upperUnitriangularGroup (Fin n) F)) [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin n) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin n) F).subtype Measure.haar μU m)
    {K : Subgroup (GL (Fin n) F)} (hK : IsCompact (K : Set (GL (Fin n) F)))
    (hBK : ∀ g : GL (Fin n) F, ∃ b ∈ upperTriangularGroup (Fin n) F, ∃ k ∈ K, g = b * k)
    {Θ : GL (Fin n) F → ℝ}
    (hΘU : ∀ u ∈ upperUnitriangularGroup (Fin n) F, ∀ g, Θ (u * g) = Θ g) {C : ℝ} {N : ℕ}
    (hΘb : ∀ a : Fin n → Fˣ, ∀ k ∈ K, |Θ (GeneralLinearGroup.diagonal a * k)| ≤
      C * √(diagModulus a) * diagLogNorm a ^ N) (e : ↥(smoothVectors μ)) :
    ∫⁻ q, ‖whittakerFn φ e (leftCornerGL (CosetSpace.out _ q) 0) * Θ (CosetSpace.out _ q)‖ₑ ∂m
      < ∞ := by
  obtain ⟨R, B, C₁, hC₁, hW⟩ := exists_norm_whittakerFn_leftCornerGL_le hμ hφ hK e
  refine lintegral_out_lt_top_of_diagonal_mul_le μU hm hK hBK (B := B) (c := C₁ * |C|) (M := R + N)
    (f := fun g => ‖whittakerFn φ e (leftCornerGL g 0) * Θ g‖ₑ) (fun u hu g => ?_)
    (by positivity) fun a k hk => ?_
  · rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul,
      norm_whittakerFn_leftCornerGL_mul hφ e hu, hΘU u hu]
  · have hδ := (diagModulus_pos a).le
    have hL := zero_le_one.trans (one_le_diagLogNorm a)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hδ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul (hW a k hk) ((hΘb a k hk).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.sqrt_nonneg _)) (pow_nonneg hL N))) (abs_nonneg _) ?_).trans_eq ?_)
    · split_ifs <;> positivity
    · rw [Real.sqrt_mul hδ, pow_add]
      linear_combination ((if ∀ i, absF (a i : F) ≤ B then 1 else 0) * C₁ * |C| *
        √(∏ i, absF (a i : F)) * diagLogNorm a ^ R * diagLogNorm a ^ N) * Real.mul_self_sqrt hδ

/-- **Absolute convergence of `∫ W(γ) Θ(γ) dγ` over `N_n(F)\GL_n(F)`**, with the bound on `Θ` for
`k ∈ GL_n(𝒪)`: `lintegral_whittakerFn_mul_lt_top_of_iwasawa` for `K = GL_n(𝒪)`, where
`GL_n(F) = B(F) K` is the Iwasawa decomposition (`exists_eq_mul_mem_integralGL`). -/
theorem lintegral_whittakerFn_mul_lt_top (hμ : IsTempered μ)
    {φ : Module.Dual ℂ ↥(smoothVectors μ)} (hφ : φ ∈ whittakerForms ψ μ)
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
    (μU : Measure ↥(upperUnitriangularGroup (Fin n) F)) [μU.IsHaarMeasure]
    {m : Measure (CosetSpace (upperUnitriangularGroup (Fin n) F).subtype)}
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin n) F).subtype Measure.haar μU m)
    {Θ : GL (Fin n) F → ℝ}
    (hΘU : ∀ u ∈ upperUnitriangularGroup (Fin n) F, ∀ g, Θ (u * g) = Θ g) {C : ℝ} {N : ℕ}
    (hΘb : ∀ a : Fin n → Fˣ, ∀ k ∈ integralGL F n, |Θ (GeneralLinearGroup.diagonal a * k)| ≤
      C * √(diagModulus a) * diagLogNorm a ^ N) (e : ↥(smoothVectors μ)) :
    ∫⁻ q, ‖whittakerFn φ e (leftCornerGL (CosetSpace.out _ q) 0) * Θ (CosetSpace.out _ q)‖ₑ ∂m
      < ∞ :=
  lintegral_whittakerFn_mul_lt_top_of_iwasawa hμ hφ μU hm (isCompact_integralGL F n)
    exists_eq_mul_mem_integralGL hΘU hΘb e

end Whittaker

end GSpinGGP
