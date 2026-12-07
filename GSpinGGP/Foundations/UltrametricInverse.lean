/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.HaarLocal

/-!
# Ultrametric local inverse and measure preservation

Let `F` be a local field and `E` a finite-dimensional normed `F`-vector space with an ultrametric
norm. A map `T : E → E` with `T 0 = 0` and strict Fréchet derivative `id` at `0` is an exact
isometry mapping sufficiently small closed balls around `0` onto themselves, and therefore preserves
every additive Haar measure on `E` locally near `0`.

## Main results

* `ultrametric_strictFDeriv_isometry_on_closedBall`: `T` is an exact isometry on a small closed
  ball `B(0, r)`, maps `B(0, r)` onto itself, and maps every smaller coset `x₀ + B(0, s)` onto
  `T x₀ + B(0, s)`.
* `ultrametric_isometry_piecewise_homeomorph`: extending such a local isometry by `id` outside the
  clopen ball `B(0, r)` yields a global homeomorphism `E ≃ₜ E`.
* `ultrametric_strictFDeriv_measure_image`: for every measurable `S ⊆ B(0, r)`, `T '' S` is
  measurable and `μ (T '' S) = μ S` for any additive Haar measure `μ` on `E`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal Pointwise

set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]

/-- On an ultrametric finite-dimensional `F`-vector space, a map with `T 0 = 0` and strict Fréchet
derivative `id` at `0` is an exact isometry on a small closed ball `B(0, r)`, maps `B(0, r)` onto
itself (via Banach's fixed point theorem), and preserves every smaller coset `x₀ + B(0, s)`. -/
theorem ultrametric_strictFDeriv_isometry_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E] {T : E → E} (hT0 : T 0 = 0)
    (hTd : HasStrictFDerivAt T (ContinuousLinearMap.id F E) 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖T x - T y‖ = ‖x - y‖) ∧
      T '' closedBall (0 : E) r = closedBall (0 : E) r ∧
      ∀ {s : ℝ}, 0 < s → s ≤ r → ∀ x₀ ∈ closedBall (0 : E) r,
        T '' (x₀ +ᵥ closedBall (0 : E) s) = T x₀ +ᵥ closedBall (0 : E) s := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : ProperSpace E := FiniteDimensional.proper F E
  have hbound := (hasStrictFDerivAt_iff_isLittleO.mp hTd).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.mp hbound
  set r : ℝ := r' / 2
  have hr : 0 < r := half_pos hr'
  have hcontr : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖(T x - T y) - (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hmem : (x, y) ∈ Metric.ball ((0 : E), (0 : E)) r' := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      rw [mem_closedBall_zero_iff] at hx hy
      exact max_lt (hx.trans_lt (half_lt_self hr')) (hy.trans_lt (half_lt_self hr'))
    simpa [ContinuousLinearMap.id_apply] using hball hmem
  have hiso : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖T x - T y‖ = ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hlt : ‖(T x - T y) - (x - y)‖ < ‖x - y‖ := (hcontr x hx y hy).trans_lt (by linarith)
    have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [sub_add_cancel, max_eq_right hlt.le] at hmax
    exact hmax
  have h0mem : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr.le
  have hmaps : MapsTo T (closedBall (0 : E) r) (closedBall (0 : E) r) := by
    intro x hx
    have h := hiso x hx 0 h0mem
    rw [hT0, sub_zero, sub_zero] at h
    rw [mem_closedBall_zero_iff, h]
    exact mem_closedBall_zero_iff.mp hx
  have hsurj : ∀ w ∈ closedBall (0 : E) r, ∃ x ∈ closedBall (0 : E) r, T x = w := by
    intro w hw
    set g : E → E := fun x => w - (T x - x)
    have hg_maps : MapsTo g (closedBall (0 : E) r) (closedBall (0 : E) r) := by
      intro x hx
      have h1 : ‖T x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by simpa [hT0] using hcontr x hx 0 h0mem
      rw [mem_closedBall_zero_iff] at hw hx ⊢
      have h2 : ‖-(T x - x)‖ ≤ r := by rw [norm_neg]; linarith
      simpa [g, sub_eq_add_neg] using
        (IsUltrametricDist.norm_add_le_max w (-(T x - x))).trans (max_le hw h2)
    have hK : (⟨1 / 2, by norm_num⟩ : ℝ≥0) < 1 := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
    have hlip : ContractingWith ⟨1 / 2, by norm_num⟩
        (hg_maps.restrict g (closedBall (0 : E) r) (closedBall (0 : E) r)) := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
      have hsub : g x.val - g y.val = -((T x.val - T y.val) - (x.val - y.val)) := by
        simp only [g]; abel
      rw [hsub, norm_neg]
      exact hcontr x.val x.property y.val y.property
    obtain ⟨x, hx, hfix, -, -⟩ := hlip.exists_fixedPoint' isClosed_closedBall.isComplete
      hg_maps h0mem (edist_ne_top _ _)
    refine ⟨x, hx, ?_⟩
    have hfix' : w - (T x - x) = x := hfix
    rw [sub_eq_iff_eq_add] at hfix'
    calc T x = (T x - x) + x := by abel
      _ = x + (T x - x) := add_comm _ _
      _ = w := hfix'.symm
  have himg_ball : T '' closedBall (0 : E) r = closedBall (0 : E) r :=
    Subset.antisymm (image_subset_iff.mpr hmaps) fun w hw => hsurj w hw
  refine ⟨r, hr, hiso, himg_ball, fun {s} _ hsr x₀ hx₀ => ?_⟩
  ext w
  simp only [mem_image, mem_leftAddCoset_iff, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_r : x ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, show x = x₀ + (-x₀ + x) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (mem_closedBall_zero_iff.mp hx₀) (hx.trans hsr))
    rw [show -T x₀ + T x = T x - T x₀ by abel, hiso x hx_r x₀ hx₀, show x - x₀ = -x₀ + x by abel]
    exact hx
  · intro hw
    have hw_r : w ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, show w = T x₀ + (-T x₀ + w) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (mem_closedBall_zero_iff.mp (hmaps hx₀)) (hw.trans hsr))
    obtain ⟨x, hx_r, rfl⟩ := hsurj w hw_r
    refine ⟨x, ?_, rfl⟩
    rw [show -x₀ + x = x - x₀ by abel, ← hiso x hx_r x₀ hx₀, show T x - T x₀ = -T x₀ + T x by abel]
    exact hw

/-- Extending a surjective isometry of a compact clopen ball `B(0, r)` in an ultrametric space by
the identity outside `B(0, r)` produces a global homeomorphism `E ≃ₜ E`. -/
theorem ultrametric_isometry_piecewise_homeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E] {T : E → E} {r : ℝ}
    (hr : 0 < r)
    (hiso : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖T x - T y‖ = ‖x - y‖)
    (himg : T '' closedBall (0 : E) r = closedBall (0 : E) r) :
    ∃ h : E ≃ₜ E, (∀ x ∈ closedBall (0 : E) r, h x = T x) ∧
      (∀ x ∉ closedBall (0 : E) r, h x = x) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : ProperSpace E := FiniteDimensional.proper F E
  classical
  set B : Set E := closedBall (0 : E) r
  have hBopen : IsOpen B := IsUltrametricDist.isOpen_closedBall (0 : E) hr.ne'
  have hBclosed : IsClosed B := isClosed_closedBall
  have hBcpt : IsCompact B := isCompact_closedBall (0 : E) r
  have hmaps : MapsTo T B B := fun x hx => himg ▸ mem_image_of_mem T hx
  have hsurj : ∀ w ∈ B, ∃ x ∈ B, T x = w := fun w hw => by rwa [← himg] at hw
  let T' : E → E := B.piecewise T id
  have hT'_on : ∀ x ∈ B, T' x = T x := fun x hx => piecewise_eq_of_mem B T id hx
  have hT'_off : ∀ x ∉ B, T' x = x := fun x hx => piecewise_eq_of_notMem B T id hx
  have hT'_cont : Continuous T' := by
    have hTon : ContinuousOn T B := by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      exact ⟨ε, hε, fun y hy hxy => by
        rw [dist_eq_norm, hiso y hy x hx, ← dist_eq_norm]; exact hxy⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ B
    · exact (hTon.continuousAt (hBopen.mem_nhds hx)).congr
        (Filter.eventually_of_mem (hBopen.mem_nhds hx) fun y hy => (hT'_on y hy).symm)
    · exact continuous_id.continuousAt.congr
        (Filter.eventually_of_mem (hBclosed.isOpen_compl.mem_nhds hx) fun y hy =>
          (hT'_off y hy).symm)
  have hT'_inj : Function.Injective T' := by
    intro x y hxy
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · rw [hT'_on x hx, hT'_on y hy] at hxy
      have h0 := hiso x hx y hy
      rw [hxy, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h0
      exact h0
    · rw [hT'_on x hx, hT'_off y hy] at hxy; exact absurd (hxy ▸ hmaps hx) hy
    · rw [hT'_off x hx, hT'_on y hy] at hxy; exact absurd (hxy.symm ▸ hmaps hy) hx
    · rwa [hT'_off x hx, hT'_off y hy] at hxy
  have hT'_surj : Function.Surjective T' := fun w => by
    by_cases hw : w ∈ B
    · obtain ⟨x, hx, rfl⟩ := hsurj w hw; exact ⟨x, hT'_on x hx⟩
    · exact ⟨w, hT'_off w hw⟩
  let e := Equiv.ofBijective T' ⟨hT'_inj, hT'_surj⟩
  have hT'_inv_cont : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : e.symm ⁻¹' C = T' '' C := by
      ext y
      simp only [mem_preimage, mem_image]
      exact ⟨fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ => by have h1 : e.symm (T' x) = x := e.symm_apply_apply x; rwa [← hxy, h1]⟩
    rw [hpre, show T' '' C = T' '' (C ∩ B) ∪ T' '' (C ∩ Bᶜ) by
      rw [← image_union, inter_union_compl]]
    refine IsClosed.union ((hBcpt.inter_left hC).image hT'_cont).isClosed ?_
    have hid : T' '' (C ∩ Bᶜ) = C ∩ Bᶜ := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨x, ⟨hxC, hxB⟩, hxy⟩ => by rw [← hxy, hT'_off x hxB]; exact ⟨hxC, hxB⟩,
        fun ⟨hyC, hyB⟩ => ⟨y, ⟨hyC, hyB⟩, hT'_off y hyB⟩⟩
    rw [hid]
    exact hC.inter hBopen.isClosed_compl
  exact ⟨⟨e, hT'_cont, hT'_inv_cont⟩, hT'_on, hT'_off⟩

/-- **Ultrametric local inverse theorem for Haar measure.** A map `T : E → E` on an ultrametric
finite-dimensional `F`-vector space with `T 0 = 0` and strict Fréchet derivative `id` at `0` is an
exact measure-preserving isometry on a sufficiently small closed ball around `0`. -/
theorem ultrametric_strictFDeriv_measure_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {T : E → E} (hT0 : T 0 = 0)
    (hTd : HasStrictFDerivAt T (ContinuousLinearMap.id F E) 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖T x - T y‖ = ‖x - y‖) ∧
      T '' closedBall (0 : E) r = closedBall (0 : E) r ∧
      ∀ S ⊆ closedBall (0 : E) r, MeasurableSet S →
        MeasurableSet (T '' S) ∧ μ (T '' S) = μ S := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  haveI : ProperSpace E := FiniteDimensional.proper F E
  obtain ⟨r, hr, hiso, himg_ball, hcoset⟩ :=
    ultrametric_strictFDeriv_isometry_on_closedBall (F := F) hT0 hTd
  obtain ⟨hT'homeo, hT'_on, hT'_off⟩ :=
    ultrametric_isometry_piecewise_homeomorph (F := F) hr hiso himg_ball
  have hmaps : MapsTo T (closedBall (0 : E) r) (closedBall (0 : E) r) :=
    fun x hx => himg_ball ▸ mem_image_of_mem T hx
  have hsurj : ∀ w ∈ closedBall (0 : E) r, ∃ x ∈ closedBall (0 : E) r, T x = w :=
    fun w hw => by rwa [← himg_ball] at hw
  let L : ℕ → AddSubgroup E := fun n =>
    { carrier := closedBall (0 : E) (r / 2 ^ n)
      zero_mem' := mem_closedBall_self (by positivity)
      add_mem' := fun {a b} ha hb => by
        rw [mem_closedBall_zero_iff] at ha hb ⊢
        exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      neg_mem' := fun {a} ha => by rw [mem_closedBall_zero_iff] at ha ⊢; rwa [norm_neg] }
  have hL0 : (L 0 : Set E) = closedBall (0 : E) r := by simp [L]
  have hLanti : Antitone L := fun m n hmn x hx => by
    change x ∈ closedBall (0 : E) (r / 2 ^ n) at hx
    change x ∈ closedBall (0 : E) (r / 2 ^ m)
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact hx.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hmn))
  have hLopen : ∀ n, IsOpen (L n : Set E) := fun n =>
    IsUltrametricDist.isOpen_closedBall (0 : E) (by positivity : r / 2 ^ n ≠ 0)
  have hLcpt : IsCompact (L 0 : Set E) := by rw [hL0]; exact isCompact_closedBall (0 : E) r
  have hLbasis : ∀ U ∈ 𝓝 (0 : E), ∃ n, (L n : Set E) ⊆ U := by
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, fun x hx => hεU ?_⟩
    change x ∈ closedBall (0 : E) (r / 2 ^ n) at hx
    rw [mem_closedBall_zero_iff] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have hlt : r / 2 ^ n < ε := by
      rw [one_div_pow, one_div] at hn
      rwa [div_eq_mul_inv, mul_comm, ← lt_div_iff₀ hr]
    exact hx.trans_lt hlt
  set μ₁ : Measure E := μ.restrict (L 0 : Set E)
  set μ₂ : Measure E := μ₁.map hT'homeo
  haveI : IsFiniteMeasure μ₁ := ⟨by rw [Measure.restrict_apply_univ]; exact hLcpt.measure_lt_top⟩
  have hμ₁_compl : μ₁ (L 0 : Set E)ᶜ = 0 := by
    rw [Measure.restrict_apply (hLopen 0).isClosed_compl.measurableSet, compl_inter_self,
      measure_empty]
  have hpreL0 : hT'homeo ⁻¹' (L 0 : Set E) = (L 0 : Set E) := by
    ext x
    simp only [mem_preimage]
    by_cases hx : x ∈ (L 0 : Set E)
    · rw [hT'_on x (hL0 ▸ hx)]
      exact iff_of_true (hL0.symm ▸ hmaps (hL0 ▸ hx)) hx
    · rw [hT'_off x (hL0 ▸ hx)]
  have hμ₂_compl : μ₂ (L 0 : Set E)ᶜ = 0 := by
    rw [Measure.map_apply hT'homeo.continuous.measurable (hLopen 0).isClosed_compl.measurableSet,
      preimage_compl, hpreL0]
    exact hμ₁_compl
  have hμ₁_coset : ∀ n, ∀ x ∈ L 0, μ₁ (x +ᵥ (L n : Set E)) = μ₁ (L n : Set E) := by
    intro n x hx
    have hsub1 : x +ᵥ (L n : Set E) ⊆ (L 0 : Set E) := by
      rintro _ ⟨y, hy, rfl⟩; exact (L 0).add_mem hx (hLanti (Nat.zero_le n) hy)
    have hsub2 : (L n : Set E) ⊆ (L 0 : Set E) := fun y hy => hLanti (Nat.zero_le n) hy
    rw [Measure.restrict_apply ((hLopen n).vadd x).measurableSet,
      Measure.restrict_apply (hLopen n).measurableSet,
      inter_eq_left.mpr hsub1, inter_eq_left.mpr hsub2, measure_vadd]
  have hμ₂_coset : ∀ n, ∀ y ∈ L 0, μ₂ (y +ᵥ (L n : Set E)) = μ₂ (L n : Set E) := by
    intro n y hy
    obtain ⟨x, hx, hxy⟩ := hsurj y (hL0 ▸ SetLike.mem_coe.mpr hy)
    have hxL : x ∈ L 0 := SetLike.mem_coe.mp (hL0.symm ▸ hx)
    have hsn : 0 < r / 2 ^ n := by positivity
    have hsnle : r / 2 ^ n ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
    have hLn_eq : (L n : Set E) = closedBall (0 : E) (r / 2 ^ n) := rfl
    have himg_cos : hT'homeo '' (x +ᵥ (L n : Set E)) = y +ᵥ (L n : Set E) := by
      have hsub : x +ᵥ (L n : Set E) ⊆ (L 0 : Set E) := by
        rintro _ ⟨u, hu, rfl⟩; exact (L 0).add_mem hxL (hLanti (Nat.zero_le n) hu)
      have heq : hT'homeo '' (x +ᵥ (L n : Set E)) = T '' (x +ᵥ (L n : Set E)) :=
        image_congr fun u hu => hT'_on u (hL0 ▸ hsub hu)
      rw [heq, ← hxy, hLn_eq]
      exact hcoset hsn hsnle x hx
    have himg_0 : hT'homeo '' (L n : Set E) = (L n : Set E) := by
      have hsub : (L n : Set E) ⊆ (L 0 : Set E) := fun u hu => hLanti (Nat.zero_le n) hu
      have heq : hT'homeo '' (L n : Set E) = T '' (L n : Set E) :=
        image_congr fun u hu => hT'_on u (hL0 ▸ hsub hu)
      rw [heq, hLn_eq]
      simpa [hT0] using hcoset hsn hsnle 0 (mem_closedBall_self hr.le)
    rw [Measure.map_apply hT'homeo.continuous.measurable ((hLopen n).vadd y).measurableSet,
      Measure.map_apply hT'homeo.continuous.measurable (hLopen n).measurableSet]
    conv_lhs => rw [← himg_cos, preimage_image_eq _ hT'homeo.injective]
    conv_rhs => rw [← himg_0, preimage_image_eq _ hT'homeo.injective]
    exact hμ₁_coset n x hxL
  have h0eq : μ₁ (L 0 : Set E) = μ₂ (L 0 : Set E) := by
    rw [Measure.map_apply hT'homeo.continuous.measurable (hLopen 0).measurableSet, hpreL0]
  have hμeq : μ₁ = μ₂ := Measure.eq_of_forall_vadd_coset L hLanti hLopen hLcpt hLbasis μ₁ μ₂
    hμ₁_compl hμ₂_compl hμ₁_coset hμ₂_coset h0eq
  refine ⟨r, hr, hiso, himg_ball, fun S hS hSm => ?_⟩
  have hS0 : S ⊆ (L 0 : Set E) := hL0.symm ▸ hS
  have hTS : T '' S = hT'homeo '' S := (image_congr fun x hx => hT'_on x (hS hx)).symm
  have hTS_sub : hT'homeo '' S ⊆ (L 0 : Set E) := by
    rw [← hTS, hL0]; exact (image_mono hS).trans himg_ball.subset
  have hTS_meas : MeasurableSet (hT'homeo '' S) :=
    hT'homeo.measurableEmbedding.measurableSet_image.mpr hSm
  rw [hTS]
  refine ⟨hTS_meas, ?_⟩
  calc μ (hT'homeo '' S) = μ₁ (hT'homeo '' S) := by
        rw [Measure.restrict_apply hTS_meas, inter_eq_left.mpr hTS_sub]
    _ = μ₂ (hT'homeo '' S) := by rw [← hμeq]
    _ = μ₁ (hT'homeo ⁻¹' (hT'homeo '' S)) :=
        Measure.map_apply hT'homeo.continuous.measurable hTS_meas
    _ = μ₁ S := by rw [preimage_image_eq S hT'homeo.injective]
    _ = μ S := by rw [Measure.restrict_apply hSm, inter_eq_left.mpr hS0]

end GSpinGGP
