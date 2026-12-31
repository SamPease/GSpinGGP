/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.HaarNormalQuotient
import GSpinGGP.Foundations.RegularSubgroup
import GSpinGGP.Foundations.WeilMeasureSES

/-!
# Weak containment in the regular representation: from a quotient to the group

Let `N` be a closed normal subgroup of a locally compact Hausdorff group `P` such that the constant
function `1` on `N` is a limit, uniformly on compact sets, of sums of diagonal coefficients of `λ_N`
(the trivial representation of `N` is weakly contained in `λ_N`, i.e. `N` is amenable).  Then
`λ_{P/N}`, as a representation of `P`, is weakly contained in `λ_P`
(`weaklyContainedIn_comap_mk_leftRegular`); so if `π ≺ λ_{P/N}`, then `π ≺ λ_P` as a representation
of `P` (`WeaklyContainedIn.comap_mk`).

The hypothesis on `N` holds when every compact subset of `N` lies in a compact open subgroup
(`isCoeffLimit_one_of_forall_exists_subgroup`), e.g. for unipotent `p`-adic groups.  Unipotent real
groups are nilpotent, hence amenable, and satisfy it too.
-/

open MeasureTheory Filter Topology
open scoped Pointwise InnerProductSpace

namespace GSpinGGP

universe u

/-- **A group exhausted by compact open subgroups is amenable**, in the form `1 ≺ λ_N`: if every
compact subset of `N` lies in a compact open subgroup, then the constant function `1` is a limit,
uniformly on compact sets, of diagonal coefficients of `λ_N`, namely those of the normalized
indicator functions of the compact open subgroups. -/
theorem isCoeffLimit_one_of_forall_exists_subgroup {N : Type u} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [LocallyCompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    (h : ∀ C : Set N, IsCompact C → ∃ V : Subgroup N,
      IsOpen (V : Set N) ∧ IsCompact (V : Set N) ∧ C ⊆ V) :
    IsCoeffLimit (leftRegular N) fun _ => 1 := by
  intro C hC ε hε
  obtain ⟨V, hVo, hVc, hCV⟩ := h C hC
  set m : ℝ := (Measure.haar : Measure N).real V
  have hm : 0 < m := ENNReal.toReal_pos (hVo.measure_pos _ ⟨1, V.one_mem⟩).ne' hVc.measure_ne_top
  -- `f = vol(V)^{-1/2} 1_V`
  let f : N → ℂ := (V : Set N).indicator fun _ => ((√m)⁻¹ : ℝ)
  have hf : MemLp f 2 (Measure.haar : Measure N) :=
    memLp_indicator_const 2 hVo.measurableSet.nullMeasurableSet _ (.inr hVc.measure_ne_top)
  refine ⟨1, fun _ => hf.toLp f, fun g hg => ?_⟩
  have h1 : regCoeff f g = 1 := by
    have h2 : ∀ x, star (f (g⁻¹ * x)) * f x =
        (V : Set N).indicator (fun _ => ((m⁻¹ : ℝ) : ℂ)) x := by
      intro x
      have hx : g⁻¹ * x ∈ (V : Set N) ↔ x ∈ (V : Set N) :=
        V.mul_mem_cancel_left (V.inv_mem (hCV hg))
      by_cases hxV : x ∈ (V : Set N)
      · simp only [f, Set.indicator_of_mem hxV, Set.indicator_of_mem (hx.2 hxV), Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hm.le]
      · simp only [f, Set.indicator_of_notMem hxV, mul_zero]
    simp only [regCoeff, h2]
    rw [integral_indicator_const _ hVo.measurableSet, Complex.real_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hm.ne', Complex.ofReal_one]
  rw [Fin.sum_univ_one, show ⟪(leftRegular N).ρ g (hf.toLp f), hf.toLp f⟫_ℂ = regCoeff f g from
    inner_leftRegular_toLp hf g, h1, sub_self, norm_zero]
  exact hε

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
  {N : Subgroup P} [N.Normal] [MeasurableSpace (P ⧸ N)] [BorelSpace (P ⧸ N)]

/-- **Weil's formula for real functions with a given fibre integral**: there is `c > 0` with
`∫_P r = c ∫_{P/N} f` whenever `r ∈ C_c(P)` and `∫_N r(p n) dn = f(pN)`. -/
private theorem exists_integral_eq_mul_integral_quotient_real [LocallyCompactSpace N]
    (hN : IsClosed (N : Set P)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : P → ℝ) (f : P ⧸ N → ℝ), Continuous r → HasCompactSupport r →
      (∀ p : P, ∫ n : N, r (p * n) ∂Measure.haar = f p) →
      Integrable f Measure.haar ∧ ∫ p, r p ∂Measure.haar = c * ∫ x, f x ∂Measure.haar := by
  have H := TopologicalGroup.IsSES.ofClosedSubgroup N hN
  obtain ⟨c, hc, h⟩ := H.exists_integral_eq_mul_integral_pushforward
    (Measure.haar : Measure N) (Measure.haar : Measure P) (Measure.haar : Measure (P ⧸ N))
  refine ⟨c, by exact_mod_cast pos_iff_ne_zero.2 hc, fun r f hr hrs hf => ?_⟩
  let R : CompactlySupportedContinuousMap P ℝ := ⟨⟨r, hr⟩, hrs⟩
  have hR : ⇑(H.pushforward (Measure.haar : Measure N) R) = f := funext fun x => by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    exact (H.pushforward_apply_apply _ R p).trans (hf p)
  have h1 := h R
  rw [hR] at h1
  exact ⟨hR ▸ (H.pushforward (Measure.haar : Measure N) R).integrable, h1⟩

/-- Weil's formula for complex functions, from the real one. -/
private theorem exists_integral_eq_mul_integral_quotient [LocallyCompactSpace N]
    (hN : IsClosed (N : Set P)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Φ : P → ℂ) (f : P ⧸ N → ℂ), Continuous Φ → HasCompactSupport Φ →
      (∀ p : P, ∫ n : N, Φ (p * n) ∂Measure.haar = f p) →
      ∫ p, Φ p ∂Measure.haar = c * ∫ x, f x ∂Measure.haar := by
  obtain ⟨c, hc, h⟩ := exists_integral_eq_mul_integral_quotient_real hN
  refine ⟨c, hc, fun Φ f hΦ hΦs hf => ?_⟩
  have hΦN : ∀ p : P, Integrable (fun n : N => Φ (p * n)) Measure.haar := fun p =>
    (hΦ.comp (continuous_const.mul continuous_subtypeVal)).integrable_of_hasCompactSupport
      (hΦs.comp_isClosedEmbedding ((Homeomorph.mulLeft p).isClosedEmbedding.comp
        hN.isClosedEmbedding_subtypeVal))
  have hΦi : Integrable Φ Measure.haar := hΦ.integrable_of_hasCompactSupport hΦs
  obtain ⟨hr, h1⟩ := h (fun p => (Φ p).re) (fun x => (f x).re) (Complex.continuous_re.comp hΦ)
    (hΦs.comp_left Complex.zero_re) fun p => by rw [← hf p]; exact integral_re (hΦN p)
  obtain ⟨hi, h2⟩ := h (fun p => (Φ p).im) (fun x => (f x).im) (Complex.continuous_im.comp hΦ)
    (hΦs.comp_left Complex.zero_im) fun p => by rw [← hf p]; exact integral_im (hΦN p)
  have hfi : Integrable f Measure.haar :=
    (hr.ofReal.add (hi.ofReal.mul_const Complex.I)).congr
      (.of_forall fun x => Complex.re_add_im (f x))
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul]
    exact (integral_re hΦi).symm.trans (h1.trans (congrArg _ (integral_re hfi)))
  · rw [Complex.im_ofReal_mul]
    exact (integral_im hΦi).symm.trans (h2.trans (congrArg _ (integral_im hfi)))

omit [MeasurableSpace (P ⧸ N)] [BorelSpace (P ⧸ N)] in
/-- Every `w ∈ C_c(P/N)` with complex values is the fibre integral of some `φ ∈ C_c(P)`
(`exists_pushforward_eq_of_isSES` for the real and imaginary parts). -/
private theorem exists_integral_fibre_eq [LocallyCompactSpace N] (hN : IsClosed (N : Set P))
    {w : P ⧸ N → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) :
    ∃ φ : P → ℂ, Continuous φ ∧ HasCompactSupport φ ∧
      ∀ p : P, ∫ n : N, φ (p * n) ∂Measure.haar = w p := by
  have H := TopologicalGroup.IsSES.ofClosedSubgroup N hN
  obtain ⟨r, hr, hrs, hrw⟩ := exists_pushforward_eq_of_isSES H (Measure.haar : Measure N)
    (Complex.continuous_re.comp hw) (hws.comp_left Complex.zero_re)
  obtain ⟨i, hi, his, hiw⟩ := exists_pushforward_eq_of_isSES H (Measure.haar : Measure N)
    (Complex.continuous_im.comp hw) (hws.comp_left Complex.zero_im)
  have hint : ∀ {f : P → ℝ}, Continuous f → HasCompactSupport f → ∀ p : P,
      Integrable (fun n : N => (f (p * n) : ℂ)) Measure.haar := fun hf hfs p =>
    ((hf.comp (continuous_const.mul continuous_subtypeVal)).integrable_of_hasCompactSupport
      (hfs.comp_isClosedEmbedding ((Homeomorph.mulLeft p).isClosedEmbedding.comp
        hN.isClosedEmbedding_subtypeVal))).ofReal
  refine ⟨fun p => r p + i p * Complex.I, by fun_prop,
    (hrs.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).add
      ((his.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right), fun p => ?_⟩
  rw [integral_add (hint hr hrs p) ((hint hi his p).mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]
  exact (congrArg₂ (fun a b : ℝ => (a : ℂ) + b * Complex.I) (hrw p) (hiw p)).trans
    (Complex.re_add_im _)

/-- The coefficient of `w ∈ C_c(P/N)`, as a function on `P`, is
`c⁻¹ ∫_N (∫_P conj φ(g⁻¹ p n) φ(p) dp) dn` for a function `φ ∈ C_c(P)` with fibre integral `w`. -/
private theorem isCoeffLimit_regCoeff_comp_mk (hN : IsClosed (N : Set P))
    [LocallyCompactSpace N] (h1 : IsCoeffLimit (leftRegular N) fun _ => 1) {w : P ⧸ N → ℂ}
    (hw : Continuous w) (hws : HasCompactSupport w) :
    IsCoeffLimit (leftRegular P) fun g => regCoeff w (g : P ⧸ N) := by
  obtain ⟨c, hc, hcΦ⟩ := exists_integral_eq_mul_integral_quotient hN
  obtain ⟨φ, hφ, hφs, hφw⟩ := exists_integral_fibre_eq hN hw hws
  have hlim := (h1.integral_subgroup N hN continuous_const hφ hφs).smul (inv_nonneg.2 hc.le)
  convert hlim using 1
  funext g
  -- the weight is `1`: the modular character of `P` restricts to that of `N`
  have hb : ∀ n : N, subgroupWeight N n = 1 := fun n => by
    have h := (TopologicalGroup.IsSES.ofClosedSubgroup N hN).modularCharacter_map n
    rw [subgroupWeight, show Measure.modularCharacter (n : P) = Measure.modularCharacter n from h,
      div_self, Real.sqrt_one]
    exact_mod_cast (Measure.modularCharacterFun_pos n).ne'
  have hmk : Continuous fun p : P => ((g⁻¹ * p : P) : P ⧸ N) :=
    QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id)
  have h2 := hcΦ (fun p => star (w ((g⁻¹ * p : P) : P ⧸ N)) * φ p)
    (fun x => star (w ((g : P ⧸ N)⁻¹ * x)) * w x) ((hw.comp hmk).star.mul hφ) hφs.mul_left
    fun p => by
      have : ∀ n : N, ((g⁻¹ * (p * n) : P) : P ⧸ N) = (g : P ⧸ N)⁻¹ * p := fun n => by
        rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ n.2]; rfl
      simp only [this, integral_const_mul, hφw]
  have h3 : ∫ p, star (w ((g⁻¹ * p : P) : P ⧸ N)) * φ p ∂Measure.haar =
      ∫ n : N, twoSidedCoeff φ g n ∂Measure.haar := by
    simp only [← hφw, Complex.star_def, ← integral_conj, ← integral_mul_const, twoSidedCoeff]
    refine integral_integral_swap_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (hφs.isCompact.prod
        (hN.isClosedEmbedding_subtypeVal.isCompact_preimage
          ((hφs.isCompact.inv.mul (isCompact_singleton (x := g))).mul hφs.isCompact))) ?_)
    rintro ⟨p, n⟩ hpn
    contrapose! hpn
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hpn
    have h1' : φ (g⁻¹ * p * n) ≠ 0 := fun h0 => h1 (by simp [h0])
    exact ⟨subset_tsupport _ h2, _, ⟨_, Set.inv_mem_inv.2 (subset_tsupport _ h2), g, rfl, rfl⟩, _,
      subset_tsupport _ h1', by simp [mul_assoc]⟩
  simp only [Pi.smul_apply, hb, Complex.ofReal_one, one_mul, mul_one]
  rw [← h3, h2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne',
    Complex.ofReal_one, one_mul]
  rfl

variable [T2Space (P ⧸ N)]

/-- **The regular representation of a quotient by an amenable normal subgroup**: let `N` be a
closed normal subgroup of `P` such that the constant function `1` on `N` is a limit, uniformly on
compact sets, of sums of diagonal coefficients of `λ_N`.  Then `λ_{P/N}`, as a representation of
`P`, is weakly contained in `λ_P`.  (`P/N` Hausdorff means that `N` is closed.) -/
theorem weaklyContainedIn_comap_mk_leftRegular [LocallyCompactSpace N]
    (h1 : IsCoeffLimit (leftRegular N) fun _ => 1) :
    WeaklyContainedIn ((leftRegular (P ⧸ N)).comap (QuotientGroup.mk' N) continuous_quotient_mk')
      (leftRegular P) := by
  have hN : IsClosed (N : Set P) := by
    have h := (isClosed_singleton (x := (1 : P ⧸ N))).preimage
      (QuotientGroup.continuous_mk (N := N))
    rwa [show ((↑) : P → P ⧸ N) ⁻¹' {1} = (N : Set P) from
      Set.ext fun p => QuotientGroup.eq_one_iff p] at h
  refine weaklyContainedIn_iff_isCoeffLimit.2 fun v =>
    IsCoeffLimit.of_forall_exists fun C _ ε hε => ?_
  obtain ⟨w, hw, hws, hvw⟩ := exists_norm_inner_leftRegular_sub_regCoeff_le (G := P ⧸ N) v hε
  exact ⟨_, isCoeffLimit_regCoeff_comp_mk hN h1 hw hws, fun g _ => hvw (g : P ⧸ N)⟩

/-- **Inflation from a quotient by an amenable normal subgroup preserves weak containment in the
regular representation**: if `π ≺ λ_{P/N}` and `1 ≺ λ_N`, then `π ≺ λ_P` as a representation
of `P`. -/
theorem WeaklyContainedIn.comap_mk [LocallyCompactSpace N] {π : UnitaryRep (P ⧸ N)}
    (hπ : WeaklyContainedIn π (leftRegular (P ⧸ N)))
    (h1 : IsCoeffLimit (leftRegular N) fun _ => 1) :
    WeaklyContainedIn (π.comap (QuotientGroup.mk' N) continuous_quotient_mk') (leftRegular P) :=
  (hπ.comap _ _).trans (weaklyContainedIn_comap_mk_leftRegular h1)

end GSpinGGP
