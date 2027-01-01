/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CompactExhaustion
import GSpinGGP.Foundations.HaarNormalQuotient
import GSpinGGP.Foundations.RegularSubgroup
import GSpinGGP.Foundations.WeilMeasureSES
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-!
# Weak containment in the regular representation: from a quotient to the group

Let `N` be a closed normal subgroup of a locally compact Hausdorff group `P` such that the constant
function `1` on `N` is a limit, uniformly on compact sets, of sums of diagonal coefficients of `λ_N`
(the trivial representation of `N` is weakly contained in `λ_N`, i.e. `N` is amenable).  Then
`λ_{P/N}`, as a representation of `P`, is weakly contained in `λ_P`; so if `π ≺ λ_{P/N}`, then
`π ≺ λ_P` as a representation of `P` (`WeaklyContainedIn.comap_mk`).

The hypothesis on `N` holds when every compact subset of `N` lies in a compact open subgroup
(`isCoeffLimit_one_of_forall_exists_subgroup`), e.g. when an element of an ambient totally
disconnected group contracts `N` to `1` (`isCoeffLimit_one_of_tendsto_conj`), as for unipotent
radicals over `p`-adic fields.  Unipotent real
groups are nilpotent, hence amenable, and satisfy it too.
-/

open MeasureTheory Filter Topology
open scoped Pointwise InnerProductSpace CompactlySupported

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
  refine IsCoeffLimit.of_forall_exists fun C hC ε hε => ?_
  obtain ⟨V, hVo, hVc, hCV⟩ := h C hC
  set m : ℝ := (Measure.haar : Measure N).real V
  have hm : 0 < m := ENNReal.toReal_pos (hVo.measure_pos _ ⟨1, V.one_mem⟩).ne' hVc.measure_ne_top
  -- `f = vol(V)^{-1/2} 1_V`
  let f : N → ℂ := (V : Set N).indicator fun _ => ((√m)⁻¹ : ℝ)
  have hf : MemLp f 2 (Measure.haar : Measure N) :=
    memLp_indicator_const 2 hVo.measurableSet.nullMeasurableSet _ (.inr hVc.measure_ne_top)
  refine ⟨_, isCoeffLimit_regCoeff hf, fun g hg => ?_⟩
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
  rw [h1, sub_self, norm_zero]
  exact hε.le

/-- **A contracted subgroup is amenable**, in the form `1 ≺ λ_U`: for a closed subgroup `U` of a
totally disconnected locally compact group `G`, and `c ∈ G` with `c^k u c^{-k} → 1` for `u ∈ U`.
`U` is considered as a subgroup of any subgroup `P ⊇ U`. -/
theorem isCoeffLimit_one_of_tendsto_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {U P : Subgroup G} (hU : IsClosed (U : Set G)) (hUP : U ≤ P) {c : G}
    (hc : ∀ u ∈ U, Tendsto (fun k : ℕ => c ^ k * u * (c ^ k)⁻¹) atTop (𝓝 1))
    [LocallyCompactSpace ↥(U.subgroupOf P)] [MeasurableSpace ↥P] [BorelSpace ↥P] :
    IsCoeffLimit (leftRegular ↥(U.subgroupOf P)) fun _ => 1 := by
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hUP
  refine isCoeffLimit_one_of_forall_exists_subgroup fun C hC => ?_
  obtain ⟨V, hVo, hVc, hCV⟩ :=
    exists_isOpen_isCompact_subgroup_of_tendsto_conj hU hc (hC.image e.continuous)
  exact ⟨V.comap e.toMonoidHom, hVo.preimage e.continuous,
    e.toHomeomorph.isCompact_preimage.2 hVc, fun u hu => hCV ⟨u, hu, rfl⟩⟩

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
  {N : Subgroup P} [N.Normal] [MeasurableSpace (P ⧸ N)] [BorelSpace (P ⧸ N)]

/-- Weil's formula for complex functions with a given fibre integral. -/
private theorem exists_integral_eq_mul_integral_quotient [LocallyCompactSpace N]
    (hN : IsClosed (N : Set P)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Φ : P → ℂ) (f : P ⧸ N → ℂ), Continuous Φ → HasCompactSupport Φ →
      (∀ p : P, ∫ n : N, Φ (p * n) ∂Measure.haar = f p) →
      ∫ p, Φ p ∂Measure.haar = c * ∫ x, f x ∂Measure.haar := by
  have H := TopologicalGroup.IsSES.ofClosedSubgroup N hN
  obtain ⟨c, hc, h⟩ := H.exists_integral_eq_smul_integral_pushforward
    (Measure.haar : Measure N) (Measure.haar : Measure P) (Measure.haar : Measure (P ⧸ N))
  refine ⟨c, hc, fun Φ f hΦ hΦs hf => ?_⟩
  have hR : ⇑(H.pushforward (Measure.haar : Measure N) (⟨⟨Φ, hΦ⟩, hΦs⟩ : C_c(P, ℂ))) = f :=
    funext <| QuotientGroup.mk_surjective.forall.2 fun p =>
      (H.pushforward_apply_apply _ _ p).trans (hf p)
  rw [← Complex.real_smul, ← hR]
  exact h ⟨⟨Φ, hΦ⟩, hΦs⟩

omit [MeasurableSpace (P ⧸ N)] [BorelSpace (P ⧸ N)] in
/-- Every `w ∈ C_c(P/N)` is the fibre integral of some `φ ∈ C_c(P)`: multiply `w` by a function on
`P` whose fibre integral is `1` on the support of `w`. -/
private theorem exists_integral_fibre_eq [LocallyCompactSpace N] (hN : IsClosed (N : Set P))
    {w : P ⧸ N → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) :
    ∃ φ : P → ℂ, Continuous φ ∧ HasCompactSupport φ ∧
      ∀ p : P, ∫ n : N, φ (p * n) ∂Measure.haar = w p := by
  have : IsClosed (N : Set P) := hN
  obtain ⟨β, hβ, -, hβs, -⟩ :=
    exists_continuous_one_zero_of_isCompact hws isClosed_empty (Set.disjoint_empty _)
  obtain ⟨r, hr, hrs, hrβ⟩ := exists_pushforward_eq_of_isSES
    (TopologicalGroup.IsSES.ofClosedSubgroup N hN) (Measure.haar : Measure N) β.continuous hβs
  refine ⟨fun p => r p * w p, by fun_prop,
    (hrs.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right, fun p => ?_⟩
  simp only [QuotientGroup.mk_mul_of_mem p (Subtype.property _), integral_mul_const,
    integral_complex_ofReal]
  rw [show ∫ n : N, r (p * n) ∂Measure.haar = β p from hrβ p]
  by_cases h : (p : P ⧸ N) ∈ tsupport w
  · rw [hβ h, Pi.one_apply, Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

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
        (isCompact_twoSidedSupport hN hφs (isCompact_singleton (x := g)))) ?_)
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
private theorem weaklyContainedIn_comap_mk_leftRegular [LocallyCompactSpace N]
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
