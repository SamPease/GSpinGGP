/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.XiIntegrableLam
import GSpinGGP.Foundations.CharacterAverage
import GSpinGGP.GGP.SpecPOpen
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# The weak Harish-Chandra–Schwartz space and the `ξ`-integral

For a GGP datum over a local field `F` (currently bound to `[PAdicField F]` in this file; the
definitions of the space and of the `ξ`-integral are written in unified form through
`Foundations/LocalSchwartz.lean`), this file defines the weak Harish-Chandra–Schwartz space
`𝒞^w(A_G(F)\G(F), χ⁻¹)` and the regularized integral
`𝒫_{H,ξ}(f) = ∫^*_{H(F)/A_{G,H}(F)} f(h) ξ(h) dh` on it (Thesis §9.1; Beuzart-Plessis, Astérisque
418, §7.1, pp. 159–162; cf. Waldspurger, *Une formule intégrale reliée à la conjecture locale de
Gross-Prasad, 2e partie*, §5.1), and proves Thesis Prop. 9.1.1 and Lemma 9.1.4(i) in the
non-archimedean case.

## Definitions

* `GGPData.weakSeminorm`, `GGPData.HasWeakGrowth`: `sup_g |f(g)| Ξ^G(g)⁻¹ σ_{A_G\G}(g)⁻ⁿ` and its
  finiteness.
* `GGPData.WeakSchwartzChi`: the space `𝒞^w(A_G(F)\G(F), χ⁻¹)`.
* `GGPData.IsXiExtension`: a linear form on `𝒞^w(A_G(F)\G(F), χ⁻¹)` that is continuous for the LF
  topology (`LocalIsWeakContinuous`) and agrees with `f ↦ ∫_{H/A_{G,H}} f(h) ξ(h) dh` on
  `𝒞(A_G(F)\G(F), χ⁻¹)` (Beuzart-Plessis, Prop. 7.1.1).
* `GGPData.xiExtension`, `GGPData.xiIntegral`: the chosen continuous extension to `𝒞^w` (or `0` if
  none exists), evaluated at `f ∈ 𝒞^w` and `0` outside `𝒞^w`.
* `GGPData.xiTrunc`: the truncated integral of `f ξ` over `{|λ| ≤ c} ⊆ H(F)/A_{G,H}(F)`, where
  `ξ = ψ ∘ λ` (used in the non-archimedean existence proof).

## Results

* `GGPData.xiIntegral_zero`, `GGPData.xiIntegral_add`, `GGPData.xiIntegral_smul`,
  `GGPData.xiIntegral_sub`, `GGPData.xiIntegral_sum`, `GGPData.xiIntegral_congr_datum`: linearity
  and independence of the compact subgroup `K` of the Iwasawa datum (requiring neither existence nor
  uniqueness).
* `GGPData.xiIntegral_translate_of_unique`, `GGPData.xiIntegral_conj_inv_of_unique`: equivariance
  under `H(F) × H(F)` (Beuzart-Plessis, Lemma 7.1.2(i); Thesis Lemma 9.1.4(i)) and Hermitian
  symmetry, assuming only uniqueness of the extension.
* `GGPData.xiIntegral_eq_integral_of_exists`, `GGPData.xiIntegral_eq_kernelK_of_exists`: agreement
  with the integral on `𝒞(A_G(F)\G(F), χ⁻¹)`, assuming existence of the extension.
* `GGPData.IsXiExtension.unique`, `GGPData.existsUnique_isXiExtension`: uniqueness (from compact
  support approximation, using no convergence estimates) and existence of the extension for `F`
  non-archimedean (Thesis Prop. 9.1.1; Beuzart-Plessis, Prop. 7.1.1 and (1.5.1)). Over `ℝ` and `ℂ`
  existence and uniqueness are not yet proved here.
* `GGPData.xiIntegral_eq_limUnder`, `GGPData.xiIntegral_eq_integral_of_r_eq_zero`,
  `GGPData.xiIntegral_congr_H`,
  `GGPData.exists_xiIntegral_eq_xiTrunc`, `GGPData.tendsto_xiTrunc`,
  `GGPData.exists_norm_xiIntegral_le`, `GGPData.tendsto_xiIntegral`,
  `GGPData.xiIntegral_eq_average`, `GGPData.xiIntegral_eq_integral`,
  `GGPData.xiIntegral_eq_kernelK`, `GGPData.xiIntegral_translate`, `GGPData.xiIntegral_conj_inv`:
  non-archimedean consequences, including agreement with the truncated limit and the regularization
  by averaging of Thesis (9.1.2).
* `GGPData.exists_compactSupport_approx`: non-archimedean approximation by functions of compact
  support modulo `A_G(F)`.

Thesis Lemma 9.1.4(ii) is not included.

## The truncation (non-archimedean)

`λ(h) = ∑_{0 ≤ i < r} b(z_{-i-1}, n(h) z_i)` is a sum of `r` coordinates of the unipotent part
`n(h)`.  Here the single condition `|λ(h)| ≤ c` is imposed, as suits Thesis Lemma 8.2.1(iii).
Waldspurger (2e partie, §4.3, p. 34, and §5.1, p. 60; special orthogonal groups) integrates over
`H(F) U(F)_c`, where `U(F)_c` is defined by a bound `val_F(u_{i,i-1}) ≥ -c` on each of these
coordinates.  For `r ≤ 1` the two families of domains are the same up to the parametrization by `c`.
For `r ≥ 2` the set `{|λ| ≤ c}` is larger than a set of the second kind: it contains elements
with large coordinates whose sum is small.

## Method (non-archimedean existence and uniqueness)

Let `f` be bi-invariant under a compact open subgroup `K'`.  For `u ∈ F^×` close to `1`, the element
of the split torus of the Levi of `P` acting on `z_k` by `u^k` lifts to some `S ∈ GSpin(V)(F)` with
`a = (1, S) ∈ K'`, because `GSpin(V)(F) → SO(V)(F)` is open (`isOpenMap_specP`).  Conjugation by `a`
preserves `H(F)`, its Haar measure and `f`, and multiplies `λ` by `u`.  Hence `ψ(λ)` can be replaced
by its average over `ψ(u λ)`, which vanishes for `|λ|` large (`Foundations/CharacterAverage.lean`).
The convergence of `xiTrunc` is Thesis Lemma 8.2.1(iii) (`lemma_6_5_1_iii`) and absolute
integrability on `𝒞` is Thesis Lemma 8.2.1(ii) (`lemma_6_5_1_ii`), together giving a continuous
extension on `𝒞^w`; uniqueness follows from `exists_compactSupport_approx` and
`mem_HCSchwartzChi_of_hasCompactSupportModAG`.
-/

open MeasureTheory Topology Filter
open scoped Pointwise

noncomputable section

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (χ : CentralCharOn d) (IW : d.IwasawaDatum) (ψ : NontrivialAddChar F)

/-! ## 1. Growth conditions -/

/-- The seminorm `sup_g |f(g)| Ξ^G(g)⁻¹ σ_{A_G\G}(g)⁻ⁿ` of the weak Harish-Chandra–Schwartz space
(Beuzart-Plessis, Astérisque 418, §1.5, pp. 25, 27): the general `growthSeminorm` for `Ξ^G` and
`σ_{A_G\G}`.  It is meaningful for `f` with `HasWeakGrowth IW n f`. -/
def weakSeminorm (n : ℕ) (f : ↥d.G → ℂ) : ℝ :=
  growthSeminorm IW.xiHC d.logNormModAG n f

/-- `|f| ≤ C Ξ^G σ_{A_G\G}ⁿ` for some `C`, i.e. the seminorm `weakSeminorm IW n f` is finite. -/
def HasWeakGrowth (n : ℕ) (f : ↥d.G → ℂ) : Prop :=
  HasGrowth IW.xiHC d.logNormModAG n f

/-! ## 2. The one-parameter group scaling `λ` -/

section Torus

variable {d} {S : GSpin d.QV} {u : Fˣ}
  (hS : specP d.QV S = d.torusZ fun k => u ^ ((k : ℕ) + 1))
include hS

/-- `P(S) z_j = u^j z_j`. -/
private theorem specP_zV_of_torus {j : ℤ} (hj : |j| ≤ d.r) :
    specP d.QV S (d.zV j) = ((u ^ j : Fˣ) : F) • d.zV j := by
  rw [hS, d.torusZ_zV _ hj]
  have := abs_le.1 hj
  congr 2
  unfold torusCoeff
  split_ifs with h h'
  · change u ^ _ = _
    rw [← zpow_natCast]; congr 1; simp only at h ⊢; omega
  · change (u ^ _)⁻¹ = _
    rw [← zpow_natCast, ← zpow_neg]; congr 1; simp only at h' ⊢; omega
  · rw [show j = 0 by simp only at h h'; omega, zpow_zero]

/-- `P(S)⁻¹ z_j = u^{-j} z_j`. -/
private theorem specP_inv_zV_of_torus {j : ℤ} (hj : |j| ≤ d.r) :
    specP d.QV S⁻¹ (d.zV j) = ((u ^ (-j) : Fˣ) : F) • d.zV j := by
  have hS' : specP d.QV S⁻¹ = d.torusZ fun k => u⁻¹ ^ ((k : ℕ) + 1) := by
    rw [map_inv, hS, torusZ_inv]
    exact congrArg _ (funext fun k => (inv_pow u _).symm)
  rw [specP_zV_of_torus hS' hj, inv_zpow']

/-- `S` preserves the flag `⟨z_r⟩ ⊂ ⋯ ⊂ ⟨z_r, …, z_1⟩`. -/
private theorem mem_flagStab_of_torus : S ∈ flagStab d.flag := by
  refine mem_flagStab_iff.2 fun i v hv => ?_
  refine Submodule.span_induction
    (p := fun v _ => specP d.QV S v ∈ d.flag.sub i) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    have hi : (i : ℕ) < d.r + 1 := i.2
    have hj := j.2
    rw [specP_zV_of_torus hS (by rw [abs_le]; constructor <;> omega)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- `S` commutes with `GSpin(W)`. -/
private theorem commute_incl_of_torus (a : GSpin d.QW) : S * d.incl a = d.incl a * S :=
  GSpin.commute_map_of_specP_eq _ _ (fun w => by
    rw [hS, torusZ_apply]
    exact Prod.ext rfl (funext fun _ => mul_zero _)) a

/-- `λ(a h a⁻¹) = u λ(h)` for `a = (1, S)`: the `i`-th term of `λ` is multiplied by
`u^{i+1} u^{-i}`. -/
private theorem lam_conj_of_torus {h k : ↥d.H}
    (hk : (k : ↥d.G) = d.inr S * h * (d.inr S)⁻¹) : d.lam k = u * d.lam h := by
  have hn : d.nPart k = S * d.nPart h * S⁻¹ := by
    rw [hk, d.inr_conj_eq (commute_incl_of_torus hS), nPart, map_mul d.fst,
      map_mul d.snd, snd_diag, snd_inr,
      fst_diag, fst_inr_eq_one, mul_one, inv_mul_cancel_left]
  unfold lam
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.2
  rw [hn, ← bform_specP S⁻¹, ← specP_mul_apply,
    show S⁻¹ * (S * d.nPart h * S⁻¹) = d.nPart h * S⁻¹ by group, specP_mul_apply,
    specP_inv_zV_of_torus hS (by rw [abs_le]; constructor <;> omega),
    specP_inv_zV_of_torus hS (by rw [abs_le]; constructor <;> omega), map_smul, map_smul,
    map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, ← Units.val_mul, ← zpow_add]
  congr 2
  rw [show -(i : ℤ) + -(-(i : ℤ) - 1) = 1 by ring, zpow_one]

end Torus

/-! ### Functions on `H(F)/A_{G,H}(F)` -/

/-- `λ` is a function on `H(F)/A_{G,H}(F)`. -/
private theorem lam_eq_of_mk_eq {h k : ↥d.H}
    (hhk : (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k) : d.lam h = d.lam k := by
  rw [show k = h * (h⁻¹ * k) by group, d.lam_mul,
    d.lam_eq_zero_of_mem_AGH (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hhk)), add_zero]

variable {χ} in
/-- A `χ⁻¹`-equivariant function on `G(F)` restricts to a function on `H(F)/A_{G,H}(F)`. -/
private theorem apply_eq_of_mk_eq {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) {h k : ↥d.H}
    (hhk : (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k) : f h = f k := by
  have hb := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hhk)
  have e : (k : ↥d.G) = ((⟨_, d.AGH_le_AG hb⟩ : ↥d.AG) : ↥d.G) * h := by
    change (k : ↥d.G) = ((h⁻¹ * k : ↥d.H) : ↥d.G) * h
    rw [← Subgroup.mem_center_iff.1 (d.AGH_le_center hb) h]
    exact (mul_inv_cancel_left _ _).symm
  rw [e, hf, χ.trivial_AGH _ hb, inv_one, Circle.coe_one, one_mul]

variable {d} in
/-- A function on `H(F)` that is constant on classes, evaluated at the representative of a class. -/
private theorem apply_out_mk {Y : Type*} {Φ : ↥d.H → Y}
    (hΦ : ∀ h k, (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k → Φ h = Φ k) (h : ↥d.H) :
    Φ (Quotient.out (QuotientGroup.mk h : d.HmodAGH)) = Φ h :=
  hΦ _ _ (QuotientGroup.out_eq' _)

variable {d} in
/-- A continuous function on `H(F)` that is constant on classes is continuous on the quotient. -/
private theorem continuous_out {Y : Type*} [TopologicalSpace Y] {Φ : ↥d.H → Y} (hc : Continuous Φ)
    (hΦ : ∀ h k, (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k → Φ h = Φ k) :
    Continuous fun q : d.HmodAGH => Φ (Quotient.out q) :=
  continuous_comp_out_of_invariant _ hc fun _ _ hn => hΦ _ _ (QuotientGroup.mk_mul_of_mem _ hn)

variable {d χ IW}

/-! ### The scaling automorphism -/

section Scaling

variable (d) in
/-- `x ↦ a(τ(x))` is continuous into `End(V)`. -/
private theorem continuous_torusZ_toEnd {X : Type*} [TopologicalSpace X]
    {τ : X → Fin d.r → Fˣ} (hτ : Continuous τ) :
    Continuous fun x => ((d.torusZ (τ x) : d.V ≃ₗ[F] d.V) : Module.End F d.V) := by
  have hc : ∀ i, Continuous fun x => (d.torusCoeff (τ x) i : F) := fun i => by
    have h := fun k : Fin d.r => Units.continuous_val.comp ((continuous_apply k).comp hτ)
    have h' := fun k : Fin d.r => Units.continuous_val.comp (((continuous_apply k).comp hτ).inv)
    unfold torusCoeff
    split_ifs
    exacts [h _, h' _, continuous_const]
  rw [(Module.finBasis F d.V).continuous_iff_apply]
  exact fun j => continuous_const.prodMk (continuous_pi fun i => (hc i).mul continuous_const)

variable (d) in
/-- For `K'` open and `s` small, the torus element of `SO(V)` acting on `z_k` by `(1 + s)^k` lifts
to `S ∈ GSpin(V)` with `(1, S) ∈ K'`. -/
private theorem exists_torus_lift {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ s : F, ‖s‖ ≤ ρ → ∃ (u : Fˣ) (S : GSpin d.QV),
      (u : F) = 1 + s ∧ d.inr S ∈ K' ∧ specP d.QV S = d.torusZ fun k => u ^ ((k : ℕ) + 1) := by
  let θ : Fˣ → ↥(SOGrp d.QV) := fun u => ⟨d.torusZ fun k => u ^ ((k : ℕ) + 1),
    d.torusZ_mem_SOGrp _⟩
  have hτ : Continuous fun (u : Fˣ) (k : Fin d.r) => u ^ ((k : ℕ) + 1) := by fun_prop
  have hθ : Continuous θ :=
    continuous_induced_rng.2 (TauCeti.continuous_linearEquiv_iff.2
      ⟨d.continuous_torusZ_toEnd hτ, (d.continuous_torusZ_toEnd hτ.inv).congr fun u => by
        simp only [θ, Function.comp_apply, torusZ_inv]; rfl⟩)
  have hO := (isOpenMap_specP d.nondeg_QV _ (hK'o.preimage d.continuous_inr)).preimage hθ
  have h1 := hO.mem_nhds (x := 1) ⟨1, by simp [K'.one_mem], Subtype.ext (by
    simp only [θ, one_pow]
    change specP d.QV 1 = d.torusZ 1
    rw [map_one, eq_comm]
    refine LinearEquiv.ext fun v => ?_
    rw [torusZ_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    change (d.torusCoeff 1 i : F) * v.2 i = v.2 i
    unfold torusCoeff
    split_ifs <;> simp)⟩
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Filter.mem_comap] at h1
  obtain ⟨t, ht, hts⟩ := h1
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun s hs => ?_⟩
  have hs1 : ‖s‖ < 1 := (hs.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hne : 1 + s ≠ 0 := fun h => by
    rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one] at hs1
    exact lt_irrefl _ hs1
  obtain ⟨S, hS, hSu⟩ := hts (a := Units.mk0 (1 + s) hne) (hεt (by
    rw [Metric.mem_ball, Units.val_mk0, Units.val_one, dist_eq_norm, add_sub_cancel_left]
    exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hε)))
  exact ⟨_, S, rfl, hS, congrArg Subtype.val hSu⟩

/-- Conjugation by `a = (1, S) ∈ K'`, for `S` as in `exists_torus_lift`, is an automorphism of
`H(F)` which induces a measure-preserving automorphism of `H(F)/A_{G,H}(F)`. -/
private theorem exists_conj_HmodAGH {S : GSpin d.QV} {u : Fˣ}
    (hS : specP d.QV S = d.torusZ fun k => u ^ ((k : ℕ) + 1)) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G)) (hSK : d.inr S ∈ K') :
    ∃ (e : ↥d.H ≃ₜ* ↥d.H) (T : d.HmodAGH ≃ₜ* d.HmodAGH),
      (∀ h, (e h : ↥d.G) = d.inr S * h * (d.inr S)⁻¹) ∧
      (∀ h : ↥d.H, T (QuotientGroup.mk h) = QuotientGroup.mk (e h)) ∧
      MeasurePreserving T Measure.haar Measure.haar := by
  -- `a` normalizes `H(F)`
  have hSinv : ∀ a, S⁻¹ * d.incl a = d.incl a * S⁻¹ := fun a =>
    (Commute.inv_left (commute_incl_of_torus hS a : Commute S (d.incl a))).eq
  have hnorm : d.inr S ∈ Subgroup.normalizer (d.H : Set ↥d.G) := by
    refine Subgroup.mem_normalizer_iff.2 fun h =>
      ⟨d.inr_conj_mem_H (mem_flagStab_of_torus hS) (commute_incl_of_torus hS), fun hh => ?_⟩
    have := d.inr_conj_mem_H (inv_mem (mem_flagStab_of_torus hS)) hSinv hh
    rw [map_inv] at this
    convert this using 1
    group
  let e : ↥d.H ≃ₜ* ↥d.H := d.H.normalizerConj ⟨d.inr S, hnorm⟩
  have he : ∀ h, (e h : ↥d.G) = d.inr S * h * (d.inr S)⁻¹ :=
    fun h => d.H.coe_normalizerConj_apply _ h
  -- it fixes the central subgroup `A_{G,H}(F)`, so it descends to the quotient
  have hefix : ∀ h ∈ d.AGHinH, e h = h := fun h hh => Subtype.ext (by
    rw [he, Subgroup.mem_center_iff.1 (d.AGH_le_center (Subgroup.mem_subgroupOf.1 hh)),
      mul_inv_cancel_right])
  have hmap : d.AGHinH.map e.toMulEquiv.toMonoidHom = d.AGHinH := by
    ext h
    constructor
    · rintro ⟨h', hh', rfl⟩
      exact (hefix h' hh').symm ▸ hh'
    · exact fun hh => ⟨h, hh, hefix h hh⟩
  let T : d.HmodAGH ≃ₜ* d.HmodAGH := e.quotientCongr d.AGHinH d.AGHinH hmap
  have hT : ∀ h : ↥d.H, T (QuotientGroup.mk h) = QuotientGroup.mk (e h) :=
    e.quotientCongr_mk d.AGHinH d.AGHinH hmap
  refine ⟨e, T, he, hT, T.continuous.measurable, ?_⟩
  -- it preserves the image of `K' ∩ H(F)`, hence Haar measure
  set L : Set ↥d.H := Subtype.val ⁻¹' (K' : Set ↥d.G)
  have hL : ∀ h, e h ∈ L ↔ h ∈ L := fun h => by
    simp only [L, Set.mem_preimage, he, SetLike.mem_coe]
    rw [K'.mul_mem_cancel_right (K'.inv_mem hSK), K'.mul_mem_cancel_left hSK]
  refine map_haar_eq_self_of_image_eq _ T (C := QuotientGroup.mk '' L)
    ((d.isClosed_H_in_G.isClosedEmbedding_subtypeVal.isCompact_preimage hK'c).image
      QuotientGroup.continuous_mk) ?_ ?_
  · rw [(QuotientGroup.isOpenMap_coe _ (hK'o.preimage continuous_subtypeVal)).interior_eq]
    exact ⟨_, 1, K'.one_mem, rfl⟩
  · ext q
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨e h, (hL h).2 hh, (hT h).symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨_, ⟨e.symm h, (hL _).1 (by rwa [e.apply_symm_apply]), rfl⟩, by
        rw [hT, e.apply_symm_apply]⟩

variable (d) in
/-- **Scaling of `λ`.**  For `K'` compact open and `s` small there is an automorphism of
`H(F)/A_{G,H}(F)` (conjugation by an element of `K'`) which preserves Haar measure and the functions
bi-invariant under `K'`, and multiplies `λ` by `1 + s`. -/
private theorem exists_scaling {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ s : F, ‖s‖ ≤ ρ → ∃ T : d.HmodAGH ≃ₜ* d.HmodAGH,
      MeasurePreserving T Measure.haar Measure.haar ∧
      (∀ (χ : CentralCharOn d) (f : ↥d.G → ℂ), IsChiEquivariant d χ f →
        IsBiInvariant K' f →
        ∀ q, f (Quotient.out (T q) : ↥d.H) = f (Quotient.out q : ↥d.H)) ∧
      ∀ q, d.lam (Quotient.out (T q)) = (1 + s) * d.lam (Quotient.out q) := by
  obtain ⟨ρ, hρ, hρ1, hlift⟩ := d.exists_torus_lift hK'o
  refine ⟨ρ, hρ, hρ1, fun s hs => ?_⟩
  obtain ⟨u, S, hu, hSK, hS⟩ := hlift s hs
  obtain ⟨e, T, he, hT, hTμ⟩ := exists_conj_HmodAGH hS hK'o hK'c hSK
  refine ⟨T, hTμ, fun χ f hχ hf q => ?_, fun q => ?_⟩
  · obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hT, apply_out_mk (Φ := fun h : ↥d.H => f h) fun _ _ => d.apply_eq_of_mk_eq hχ,
      apply_out_mk (Φ := fun h : ↥d.H => f h) fun _ _ => d.apply_eq_of_mk_eq hχ, he]
    exact isBiInvariant_iff_mul_mul.1 hf _ hSK _ (K'.inv_mem hSK) _
  · obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hT, apply_out_mk fun _ _ => d.lam_eq_of_mk_eq, apply_out_mk fun _ _ => d.lam_eq_of_mk_eq,
      lam_conj_of_torus hS (he h), hu]

end Scaling

/-! ## 3. The weak Harish-Chandra–Schwartz space -/

private theorem weakTerm_nonneg (n : ℕ) (f : ↥d.G → ℂ) (g : ↥d.G) :
    0 ≤ ‖f g‖ * (IW.xiHC g)⁻¹ * (d.logNormModAG g ^ n)⁻¹ :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (IW.toIwasawaDecomp.xi_nonneg g)))
    (inv_nonneg.2 (pow_nonneg (d.isLogNorm_logNormModAG.nonneg g) n))

private theorem weakTerm_le_iff {n : ℕ} {f : ↥d.G → ℂ} {g : ↥d.G} {C : ℝ} :
    ‖f g‖ * (IW.xiHC g)⁻¹ * (d.logNormModAG g ^ n)⁻¹ ≤ C ↔
      ‖f g‖ ≤ C * (IW.xiHC g * d.logNormModAG g ^ n) := by
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  exact div_le_iff₀ (mul_pos (IW.toIwasawaDecomp.xi_pos g)
    (pow_pos (d.isLogNorm_logNormModAG.pos g) n))

/-- `HasWeakGrowth` as a pointwise bound. -/
theorem hasWeakGrowth_iff {n : ℕ} {f : ↥d.G → ℂ} :
    d.HasWeakGrowth IW n f ↔ ∃ C, ∀ g, ‖f g‖ ≤ C * (IW.xiHC g * d.logNormModAG g ^ n) := by
  simp only [HasWeakGrowth, HasGrowth, bddAbove_def, Set.forall_mem_range, weakTerm_le_iff]

/-- `|f| ≤ ‖f‖_n Ξ^G σ_{A_G\G}ⁿ`. -/
theorem HasWeakGrowth.norm_le {n : ℕ} {f : ↥d.G → ℂ} (hf : d.HasWeakGrowth IW n f) (g : ↥d.G) :
    ‖f g‖ ≤ d.weakSeminorm IW n f * (IW.xiHC g * d.logNormModAG g ^ n) :=
  weakTerm_le_iff.1 (le_ciSup hf g)

/-- The seminorms `‖f‖_n` are nonnegative. -/
theorem weakSeminorm_nonneg (n : ℕ) (f : ↥d.G → ℂ) : 0 ≤ d.weakSeminorm IW n f :=
  Real.iSup_nonneg fun g => weakTerm_nonneg n f g

/-- `‖f‖_n ≤ C` if `|f| ≤ C Ξ^G σ_{A_G\G}ⁿ`. -/
theorem weakSeminorm_le {n : ℕ} {f : ↥d.G → ℂ} {C : ℝ}
    (hC : ∀ g, ‖f g‖ ≤ C * (IW.xiHC g * d.logNormModAG g ^ n)) : d.weakSeminorm IW n f ≤ C :=
  ciSup_le fun g => weakTerm_le_iff.2 (hC g)

/-- `Ξ^G σ_{A_G\G}ⁿ ≥ 0`. -/
theorem xiHC_mul_pow_nonneg (n : ℕ) (g : ↥d.G) : 0 ≤ IW.xiHC g * d.logNormModAG g ^ n :=
  mul_nonneg (IW.toIwasawaDecomp.xi_nonneg g) (pow_nonneg (d.isLogNorm_logNormModAG.nonneg g) n)

/-- The growth condition weakens as `n` grows, since `σ ≥ 1`. -/
theorem HasWeakGrowth.mono {n m : ℕ} (hnm : n ≤ m) {f : ↥d.G → ℂ} (hf : d.HasWeakGrowth IW n f) :
    d.HasWeakGrowth IW m f :=
  HasGrowth.mono IW.toIwasawaDecomp.xi_nonneg d.isLogNorm_logNormModAG.one_le hnm hf

/-- The growth condition is stable under sums. -/
theorem HasWeakGrowth.add {n : ℕ} {f f' : ↥d.G → ℂ} (hf : d.HasWeakGrowth IW n f)
    (hf' : d.HasWeakGrowth IW n f') : d.HasWeakGrowth IW n (f + f') :=
  HasGrowth.add IW.toIwasawaDecomp.xi_nonneg d.isLogNorm_logNormModAG.nonneg hf hf'

/-- The growth condition is stable under scalar multiples. -/
theorem HasWeakGrowth.smul {n : ℕ} (a : ℂ) {f : ↥d.G → ℂ} (hf : d.HasWeakGrowth IW n f) :
    d.HasWeakGrowth IW n (a • f) :=
  HasGrowth.smul a hf

/-- The growth condition is stable under differences. -/
theorem HasWeakGrowth.sub {n : ℕ} {f f' : ↥d.G → ℂ} (hf : d.HasWeakGrowth IW n f)
    (hf' : d.HasWeakGrowth IW n f') : d.HasWeakGrowth IW n (f - f') := by
  simpa [sub_eq_add_neg] using hf.add (hf'.smul (-1))

/-- The growth condition passes to dominated functions. -/
theorem HasWeakGrowth.of_norm_le {n : ℕ} {f f' : ↥d.G → ℂ} (hf : d.HasWeakGrowth IW n f)
    (h : ∀ g, ‖f' g‖ ≤ ‖f g‖) : d.HasWeakGrowth IW n f' :=
  hasWeakGrowth_iff.2 ⟨_, fun g => (h g).trans (hf.norm_le g)⟩

/-- **Translations are bounded for the seminorms**, uniformly on compact sets (BP §1.5): for
`x ∈ K₁` and `y ∈ K₂` the function `f(x⁻¹ · y)` satisfies the growth condition of `f`, with
seminorm `≪ ‖f‖_n`. -/
theorem exists_weakSeminorm_translate_le (n : ℕ) {K₁ K₂ : Set ↥d.G} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, d.HasWeakGrowth IW n f → ∀ x ∈ K₁, ∀ y ∈ K₂,
      d.HasWeakGrowth IW n (fun g => f (x⁻¹ * g * y)) ∧
        d.weakSeminorm IW n (fun g => f (x⁻¹ * g * y)) ≤ C * d.weakSeminorm IW n f := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨C, hC0, hC⟩ := IW.toIwasawaDecomp.exists_xi_mul_mul_le hK₁.inv hK₂
  obtain ⟨c, hc1, hc⟩ := d.isLogNorm_logNormModAG.exists_mul_mul_le_mul (hK₁.inv.union hK₂)
  refine ⟨C * c ^ n, by positivity, fun f hf x hx y hy => ?_⟩
  have key : ∀ g, ‖f (x⁻¹ * g * y)‖ ≤
      C * c ^ n * d.weakSeminorm IW n f * (IW.xiHC g * d.logNormModAG g ^ n) := fun g => by
    have hx' : x⁻¹ ∈ K₁⁻¹ := Set.inv_mem_inv.2 hx
    have hσ := pow_le_pow_left₀ (d.isLogNorm_logNormModAG.nonneg _)
      (hc g x⁻¹ (Or.inl hx') y (Or.inr hy)) n
    rw [mul_pow] at hσ
    refine (hf.norm_le (x⁻¹ * g * y)).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (hC g _ hx' _ hy) hσ (pow_nonneg (d.isLogNorm_logNormModAG.nonneg _) n)
        (mul_nonneg hC0.le (IW.toIwasawaDecomp.xi_nonneg g)))
      (weakSeminorm_nonneg n f)).trans_eq ?_)
    change _ * (C * IW.xiHC g * _) = _
    ring
  exact ⟨hasWeakGrowth_iff.2 ⟨_, key⟩, weakSeminorm_le key⟩

/-- The growth condition is stable under left and right translation. -/
theorem HasWeakGrowth.translate {n : ℕ} {f : ↥d.G → ℂ} (hf : d.HasWeakGrowth IW n f)
    (x y : ↥d.G) : d.HasWeakGrowth IW n fun g => f (x⁻¹ * g * y) := by
  obtain ⟨C, -, h⟩ := exists_weakSeminorm_translate_le (IW := IW) n
    (isCompact_singleton (x := x)) (isCompact_singleton (x := y))
  exact (h f hf x rfl y rfl).1

variable (d) in
private theorem exists_compactOpen_le {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) :
    ∃ K'' : Subgroup ↥d.G, IsOpen (K'' : Set ↥d.G) ∧ IsCompact (K'' : Set ↥d.G) ∧ K'' ≤ K' := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  exact exists_compactOpenSubgroup_subset (K' : Set ↥d.G) (hK'o.mem_nhds K'.one_mem)

variable (d χ IW) in
/-- **The weak Harish-Chandra–Schwartz space `𝒞^w(A_G(F)\G(F), χ⁻¹)`** (Thesis §9.1;
Beuzart-Plessis, Astérisque 418, §1.5, pp. 26–27, for the untwisted space): the functions `f` with
`f(ag) = χ(a)⁻¹ f(g)` for `a ∈ A_G(F)` that are weak Schwartz functions (`LocalIsWeakSchwartz`) for
the weights `Ξ^G` and `σ_{A_G\G}`. For `F` non-archimedean this means that `f` is bi-invariant
under some compact open subgroup and bounded by a multiple of `Ξ^G σ_{A_G\G}ⁿ` for some `n`
(`mem_weakSchwartzChi_iff`). The archimedean clause asks for `f` smooth and one `n` such that all
`R(u) L(v) f`, `u, v ∈ U(𝔤)`, are bounded by multiples of `Ξ^G σ_{A_G\G}ⁿ`.
This file still assumes `[PAdicField F]`, so the archimedean clause is at present reached only
through `Foundations/LocalSchwartz.lean`. -/
def WeakSchwartzChi : Submodule ℂ (↥d.G → ℂ) where
  carrier := {f | IsChiEquivariant d χ f ∧ LocalIsWeakSchwartz F IW.xiHC d.logNormModAG f}
  zero_mem' := ⟨fun _ _ => (mul_zero _).symm, .zero F _ _ d.isClosed_G⟩
  add_mem' := by
    rintro f f' ⟨hf, hn⟩ ⟨hf', hm⟩
    refine ⟨fun a g => ?_, hn.add IW.toIwasawaDecomp.xi_nonneg d.isLogNorm_logNormModAG.one_le hm⟩
    rw [Pi.add_apply, Pi.add_apply, hf, hf', mul_add]
  smul_mem' := by
    rintro a f ⟨hf, hn⟩
    refine ⟨fun b g => ?_, hn.smul a⟩
    rw [Pi.smul_apply, Pi.smul_apply, hf, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- `𝒞^w(A_G(F)\G(F), χ⁻¹)` for `F` non-archimedean: bi-invariance under a compact open subgroup,
`χ⁻¹`-equivariance, and `|f| ≤ C Ξ^G σ_{A_G\G}ⁿ` for some `n` and `C`. -/
theorem mem_weakSchwartzChi_iff {f : ↥d.G → ℂ} :
    f ∈ d.WeakSchwartzChi χ IW ↔
      (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ IsCompact (K' : Set ↥d.G) ∧
        IsBiInvariant K' f) ∧ IsChiEquivariant d χ f ∧ ∃ n, d.HasWeakGrowth IW n f :=
  (and_congr_right' localIsWeakSchwartz_iff).trans and_left_comm

/-- Membership in `𝒞^w(A_G(F)\G(F), χ⁻¹)` from bi-invariance under an open subgroup, not necessarily
compact. -/
theorem mem_weakSchwartzChi_of_isOpen {f : ↥d.G → ℂ} {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK' : IsBiInvariant K' f) (hf : IsChiEquivariant d χ f)
    {n : ℕ} (hn : d.HasWeakGrowth IW n f) : f ∈ d.WeakSchwartzChi χ IW := by
  obtain ⟨K'', ho, hc, hle⟩ := d.exists_compactOpen_le hK'o
  exact mem_weakSchwartzChi_iff.2 ⟨⟨K'', ho, hc, fun k hk => hK' k (hle hk)⟩, hf, n, hn⟩

variable (d χ IW) in
/-- `𝒞(A_G(F)\G(F), χ⁻¹) ⊆ 𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
theorem HCSchwartzChi_subset_weakSchwartzChi :
    d.HCSchwartzChi χ IW ⊆ d.WeakSchwartzChi χ IW :=
  fun _ hf => ⟨hf.1, hf.2.localIsWeakSchwartz⟩

/-- For `K'` open and `x, y ∈ G(F)`, there is a compact open subgroup `K''` such that
bi-`K'`-invariance of `f` implies bi-`K''`-invariance of `g ↦ f (x⁻¹ * g * y)`. -/
private theorem exists_compactOpen_biInvariant_translate (d : GGPData F) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (x y : ↥d.G) :
    ∃ K'' : Subgroup ↥d.G, IsOpen (K'' : Set ↥d.G) ∧ IsCompact (K'' : Set ↥d.G) ∧
      ∀ f : ↥d.G → ℂ, IsBiInvariant K' f → IsBiInvariant K'' fun g => f (x⁻¹ * g * y) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K'', ho, hc, h⟩ := exists_compactOpenSubgroup_conj_mem
    (Set.toFinite {x, y}).isCompact (hK'o.mem_nhds K'.one_mem)
  exact ⟨K'', ho, hc, fun f hf => hf.translate (fun κ hκ => h κ hκ x (by simp))
    fun κ hκ => h κ hκ y (by simp)⟩

private theorem isChiEquivariant_translate {f : ↥d.G → ℂ} (hf : IsChiEquivariant d χ f)
    (x y : ↥d.G) : IsChiEquivariant d χ fun g => f (x⁻¹ * g * y) := by
  intro a g
  have ha := Subgroup.mem_center_iff.1 (d.AG_le_center a.property) x⁻¹
  change f (x⁻¹ * (a * g) * y) = _
  rw [← mul_assoc, ha, mul_assoc, mul_assoc, ← mul_assoc x⁻¹, hf]

private theorem isBiInvariant_conj_inv {K' : Subgroup ↥d.G} {f : ↥d.G → ℂ}
    (hK' : IsBiInvariant K' f) : IsBiInvariant K' fun g => star (f g⁻¹) := fun k hk g =>
  ⟨congrArg star (by rw [mul_inv_rev]; exact (hK' _ (K'.inv_mem hk) _).2),
    congrArg star (by rw [mul_inv_rev]; exact (hK' _ (K'.inv_mem hk) _).1)⟩

private theorem isChiEquivariant_conj_inv {f : ↥d.G → ℂ} (hf : IsChiEquivariant d χ f) :
    IsChiEquivariant d χ fun g => star (f g⁻¹) := by
  intro a g
  have ha : ((a : ↥d.G) * g)⁻¹ = ((a⁻¹ : ↥d.AG) : ↥d.G) * g⁻¹ := by
    rw [mul_inv_rev, Subgroup.coe_inv]
    exact Subgroup.mem_center_iff.1 (inv_mem (d.AG_le_center a.property)) g⁻¹
  change star (f ((a : ↥d.G) * g)⁻¹) = _
  rw [ha, hf, star_mul', map_inv, inv_inv, Circle.coe_inv_eq_conj]
  rfl

/-- `𝒞^w(A_G(F)\G(F), χ⁻¹)` is stable under left and right translation. -/
theorem translate_mem_weakSchwartzChi {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    (x y : ↥d.G) : (fun g => f (x⁻¹ * g * y)) ∈ d.WeakSchwartzChi χ IW := by
  obtain ⟨⟨K', hK'o, -, hK'⟩, hχ, n, hn⟩ := mem_weakSchwartzChi_iff.1 hf
  obtain ⟨K'', hK''o, hK''c, hbi⟩ := d.exists_compactOpen_biInvariant_translate hK'o x y
  exact mem_weakSchwartzChi_iff.2 ⟨⟨K'', hK''o, hK''c, hbi f hK'⟩,
    isChiEquivariant_translate hχ x y, n, hn.translate x y⟩

/-- `𝒞(A_G(F)\G(F), χ⁻¹)` is stable under left and right translation. -/
theorem translate_mem_HCSchwartzChi {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW)
    (x y : ↥d.G) : (fun g => f (x⁻¹ * g * y)) ∈ d.HCSchwartzChi χ IW := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨⟨K', hK'o, -, hK'⟩, hχ, hdec⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  obtain ⟨K'', hK''o, hK''c, hbi⟩ := d.exists_compactOpen_biInvariant_translate hK'o x y
  obtain ⟨C, hC0, hC⟩ := IW.toIwasawaDecomp.exists_xi_mul_mul_le
    (isCompact_singleton (x := x⁻¹)) (isCompact_singleton (x := y))
  obtain ⟨c, hc1, hc⟩ := d.isLogNorm_logNormModAG.exists_mul_mul_le_mul
    ((isCompact_singleton (x := x)).union (isCompact_singleton (x := y⁻¹)))
  refine (d.mem_HCSchwartzChi_iff χ).2 ⟨⟨K'', hK''o, hK''c, hbi f hK'⟩,
    isChiEquivariant_translate hχ x y, fun n => ?_⟩
  obtain ⟨M, hM⟩ := hdec n
  refine ⟨C * c ^ n * max M 0, ?_⟩
  rintro _ ⟨g, rfl⟩
  set g' : ↥d.G := x⁻¹ * g * y
  have hξg' : 0 < IW.xiHC g' := IW.toIwasawaDecomp.xi_pos g'
  have hξg : 0 < IW.xiHC g := IW.toIwasawaDecomp.xi_pos g
  have hξ : (IW.xiHC g)⁻¹ ≤ C * (IW.xiHC g')⁻¹ := by
    have h1 : IW.xiHC g' ≤ C * IW.xiHC g := hC g x⁻¹ rfl y rfl
    rw [← div_eq_mul_inv, le_div_iff₀ hξg']
    exact (inv_mul_le_iff₀ hξg).2 (by linarith)
  have hσ : d.logNormModAG g ≤ c * d.logNormModAG g' := by
    simpa [g', mul_assoc] using hc g' x (Or.inl rfl) y⁻¹ (Or.inr rfl)
  have hσn : d.logNormModAG g ^ n ≤ c ^ n * d.logNormModAG g' ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (d.isLogNorm_logNormModAG.nonneg g) hσ n
  dsimp only
  calc ‖f g'‖ * (IW.xiHC g)⁻¹ * d.logNormModAG g ^ n
      ≤ ‖f g'‖ * (C * (IW.xiHC g')⁻¹) * (c ^ n * d.logNormModAG g' ^ n) := by
        gcongr
        exact pow_nonneg (d.isLogNorm_logNormModAG.nonneg g) n
    _ = C * c ^ n * (‖f g'‖ * (IW.xiHC g')⁻¹ * d.logNormModAG g' ^ n) := by ring
    _ ≤ C * c ^ n * max M 0 := mul_le_mul_of_nonneg_left
        ((hM ⟨g', rfl⟩).trans (le_max_left _ _)) (by positivity)

/-- `𝒞^w(A_G(F)\G(F), χ⁻¹)` is stable under `f ↦ (g ↦ conj f(g⁻¹))`. -/
theorem conj_inv_mem_weakSchwartzChi {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    (fun g => star (f g⁻¹)) ∈ d.WeakSchwartzChi χ IW := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, hχ, n, hn⟩ := mem_weakSchwartzChi_iff.1 hf
  exact mem_weakSchwartzChi_iff.2 ⟨⟨K', hK'o, hK'c, isBiInvariant_conj_inv hK'⟩,
    isChiEquivariant_conj_inv hχ, n,
    hn.conj_inv IW.toIwasawaDecomp.xi_inv d.isLogNorm_logNormModAG.inv_eq⟩

/-- `𝒞(A_G(F)\G(F), χ⁻¹)` is stable under `f ↦ (g ↦ conj f(g⁻¹))`. -/
private theorem conj_inv_mem_HCSchwartzChi {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    (fun g => star (f g⁻¹)) ∈ d.HCSchwartzChi χ IW := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨⟨K', hK'o, hK'c, hK'⟩, hχ, hdec⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  exact (d.mem_HCSchwartzChi_iff χ).2 ⟨⟨K', hK'o, hK'c, isBiInvariant_conj_inv hK'⟩,
    isChiEquivariant_conj_inv hχ, fun n =>
      HasDecay.conj_inv IW.toIwasawaDecomp.xi_inv d.isLogNorm_logNormModAG.inv_eq (hdec n)⟩

/-! ## 4. The `ξ`-integral as the continuous extension (unified interface) -/

/-- The defining property of the `ξ`-integral (Beuzart-Plessis, Astérisque 418, Prop. 7.1.1,
pp. 159–161; Thesis Prop. 9.1.1): `ℓ` is a linear form on `𝒞^w(A_G(F)\G(F), χ⁻¹)`, continuous for
its LF topology (`LocalIsWeakContinuous`), which agrees with `f ↦ ∫_{H/A_{G,H}} f(h) ξ(h) dh` on
`𝒞(A_G(F)\G(F), χ⁻¹)`. -/
structure IsXiExtension (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (ℓ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ) : Prop where
  continuous : LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW) ℓ
  eq_integral : ∀ f : ↥(d.WeakSchwartzChi χ IW), (f : ↥d.G → ℂ) ∈ d.HCSchwartzChi χ IW →
    ℓ f = ∫ q : d.HmodAGH, (f : ↥d.G → ℂ) (Quotient.out q : ↥d.H) *
      d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar

/-- **The `ξ`-integral as a linear form on `𝒞^w(A_G(F)\G(F), χ⁻¹)`** (Beuzart-Plessis, Astérisque
418, Prop. 7.1.1, pp. 159–161; Thesis Prop. 9.1.1): the chosen continuous linear extension of
`f ↦ ∫_{H/A_{G,H}} f ξ` to `𝒞^w`, and `0` if none exists. Existence and uniqueness are proved below
for `F` non-archimedean (`existsUnique_isXiExtension`). -/
def xiExtension (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ :=
  open scoped Classical in
  if h : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ then h.choose else 0

/-- **The `ξ`-integral** `𝒫_{H,ξ}(f) = ∫^*_{H(F)/A_{G,H}(F)} f(h) ξ(h) dh` (Beuzart-Plessis,
Astérisque 418, Prop. 7.1.1, pp. 159–161; Thesis Prop. 9.1.1): the value of `xiExtension` at `f`
when `f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)`, and `0` otherwise. For `F` non-archimedean this agrees on `𝒞^w`
with the truncated limit (`xiIntegral_eq_limUnder`) and with the regularization by averaging of
Thesis (9.1.2) (`xiIntegral_eq_average`). -/
def xiIntegral (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (f : ↥d.G → ℂ) : ℂ :=
  open scoped Classical in
  if hf : f ∈ d.WeakSchwartzChi χ IW then d.xiExtension χ ψ IW ⟨f, hf⟩ else 0

/-- On `𝒞^w`, `xiIntegral` is the evaluation of `xiExtension`. -/
theorem xiIntegral_of_mem {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW f = d.xiExtension χ ψ IW ⟨f, hf⟩ :=
  dite_eq_left hf

/-- Outside `𝒞^w`, `xiIntegral` is `0`. -/
theorem xiIntegral_of_notMem {f : ↥d.G → ℂ} (hf : f ∉ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW f = 0 :=
  dite_eq_right hf

/-- When an extension exists, `xiExtension` satisfies `IsXiExtension`. -/
theorem isXiExtension_xiExtension {ψ : NontrivialAddChar F}
    (hE : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ) :
    d.IsXiExtension χ ψ IW (d.xiExtension χ ψ IW) := by
  classical
  simpa only [xiExtension, dite_eq_left hE] using hE.choose_spec

/-- When the extension is unique, `xiExtension` equals any form satisfying `IsXiExtension`. -/
theorem xiExtension_eq_of_isXiExtension {ψ : NontrivialAddChar F}
    (hU : ∀ ℓ₁ ℓ₂, d.IsXiExtension χ ψ IW ℓ₁ → d.IsXiExtension χ ψ IW ℓ₂ → ℓ₁ = ℓ₂)
    {ℓ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ} (hℓ : d.IsXiExtension χ ψ IW ℓ) :
    d.xiExtension χ ψ IW = ℓ :=
  hU _ _ (isXiExtension_xiExtension ⟨ℓ, hℓ⟩) hℓ

/-- `xiExtension` is continuous on `𝒞^w` (whether or not a non-trivial extension exists). -/
theorem continuous_xiExtension (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) :
    LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW)
      (d.xiExtension χ ψ IW) := by
  classical
  by_cases hE : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ
  · exact (isXiExtension_xiExtension hE).continuous
  · rw [xiExtension, dite_eq_right hE]
    exact LocalIsWeakContinuous.zero F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW)
      d.isClosed_G

/-! ### Properties requiring neither existence nor uniqueness -/

/-- The `ξ`-integral of `0`. -/
theorem xiIntegral_zero (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) : d.xiIntegral χ ψ IW 0 = 0 := by
  rw [xiIntegral_of_mem ψ (zero_mem _)]
  exact map_zero _

/-- Additivity of the `ξ`-integral (Thesis Prop. 9.1.1). -/
theorem xiIntegral_add {f f' : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hf' : f' ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW (f + f') = d.xiIntegral χ ψ IW f + d.xiIntegral χ ψ IW f' := by
  rw [xiIntegral_of_mem ψ (add_mem hf hf'), xiIntegral_of_mem ψ hf, xiIntegral_of_mem ψ hf']
  exact map_add (d.xiExtension χ ψ IW) ⟨f, hf⟩ ⟨f', hf'⟩

/-- Homogeneity of the `ξ`-integral (Thesis Prop. 9.1.1). Holds for every `f`: outside `𝒞^w`,
both sides vanish (for `a = 0` by `xiIntegral_zero`, and for `a ≠ 0` because `a • f ∉ 𝒞^w`). -/
theorem xiIntegral_smul (a : ℂ) (f : ↥d.G → ℂ) :
    d.xiIntegral χ ψ IW (a • f) = a * d.xiIntegral χ ψ IW f := by
  by_cases hf : f ∈ d.WeakSchwartzChi χ IW
  · rw [xiIntegral_of_mem ψ (Submodule.smul_mem _ a hf), xiIntegral_of_mem ψ hf]
    exact map_smul (d.xiExtension χ ψ IW) a ⟨f, hf⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, zero_mul, xiIntegral_zero]
    · rw [xiIntegral_of_notMem ψ hf, mul_zero,
        xiIntegral_of_notMem ψ (mt (Submodule.smul_mem_iff _ ha).1 hf)]

/-- The `ξ`-integral of a difference (Thesis Prop. 9.1.1). -/
theorem xiIntegral_sub {f f' : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hf' : f' ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW (f - f') = d.xiIntegral χ ψ IW f - d.xiIntegral χ ψ IW f' := by
  rw [xiIntegral_of_mem ψ (sub_mem hf hf'), xiIntegral_of_mem ψ hf, xiIntegral_of_mem ψ hf']
  exact map_sub (d.xiExtension χ ψ IW) ⟨f, hf⟩ ⟨f', hf'⟩

/-- The `ξ`-integral of a finite sum. -/
theorem xiIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ↥d.G → ℂ}
    (hf : ∀ i ∈ s, f i ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW (∑ i ∈ s, f i) = ∑ i ∈ s, d.xiIntegral χ ψ IW (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact d.xiIntegral_zero χ ψ IW
  | insert i s hi ih =>
    have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih hs,
      xiIntegral_add ψ (hf i (Finset.mem_insert_self i s)) (Submodule.sum_mem _ hs)]

private theorem choose_congr {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W W' : Submodule ℂ V} (hW : W = W')
    {P : (↥W →ₗ[ℂ] ℂ) → Prop} {P' : (↥W' →ₗ[ℂ] ℂ) → Prop}
    (hP : ∀ ℓ, P ℓ ↔ P' (ℓ.comp (LinearEquiv.ofEq W W' hW).symm.toLinearMap)) (x : V) :
    open scoped Classical in
    (if hx : x ∈ W then (if h : ∃ ℓ, P ℓ then h.choose else 0) ⟨x, hx⟩ else 0) =
      if hx : x ∈ W' then (if h : ∃ ℓ, P' ℓ then h.choose else 0) ⟨x, hx⟩ else 0 := by
  subst hW
  have hPe : P = P' := funext fun ℓ => propext (by simpa using hP ℓ)
  subst hPe
  rfl

variable (d χ) in
/-- **Independence of the compact subgroup `K`**: two Iwasawa data with the same minimal parabolic
flags define the same spaces `𝒞`, `𝒞^w`, the same extension predicate and the same `ξ`-integral.
Neither existence nor uniqueness of the extension is assumed. -/
theorem xiIntegral_congr_datum {IW IW' : d.IwasawaDatum} (hW : IW.FW = IW'.FW) (hV : IW.FV = IW'.FV)
    (f : ↥d.G → ℂ) : d.xiIntegral χ ψ IW f = d.xiIntegral χ ψ IW' f := by
  obtain ⟨c, C, hc, hC, heq⟩ := IW.exists_xiHC_equiv IW' hW hV
  have hle₁ : ∀ g, c * IW'.xiHC g ≤ IW.xiHC g := fun g => (heq g).1
  have hle₂ : ∀ g, C⁻¹ * IW.xiHC g ≤ IW'.xiHC g := fun g => (inv_mul_le_iff₀ hC).2 (heq g).2
  have hξ := IW.toIwasawaDecomp.xi_pos
  have hξ' := IW'.toIwasawaDecomp.xi_pos
  have hσ := d.isLogNorm_logNormModAG.nonneg
  have hHC : d.HCSchwartzChi χ IW = d.HCSchwartzChi χ IW' :=
    Set.ext fun g => and_congr_right fun _ =>
      ⟨fun h => h.of_le_weight hξ hσ (inv_pos.2 hC) hle₂, fun h => h.of_le_weight hξ' hσ hc hle₁⟩
  have hWeak : d.WeakSchwartzChi χ IW = d.WeakSchwartzChi χ IW' :=
    Submodule.ext fun g => and_congr_right fun _ =>
      ⟨fun h => h.of_le_weight hξ hσ (inv_pos.2 hC) hle₂, fun h => h.of_le_weight hξ' hσ hc hle₁⟩
  refine choose_congr hWeak (fun ℓ => ?_) f
  let e := LinearEquiv.ofEq _ _ hWeak
  constructor
  · intro hℓ
    refine ⟨(LocalIsWeakContinuous.congr_submodule hWeak).1
      (hℓ.continuous.of_le_weight hξ' hσ hc hle₁), fun g hg => ?_⟩
    exact hℓ.eq_integral (e.symm g) (hHC ▸ hg)
  · intro hℓ
    refine ⟨((LocalIsWeakContinuous.congr_submodule hWeak).2
      hℓ.continuous).of_le_weight hξ hσ (inv_pos.2 hC) hle₂, fun g hg => ?_⟩
    have hcoe : ∀ {W W' : Submodule ℂ (↥d.G → ℂ)} (h : W = W') (x : ↥W),
        ((LinearEquiv.ofEq W W' h x : ↥W') : ↥d.G → ℂ) = x := by
      rintro W _ rfl x; rfl
    have h1 := hℓ.eq_integral (e g) (hHC ▸ hg)
    simpa only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, hcoe] using h1

/-! ### Properties requiring existence of the extension -/

/-- On `𝒞(A_G(F)\G(F), χ⁻¹)` the `ξ`-integral equals `∫_{H/A_{G,H}} f(h) ξ(h) dh`, provided a
continuous extension exists (Beuzart-Plessis, Astérisque 418, Prop. 7.1.1; Thesis Prop. 9.1.1). -/
theorem xiIntegral_eq_integral_of_exists {ψ : NontrivialAddChar F}
    (hE : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ) {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW f = ∫ q : d.HmodAGH,
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar := by
  rw [xiIntegral_of_mem ψ (HCSchwartzChi_subset_weakSchwartzChi d χ IW hf)]
  exact (isXiExtension_xiExtension hE).eq_integral ⟨f, _⟩ hf

/-- On `𝒞(A_G(F)\G(F), χ⁻¹)` the `ξ`-integral equals `K(f, 1)`, provided a continuous extension
exists (Thesis Prop. 9.1.1 and §10.1). -/
theorem xiIntegral_eq_kernelK_of_exists {ψ : NontrivialAddChar F}
    (hE : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ) {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW f = kernelK d ψ f 1 := by
  rw [xiIntegral_eq_integral_of_exists hE hf]
  simp only [kernelK, kernelIntegrand, inv_one, one_mul, mul_one]

/-! ### Properties requiring uniqueness of the extension -/

/-- Invariance of the Haar measure of `H(F)/A_{G,H}(F)` under `h ↦ h₀⁻¹ h h₁`, for functions on
`H(F)` that are constant on classes. -/
private theorem integral_mul_mul_out {Φ : ↥d.H → ℂ}
    (hΦ : ∀ h k, (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k → Φ h = Φ k)
    (h₀ h₁ : ↥d.H) : ∫ q : d.HmodAGH, Φ (h₀⁻¹ * Quotient.out q * h₁) ∂Measure.haar =
      ∫ q : d.HmodAGH, Φ (Quotient.out q) ∂Measure.haar := by
  have := d.isMulRightInvariant_haar_HmodAGH
  rw [← integral_mul_left_eq_self (μ := (Measure.haar : Measure d.HmodAGH))
      (fun q : d.HmodAGH => Φ (Quotient.out q)) (QuotientGroup.mk h₀⁻¹),
    ← integral_mul_right_eq_self (μ := (Measure.haar : Measure d.HmodAGH))
      (fun q : d.HmodAGH => Φ (Quotient.out (QuotientGroup.mk h₀⁻¹ * q))) (QuotientGroup.mk h₁)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [← QuotientGroup.mk_mul]
  rw [mul_assoc]
  exact hΦ _ _ (by simp only [QuotientGroup.mk_mul, QuotientGroup.out_eq'])

/-- Change of variables `h ↦ h₀⁻¹ h h₁` in the integral `∫_{H/A_{G,H}} f(h) ξ(h) dh`. -/
private theorem integral_translate_xi {f : ↥d.G → ℂ} (hf : IsChiEquivariant d χ f)
    (h₀ h₁ : ↥d.H) :
    ∫ q : d.HmodAGH, f ((h₀ : ↥d.G)⁻¹ * (Quotient.out q : ↥d.H) * h₁) *
        d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar =
      d.xi ψ.toAddChar h₀ * (d.xi ψ.toAddChar h₁)⁻¹ *
        ∫ q : d.HmodAGH, f (Quotient.out q : ↥d.H) *
          d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar := by
  have hξ : ∀ h, d.xi ψ.toAddChar h ≠ 0 := fun h => Circle.coe_ne_zero _
  rw [← integral_mul_mul_out (Φ := fun h : ↥d.H => f h * d.xi ψ.toAddChar h)
      (fun h k hhk => by simp only [d.apply_eq_of_mk_eq hf hhk, xi, d.lam_eq_of_mk_eq hhk]) h₀ h₁,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, d.xi_mul, d.xi_inv]
  field_simp [hξ h₀, hξ h₁]

/-- Translation `f ↦ f(x⁻¹ · y)` as a linear map on `𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
def translateWeak (d : GGPData F) (χ : CentralCharOn d) (IW : d.IwasawaDatum)
    (x y : ↥d.G) : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ↥(d.WeakSchwartzChi χ IW) :=
  (LinearMap.funLeft ℂ ℂ fun g : ↥d.G => x⁻¹ * g * y).restrict
    fun _ hf => translate_mem_weakSchwartzChi hf x y

/-- Continuity is stable under translation (the only non-archimedean step in the equivariance of the
`ξ`-integral). -/
private theorem continuous_smul_comp_translateWeak {ℓ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ}
    (hℓ : LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW) ℓ)
    (c : ℂ) (x y : ↥d.G) :
    LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW)
      (c • ℓ ∘ₗ translateWeak d χ IW x y) := by
  refine localIsWeakContinuous_iff.2 fun K' hK'o hK'c n => ?_
  obtain ⟨K'', hK''o, hK''c, hbi⟩ := d.exists_compactOpen_biInvariant_translate hK'o x y
  obtain ⟨C₁, hC₁⟩ := localIsWeakContinuous_iff.1 hℓ K'' hK''o hK''c n
  obtain ⟨C₂, -, hC₂⟩ := exists_weakSeminorm_translate_le (IW := IW) n
    (isCompact_singleton (x := x)) (isCompact_singleton (x := y))
  refine ⟨‖c‖ * (max C₁ 0 * C₂), fun g hgK hgn => ?_⟩
  obtain ⟨hn, hs⟩ := hC₂ g.val hgn x rfl y rfl
  have h1 := (hC₁ (translateWeak d χ IW x y g) (hbi g.val hgK) hn).trans
    ((mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (weakSeminorm_nonneg n _)).trans
      (mul_le_mul_of_nonneg_left hs (le_max_right _ _)))
  rw [LinearMap.smul_apply, norm_smul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

/-- **Equivariance of the `ξ`-integral** (Beuzart-Plessis, Astérisque 418, Lemma 7.1.2(i), p. 161;
Thesis Lemma 9.1.4(i)): `𝒫_{H,ξ}(f(h₀⁻¹ · h₁)) = ξ(h₀) ξ(h₁)⁻¹ 𝒫_{H,ξ}(f)` for `h₀, h₁ ∈ H(F)`,
assuming only uniqueness of the continuous extension (if none exists, both sides are `0`). -/
theorem xiIntegral_translate_of_unique {ψ : NontrivialAddChar F}
    (hU : ∀ ℓ₁ ℓ₂, d.IsXiExtension χ ψ IW ℓ₁ → d.IsXiExtension χ ψ IW ℓ₂ → ℓ₁ = ℓ₂)
    {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) (h₀ h₁ : ↥d.H) :
    d.xiIntegral χ ψ IW (fun g => f ((h₀ : ↥d.G)⁻¹ * g * h₁)) =
      d.xi ψ.toAddChar h₀ * (d.xi ψ.toAddChar h₁)⁻¹ * d.xiIntegral χ ψ IW f := by
  rw [xiIntegral_of_mem ψ hf, xiIntegral_of_mem ψ (translate_mem_weakSchwartzChi hf h₀ h₁)]
  by_cases hE : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ
  · have hℓ := isXiExtension_xiExtension hE
    have hc : d.xi ψ.toAddChar h₀ * (d.xi ψ.toAddChar h₁)⁻¹ ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero _) (inv_ne_zero (Circle.coe_ne_zero _))
    -- the translate of the extension, divided by `ξ(h₀) ξ(h₁)⁻¹`, is again an extension
    have h := hU _ _ ⟨continuous_smul_comp_translateWeak hℓ.continuous
      (d.xi ψ.toAddChar h₀ * (d.xi ψ.toAddChar h₁)⁻¹)⁻¹ h₀ h₁, fun g hg => by
        have h1 := (hℓ.eq_integral (translateWeak d χ IW h₀ h₁ g)
          (translate_mem_HCSchwartzChi hg h₀ h₁)).trans (integral_translate_xi ψ g.property.1 h₀ h₁)
        rw [LinearMap.smul_apply, LinearMap.comp_apply, h1, smul_eq_mul,
          inv_mul_cancel_left₀ hc]⟩ hℓ
    exact (inv_mul_eq_iff_eq_mul₀ hc).1 (LinearMap.congr_fun h ⟨f, hf⟩)
  · simp [xiExtension, dite_eq_right hE]

/-- Conjugation-inversion `f ↦ (g ↦ conj f(g⁻¹))` as a conjugate-linear map on
`𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
private def conjInvWeak (d : GGPData F) (χ : CentralCharOn d) (IW : d.IwasawaDatum) :
    ↥(d.WeakSchwartzChi χ IW) →ₗ⋆[ℂ] ↥(d.WeakSchwartzChi χ IW) where
  toFun g := ⟨fun x => star (g.val x⁻¹), conj_inv_mem_weakSchwartzChi g.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ => star_add _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => star_mul' _ _)

/-- Continuity is stable under `ℓ ↦ (g ↦ conj ℓ(g^*))` (the only non-archimedean step in the
Hermitian symmetry of the `ξ`-integral). -/
private theorem continuous_star_comp_conjInvWeak {ℓ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ}
    (hℓ : LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW) ℓ) :
    LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW)
      ((starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap.comp (ℓ.comp (conjInvWeak d χ IW))) := by
  have := d.isMulRightInvariant_haar_G
  refine localIsWeakContinuous_iff.2 fun K' hK'o hK'c n => ?_
  obtain ⟨C, hC⟩ := localIsWeakContinuous_iff.1 hℓ K' hK'o hK'c n
  refine ⟨C, fun g hgK hgn => ?_⟩
  have hxi : ∀ g, IW.xiHC g⁻¹ = IW.xiHC g := IW.toIwasawaDecomp.xi_inv
  change ‖star (ℓ (conjInvWeak d χ IW g))‖ ≤ _
  rw [norm_star, ← growthSeminorm_conj_inv hxi d.isLogNorm_logNormModAG.inv_eq n g.val]
  exact hC (conjInvWeak d χ IW g) (isBiInvariant_conj_inv hgK)
    (hgn.conj_inv hxi d.isLogNorm_logNormModAG.inv_eq)

/-- **Hermitian symmetry of the `ξ`-integral**: `𝒫_{H,ξ}(g ↦ conj f(g⁻¹)) = conj 𝒫_{H,ξ}(f)`,
assuming only uniqueness of the continuous extension (if none exists, both sides are `0`). -/
theorem xiIntegral_conj_inv_of_unique {ψ : NontrivialAddChar F}
    (hU : ∀ ℓ₁ ℓ₂, d.IsXiExtension χ ψ IW ℓ₁ → d.IsXiExtension χ ψ IW ℓ₂ → ℓ₁ = ℓ₂)
    {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW (fun g => star (f g⁻¹)) = star (d.xiIntegral χ ψ IW f) := by
  rw [xiIntegral_of_mem ψ hf, xiIntegral_of_mem ψ (conj_inv_mem_weakSchwartzChi hf)]
  by_cases hE : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ
  · -- When an extension `ℓ` exists, `g ↦ conj ℓ(g^*)` is again a `ℂ`-linear extension.
    set ℓ := d.xiExtension χ ψ IW
    have hℓ : d.IsXiExtension χ ψ IW ℓ := isXiExtension_xiExtension hE
    let ℓ' : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ :=
      (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap.comp (ℓ.comp (conjInvWeak d χ IW))
    have hℓ' : d.IsXiExtension χ ψ IW ℓ' := by
      refine ⟨continuous_star_comp_conjInvWeak hℓ.continuous, fun g hg => ?_⟩
      -- Agreement with the integral on `𝒞` by inversion invariance of Haar measure.
      have := d.isMulRightInvariant_haar_HmodAGH
      have : MeasurableMul₂ d.HmodAGH := ContinuousMul.measurableMul₂
      have := Measure.isInvInvariant_of_isMulRightInvariant (Measure.haar : Measure d.HmodAGH)
      change star (ℓ (conjInvWeak d χ IW g)) = _
      rw [hℓ.eq_integral _ (conj_inv_mem_HCSchwartzChi hg)]
      have hpt : ∀ h : ↥d.H, star (g.val (h : ↥d.G)⁻¹) * d.xi ψ.toAddChar h =
          starRingEnd ℂ (g.val (h⁻¹ : ↥d.H) * d.xi ψ.toAddChar h⁻¹) := fun h => by
        rw [map_mul, d.xi_inv, xi, ← Circle.coe_inv, ← Circle.coe_inv_eq_conj, inv_inv]
        rfl
      simp_rw [conjInvWeak, LinearMap.coe_mk, AddHom.coe_mk, hpt]
      rw [integral_conj, Complex.star_def, starRingEnd_self_apply,
        ← integral_inv_eq_self _ (Measure.haar : Measure d.HmodAGH)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      have hmk : (QuotientGroup.mk (Quotient.out (q⁻¹ : d.HmodAGH) : ↥d.H)⁻¹ : d.HmodAGH) =
          QuotientGroup.mk (Quotient.out q) := by
        simp only [QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_inv]
      simp only [d.apply_eq_of_mk_eq g.property.1 hmk, xi, d.lam_eq_of_mk_eq hmk]
    have hres := congrArg star (LinearMap.congr_fun (hU ℓ' ℓ hℓ' hℓ) ⟨f, hf⟩)
    simpa [ℓ', conjInvWeak] using hres
  · simp [xiExtension, dite_eq_right hE]

/-! ## 5. Truncated integrals and non-archimedean existence -/

variable (d) in
/-- `∫_{|λ(h)| ≤ c} f(h) ξ(h) dh`, over `H(F)/A_{G,H}(F)` with its Haar measure. The truncation
`|λ(h)| ≤ c` is adapted to Thesis Lemma 8.2.1(iii); it is analogous to that of Waldspurger, 2e
partie, §5.1, p. 60, which bounds each of the `r` coordinates whose sum is `λ`. The integrand and
`λ` are invariant under `A_{G,H}(F)`, and the integral is written with coset representatives, as in
`kernelK`. Non-archimedean by nature. -/
def xiTrunc (c : ℝ) (f : ↥d.G → ℂ) : ℂ :=
  ∫ q in {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c},
    f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar

variable (d) in
/-- The truncated limit `lim_{c → ∞} xiTrunc c f`, used to construct the continuous extension in
the non-archimedean case. -/
private def xiTruncLim (f : ↥d.G → ℂ) : ℂ := limUnder atTop fun c : ℝ => d.xiTrunc ψ c f

variable (d) in
/-- `|ξ(h)| = 1`. -/
theorem norm_xi (h : ↥d.H) : ‖d.xi ψ.toAddChar h‖ = 1 := Circle.norm_coe _

variable (d) in
private theorem measurableSet_trunc (c : ℝ) :
    MeasurableSet {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c} :=
  (isClosed_le d.continuous_lam_out.norm continuous_const).measurableSet

/-- Elements of `𝒞^w` are continuous. -/
private theorem continuous_of_mem {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    Continuous f := by
  obtain ⟨⟨K', hK'o, -, hK'⟩, -⟩ := mem_weakSchwartzChi_iff.1 hf
  exact (isLocallyConstant_of_mul_right_invariant hK'o fun x k hk => (hK' k hk x).2).continuous

/-- `f ξ` is continuous on `H(F)/A_{G,H}(F)`. -/
theorem continuous_mul_xi_out {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    Continuous fun q : d.HmodAGH =>
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) :=
  continuous_out (Φ := fun h : ↥d.H => f h * d.xi ψ.toAddChar h)
    (((continuous_of_mem hf).comp continuous_subtypeVal).mul (d.continuous_xi ψ))
    fun h k hhk => by
      simp only [d.apply_eq_of_mk_eq hf.1 hhk, xi, d.lam_eq_of_mk_eq hhk]

variable (IW) in
/-- **Domination of the truncated integrals**: on `{|λ| ≤ c}` the function `Ξ^G σ_{A_G\G}ⁿ` has an
integrable majorant, from Thesis Lemma 8.2.1(iii) with `δ = 1`, `σⁿ ≪ e^{εσ}` and
`1 ≤ (1 + c)(1 + |λ|)⁻¹`. -/
theorem exists_integrable_majorant (n : ℕ) (c : ℝ) :
    ∃ B : d.HmodAGH → ℝ, Integrable B Measure.haar ∧ (∀ q, 0 ≤ B q) ∧
      ∀ q, ‖d.lam (Quotient.out q)‖ ≤ c →
        IW.xiHC (Quotient.out q : ↥d.H) * d.logNormModAG (Quotient.out q : ↥d.H) ^ n ≤ B q := by
  obtain ⟨ε, hε, hint⟩ := d.lemma_6_5_1_iii IW 1 one_pos
  have hI0 : ∀ q : d.HmodAGH, 0 ≤ IW.xiHC (Quotient.out q : ↥d.H) *
      Real.exp (ε * d.logNormMod (Quotient.out q : ↥d.H)) *
        (1 + ‖d.lam (Quotient.out q)‖) ^ (-1 : ℝ) := fun q =>
    mul_nonneg (mul_nonneg (IW.toIwasawaDecomp.xi_nonneg _) (Real.exp_nonneg _))
      (Real.rpow_nonneg (by positivity) _)
  refine ⟨_, hint.const_mul ((n.factorial / ε ^ n) * (1 + max c 0)),
    fun q => mul_nonneg (by positivity) (hI0 q), fun q hq => ?_⟩
  set g : ↥d.G := ((Quotient.out q : ↥d.H) : ↥d.G)
  set t := ‖d.lam (Quotient.out q)‖
  have hσ0 := d.isLogNorm_logNormMod.nonneg g
  -- `σ ^ n ≤ n! ε⁻ⁿ exp (ε σ)`
  have h1 : d.logNormModAG g ^ n ≤ n.factorial / ε ^ n * Real.exp (ε * d.logNormMod g) := by
    refine (pow_le_pow_left₀ (d.isLogNorm_logNormModAG.nonneg g)
      (d.logNormModAG_le_logNormMod g) n).trans ?_
    have := Real.pow_div_factorial_le_exp _ (mul_nonneg hε.le hσ0) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- `1 ≤ (1 + c) (1 + |λ|)⁻¹`
  have h2 : 1 ≤ (1 + max c 0) * (1 + t) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div (by positivity)]
    linarith [le_max_left c 0]
  calc IW.xiHC g * d.logNormModAG g ^ n
      ≤ IW.xiHC g * (n.factorial / ε ^ n * Real.exp (ε * d.logNormMod g)) :=
        mul_le_mul_of_nonneg_left h1 (IW.toIwasawaDecomp.xi_nonneg g)
    _ ≤ IW.xiHC g * (n.factorial / ε ^ n * Real.exp (ε * d.logNormMod g)) *
          ((1 + max c 0) * (1 + t) ^ (-1 : ℝ)) :=
        le_mul_of_one_le_right (mul_nonneg (IW.toIwasawaDecomp.xi_nonneg g) (by positivity)) h2
    _ = _ := by ring

/-- **The truncated integrals converge absolutely** for `f ∈ 𝒞^w` (Thesis Lemma 8.2.1(iii);
cf. Waldspurger, 2e partie, §4.3(4) and §5.1, for another truncation). -/
theorem integrableOn_xiTrunc {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) (c : ℝ) :
    IntegrableOn (fun q : d.HmodAGH =>
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q))
      {q | ‖d.lam (Quotient.out q)‖ ≤ c} Measure.haar := by
  obtain ⟨n, hn⟩ := (mem_weakSchwartzChi_iff.1 hf).2.2
  obtain ⟨B, hB, -, hle⟩ := exists_integrable_majorant IW n c
  refine Integrable.mono' (hB.const_mul (d.weakSeminorm IW n f)).integrableOn
    (continuous_mul_xi_out ψ hf).aestronglyMeasurable
    (ae_restrict_of_forall_mem (d.measurableSet_trunc c) fun q hq => ?_)
  rw [norm_mul, norm_xi, mul_one]
  exact (hn.norm_le _).trans (mul_le_mul_of_nonneg_left (hle q hq) (weakSeminorm_nonneg n f))

variable (IW) in
/-- `|xiTrunc c f| ≪ ‖f‖_n`. -/
private theorem exists_norm_xiTrunc_le (n : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, d.HasWeakGrowth IW n f →
      ‖d.xiTrunc ψ c f‖ ≤ C * d.weakSeminorm IW n f := by
  obtain ⟨B, hB, hB0, hle⟩ := exists_integrable_majorant IW n c
  refine ⟨∫ q, B q ∂Measure.haar, integral_nonneg hB0, fun f hn => ?_⟩
  have hB' := hB.const_mul (d.weakSeminorm IW n f)
  refine (norm_integral_le_of_norm_le hB'.integrableOn
    (ae_restrict_of_forall_mem (d.measurableSet_trunc c) fun q hq => ?_)).trans
    ((setIntegral_le_integral hB' (Eventually.of_forall fun q =>
      mul_nonneg (weakSeminorm_nonneg n f) (hB0 q))).trans_eq ?_)
  · rw [norm_mul, norm_xi, mul_one]
    exact (hn.norm_le _).trans (mul_le_mul_of_nonneg_left (hle q hq) (weakSeminorm_nonneg n f))
  · rw [integral_const_mul, mul_comm]

private theorem aecover_trunc : AECover (Measure.haar : Measure d.HmodAGH) atTop
    fun c : ℝ => {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c} where
  ae_eventually_mem := Eventually.of_forall fun _ => eventually_ge_atTop _
  measurableSet c := d.measurableSet_trunc c

variable (d) in
/-- If `f ξ` is integrable on `H(F)/A_{G,H}(F)` then the truncated limit is its integral. -/
private theorem xiTruncLim_eq_integral {f : ↥d.G → ℂ} (hi : Integrable (fun q : d.HmodAGH =>
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q)) Measure.haar) :
    d.xiTruncLim ψ f = ∫ q : d.HmodAGH,
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar :=
  (aecover_trunc.integral_tendsto_of_countably_generated hi).limUnder_eq

/-! ### Stabilization of the truncated integrals -/

/-- `f` itself is integrable on `{|λ| ≤ c}`. -/
private theorem integrableOn_apply_out {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    (ψ : NontrivialAddChar F) (c : ℝ) :
    IntegrableOn (fun q : d.HmodAGH => f (Quotient.out q : ↥d.H))
      {q | ‖d.lam (Quotient.out q)‖ ≤ c} Measure.haar :=
  Integrable.mono (integrableOn_xiTrunc ψ hf c)
    (continuous_out (Φ := fun h : ↥d.H => f h) ((continuous_of_mem hf).comp continuous_subtypeVal)
      fun _ _ => d.apply_eq_of_mk_eq hf.1).aestronglyMeasurable
    (Eventually.of_forall fun q => by rw [norm_mul, norm_xi, mul_one])

variable (d) in
/-- On a set defined by a bounded condition on `|λ|`, the phase `ψ(λ)` can be replaced by its
average over `ψ((1 + t) λ)`, `|t| ≤ ρ'`, when `f` is bi-invariant under `K'` and `ρ'` is small. -/
private theorem exists_setIntegral_average {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure] :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ ρ', 0 < ρ' → ρ' ≤ ρ → ∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum),
      ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f → ∀ c : ℝ, ∀ s ⊆ Set.Iic c,
      MeasurableSet s →
      ∫ q in {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ∈ s}, f (Quotient.out q : ↥d.H) *
        ⨍ t in Metric.closedBall (0 : F) ρ', ψ ((1 + t) * d.lam (Quotient.out q)) ∂ν
          ∂Measure.haar =
      ∫ q in {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ∈ s},
        f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨ρ, hρ, hρ1, hT⟩ := d.exists_scaling hK'o hK'c
  refine ⟨ρ, hρ, hρ1, fun ρ' hρ'0 hρ' χ IW f hf hfK c s hsc hs => ?_⟩
  refine setIntegral_mul_average_addChar ψ.continuous measurableSet_closedBall
    (Metric.measure_closedBall_pos ν _ hρ'0).ne' measure_closedBall_lt_top.ne
    d.continuous_lam_out.measurable
    ((integrableOn_apply_out hf ψ c).mono_set fun q hq => hsc hq) fun t ht => ?_
  have ht' : ‖t‖ ≤ ρ := (mem_closedBall_zero_iff.1 ht).trans hρ'
  obtain ⟨T, hTμ, hTf, hTl⟩ := hT t ht'
  have hu : ‖1 + t‖ = 1 := by
    simpa using TauCeti.norm_one_sub_of_norm_lt_one (x := -t)
      (by rw [norm_neg]; exact ht'.trans_lt hρ1)
  refine ⟨T.toHomeomorph.toMeasurableEquiv, hTμ, ?_, hTf χ f hf.1 hfK, hTl⟩
  ext q
  change ‖d.lam (Quotient.out (T q))‖ ∈ s ↔ ‖d.lam (Quotient.out q)‖ ∈ s
  rw [hTl, norm_mul, hu, one_mul]

variable (d) in
/-- The truncated integrals are constant for `c ≥ c₀`, with `c₀` depending only on `K'`. -/
private theorem exists_xiTrunc_eq {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G)) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum),
      ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f → ∀ c ≥ c₀,
        d.xiTrunc ψ c f = d.xiTrunc ψ c₀ f := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨ρ, hρ, -, hav⟩ := d.exists_setIntegral_average ψ hK'o hK'c Measure.addHaar
  obtain ⟨c₀, hc₀, hvan⟩ := average_addChar_one_add_mul_eq_zero ψ.ne_one Measure.addHaar hρ
  refine ⟨c₀, hc₀, fun χ IW f hf hfK c hc => ?_⟩
  -- the annulus `c₀ < |λ| ≤ c` contributes `0`
  have h0 := (hav ρ hρ le_rfl χ IW f hf hfK c (Set.Ioc c₀ c) Set.Ioc_subset_Iic_self
    measurableSet_Ioc).symm.trans (setIntegral_eq_zero_of_forall_eq_zero fun q hq =>
      mul_eq_zero_of_right _ (hvan _ (Set.mem_Ioc.1 hq).1))
  have hmeas : MeasurableSet {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ∈ Set.Ioc c₀ c} :=
    d.continuous_lam_out.norm.measurable measurableSet_Ioc
  have hunion : {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c} =
      {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c₀} ∪
        {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ∈ Set.Ioc c₀ c} := by
    ext q
    exact ⟨fun h => (le_or_gt _ c₀).imp id fun h' => ⟨h', h⟩,
      fun h => h.elim (fun h => le_trans h hc) fun h => h.2⟩
  have hint := integrableOn_xiTrunc ψ hf c
  have hdisj : Disjoint {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c₀}
      {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ∈ Set.Ioc c₀ c} :=
    Set.disjoint_left.2 fun q h h' => not_lt.2 h (Set.mem_Ioc.1 h').1
  rw [xiTrunc, hunion, setIntegral_union hdisj hmeas
    (hint.mono_set fun q h => le_trans h hc) (hint.mono_set fun q h => h.2), h0, add_zero]
  rfl

variable (d) in
/-- Stabilization of the truncated limit: for `f ∈ 𝒞^w` bi-invariant under `K'`, the truncated
limit equals `xiTrunc c f` for every `c ≥ c₀`. -/
private theorem exists_xiTruncLim_eq_xiTrunc (K' : Subgroup ↥d.G) (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum),
      ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f → ∀ c ≥ c₀,
        d.xiTruncLim ψ f = d.xiTrunc ψ c f := by
  obtain ⟨c₀, hc₀, h⟩ := d.exists_xiTrunc_eq ψ hK'o hK'c
  refine ⟨c₀, hc₀, fun χ IW f hf hfK c hc => ?_⟩
  rw [h χ IW f hf hfK c hc]
  exact (tendsto_const_nhds.congr' ((eventually_ge_atTop c₀).mono fun c' hc' =>
    (h χ IW f hf hfK c' hc').symm)).limUnder_eq

private theorem tendsto_xiTrunc_lim {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    Tendsto (fun c => d.xiTrunc ψ c f) atTop (𝓝 (d.xiTruncLim ψ f)) := by
  obtain ⟨K', hK'o, hK'c, hfK⟩ := (mem_weakSchwartzChi_iff.1 hf).1
  obtain ⟨c₀, -, h⟩ := d.exists_xiTruncLim_eq_xiTrunc ψ K' hK'o hK'c
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop c₀).mono (h χ IW f hf hfK))

private theorem xiTruncLim_add {f f' : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hf' : f' ∈ d.WeakSchwartzChi χ IW) :
    d.xiTruncLim ψ (f + f') = d.xiTruncLim ψ f + d.xiTruncLim ψ f' := by
  refine tendsto_nhds_unique (tendsto_xiTrunc_lim ψ (add_mem hf hf'))
    (((tendsto_xiTrunc_lim ψ hf).add (tendsto_xiTrunc_lim ψ hf')).congr fun c => ?_)
  simp only [xiTrunc, Pi.add_apply, add_mul]
  exact (integral_add (integrableOn_xiTrunc ψ hf c) (integrableOn_xiTrunc ψ hf' c)).symm

private theorem xiTruncLim_smul (a : ℂ) {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    d.xiTruncLim ψ (a • f) = a * d.xiTruncLim ψ f := by
  refine tendsto_nhds_unique (tendsto_xiTrunc_lim ψ (Submodule.smul_mem _ a hf))
    (((tendsto_xiTrunc_lim ψ hf).const_mul a).congr fun c => ?_)
  simp only [xiTrunc, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (integral_const_mul a _).symm

variable (d χ IW) in
private theorem exists_norm_xiTruncLim_le (K' : Subgroup ↥d.G) (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f →
      d.HasWeakGrowth IW n f → ‖d.xiTruncLim ψ f‖ ≤ C * d.weakSeminorm IW n f := by
  obtain ⟨c₀, -, h⟩ := d.exists_xiTruncLim_eq_xiTrunc ψ K' hK'o hK'c
  obtain ⟨C, hC, hle⟩ := exists_norm_xiTrunc_le IW ψ n c₀
  exact ⟨C, hC, fun f hf hfK hn => h χ IW f hf hfK c₀ le_rfl ▸ hle f hn⟩

/-! ## 6. Approximation by functions of compact support -/

variable (d) in
/-- `K' B_j K'`, for `B_j = {σ_{A_G\G} ≤ j}`. -/
private def cutoffSet (K' : Subgroup ↥d.G) (j : ℕ) : Set ↥d.G :=
  {g | ∃ k ∈ K', ∃ k' ∈ K', d.logNormModAG (k * g * k') ≤ j}

/-- `K' B_j K'` is bi-invariant under `K'`. -/
private theorem mul_mul_mem_cutoffSet_iff {K' : Subgroup ↥d.G} {j : ℕ} {k k' : ↥d.G}
    (hk : k ∈ K') (hk' : k' ∈ K') (g : ↥d.G) :
    k * g * k' ∈ d.cutoffSet K' j ↔ g ∈ d.cutoffSet K' j := by
  have h : ∀ g, ∀ k ∈ K', ∀ k' ∈ K', g ∈ d.cutoffSet K' j → k * g * k' ∈ d.cutoffSet K' j := by
    rintro g k hk k' hk' ⟨l, hl, l', hl', h⟩
    refine ⟨l * k⁻¹, K'.mul_mem hl (K'.inv_mem hk), k'⁻¹ * l', K'.mul_mem (K'.inv_mem hk') hl', ?_⟩
    rwa [show l * k⁻¹ * (k * g * k') * (k'⁻¹ * l') = l * g * l' by group]
  refine ⟨fun hg => ?_, h g k hk k' hk'⟩
  have := h _ _ (K'.inv_mem hk) _ (K'.inv_mem hk') hg
  rwa [show k⁻¹ * (k * g * k') * k'⁻¹ = g by group] at this

/-- `K' B_j K'` is invariant under `A_G(F)`. -/
private theorem AG_mul_mem_cutoffSet_iff {K' : Subgroup ↥d.G} {j : ℕ} (a : ↥d.AG) (g : ↥d.G) :
    (a : ↥d.G) * g ∈ d.cutoffSet K' j ↔ g ∈ d.cutoffSet K' j := by
  have h : ∀ k k' : ↥d.G, d.logNormModAG (k * (a * g) * k') = d.logNormModAG (k * g * k') :=
    fun k k' => by
      rw [← mul_assoc, Subgroup.mem_center_iff.1 (d.AG_le_center a.2) k, mul_assoc, mul_assoc,
        ← mul_assoc k]
      exact d.logNormModSub_mul_left d.AG a.2 _
  simp only [cutoffSet, Set.mem_ofPred_eq, h]

/-- `K' B_j K'` is compact modulo `A_G(F)`. -/
private theorem exists_cutoffSet_subset {K' : Subgroup ↥d.G} (hK'c : IsCompact (K' : Set ↥d.G))
    (j : ℕ) : ∃ C : Set ↥d.G, IsCompact C ∧ d.cutoffSet K' j ⊆ (d.AG : Set ↥d.G) * C := by
  refine ⟨K' * {g | d.logNormG g ≤ j + 1} * K',
    (hK'c.mul (isCompact_logNorm_le d.isClosed_G _)).mul hK'c, ?_⟩
  rintro g ⟨k, hk, k', hk', h⟩
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt (h.trans_lt (lt_add_one (j : ℝ)))
  refine Set.mem_mul.2 ⟨(a : ↥d.G)⁻¹, d.AG.inv_mem a.2, k⁻¹ * (a * (k * g * k')) * k'⁻¹,
    ⟨_, ⟨_, K'.inv_mem hk, _, ha.le, rfl⟩, _, K'.inv_mem hk', rfl⟩, ?_⟩
  rw [← mul_assoc k⁻¹, Subgroup.mem_center_iff.1 (d.AG_le_center a.2) k⁻¹]
  group

/-- **Approximation by compactly supported functions**: `f ∈ 𝒞^w` with finite seminorm `‖f‖_n` is
the limit, for `‖·‖_{n+1}` and pointwise, of functions `F'_j` of compact support modulo `A_G(F)`,
bi-invariant under the same `K'` and dominated by `|f|` (BP §1.5, for the density
of `𝒞` in `𝒞^w`). -/
theorem exists_compactSupport_approx {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    (hfK : IsBiInvariant K' f) {n : ℕ} (hn : d.HasWeakGrowth IW n f) :
    ∃ F' : ℕ → ↥d.G → ℂ, (∀ j, F' j ∈ d.WeakSchwartzChi χ IW ∧ IsBiInvariant K' (F' j) ∧
        HasCompactSupportModAG d (F' j) ∧ ∀ g, ‖F' j g‖ ≤ ‖f g‖) ∧
      (∀ g, ∀ᶠ j in atTop, F' j g = f g) ∧
      Tendsto (fun j => d.weakSeminorm IW (n + 1) (f - F' j)) atTop (𝓝 0) := by
  classical
  have hle : ∀ j g, ‖(d.cutoffSet K' j).indicator f g‖ ≤ ‖f g‖ :=
    fun j g => norm_indicator_le_norm_self f g
  have hmem : ∀ {j : ℕ} {g}, d.logNormModAG g ≤ j → g ∈ d.cutoffSet K' j := fun {j g} h =>
    ⟨1, K'.one_mem, 1, K'.one_mem, by rwa [one_mul, mul_one]⟩
  refine ⟨fun j => (d.cutoffSet K' j).indicator f, fun j => ?_, fun g => ?_, ?_⟩
  · have hbi : IsBiInvariant K' ((d.cutoffSet K' j).indicator f) :=
      isBiInvariant_iff_mul_mul.2 fun k hk k' hk' g => by
        simp only [Set.indicator, mul_mul_mem_cutoffSet_iff hk hk',
          isBiInvariant_iff_mul_mul.1 hfK k hk k' hk']
    refine ⟨mem_weakSchwartzChi_of_isOpen hK'o hbi (fun a g => ?_)
      (hn.of_norm_le (hle j)), hbi, ?_, hle j⟩
    · simp only [Set.indicator, AG_mul_mem_cutoffSet_iff, hf.1 a g, mul_ite, mul_zero]
    · obtain ⟨C, hC, hsub⟩ := exists_cutoffSet_subset hK'c j
      exact ⟨C, hC, Set.support_indicator_subset.trans hsub⟩
  · obtain ⟨j₀, hj₀⟩ := exists_nat_ge (d.logNormModAG g)
    exact (eventually_ge_atTop j₀).mono fun j hj =>
      Set.indicator_of_mem (hmem (hj₀.trans (Nat.cast_le.2 hj))) f
  · -- off `K' B_j K'` one has `σ > j`, hence `σ ^ n ≤ j⁻¹ σ ^ (n + 1)`
    refine squeeze_zero' (Eventually.of_forall fun j => weakSeminorm_nonneg _ _)
      ((eventually_gt_atTop 0).mono fun j hj => weakSeminorm_le fun g => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (d.weakSeminorm IW n f))
    have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
    have hW := weakSeminorm_nonneg (IW := IW) n f
    change ‖f g - (d.cutoffSet K' j).indicator f g‖ ≤ _
    by_cases hg : g ∈ d.cutoffSet K' j
    · rw [Set.indicator_of_mem hg, sub_self, norm_zero]
      exact mul_nonneg (div_nonneg hW hj'.le) (xiHC_mul_pow_nonneg _ g)
    · rw [Set.indicator_of_notMem hg, sub_zero]
      refine (hn.norm_le g).trans ?_
      have hσ : (j : ℝ) ≤ d.logNormModAG g := (not_le.1 fun h => hg (hmem h)).le
      have h0 := xiHC_mul_pow_nonneg (IW := IW) n g
      rw [div_mul_eq_mul_div, le_div_iff₀ hj', pow_succ]
      exact (mul_le_mul_of_nonneg_left hσ (mul_nonneg hW h0)).trans_eq (by ring)

/-! ## 7. Existence, uniqueness, and non-archimedean interface -/

/-- Schwartz functions are integrable over `H(F)/A_{G,H}(F)`. -/
private theorem integrable_of_mem_HCSchwartzChi {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    Integrable (fun q : d.HmodAGH =>
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q)) Measure.haar := by
  obtain ⟨d₀, -, hint⟩ := d.lemma_6_5_1_ii IW
  obtain ⟨C₁, hC₁, hσ⟩ := d.exists_logNormMod_le_logNormModAG
  set N := ⌈d₀⌉₊
  obtain ⟨C, hC⟩ := ((d.mem_HCSchwartzChi_iff χ).1 hf).2.2 N
  have hξ0 := IW.toIwasawaDecomp.xi_nonneg
  refine (hint.const_mul (C * C₁ ^ N)).mono'
    (continuous_mul_xi_out ψ (HCSchwartzChi_subset_weakSchwartzChi d χ IW hf)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  set h : ↥d.H := Quotient.out q
  have hA := d.isLogNorm_logNormModAG.pos h
  have hM := d.isLogNorm_logNormMod.pos h
  have hCh : ‖f h‖ * (IW.xiHC h)⁻¹ * d.logNormModAG h ^ N ≤ C := hC ⟨h, rfl⟩
  -- `σ_{A_G\G}⁻ᴺ ≪ σ_{A_{G,H}\G}⁻ᴺ ≤ σ_{A_{G,H}\G} ^ (-d₀)` on `H(F)`
  have h1 : (1 : ℝ) ≤ C₁ ^ N * d.logNormModAG h ^ N * d.logNormMod h ^ (-d₀) := by
    rw [← mul_pow, Real.rpow_neg hM.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hM _)]
    calc d.logNormMod h ^ d₀ ≤ d.logNormMod h ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (d.isLogNorm_logNormMod.one_le h) (Nat.le_ceil d₀)
      _ = d.logNormMod h ^ N := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ hM.le (hσ h h.2) N
  have hξ := IW.toIwasawaDecomp.xi_pos (h : ↥d.G)
  have h2 : ‖f h‖ * d.logNormModAG h ^ N ≤ C * IW.xiHC h := by
    rw [mul_right_comm, ← div_eq_mul_inv] at hCh
    exact (div_le_iff₀ hξ).1 hCh
  rw [norm_mul, norm_xi, mul_one]
  calc ‖f h‖ ≤ ‖f h‖ * (C₁ ^ N * d.logNormModAG h ^ N * d.logNormMod h ^ (-d₀)) :=
        le_mul_of_one_le_right (norm_nonneg _) h1
    _ = ‖f h‖ * d.logNormModAG h ^ N * (C₁ ^ N * d.logNormMod h ^ (-d₀)) := by ring
    _ ≤ C * IW.xiHC h * (C₁ ^ N * d.logNormMod h ^ (-d₀)) := by gcongr
    _ = _ := by ring

/-- Passage to the limit under any `LocalIsWeakContinuous` linear form on `𝒞^w`. -/
private theorem tendsto_of_localIsWeakContinuous {ℓ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ}
    (hℓ : LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW) ℓ)
    {f : ↥(d.WeakSchwartzChi χ IW)} {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) (hfK : IsBiInvariant K' f.val)
    {F' : ℕ → ↥(d.WeakSchwartzChi χ IW)} (hF'K : ∀ j, IsBiInvariant K' (F' j).val) {n : ℕ}
    (hn : ∀ j, d.HasWeakGrowth IW n (f.val - (F' j).val))
    (h : Tendsto (fun j => d.weakSeminorm IW n (f.val - (F' j).val)) atTop (𝓝 0)) :
    Tendsto (fun j => ℓ (F' j)) atTop (𝓝 (ℓ f)) := by
  obtain ⟨C, hC⟩ := localIsWeakContinuous_iff.1 hℓ K' hK'o hK'c n
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (by simpa using h.const_mul C))
  rw [norm_sub_rev, ← map_sub]
  exact hC (f - F' j)
    (fun k hk g => ⟨congrArg₂ (· - ·) (hfK k hk g).1 (hF'K j k hk g).1,
      congrArg₂ (· - ·) (hfK k hk g).2 (hF'K j k hk g).2⟩) (hn j)

/-- The truncated limit as a linear form on `𝒞^w`, satisfying `IsXiExtension`. -/
private def xiTruncLimLinear (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ where
  toFun f := d.xiTruncLim ψ f.val
  map_add' f f' := xiTruncLim_add ψ f.property f'.property
  map_smul' a f := xiTruncLim_smul ψ a f.property

private theorem isXiExtension_xiTruncLimLinear (d : GGPData F) (χ : CentralCharOn d)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    d.IsXiExtension χ ψ IW (d.xiTruncLimLinear χ ψ IW) where
  continuous := localIsWeakContinuous_iff.2 fun K' hK'o hK'c n => by
    obtain ⟨C, -, hC⟩ := d.exists_norm_xiTruncLim_le χ IW ψ K' hK'o hK'c n
    exact ⟨C, fun f hfK hn => hC f.val f.property hfK hn⟩
  eq_integral f hf := d.xiTruncLim_eq_integral ψ (integrable_of_mem_HCSchwartzChi ψ hf)

/-- Two continuous linear forms on `𝒞^w` agree at `f` if they agree on the functions in `𝒞`
dominated by `|f|` (density of `𝒞` in `𝒞^w`, Beuzart-Plessis, Astérisque 418, (1.5.1), p. 27). -/
private theorem apply_eq_of_eq_on_dominated {ℓ ℓ₀ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ}
    (hℓ : LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW) ℓ)
    (hℓ₀ : LocalIsWeakContinuous F IW.xiHC d.logNormModAG (d.WeakSchwartzChi χ IW) ℓ₀)
    (f : ↥(d.WeakSchwartzChi χ IW))
    (h : ∀ f' : ↥(d.WeakSchwartzChi χ IW), f'.val ∈ d.HCSchwartzChi χ IW →
      (∀ g, ‖f'.val g‖ ≤ ‖f.val g‖) → ℓ f' = ℓ₀ f') : ℓ f = ℓ₀ f := by
  obtain ⟨⟨K', hK'o, hK'c, hfK⟩, -, n, hn⟩ := mem_weakSchwartzChi_iff.1 f.property
  obtain ⟨F', hF', -, htend⟩ := exists_compactSupport_approx f.property hK'o hK'c hfK hn
  let G' : ℕ → ↥(d.WeakSchwartzChi χ IW) := fun j => ⟨F' j, (hF' j).1⟩
  have hG'K : ∀ j, IsBiInvariant K' (G' j).val := fun j => (hF' j).2.1
  have hgn : ∀ j, d.HasWeakGrowth IW (n + 1) (f.val - (G' j).val) := fun j =>
    (hn.mono (Nat.le_succ n)).sub ((hn.of_norm_le (hF' j).2.2.2).mono (Nat.le_succ n))
  have heq : ∀ j, ℓ (G' j) = ℓ₀ (G' j) := fun j => by
    have hlc : IsLocallyConstant (F' j) :=
      isLocallyConstant_of_mul_right_invariant hK'o fun x k hk => ((hF' j).2.1 k hk x).2
    exact h (G' j) (d.mem_HCSchwartzChi_of_hasCompactSupportModAG χ IW hlc (hF' j).1.1
      (hF' j).2.2.1) (hF' j).2.2.2
  exact tendsto_nhds_unique
    (tendsto_of_localIsWeakContinuous hℓ hK'o hK'c hfK hG'K hgn htend)
    ((tendsto_of_localIsWeakContinuous hℓ₀ hK'o hK'c hfK hG'K hgn htend).congr
      fun j => (heq j).symm)

/-- **Uniqueness of the continuous extension** for `F` non-archimedean: `𝒞` is dense in `𝒞^w`
(Beuzart-Plessis, Astérisque 418, (1.5.1), p. 27). Uses no convergence estimates. -/
theorem IsXiExtension.unique {ψ : NontrivialAddChar F}
    {ℓ ℓ₀ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ} (hℓ : d.IsXiExtension χ ψ IW ℓ)
    (hℓ₀ : d.IsXiExtension χ ψ IW ℓ₀) : ℓ = ℓ₀ :=
  LinearMap.ext fun f => apply_eq_of_eq_on_dominated hℓ.continuous hℓ₀.continuous f
    fun f' hf' _ => (hℓ.eq_integral f' hf').trans (hℓ₀.eq_integral f' hf').symm

/-- **Existence and uniqueness of the `ξ`-integral** for `F` non-archimedean (Beuzart-Plessis,
Astérisque 418, Prop. 7.1.1, pp. 159–161, and (1.5.1), p. 27; Thesis Prop. 9.1.1): there is a
unique continuous linear form on `𝒞^w(A_G(F)\G(F), χ⁻¹)` extending `f ↦ ∫_{H/A_{G,H}} f ξ`.
Existence uses the convergence statements of Thesis Lemma 8.2.1(ii) and (iii) (`lemma_6_5_1_ii`
and `lemma_6_5_1_iii`); uniqueness is `IsXiExtension.unique`. Over `ℝ` and `ℂ` existence and
uniqueness are not yet proved here (the real statement is Beuzart-Plessis, Prop. 7.1.1 and
(1.5.1), for the archimedean `𝒞^w`). -/
theorem existsUnique_isXiExtension (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) : ∃! ℓ, d.IsXiExtension χ ψ IW ℓ :=
  ⟨_, d.isXiExtension_xiTruncLimLinear χ ψ IW,
    fun _ hℓ => hℓ.unique (d.isXiExtension_xiTruncLimLinear χ ψ IW)⟩

/-- In the non-archimedean case, `xiIntegral` on `𝒞^w` equals the limit of the truncated integrals
`xiTrunc`. Non-archimedean by nature (over `ℝ` the regularization uses an elliptic operator,
Beuzart-Plessis, Prop. 7.1.1, pp. 160–161). -/
theorem xiIntegral_eq_limUnder {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW f = limUnder atTop fun c : ℝ => d.xiTrunc ψ c f := by
  rw [xiIntegral_of_mem ψ hf,
    xiExtension_eq_of_isXiExtension (fun _ _ => IsXiExtension.unique)
      (d.isXiExtension_xiTruncLimLinear χ ψ IW)]
  rfl

/-- For `r = 0` the `ξ`-integral on `𝒞^w` is the integral over `H(F)/A_{G,H}(F)`. -/
theorem xiIntegral_eq_integral_of_r_eq_zero (hr : d.r = 0) {f : ↥d.G → ℂ}
    (hf : f ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW f = ∫ q : d.HmodAGH, f (Quotient.out q : ↥d.H) ∂Measure.haar := by
  rw [d.xiIntegral_eq_limUnder ψ hf]
  have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  have hlam : ∀ h : ↥d.H, d.lam h = 0 := fun h => Finset.sum_of_isEmpty _
  refine (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun c hc => ?_)).limUnder_eq
  simp only [xiTrunc, xi, hlam, norm_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  rw [show {q : d.HmodAGH | (0 : ℝ) ≤ c} = Set.univ from Set.eq_univ_of_forall fun _ => hc,
    Measure.restrict_univ]

/-- Two functions in `𝒞^w` that agree on `H(F)` have the same `ξ`-integral. (Proved here in the
non-archimedean case by approximation by functions of compact support modulo `A_G(F)`, without
convergence estimates; true over `ℝ` as well via smooth cutoffs.) -/
theorem xiIntegral_congr_H {f f' : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hf' : f' ∈ d.WeakSchwartzChi χ IW) (h : ∀ x : ↥d.H, f x = f' x) :
    d.xiIntegral χ ψ IW f = d.xiIntegral χ ψ IW f' := by
  classical
  rw [← sub_eq_zero, ← xiIntegral_sub ψ hf hf', xiIntegral_of_mem ψ (Submodule.sub_mem _ hf hf')]
  by_cases hE : ∃ ℓ, d.IsXiExtension χ ψ IW ℓ
  · refine apply_eq_of_eq_on_dominated (d.continuous_xiExtension χ ψ IW)
      (LocalIsWeakContinuous.zero F IW.xiHC d.logNormModAG _ d.isClosed_G) _ fun f₁ hf₁ hle => ?_
    -- a function dominated by `|f - f'|` vanishes on `H(F)`
    have h0 : ∀ x : ↥d.H, f₁.val x = 0 := fun x =>
      norm_le_zero_iff.1 ((hle x).trans (by simp [h x]))
    rw [(isXiExtension_xiExtension hE).eq_integral f₁ hf₁]
    simp [h0]
  · rw [xiExtension, dite_eq_right hE, LinearMap.zero_apply]

/-- **Equivariance of the `ξ`-integral** for `F` non-archimedean (Thesis Lemma 9.1.4(i);
Beuzart-Plessis, Lemma 7.1.2(i)): `𝒫_{H,ξ}(f(h₀⁻¹ · h₁)) = ξ(h₀) ξ(h₁)⁻¹ 𝒫_{H,ξ}(f)`. -/
theorem xiIntegral_translate {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) (h₀ h₁ : ↥d.H) :
    d.xiIntegral χ ψ IW (fun g => f ((h₀ : ↥d.G)⁻¹ * g * h₁)) =
      d.xi ψ.toAddChar h₀ * (d.xi ψ.toAddChar h₁)⁻¹ * d.xiIntegral χ ψ IW f :=
  xiIntegral_translate_of_unique (fun _ _ => IsXiExtension.unique) hf h₀ h₁

/-- **Hermitian symmetry of the `ξ`-integral** for `F` non-archimedean:
`𝒫_{H,ξ}(g ↦ conj f(g⁻¹)) = conj 𝒫_{H,ξ}(f)`. -/
theorem xiIntegral_conj_inv {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW (fun g => star (f g⁻¹)) = star (d.xiIntegral χ ψ IW f) :=
  xiIntegral_conj_inv_of_unique (fun _ _ => IsXiExtension.unique) hf

/-- On `𝒞(A_G(F)\G(F), χ⁻¹)` the `ξ`-integral is `K(f, 1) = ∫_{H(F)/A_{G,H}(F)} f(h) ξ(h) dh`
for `F` non-archimedean (Thesis Prop. 9.1.1 and §10.1). -/
theorem xiIntegral_eq_kernelK {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    d.xiIntegral χ ψ IW f = kernelK d ψ f 1 :=
  xiIntegral_eq_kernelK_of_exists (d.existsUnique_isXiExtension χ ψ IW).exists hf

/-- If `f ∈ 𝒞^w` and `f ξ` is integrable on `H(F)/A_{G,H}(F)` then the `ξ`-integral is its integral
(Thesis Prop. 9.1.1). (Proved here in the non-archimedean case from `xiIntegral_eq_limUnder`;
true over `ℝ` as well via bounded smooth cutoffs and dominated convergence.) -/
theorem xiIntegral_eq_integral {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hi : Integrable (fun q : d.HmodAGH =>
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q)) Measure.haar) :
    d.xiIntegral χ ψ IW f = ∫ q : d.HmodAGH,
      f (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q) ∂Measure.haar :=
  (xiIntegral_eq_limUnder ψ hf).trans (d.xiTruncLim_eq_integral ψ hi)

variable (d) in
/-- **Stabilization** (Thesis Prop. 9.1.1; cf. Waldspurger, 2e partie, §5.1, Lemme, p. 60, for
another truncation): for `f ∈ 𝒞^w` bi-invariant under `K'`, the `ξ`-integral is the truncated
integral for every `c ≥ c₀`, with `c₀` depending only on `K'` (and `ψ`), not on `χ`.
Non-archimedean by nature. -/
theorem exists_xiIntegral_eq_xiTrunc (K' : Subgroup ↥d.G) (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum),
      ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f → ∀ c ≥ c₀,
        d.xiIntegral χ ψ IW f = d.xiTrunc ψ c f := by
  obtain ⟨c₀, hc₀, h⟩ := d.exists_xiTruncLim_eq_xiTrunc ψ K' hK'o hK'c
  exact ⟨c₀, hc₀, fun χ IW f hf hfK c hc =>
    (xiIntegral_eq_limUnder ψ hf).trans (h χ IW f hf hfK c hc)⟩

/-- The truncated integrals converge to the `ξ`-integral (non-archimedean by nature). -/
theorem tendsto_xiTrunc {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) :
    Tendsto (fun c => d.xiTrunc ψ c f) atTop (𝓝 (d.xiIntegral χ ψ IW f)) := by
  rw [xiIntegral_eq_limUnder ψ hf]
  exact tendsto_xiTrunc_lim ψ hf

variable (d χ) in
/-- **Continuity of the `ξ`-integral** (Thesis Prop. 9.1.1): on the functions bi-invariant under
`K'`, it is bounded by each seminorm of `𝒞^w`. Non-archimedean form (the general continuity
predicate is `LocalIsWeakContinuous`). -/
theorem exists_norm_xiIntegral_le (IW : d.IwasawaDatum) (K' : Subgroup ↥d.G)
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f →
      d.HasWeakGrowth IW n f → ‖d.xiIntegral χ ψ IW f‖ ≤ C * d.weakSeminorm IW n f := by
  obtain ⟨C, hC, hle⟩ := d.exists_norm_xiTruncLim_le χ IW ψ K' hK'o hK'c n
  refine ⟨C, hC, fun f hf hfK hn => ?_⟩
  rw [xiIntegral_eq_limUnder ψ hf]
  exact hle f hf hfK hn

/-- **Passage to the limit**: if the functions `F' j` are bi-invariant under a fixed `K'` and
converge to `f` for one of the seminorms, then their `ξ`-integrals converge to that of `f`.
Non-archimedean form (over `ℝ` convergence uses the seminorms on all derivatives `R(u) L(v)`). -/
theorem tendsto_xiIntegral {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) {K' : Subgroup ↥d.G}
    (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G)) (hfK : IsBiInvariant K' f)
    {F' : ℕ → ↥d.G → ℂ} (hF' : ∀ j, F' j ∈ d.WeakSchwartzChi χ IW)
    (hF'K : ∀ j, IsBiInvariant K' (F' j)) {n : ℕ} (hn : ∀ j, d.HasWeakGrowth IW n (f - F' j))
    (h : Tendsto (fun j => d.weakSeminorm IW n (f - F' j)) atTop (𝓝 0)) :
    Tendsto (fun j => d.xiIntegral χ ψ IW (F' j)) atTop (𝓝 (d.xiIntegral χ ψ IW f)) := by
  have heq : (fun j => d.xiIntegral χ ψ IW (F' j)) =
      fun j => d.xiExtension χ ψ IW ⟨F' j, hF' j⟩ :=
    funext fun j => xiIntegral_of_mem ψ (hF' j)
  rw [heq, xiIntegral_of_mem ψ hf]
  exact tendsto_of_localIsWeakContinuous (d.continuous_xiExtension χ ψ IW) hK'o hK'c hfK
    (F' := fun j => ⟨F' j, hF' j⟩) hF'K hn h

variable (d χ) in
/-- **The regularization by averaging** (Thesis (9.1.2); Beuzart-Plessis, Prop. 7.1.1): for `ρ'`
small, `𝒫_{H,ξ}(f) = ∫_{H(F)/A_{G,H}(F)} f(h) ⨍_{|s| ≤ ρ'} ψ((1 + s) λ(h)) ds dh`, and the
integral over `H(F)/A_{G,H}(F)` is absolutely convergent. As `ρ < 1`, the inner average is over the
compact open subgroup `1 + {|s| ≤ ρ'}` of `F^×`, acting on `λ` through the split torus; on this
group the additive measure `ds` is a Haar measure of `F^×`. Non-archimedean form (real counterpart:
Beuzart-Plessis, Lemma 7.1.2(ii), pp. 161–162). -/
theorem xiIntegral_eq_average (IW : d.IwasawaDatum) [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (K' : Subgroup ↥d.G) (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ ρ', 0 < ρ' → ρ' ≤ ρ →
      ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f →
      Integrable (fun q : d.HmodAGH => f (Quotient.out q : ↥d.H) *
        ⨍ s in Metric.closedBall (0 : F) ρ', ψ ((1 + s) * d.lam (Quotient.out q)) ∂ν)
        Measure.haar ∧
      d.xiIntegral χ ψ IW f = ∫ q : d.HmodAGH, f (Quotient.out q : ↥d.H) *
        ⨍ s in Metric.closedBall (0 : F) ρ', ψ ((1 + s) * d.lam (Quotient.out q)) ∂ν
        ∂Measure.haar := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨ρ, hρ, hρ1, hav⟩ := d.exists_setIntegral_average ψ hK'o hK'c ν
  obtain ⟨c₀, -, hc₀⟩ := d.exists_xiIntegral_eq_xiTrunc ψ K' hK'o hK'c
  refine ⟨ρ, hρ, hρ1, fun ρ' hρ'0 hρ' f hf hfK => ?_⟩
  obtain ⟨c₁, -, hvan⟩ := average_addChar_one_add_mul_eq_zero ψ.ne_one ν hρ'0
  -- the integrand vanishes for `|λ| > c := max c₀ c₁`
  set c := max c₀ c₁
  have h0 : ∀ q : d.HmodAGH, q ∉ {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c} →
      f (Quotient.out q : ↥d.H) *
        ⨍ s in Metric.closedBall (0 : F) ρ', ψ ((1 + s) * d.lam (Quotient.out q)) ∂ν = 0 :=
    fun q hq => mul_eq_zero_of_right _ (hvan _ ((le_max_right _ _).trans_lt (not_le.1 hq)))
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset fun q hq => ?_).1
      (integrableOn_mul_average_addChar ψ.continuous measure_closedBall_lt_top.ne
        d.continuous_lam_out.measurable (integrableOn_apply_out hf ψ c))
    exact not_not.1 fun h => hq (h0 q h)
  · rw [hc₀ χ IW f hf hfK c (le_max_left _ _), ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    exact (hav ρ' hρ'0 hρ' χ IW f hf hfK c (Set.Iic c) subset_rfl measurableSet_Iic).symm

end GGPData

end GSpinGGP
