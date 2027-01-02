/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FourierSelfDual
import GSpinGGP.Foundations.LocallyConstantIntegral
import GSpinGGP.Foundations.SquarePushforward
import GSpinGGP.GGP.GLLiftTopology
import GSpinGGP.TraceFormula.XiConeIntegral
import GSpinGGP.TraceFormula.XiIntegral
import GSpinGGP.TraceFormula.XiIntegralN

/-!
# The `ξ`-integral and the one-parameter torus scaling `λ`

Let `a : F^× → G(F)` be the one-parameter subgroup with `λ(a(t) h a(t)⁻¹) = t λ(h)`
(`GGPData.torusScaling`) and `P` the stabilizer of `Z_•`. For `φ ∈ C_c^∞(F^×)` and
`f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)` put `(Ad_a(φ) f)(g) = ∫_{F^×} φ(t) f(a(t)⁻¹ g a(t)) d^×t` and
`φ'(t) = |t|⁻¹ δ_P(a(t)) φ(t)`. This file proves Thesis Lemma 9.1.4(ii) (Beuzart-Plessis,
Astérisque 418, Lemma 7.1.2(ii), pp. 161–162) for `F` non-archimedean:
`𝒫_{H,ξ}(Ad_a(φ) f) = ∫_{H(F)/A_{G,H}(F)} f(h) φ̂'(λ(h)) dh`, with `φ̂'(x) = ∫_F φ'(t) ψ(tx) dt`,
the second integral being absolutely convergent.

## Definitions (every local field)

* `GGPData.torusModulus`: `t ↦ δ_P(a(t))`; `GGPData.torusWeight`: `φ'`, extended by `0` to `F`.
* `GGPData.torusAd`: `Ad_a(φ) f`.

## Results (non-archimedean)

* `GGPData.map_conj_torusScaling_haar`: conjugation by `a(t)⁻¹` multiplies the Haar measure of
  `H(F)/A_{G,H}(F)` by `δ_P(a(t))`.
* `GGPData.torusAd_mem_weakSchwartzChi`: `Ad_a(φ)` preserves `𝒞^w(A_G(F)\G(F), χ⁻¹)`.
* `GGPData.integrable_mul_fourierWRT_lam`, `GGPData.xiIntegral_torusAd`: **Thesis Lemma 9.1.4(ii)**;
  `GGPData.integral_mul_xiIntegral_conj`: the same with `∫_{F^×} φ(t) 𝒫_{H,ξ}(Ad_{a(t)} f) d^×t`
  on the left.

Over `ℝ` and `ℂ` the three results have the same statement, with `φ` smooth of compact support in
`F^×`; then `φ̂'` is a Schwartz function instead of a function of compact support.

## Method

Let `f` be bi-invariant under a compact open subgroup. For `t` in the support of `φ` the functions
`Ad_{a(t)} f` are bi-invariant under one compact open subgroup, so that their `ξ`-integrals are
integrals over `{|λ| ≤ |t| c}` for one `c` (`exists_xiIntegral_eq_xiTrunc`). The substitution
`h ↦ a(t) h a(t)⁻¹` turns them into integrals over the fixed set `{|λ| ≤ c}`, where Fubini's theorem
applies.
-/

open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Pointwise ENNReal NNReal

noncomputable section

namespace GSpinGGP

namespace GGPData

/-! ## 1. Definitions over every local field -/

section AnyLocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- `t ↦ a(t)` is continuous. -/
theorem continuous_torusScaling : Continuous d.torusScaling := by
  refine d.continuous_inr.comp
    ((isClosedEmbedding_glLift d.nondeg_QV d.isHypFrame_flag).continuous.comp ?_)
  have h : ∀ (e : Fin d.r → ℕ),
      Continuous fun t : Fˣ => (Matrix.diagonal fun k => ((t ^ e k : Fˣ) : F)) := fun e =>
    (continuous_pi fun k => Units.continuous_val.comp (continuous_pow (e k))).matrix_diagonal
  refine Units.continuous_iff.2 ⟨h _, ?_⟩
  refine ((h fun k => d.r - (k : ℕ)).comp continuous_inv).congr fun t => ?_
  simp [Matrix.GeneralLinearGroup.diagonal, MonoidHom.pi]

/-- The parabolic subgroup `P = GSpin(W) × P_V` of `G`, `P_V` the stabilizer of the flag `Z_•`
(Thesis §5.2). -/
abbrev flagParabolic : Subgroup ↥d.G :=
  d.whittB ((IsWtGrading.zero d.QW (Pi.basisFun F (Fin d.m))).flag d.nondeg) d.flag

theorem torusScaling_mem_flagParabolic (t : Fˣ) : d.torusScaling t ∈ d.flagParabolic :=
  ⟨by rw [flagStab_eq_top_of_len_eq_zero _ rfl]; trivial,
    (d.isTorusScaling_torusScaling t).mem_flagStab⟩

/-- `t ↦ δ_P(a(t))`, `P` the stabilizer of `Z_•`.  Unified: every local field. -/
def torusModulus : Fˣ →* ℝ≥0 :=
  have : LocallyCompactSpace ↥d.flagParabolic := (d.isClosed_whittB _ _).locallyCompactSpace
  modularCharacter.comp (d.torusScaling.codRestrict _ d.torusScaling_mem_flagParabolic)

/-- `φ'(t) = |t|⁻¹ δ_P(a(t)) φ(t)` for `t ∈ F^×` and `φ'(0) = 0` (Thesis Lemma 9.1.4(ii);
Beuzart-Plessis, Astérisque 418, Lemma 7.1.2(ii), p. 161).  Unified: every local field. -/
def torusWeight (φ : Fˣ → ℂ) : F → ℂ :=
  Function.extend Units.val
    (fun t : Fˣ => (((absF (t : F))⁻¹ * d.torusModulus t : ℝ) : ℂ) * φ t) 0

theorem torusWeight_coe (φ : Fˣ → ℂ) (t : Fˣ) :
    d.torusWeight φ t = (((absF (t : F))⁻¹ * d.torusModulus t : ℝ) : ℂ) * φ t :=
  Units.val_injective.extend_apply _ _ t

/-- `(Ad_a(φ) f)(g) = ∫_{F^×} φ(t) f(a(t)⁻¹ g a(t)) d^×t`, `d^×t = |t|⁻¹ dμ(t)` (Thesis §9.1;
Beuzart-Plessis, Astérisque 418, §7.1, p. 161).  Unified: every local field. -/
def torusAd [MeasurableSpace F] (μ : Measure F) (φ : Fˣ → ℂ) (f : ↥d.G → ℂ) (g : ↥d.G) : ℂ :=
  ∫ t : Fˣ, φ t * f ((d.torusScaling t)⁻¹ * g * d.torusScaling t) ∂(mulHaarF μ)

end AnyLocalField

/-! ## 2. The change of variables on `H/A_{G,H}` -/

section NonArchimedean

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

theorem Pbar_torusScaling_snd (t : Fˣ) :
    ((d.Pbar (d.torusScaling t)).2 : d.V ≃ₗ[F] d.V) = d.torusZ fun k => t ^ ((k : ℕ) + 1) :=
  isTorusScaling_iff.1 (d.isTorusScaling_torusScaling t)

theorem torusScaling_mem_flagLeviZ (t : Fˣ) : d.torusScaling t ∈ d.flagLeviZ.M :=
  mem_flagLeviZ_of_torusZ (d.Pbar_torusScaling_snd t)

theorem torusModulus_apply (t : Fˣ) : d.torusModulus t = modularCharacter
    (⟨d.torusScaling t, d.flagLeviZ.isLevi.le (d.torusScaling_mem_flagLeviZ t)⟩ :
      ↥d.flagLeviZ.P) := rfl

/-- **`δ_P(a(t)) = ∏_{0 ≤ j < r} |t|^{(j+1)(m+1+2j)}`**, `m = dim W`. -/
theorem torusModulus_eq_prod (t : Fˣ) : (d.torusModulus t : ℝ) =
    ∏ j : Fin d.r, absF (t : F) ^ (((j : ℕ) + 1) * (d.m + 1 + 2 * (j : ℕ))) := by
  rw [torusModulus_apply, d.modularCharacter_flagLeviZ_torusZ (d.torusScaling_mem_flagLeviZ t)
    (d.Pbar_torusScaling_snd t)]
  exact Finset.prod_congr rfl fun j _ => by rw [Units.val_pow_eq_pow_val, absF_pow, ← pow_mul]

/-- The automorphism `h ↦ a(t) h a(t)⁻¹` of `H(F)/A_{G,H}(F)`. -/
abbrev conjTorusScaling (t : Fˣ) : d.HmodAGH ≃ₜ* d.HmodAGH :=
  conjHmodAGH ⟨d.torusScaling t, (d.isTorusScaling_torusScaling t).inr_mem_normalizer⟩

private theorem conjTorusScaling_symm_mk (t : Fˣ) {h k : ↥d.H}
    (hk : (k : ↥d.G) = (d.torusScaling t)⁻¹ * h * d.torusScaling t) :
    (d.conjTorusScaling t).symm (QuotientGroup.mk h) = QuotientGroup.mk k := by
  refine (d.conjTorusScaling t).symm_apply_eq.2 ?_
  rw [conjHmodAGH_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv, hk]
  group

/-- `∫_{H/A_{G,H}} Φ(a(t)⁻¹ h a(t)) dh = δ_P(a(t)) ∫_{H/A_{G,H}} Φ(h) dh`: conjugation by `a(t)`
fixes `GSpin(W)` and multiplies the Haar measure of `N` by `δ_P(a(t))⁻¹`. -/
private theorem lintegral_conjTorusScaling_symm (t : Fˣ) {Φ : d.HmodAGH → ℝ≥0∞}
    (hΦ : Measurable Φ) : ∫⁻ q, Φ ((d.conjTorusScaling t).symm q) ∂haar =
      d.torusModulus t * ∫⁻ q, Φ q ∂haar := by
  let _ : MeasurableSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range) := borel _
  have : BorelSpace (GSpin d.QW ⧸ (scalarGSpin d.QW).range) := ⟨rfl⟩
  obtain ⟨c, -, -, hc⟩ := d.exists_lintegral_HmodAGH
  set a := d.torusScaling t with ha
  have hS := d.isTorusScaling_torusScaling t
  have hmk : Measurable (QuotientGroup.mk : ↥d.H → d.HmodAGH) :=
    QuotientGroup.continuous_mk.measurable
  have hinv : ∀ s ∈ d.AGHinH, ∀ h : ↥d.H,
      (QuotientGroup.mk (s * h) : d.HmodAGH) = QuotientGroup.mk h := fun s hs h => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s).2 hs, one_mul]
  have key : ∀ Ψ : d.HmodAGH → ℝ≥0∞, Measurable Ψ → ∫⁻ q, Ψ q ∂haar =
      c * ∫⁻ q : GSpin d.QW ⧸ (scalarGSpin d.QW).range, ∫⁻ n : ↥d.N,
        Ψ (QuotientGroup.mk (d.diagToH (Quotient.out q) * d.inrToH n)) ∂haar ∂haar :=
    fun Ψ hΨ => by
      rw [← hc (fun h => Ψ (QuotientGroup.mk h)) (hΨ.comp hmk) fun s hs h => by rw [hinv s hs]]
      exact lintegral_congr fun q => congrArg Ψ (QuotientGroup.out_eq' q).symm
  rw [key (fun q => Φ ((d.conjTorusScaling t).symm q))
      (hΦ.comp (d.conjTorusScaling t).symm.continuous.measurable), key _ hΦ,
    mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  congr 1
  refine lintegral_congr fun q => ?_
  set w := Quotient.out q
  -- the integrand on `N` is the restriction of a function on `G`
  let f : ↥d.G → ℝ≥0∞ :=
    Function.extend Subtype.val (fun h : ↥d.H => Φ (QuotientGroup.mk (d.diagToH w * h))) 0
  have hfH : ∀ h : ↥d.H, f h = Φ (QuotientGroup.mk (d.diagToH w * h)) :=
    Subtype.val_injective.extend_apply _ _
  have hf : Measurable f :=
    (MeasurableEmbedding.subtypeVal d.isClosed_H_in_G.measurableSet).measurable_extend
      (hΦ.comp (hmk.comp (continuous_const.mul continuous_id).measurable)) measurable_const
  have hN := lintegral_N_conj ⟨a, d.torusScaling_mem_flagLeviZ t⟩ hf
  refine Eq.trans (lintegral_congr fun n => ?_) (hN.trans (congrArg₂ _ ?_
    (lintegral_congr fun n => hfH (d.inrToH n))))
  · have hmem : a⁻¹ * d.inr n * a ∈ d.H := by
      have h := hS.inv.conj_mem_H (d.inr_mem_H n.property)
      rwa [map_inv, inv_inv] at h
    refine Eq.trans ?_ (hfH ⟨_, hmem⟩).symm
    refine congrArg Φ (d.conjTorusScaling_symm_mk t ?_)
    have hw : d.diag w * a = a * d.diag w := (d.inr_mul_diag hS.commute_incl w).symm
    change d.diag w * (a⁻¹ * d.inr n * a) = a⁻¹ * (d.diag w * d.inr n) * a
    rw [← mul_assoc a⁻¹, ← mul_assoc, ← mul_assoc,
      show d.diag w * a⁻¹ = a⁻¹ * d.diag w from (Commute.inv_right hw).eq]
  · rw [d.torusModulus_apply]

/-- **The modulus of `a(t)` on `H/A_{G,H}`** is `δ_P(a(t))`. -/
theorem map_conj_torusScaling_haar (t : Fˣ) :
    (haar : Measure d.HmodAGH).map (d.conjTorusScaling t).symm = d.torusModulus t • haar := by
  ext s hs
  have hm : Measurable (d.conjTorusScaling t).symm :=
    (d.conjTorusScaling t).symm.continuous.measurable
  rw [map_apply hm hs, ← lintegral_indicator_one (hm hs)]
  refine (d.lintegral_conjTorusScaling_symm t (measurable_one.indicator hs)).trans ?_
  rw [lintegral_indicator_one hs]
  rfl

variable {d} {χ : CentralCharOn d} {IW : d.IwasawaDatum} (ψ : NontrivialAddChar F)

/-- **The truncated integral of `Ad_{a(t)} f`**, by the substitution `h ↦ a(t) h a(t)⁻¹`:
`∫_{|λ| ≤ |t| c} f(a(t)⁻¹ h a(t)) ψ(λ(h)) dh = δ_P(a(t)) ∫_{|λ| ≤ c} f(h) ψ(t λ(h)) dh`. -/
theorem xiTrunc_conj_torusScaling {f : ↥d.G → ℂ} (hf : IsChiEquivariant d χ f) (t : Fˣ) (c : ℝ) :
    d.xiTrunc ψ (‖(t : F)‖ * c)
        (fun g => f ((d.torusScaling t)⁻¹ * g * d.torusScaling t)) =
      (d.torusModulus t : ℂ) * ∫ q in {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c},
        f (Quotient.out q : ↥d.H) * ψ (t * d.lam (Quotient.out q)) ∂haar := by
  set T := d.conjTorusScaling t
  have ht : 0 < ‖(t : F)‖ := norm_pos_iff.2 t.ne_zero
  -- `q = T q'`, with representatives `h = a h' a⁻¹`
  have hq : ∀ q : d.HmodAGH, d.lam (Quotient.out q) = t * d.lam (Quotient.out (T.symm q)) ∧
      f ((d.torusScaling t)⁻¹ * (Quotient.out q : ↥d.H) * d.torusScaling t) =
        f (Quotient.out (T.symm q) : ↥d.H) := fun q => by
    set h : ↥d.H := Quotient.out q
    have hmem : (d.torusScaling t)⁻¹ * h * d.torusScaling t ∈ d.H := by
      have h := (d.isTorusScaling_torusScaling t).inv.conj_mem_H h.property
      rwa [map_inv, inv_inv] at h
    have hk : T.symm q = QuotientGroup.mk ⟨_, hmem⟩ := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact d.conjTorusScaling_symm_mk t rfl
    rw [hk, apply_out_mk (Φ := fun h : ↥d.H => d.lam h) fun _ _ => d.lam_eq_of_mk_eq,
      apply_out_mk (Φ := fun h : ↥d.H => f h) fun _ _ => d.apply_eq_of_mk_eq hf]
    exact ⟨d.lam_conj_torusScaling t (by group), rfl⟩
  have hset : {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ ‖(t : F)‖ * c} =
      T.symm ⁻¹' {q | ‖d.lam (Quotient.out q)‖ ≤ c} := Set.ext fun q => by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, (hq q).1, norm_mul,
      mul_le_mul_iff_right₀ ht]
  have hT : MeasurableEmbedding T.symm := T.symm.toHomeomorph.measurableEmbedding
  rw [xiTrunc, hset]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    ((hT.setIntegral_map (fun q : d.HmodAGH => f (Quotient.out q : ↥d.H) *
      ψ (t * d.lam (Quotient.out q))) _).symm.trans ?_)
  · change f _ * ψ (d.lam (Quotient.out q)) = _
    rw [(hq q).2, (hq q).1]
  · rw [d.map_conj_torusScaling_haar, Measure.restrict_smul, integral_smul_nnreal_measure]
    rfl

/-! ## 3. Local constancy in `t` -/

variable (d) in
/-- The functions `|t|⁻¹` and `δ_P(a(t))` are locally constant on `F^×`, and `f(a(t)⁻¹ g a(t))` is
so uniformly in `g` if `f` is bi-invariant under an open subgroup `K'`: there is an open subgroup
`K₀` of `F^×` under which these functions are invariant. -/
private theorem exists_subgroup_torus_invariant {K' : Subgroup ↥d.G}
    (hK' : IsOpen (K' : Set ↥d.G)) : ∃ K₀ : Subgroup Fˣ, IsOpen (K₀ : Set Fˣ) ∧
      ∀ t, ∀ u ∈ K₀, absF ((t * u : Fˣ) : F) = absF (t : F) ∧
        d.torusModulus (t * u) = d.torusModulus t ∧ ∀ f : ↥d.G → ℂ, IsBiInvariant K' f → ∀ g,
          f ((d.torusScaling (t * u))⁻¹ * g * d.torusScaling (t * u)) =
            f ((d.torusScaling t)⁻¹ * g * d.torusScaling t) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace F F
  have hO := Units.isOpenEmbedding_val (R := F)
  have : LocallyCompactSpace Fˣ := hO.locallyCompactSpace
  have : T2Space Fˣ := hO.isEmbedding.t2Space
  have : TotallyDisconnectedSpace Fˣ := hO.isEmbedding.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hU : (d.torusScaling ⁻¹' (K' : Set ↥d.G)) ∩ {u : Fˣ | absF (u : F) = 1} ∈ 𝓝 (1 : Fˣ) := by
    refine inter_mem ((hK'.preimage d.continuous_torusScaling).mem_nhds (by simp [K'.one_mem])) ?_
    have h := eventually_absF_eq (F := F) (a := 1) one_ne_zero
    rw [absF_one] at h
    exact (Units.continuous_val.tendsto' (1 : Fˣ) (1 : F) rfl).eventually h
  obtain ⟨K₀, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset _ hU
  refine ⟨K₀, hKo, fun t u hu => ⟨?_, ?_, fun f hf g => ?_⟩⟩
  · rw [Units.val_mul, absF_mul, (hK hu).2, mul_one]
  · have h1 : d.torusModulus u = 1 := by
      have : LocallyCompactSpace ↥d.flagParabolic := (d.isClosed_whittB _ _).locallyCompactSpace
      refine TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := K₀.map
        (d.torusScaling.codRestrict _ d.torusScaling_mem_flagParabolic)) ?_ ⟨u, hu, rfl⟩
      exact hKc.image (d.continuous_torusScaling.subtype_mk _)
    rw [map_mul, h1, mul_one]
  · rw [map_mul, ← isBiInvariant_iff_mul_mul.1 hf _ (K'.inv_mem (hK hu).1) _ (hK hu).1
      ((d.torusScaling t)⁻¹ * g * d.torusScaling t)]
    exact congrArg f (by group)

variable (d) in
/-- `φ' ∈ C_c^∞(F)` for `φ ∈ C_c^∞(F^×)`. -/
theorem isTestFn_torusWeight {φ : Fˣ → ℂ} (hφ : IsTestFn φ) : IsTestFn (d.torusWeight φ) := by
  obtain ⟨K₀, hKo, hK⟩ := d.exists_subgroup_torus_invariant (K' := ⊤) isOpen_univ
  have h : IsLocallyConstant fun t : Fˣ => (((absF (t : F))⁻¹ * d.torusModulus t : ℝ) : ℂ) :=
    isLocallyConstant_of_mul_right_invariant hKo fun t u hu => by
      rw [(hK t u hu).1, (hK t u hu).2.1]
  exact IsTestFn.extend_unitsVal ⟨h.mul hφ.1, hφ.2.mul_left⟩

/-- `Ad_{a(t)}` preserves `𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
private theorem conj_torusScaling_mem {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) (t : Fˣ) :
    (fun g => f ((d.torusScaling t)⁻¹ * g * d.torusScaling t)) ∈ d.WeakSchwartzChi χ IW :=
  translate_mem_weakSchwartzChi hf _ _

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- `Ad_a(φ) f ∈ 𝒞^w`, and a linear form on `𝒞^w` commutes with the integral defining it: since `f`
is bi-invariant under an open subgroup, this is an integral of a locally constant family of
functions. -/
private theorem exists_torusAd_eq {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) : ∃ v : ↥(d.WeakSchwartzChi χ IW), (v : ↥d.G → ℂ) =
      d.torusAd μ φ f ∧ ∀ ℓ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ,
        ∫ t : Fˣ, φ t * ℓ ⟨_, conj_torusScaling_mem hf t⟩ ∂(mulHaarF μ) = ℓ v := by
  have := isHaarMeasure_mulHaarF μ
  obtain ⟨⟨K', hK'o, -, hK'⟩, -⟩ := mem_weakSchwartzChi_iff.1 hf
  obtain ⟨K₀, hKo, hK⟩ := d.exists_subgroup_torus_invariant hK'o
  let c : Fˣ → ↥(d.WeakSchwartzChi χ IW) := fun t => ⟨_, conj_torusScaling_mem hf t⟩
  have hc : IsLocallyConstant c := isLocallyConstant_of_mul_right_invariant hKo fun t u hu =>
    Subtype.ext (funext fun g => (hK t u hu).2.2 f hK' g)
  have hΦ : IsLocallyConstant fun t => φ t • c t := (hφ.1.prodMk hc).comp fun p => p.1 • p.2
  obtain ⟨v, hv⟩ := exists_forall_integral_linearMap_eq (E := ℂ) (mulHaarF μ) hΦ
    hφ.2.smul_right
  have hv' : ∀ ℓ : ↥(d.WeakSchwartzChi χ IW) →ₗ[ℂ] ℂ,
      ∫ t : Fˣ, φ t * ℓ (c t) ∂(mulHaarF μ) = ℓ v := fun ℓ => by
    refine Eq.trans ?_ (hv (ℓ.restrictScalars ℝ))
    exact integral_congr_ae (Eventually.of_forall fun t => (map_smul ℓ (φ t) (c t)).symm)
  exact ⟨v, funext fun g =>
    (hv' ((LinearMap.proj g).comp (d.WeakSchwartzChi χ IW).subtype)).symm, hv'⟩

/-- **`Ad_a(φ) f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)`** for `f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)` and
`φ ∈ C_c^∞(F^×)` (Beuzart-Plessis, Astérisque 418, §7.1, p. 161). -/
theorem torusAd_mem_weakSchwartzChi {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) : d.torusAd μ φ f ∈ d.WeakSchwartzChi χ IW := by
  obtain ⟨v, hv, -⟩ := exists_torusAd_eq μ hf hφ
  exact hv ▸ v.property

/-- `𝒫_{H,ξ}(Ad_a(φ) f) = ∫_{F^×} φ(t) 𝒫_{H,ξ}(Ad_{a(t)} f) d^×t`. -/
theorem xiIntegral_torusAd_eq_integral {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) : d.xiIntegral χ ψ IW (d.torusAd μ φ f) =
      ∫ t : Fˣ, φ t * d.xiIntegral χ ψ IW
        (fun g => f ((d.torusScaling t)⁻¹ * g * d.torusScaling t)) ∂(mulHaarF μ) := by
  obtain ⟨v, hv, h⟩ := exists_torusAd_eq μ hf hφ
  rw [← hv, d.xiIntegral_of_mem ψ v.property, ← h]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only; rw [d.xiIntegral_of_mem ψ (conj_torusScaling_mem hf t)])

/-! ## 4. The Fourier transform -/

/-- `∫_{F^×} φ(t) δ_P(a(t)) ψ(t x) d^×t = φ̂'(x)`. -/
private theorem integral_torusModulus_eq_fourierWRT (φ : Fˣ → ℂ) (x : F) :
    ∫ t : Fˣ, φ t * d.torusModulus t * ψ (t * x) ∂(mulHaarF μ) =
      fourierWRT μ (LinearMap.mul F F) ψ (d.torusWeight φ) x := by
  have hd : Measurable fun t : F => (absF t)⁻¹.toNNReal :=
    continuous_absF.measurable.inv.real_toNNReal
  let G : F → ℂ := fun s => (absF s : ℂ) * (d.torusWeight φ s * ψ (s * x))
  have hG : ∀ t : Fˣ, φ t * d.torusModulus t * ψ (t * x) = G t := fun t => by
    have h0 : (absF (t : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (absF_pos t.ne_zero).ne'
    simp only [G, torusWeight_coe]
    push_cast
    field_simp
  simp_rw [hG]
  rw [← Units.measurableEmbedding_val₀.integral_map, map_val_mulHaarF]
  refine (integral_withDensity_eq_integral_smul hd G).trans ?_
  refine integral_congr_ae ((μ.ae_ne 0).mono fun s hs => ?_)
  have h0 := absF_pos hs
  simp only [G, NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 h0.le), Complex.real_smul,
    LinearMap.mul_apply']
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h0.ne', Complex.ofReal_one, one_mul]

/-- `φ̂'` is continuous with compact support. -/
private theorem fourierWRT_torusWeight {φ : Fˣ → ℂ} (hφ : IsTestFn φ) :
    Continuous (fourierWRT μ (LinearMap.mul F F) ψ (d.torusWeight φ)) ∧
      HasCompactSupport (fourierWRT μ (LinearMap.mul F F) ψ (d.torusWeight φ)) :=
  ⟨continuous_fourierWRT _ ψ (d.isTestFn_torusWeight hφ),
    hasCompactSupport_fourierWRT (B := LinearMap.mul F F)
      ⟨fun x h => by simpa using h 1, fun x h => by simpa using h 1⟩ ψ
      (d.isTestFn_torusWeight hφ)⟩

/-- **Absolute convergence in Thesis Lemma 9.1.4(ii)** (Beuzart-Plessis, Astérisque 418,
Lemma 7.1.2(ii)): `f(h) φ̂'(λ(h))` is integrable over `H(F)/A_{G,H}(F)`. -/
theorem integrable_mul_fourierWRT_lam {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) : Integrable (fun q : d.HmodAGH =>
      f (Quotient.out q : ↥d.H) * fourierWRT μ (LinearMap.mul F F) ψ (d.torusWeight φ)
        (d.lam (Quotient.out q))) haar := by
  obtain ⟨hc, hs⟩ := fourierWRT_torusWeight (d := d) ψ μ hφ
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  refine (integrableOn_iff_integrable_of_support_subset
    (s := {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ R}) fun q hq => ?_).1 ?_
  · exact hR _ (subset_tsupport _ (right_ne_zero_of_mul hq))
  · exact (integrableOn_apply_out hf ψ R).mul_bdd
      (hc.comp d.continuous_lam_out).aestronglyMeasurable (Eventually.of_forall fun q => hM _)

omit [MeasurableSpace F] [BorelSpace F] in
/-- For `t` in a compact subset of `F^×` and `c` large, `𝒫_{H,ξ}(Ad_{a(t)} f)` is the integral
`δ_P(a(t)) ∫_{|λ| ≤ c} f(h) ψ(t λ(h)) dh`. -/
private theorem exists_xiIntegral_conj_eq {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {S : Set Fˣ} (hS : IsCompact S) : ∃ c₀ : ℝ, ∀ c ≥ c₀, ∀ t ∈ S, d.xiIntegral χ ψ IW
        (fun g => f ((d.torusScaling t)⁻¹ * g * d.torusScaling t)) =
      (d.torusModulus t : ℂ) * ∫ q in {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c},
        f (Quotient.out q : ↥d.H) * ψ (t * d.lam (Quotient.out q)) ∂haar := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨⟨K', hK'o, -, hK'⟩, hχ, -⟩ := mem_weakSchwartzChi_iff.1 hf
  -- one compact open subgroup for all `Ad_{a(t)} f`, `t ∈ S`
  obtain ⟨K₁, hK₁o, hK₁c, hK₁⟩ := exists_compactOpenSubgroup_conj_mem
    (hS.image d.continuous_torusScaling) (hK'o.mem_nhds K'.one_mem)
  obtain ⟨c₁, hc₁, h⟩ := d.exists_xiIntegral_eq_xiTrunc ψ K₁ hK₁o hK₁c
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := fun t : Fˣ => ((t⁻¹ : Fˣ) : F))
    (Units.continuous_val.comp continuous_inv).continuousOn
  refine ⟨c₁ * M, fun c hc t ht => ?_⟩
  have hinv : ∀ κ ∈ K₁, (d.torusScaling t)⁻¹ * κ * d.torusScaling t ∈ K' := fun κ hκ =>
    hK₁ κ hκ _ ⟨t, ht, rfl⟩
  rw [← xiTrunc_conj_torusScaling ψ hχ]
  refine h χ IW _ (conj_torusScaling_mem hf t) (hK'.translate hinv hinv) _ ?_
  calc c₁ = ‖(t : F)‖ * (c₁ * ‖((t⁻¹ : Fˣ) : F)‖) := by
        rw [mul_left_comm, ← norm_mul, Units.mul_inv, norm_one, mul_one]
    _ ≤ ‖(t : F)‖ * c := by gcongr; exact (by gcongr; exact hM t ht : _ ≤ c₁ * M).trans hc

/-- The integrand `φ(t) δ_P(a(t)) ψ(t λ(h)) f(h)` is integrable over `F^× × {|λ| ≤ c}`. -/
private theorem integrable_prod_torusScaling {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) (c : ℝ) :
    Integrable (fun p : Fˣ × d.HmodAGH => φ p.1 * d.torusModulus p.1 *
        ψ (p.1 * d.lam (Quotient.out p.2)) * f (Quotient.out p.2 : ↥d.H))
      ((mulHaarF μ).prod (haar.restrict {q | ‖d.lam (Quotient.out q)‖ ≤ c})) := by
  have := isHaarMeasure_mulHaarF μ
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology Fˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hδ : Continuous fun t : Fˣ => (d.torusModulus t : ℂ) := by
    have : LocallyCompactSpace ↥d.flagParabolic := (d.isClosed_whittB _ _).locallyCompactSpace
    exact Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
      (TauCeti.continuous_modularCharacter.comp (d.continuous_torusScaling.subtype_mk _)))
  have h1 : Integrable (fun t => φ t * d.torusModulus t) (mulHaarF μ) :=
    (hφ.1.continuous.mul hδ).integrable_of_hasCompactSupport hφ.2.mul_right
  have hψ : Continuous fun p : Fˣ × d.HmodAGH => ψ (p.1 * d.lam (Quotient.out p.2)) :=
    ψ.continuous_val.comp ((Units.continuous_val.comp _root_.continuous_fst).mul
      (d.continuous_lam_out.comp _root_.continuous_snd))
  refine ((h1.mul_prod (integrableOn_apply_out hf ψ c)).mul_bdd hψ.aestronglyMeasurable
    (Eventually.of_forall fun p => (ψ.norm_apply _).le)).congr (Eventually.of_forall fun p => ?_)
  exact mul_right_comm _ _ _

/-- **Thesis Lemma 9.1.4(ii), iterated form**: for `f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)` and
`φ ∈ C_c^∞(F^×)`, `∫_{F^×} φ(t) 𝒫_{H,ξ}(Ad_{a(t)} f) d^×t = ∫_{H/A_{G,H}} f(h) φ̂'(λ(h)) dh`. -/
theorem integral_mul_xiIntegral_conj {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) :
    ∫ t : Fˣ, φ t * d.xiIntegral χ ψ IW
        (fun g => f ((d.torusScaling t)⁻¹ * g * d.torusScaling t)) ∂(mulHaarF μ) =
      ∫ q : d.HmodAGH, f (Quotient.out q : ↥d.H) *
        fourierWRT μ (LinearMap.mul F F) ψ (d.torusWeight φ) (d.lam (Quotient.out q)) ∂haar := by
  obtain ⟨c₀, hc₀⟩ := exists_xiIntegral_conj_eq ψ hf hφ.2
  obtain ⟨R, hR⟩ := (fourierWRT_torusWeight (d := d) ψ μ hφ).2.isBounded.exists_norm_le
  set c := max c₀ R
  -- the left side is an iterated integral over `F^× × {|λ| ≤ c}`
  have h1 : ∀ t : Fˣ, φ t * d.xiIntegral χ ψ IW
      (fun g => f ((d.torusScaling t)⁻¹ * g * d.torusScaling t)) =
        ∫ q in {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c}, φ t * d.torusModulus t *
          ψ (t * d.lam (Quotient.out q)) * f (Quotient.out q : ↥d.H) ∂haar := fun t => by
    by_cases ht : t ∈ tsupport φ
    · rw [hc₀ c (le_max_left _ _) t ht, ← mul_assoc, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    · simp [image_eq_zero_of_notMem_tsupport ht]
  simp_rw [h1]
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology Fˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have := isHaarMeasure_mulHaarF μ
  rw [integral_integral_swap (integrable_prod_torusScaling ψ μ hf hφ c)]
  -- the integral over `F^×` is `φ̂'(λ(h))`, which vanishes for `|λ(h)| > c`
  simp_rw [integral_mul_const, integral_torusModulus_eq_fourierWRT, mul_comm _ (f _)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hq ((hR _ h).trans (le_max_right _ _)), mul_zero]

/-- **Thesis Lemma 9.1.4(ii)** (Beuzart-Plessis, Astérisque 418, Lemma 7.1.2(ii), pp. 161–162), `F`
non-archimedean: for `f ∈ 𝒞^w(A_G(F)\G(F), χ⁻¹)`, `φ ∈ C_c^∞(F^×)` and
`φ'(t) = |t|⁻¹ δ_P(a(t)) φ(t)`,
`𝒫_{H,ξ}(Ad_a(φ) f) = ∫_{H(F)/A_{G,H}(F)} f(h) φ̂'(λ(h)) dh`, `φ̂'(x) = ∫_F φ'(t) ψ(tx) dt`.
The integral converges absolutely (`integrable_mul_fourierWRT_lam`), and `Ad_a(φ) f ∈ 𝒞^w`
(`torusAd_mem_weakSchwartzChi`).  The measure `dt` is any Haar measure of `F`, and
`d^×t = |t|⁻¹ dt`. -/
theorem xiIntegral_torusAd {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW)
    {φ : Fˣ → ℂ} (hφ : IsTestFn φ) : d.xiIntegral χ ψ IW (d.torusAd μ φ f) =
      ∫ q : d.HmodAGH, f (Quotient.out q : ↥d.H) *
        fourierWRT μ (LinearMap.mul F F) ψ (d.torusWeight φ) (d.lam (Quotient.out q)) ∂haar :=
  (xiIntegral_torusAd_eq_integral ψ μ hf hφ).trans (integral_mul_xiIntegral_conj ψ μ hf hφ)

end NonArchimedean

end GGPData

end GSpinGGP
