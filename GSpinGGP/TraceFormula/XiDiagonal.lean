/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.AbsFNorm
import GSpinGGP.Foundations.FrameAppend
import GSpinGGP.GGP.FrameFlag
import GSpinGGP.HarmonicAnalysis.XiConjugate
import GSpinGGP.TraceFormula.XiG
import GSpinGGP.TraceFormula.XiLevi

/-!
# `Ξ^G` on diagonal elements of hyperbolic frames

* `GGPData.IwasawaDatum.exists_xiHC_equiv_of_isFull`: the functions `Ξ^G` of any two Iwasawa data
  (any full flags, any compact subgroups) are equivalent.
* `GGPData.frameLevi`: the flag Levi datum of a frame of `W` and a frame of `V`.
* `GGPData.modularCharacter_frameLevi`:
  `δ_{P₀}(a, b) = ∏ |tᵢ|^{dim W_an + 2i} ∏ |sⱼ|^{dim V_an + 2j}`.
* `GGPData.exists_xiHC_diag_le`, `GGPData.exists_le_xiHC_diag`: the resulting upper bound for
  `Ξ^G(a, b)` and the lower bound for `Ξ^G(a, 1)`, `a` in the closed chamber
  (Beuzart-Plessis, Astérisque 418, Prop. 1.5.1(i)–(ii)).

Non-archimedean (the estimates of `Ξ` used are those of Waldspurger 2003); the real counterparts
have the same form.
-/

noncomputable section

open MeasureTheory Module QuadraticMap

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- A diagonal element with `‖tⱼ‖ ≤ ‖tᵢ‖`, `‖tⱼ tᵢ‖ ≤ 1` for `i < j`, and `‖tᵢ‖ ≤ 1` if the
anisotropic part `W` is nonzero, lies in the closed chamber of the flag of the frame. -/
theorem IsHypFrame.inFactorChamber_of_rel {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {W : Submodule F V} {n : ℕ} {e f : Fin n → V}
    (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q)
    (m : ↥(flagLevi (Q := Q) hF.frameBasis (IsHypFrame.wt n (finrank F W)))) {t : Fin n → Fˣ}
    (hm : IsHypFrame.IsDiag Q W e f m.val t)
    (hrel : ∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖ ∧ ‖(t j : F)‖ * ‖(t i : F)‖ ≤ 1)
    (h1 : W ≠ ⊥ → ∀ i, ‖(t i : F)‖ ≤ 1) :
    GGPData.FlagLeviDatum.InFactorChamber (hF.flag hQ) m := by
  have h : ∀ i : Fin n, wtDet (Q := Q) hF.frameBasis (IsHypFrame.wt n (finrank F W))
    ((i : ℤ) + 1) m = t i := hm.wtDet hF
  refine ⟨fun i j hij => by rw [h i, h j]; exact hrel i j hij, fun h0 i => ?_⟩
  rw [h i]
  refine h1 (fun hW => h0 ?_) i
  rw [wtSpan, Submodule.span_eq_bot]
  rintro _ ⟨j, hj, rfl⟩
  rcases j with j | j | j
  · subst hW
    exact (Nat.not_lt_zero _ (j.2.trans_eq (finrank_bot F V))).elim
  · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hj; omega
  · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hj; omega

/-- A diagonal element with `‖tⱼ‖ ≤ ‖tᵢ‖ ≤ 1` for `i < j` lies in the closed chamber of the flag of
the frame. -/
theorem IsHypFrame.inFactorChamber {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} {W : Submodule F V} {n : ℕ} {e f : Fin n → V}
    (hF : IsHypFrame Q W e f) (hQ : IsNondeg Q)
    (m : ↥(flagLevi (Q := Q) hF.frameBasis (IsHypFrame.wt n (finrank F W)))) {t : Fin n → Fˣ}
    (hm : IsHypFrame.IsDiag Q W e f m.val t) (hmono : ∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖)
    (h1 : ∀ i, ‖(t i : F)‖ ≤ 1) :
    GGPData.FlagLeviDatum.InFactorChamber (hF.flag hQ) m := by
  refine hF.inFactorChamber_of_rel hQ m hm (fun i j hij => ⟨hmono i j hij, ?_⟩) fun _ => h1
  nlinarith [h1 i, h1 j, norm_nonneg (t i : F), norm_nonneg (t j : F)]

namespace GGPData

variable {d : GGPData F}

/-- Every pair of full flags underlies an Iwasawa datum. -/
theorem exists_iwasawaDatum_of_isFull {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hW : FW.IsFull) (hV : FV.IsFull) : ∃ IW : d.IwasawaDatum, IW.FW = FW ∧ IW.FV = FV := by
  obtain ⟨K, hKc, hdec⟩ := tits_iwasawa d FW FV hW hV
  refine ⟨⟨FW, FV, hW, hV, K, hKc, fun g => ?_, d.AG_le_whittB FW FV⟩, rfl, rfl⟩
  obtain ⟨k, hk, p, hp, h⟩ := hdec g⁻¹
  exact ⟨p⁻¹, inv_mem hp, k⁻¹, inv_mem hk, by rw [← mul_inv_rev, ← h, inv_inv]⟩

namespace IwasawaDatum

/-- **`Ξ^G` does not depend on the Iwasawa datum, up to equivalence**: the minimal parabolic
subgroups are conjugate (`exists_conj_flagStab_eq`). -/
theorem exists_xiHC_equiv_of_isFull (IW IW' : d.IwasawaDatum) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ g : ↥d.G, c * IW'.xiHC g ≤ IW.xiHC g ∧ IW.xiHC g ≤ C * IW'.xiHC g := by
  obtain ⟨yW, hyW⟩ := exists_conj_flagStab_eq d.nondeg IW.fullW IW'.fullW
  obtain ⟨yV, hyV⟩ := exists_conj_flagStab_eq d.nondeg_QV IW.fullV IW'.fullV
  refine IW.toIwasawaDecomp.exists_xi_equiv_of_conj IW'.toIwasawaDecomp (y := d.pair (yW, yV)) ?_
  change d.whittB IW'.FW IW'.FV = (d.whittB IW.FW IW.FV).map _
  ext g
  rw [Subgroup.mem_map_equiv]
  simp only [whittB, Subgroup.mem_inf, Subgroup.mem_comap, hyW, hyV, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply, map_mul, map_inv, d.fst_pair, d.snd_pair]

/-- `δ_{P₀}` is trivial on the central scalars. -/
theorem delta_scalars (IW : d.IwasawaDatum) {z : ↥d.G} (hz : z ∈ d.scalars) :
    IW.toIwasawaDecomp.delta ⟨z, IW.AG_le_P0 (d.scalars_le_AG hz)⟩ = 1 :=
  IW.toIwasawaDecomp.delta_eq_one_of_central _ fun y => Subtype.ext
    (Subgroup.mem_center_iff.1 (d.AG_le_center (d.scalars_le_AG hz)) y)

/-- `Ξ^G` is invariant under the central scalars. -/
theorem xiHC_scalars_mul (IW : d.IwasawaDatum) {z : ↥d.G} (hz : z ∈ d.scalars) (g : ↥d.G) :
    IW.xiHC (z * g) = IW.xiHC g :=
  IW.toIwasawaDecomp.xi_mul_left_of_central (IW.AG_le_P0 (d.scalars_le_AG hz))
    (Subgroup.mem_center_iff.1 (d.AG_le_center (d.scalars_le_AG hz))) g

end IwasawaDatum

variable (d)

/-- **Lower bound on the chamber**: `c δ_{P₀}(m)^{1/2} ≤ Ξ^G(m)` for `m ∈ M₀^+`
(`le_xi_of_mem_chamber`, for any Iwasawa datum). -/
theorem FlagLeviDatum.exists_sqrt_modularCharacter_le_xiHC (L : d.FlagLeviDatum)
    (hLW : L.FW.IsFull) (hLV : L.FV.IsFull) (IW : d.IwasawaDatum) [LocallyCompactSpace ↥L.P] :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ↥L.M, L.InChamber m →
      c * √(Measure.modularCharacter (⟨(m : ↥d.G), L.isLevi.le m.2⟩ : ↥L.P) : ℝ) ≤
        IW.xiHC (m : ↥d.G) := by
  obtain ⟨I, hIP, -⟩ := exists_iwasawaPair_xi_le_sqrt_rho d L.FW L.FV hLW hLV
  obtain ⟨IW', hW', hV'⟩ := exists_iwasawaDatum_of_isFull hLW hLV
  have hPP : IW'.toIwasawaDecomp.P = I.P := (congrArg₂ d.whittB hW' hV').trans hIP.symm
  obtain ⟨c₁, C₁, hc₁, -, h₁⟩ := IW.exists_xiHC_equiv_of_isFull IW'
  obtain ⟨c₂, C₂, hc₂, -, h₂⟩ := IW'.toIwasawaDecomp.exists_xi_equiv I.toIwasawaDecomp hPP
  obtain ⟨c₃, hc₃, h₃⟩ := L.le_xi_of_mem_chamber hLW hLV I hIP
  refine ⟨c₁ * (c₂ * c₃), by positivity, fun m hm => ?_⟩
  have key := h₃ m hm
  rw [show I.delta ⟨(m : ↥d.G), hIP ▸ L.isLevi.le m.2⟩ = _ from
    congrArg ((↑) : NNReal → ℝ) (Measure.modularCharacter_congr hIP _ _ (L.isLevi.le m.2))] at key
  rw [mul_assoc, mul_assoc]
  calc _ ≤ c₁ * (c₂ * I.xi (m : ↥d.G)) := by gcongr
    _ ≤ c₁ * IW'.xiHC (m : ↥d.G) := by gcongr; exact (h₂ _).1
    _ ≤ _ := (h₁ _).1

section Frames

variable {W : Submodule F (Fin d.m → F)} {n : ℕ} {e f : Fin n → Fin d.m → F}
  {U : Submodule F d.V} {n' : ℕ} {e' f' : Fin n' → d.V}

/-- The flag Levi datum of a frame of `W` and a frame of `V`. -/
def frameLevi (hF : IsHypFrame d.QW W e f) (hF' : IsHypFrame d.QV U e' f') : d.FlagLeviDatum where
  FW := hF.flag d.nondeg
  FV := hF'.flag d.nondeg_QV
  ιW := _
  ιV := _
  bW := hF.frameBasis
  wtW := IsHypFrame.wt n _
  bV := hF'.frameBasis
  wtV := IsHypFrame.wt n' _
  hsW := hF.isFlagSplitting d.nondeg
  hsV := hF'.isFlagSplitting d.nondeg_QV

variable {d} {a : GSpin d.QW} {t : Fin n → Fˣ} {b : GSpin d.QV} {s : Fin n' → Fˣ}
  (hF : IsHypFrame d.QW W e f) (hF' : IsHypFrame d.QV U e' f')

theorem pair_mem_frameLevi (ha : IsHypFrame.IsDiag d.QW W e f a t)
    (hb : IsHypFrame.IsDiag d.QV U e' f' b s) : d.pair (a, b) ∈ (d.frameLevi hF hF').M :=
  Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.2 (by rw [d.fst_pair]; exact ha.mem_flagLevi hF _),
    Subgroup.mem_comap.2 (by rw [d.snd_pair]; exact hb.mem_flagLevi hF' _)⟩

/-- **The modular character of the minimal parabolic subgroup on diagonal elements.** -/
theorem modularCharacter_frameLevi (ha : IsHypFrame.IsDiag d.QW W e f a t)
    (hb : IsHypFrame.IsDiag d.QV U e' f' b s) :
    (Measure.modularCharacter (⟨d.pair (a, b), (d.frameLevi hF hF').isLevi.le
      (pair_mem_frameLevi hF hF' ha hb)⟩ : ↥(d.frameLevi hF hF').P) : ℝ) =
      (∏ i, absF (t i : F) ^ (finrank F W + 2 * (i : ℕ))) *
        ∏ j, absF (s j : F) ^ (finrank F U + 2 * (j : ℕ)) := by
  refine ((d.frameLevi hF hF').modularCharacter_flagStab_eq_prod_wtDet
    ⟨_, pair_mem_frameLevi hF hF' ha hb⟩).trans ?_
  congr 1
  · refine Finset.prod_congr rfl fun i _ => congrArg₂ (· ^ ·) (congrArg absF ?_)
      (IsHypFrame.wtModExp_wt (finrank F W) i)
    exact congrArg Units.val (ha.wtDet hF i)
  · refine Finset.prod_congr rfl fun i _ => congrArg₂ (· ^ ·) (congrArg absF ?_)
      (IsHypFrame.wtModExp_wt (finrank F U) i)
    exact congrArg Units.val (hb.wtDet hF' i)

include hF hF'

/-- **Upper bound**: `Ξ^G(a, b) ≤ C δ_{P₀}(a, b)^{1/2} σ(a, b)^D` for `(a, b)` diagonal, with the
log-norm `σ` of `SO(W) × SO(V)`. -/
theorem exists_xiHC_diag_le (IW : d.IwasawaDatum) (hW : (d.QW.restrict W).Anisotropic)
    (hU : (d.QV.restrict U).Anisotropic) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ a t b s, IsHypFrame.IsDiag d.QW W e f a t →
      IsHypFrame.IsDiag d.QV U e' f' b s →
      IW.xiHC (d.pair (a, b)) ≤ C * √((∏ i, absF (t i : F) ^ (finrank F W + 2 * (i : ℕ))) *
        ∏ j, absF (s j : F) ^ (finrank F U + 2 * (j : ℕ))) *
          d.logNormSO (d.Pbar (d.pair (a, b))) ^ D := by
  obtain ⟨IW', hW', hV'⟩ := exists_iwasawaDatum_of_isFull (d := d)
    (hF.isFull_flag d.nondeg hW) (hF'.isFull_flag d.nondeg_QV hU)
  obtain ⟨c₁, C₁, -, hC₁, h₁⟩ := IW.exists_xiHC_equiv_of_isFull IW'
  obtain ⟨C₂, D, hC₂, h₂⟩ := IW'.exists_xiHC_le_sqrt_delta
  obtain ⟨C₃, hC₃, h₃⟩ := d.exists_logNorm_scalars_mul_le
  refine ⟨C₁ * (C₂ * (C₃ + 1) ^ D), D, by positivity, fun a t b s ha hb => ?_⟩
  obtain ⟨z, hz, hzn⟩ := h₃ (d.pair (a, b))
  have hS := one_le_logNormSO d (d.Pbar (d.pair (a, b)))
  have hP : IW'.P0 = (d.frameLevi hF hF').P := by rw [IwasawaDatum.P0, hW', hV']; rfl
  have hm : d.pair (a, b) ∈ IW'.P0 :=
    hP ▸ (d.frameLevi hF hF').isLevi.le (pair_mem_frameLevi hF hF' ha hb)
  let p : ↥IW'.toIwasawaDecomp.P := ⟨d.pair (a, b), hm⟩
  let q : ↥IW'.toIwasawaDecomp.P := ⟨z, IW'.AG_le_P0 (d.scalars_le_AG hz)⟩
  have hδ : IW'.toIwasawaDecomp.delta (q * p) =
      (∏ i, absF (t i : F) ^ (finrank F W + 2 * (i : ℕ))) *
        ∏ j, absF (s j : F) ^ (finrank F U + 2 * (j : ℕ)) := by
    rw [IW'.toIwasawaDecomp.delta_mul, IW'.delta_scalars hz, one_mul,
      ← modularCharacter_frameLevi hF hF' ha hb]
    exact congrArg _ (Measure.modularCharacter_congr hP _ _ _)
  calc IW.xiHC (d.pair (a, b)) ≤ C₁ * IW'.xiHC (d.pair (a, b)) := (h₁ _).2
    _ = C₁ * IW'.xiHC ((q * p : ↥IW'.toIwasawaDecomp.P) : ↥d.G) := by
        rw [← IW'.xiHC_scalars_mul hz]; rfl
    _ ≤ C₁ * (C₂ * √(IW'.toIwasawaDecomp.delta (q * p)) * d.logNormG (z * d.pair (a, b)) ^ D) := by
        gcongr; exact h₂ (q * p)
    _ ≤ C₁ * (C₂ * √(IW'.toIwasawaDecomp.delta (q * p)) *
          ((C₃ + 1) * d.logNormSO (d.Pbar (d.pair (a, b)))) ^ D) := by
        have h0 := zero_le_one.trans (d.one_le_logNormG (z * d.pair (a, b)))
        gcongr
        exact hzn.trans (by nlinarith)
    _ = _ := by rw [hδ, mul_pow]; ring

/-- **Lower bound**: `c δ_{P₀}(a, 1)^{1/2} ≤ Ξ^G(a, 1)` for `a` diagonal in the closed chamber. -/
theorem exists_le_xiHC_diag (IW : d.IwasawaDatum) (hW : (d.QW.restrict W).Anisotropic)
    (hU : (d.QV.restrict U).Anisotropic) :
    ∃ c : ℝ, 0 < c ∧ ∀ a t, IsHypFrame.IsDiag d.QW W e f a t →
      (∀ i j, i < j → ‖(t j : F)‖ ≤ ‖(t i : F)‖) → (∀ i, ‖(t i : F)‖ ≤ 1) →
      c * √(∏ i, absF (t i : F) ^ (finrank F W + 2 * (i : ℕ))) ≤ IW.xiHC (d.pair (a, 1)) := by
  set L := d.frameLevi hF hF'
  have hLW : L.FW.IsFull := hF.isFull_flag d.nondeg hW
  have hLV : L.FV.IsFull := hF'.isFull_flag d.nondeg_QV hU
  obtain ⟨c, hc, h⟩ := FlagLeviDatum.exists_sqrt_modularCharacter_le_xiHC d L hLW hLV IW
  refine ⟨c, hc, fun a t ha hmono h1 => ?_⟩
  have hb : IsHypFrame.IsDiag d.QV U e' f' 1 1 := IsHypFrame.isDiag_one
  have hmem := pair_mem_frameLevi hF hF' ha hb
  have hδ := modularCharacter_frameLevi hF hF' ha hb
  simp only [Pi.one_apply, Units.val_one, absF_one, one_pow, Finset.prod_const_one, mul_one] at hδ
  have hch : L.InChamber ⟨_, hmem⟩ :=
    ⟨hF.inFactorChamber d.nondeg _ (by simpa only [d.fst_pair] using ha) hmono h1,
      hF'.inFactorChamber d.nondeg_QV (t := 1) _ (by simpa only [d.snd_pair] using hb)
        (fun _ _ _ => le_rfl) fun _ => norm_one.le⟩
  exact (congrArg (fun r : ℝ => c * √r) hδ.symm).trans_le (h ⟨_, hmem⟩ hch)

end Frames

end GGPData

end GSpinGGP
