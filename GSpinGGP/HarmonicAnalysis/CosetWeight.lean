/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralQuotientIntegrable
import GSpinGGP.Foundations.SemidirectHaar
import GSpinGGP.Foundations.CosetSpaceMeasurable
import GSpinGGP.Foundations.ModularCharacter
import GSpinGGP.HarmonicAnalysis.QuotientIntegral
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Integrals over `(H ∩ P)\H` by weights

Let `H` and `P` be closed subgroups of a locally compact group `G`. As `H ∩ P` need not be
unimodular, there is no invariant measure on `(H ∩ P)\H`, only an invariant integral of functions
with `φ(s h) = δ_{H ∩ P}(s) φ(h)`. It is written here as `∫_H w φ`, for a weight `w ≥ 0` on `H` with
`∫_{H ∩ P} w(s h) δ_{H ∩ P}(s) d_L s = 1` (`IsCosetWeight`, `exists_isCosetWeight`). The constants
below do not depend on `w`. A weight is an orbit cutoff (Tau Ceti) for the right Haar measure of
`H ∩ P` (`isCosetWeight_iff_isOrbitCutoff`).

* `IsCosetWeight.measurePreserving_mul`: `(h, s) ↦ s h` carries `w(h) dh × d_L s` to the Haar
  measure of `H`.
* `IwasawaDecomp.exists_lintegral_K_eq_lintegral_weight`,
  `IwasawaDecomp.exists_integral_K_eq_integral_weight`: let `G = P K` and `H` be unimodular, and
  `H P` open with null complement. Then `∫_K φ(k) dk = c ∫_H w φ` if `φ(p x) = δ_P(p) φ(x)`, for
  measurable `φ ≥ 0` and for continuous complex-valued `φ`.
* `exists_lintegral_quotient_eq_lintegral_weight`, `exists_integral_quotient_eq_integral_weight`:
  for a closed central subgroup `A` of `G` contained in `H ∩ P`,
  `∫_{H/A} Ψ = c ∫_H w(h) ∫_{(H ∩ P)/A} Ψ(s h) d_L s dh`. Neither `H` nor `H ∩ P` has to be
  unimodular. `exists_measurePreserving_quotient_weight` is the same statement for measures.
* `exists_integral_integral_quotient_eq`: for a kernel `k` on `H × H` with `k(x, y a) = k(x, y)`,
  `∫_{H/A} ∫_H k(x, x h) dμ(x) dh = c ∫_H ∫_H w(y) ∫_{(H ∩ P)/A} k(x, s y) d_L s dy dμ(x)`.
* `IwasawaDecomp.exists_integral_quotient_integral_K_inner_eq`: the double integral formula for
  `∫_{H/A} ∫_K (f(k), f'(k h)) dk dh`, for functions on `P\G` twisted by `δ_P^{1/2}`.
* `integral_out_mul_mul_of_invariant`: `∫_{S/N} f(s q t) d_L q = δ_S(t) ∫_{S/N} f(q) d_L q`, and
  its consequence `integral_sqrt_modularCharacter_mul_inner` for coefficients of `S`.

These are the changes of variables in the proof of Thesis Prop. 9.3.7 (Beuzart-Plessis,
Astérisque 418, proof of Prop. 7.4.1, pp. 172–174). They hold for all locally compact groups, so
they serve non-archimedean and archimedean local fields alike.
-/

open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal InnerProductSpace NNReal Pointwise

noncomputable section

namespace GSpinGGP

section Translate

variable {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  [T2Space S] (N : Subgroup S) [N.Normal] (hN : IsClosed (N : Set S))
  (hNc : N ≤ Subgroup.center S) [MeasurableSpace (S ⧸ N)] [BorelSpace (S ⧸ N)]
include hN hNc

/-- `∫_{S/N} f(s q t) d_L q = δ_S(t) ∫_{S/N} f(q) d_L q` for `N` closed and central. -/
theorem integral_out_mul_mul_of_invariant {f : S → ℂ} (hf : ∀ x, ∀ a ∈ N, f (x * a) = f x)
    (s t : S) : ∫ q : S ⧸ N, f (s * Quotient.out q * t) ∂haar =
      (modularCharacter t : ℝ) * ∫ q : S ⧸ N, f (Quotient.out q) ∂haar := by
  have : IsClosed (N : Set S) := hN
  let g : S ⧸ N → ℂ := fun q => f (Quotient.out q)
  have e : ∀ q : S ⧸ N, f (s * Quotient.out q * t) = g (s * q * t) := fun q => by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    exact (comp_out_mk_of_invariant N hf (s * Quotient.out q * t)).symm
  have hδ : modularCharacter t = modularCharacter (QuotientGroup.mk t : S ⧸ N) :=
    (TopologicalGroup.IsSES.ofClosedSubgroup N hN).modularCharacter_eq_of_commute fun a =>
      (Subgroup.mem_center_iff.1 (hNc a.2) t).symm
  simp only [e]
  rw [integral_mul_left_eq_self (fun q : S ⧸ N => g (q * t)),
    TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular, hδ, Complex.real_smul]

end Translate

/-- For a unitary representation `ρ` of `S` that is trivial on `N`, the form
`(v, v') ↦ ∫_{S/N} (v, ρ(q)v') δ_S(q)^{1/2} d_L q` is multiplied by `δ_S(s)^{1/2} δ_S(t)^{1/2}` if
`(v, v')` is replaced by `(ρ(s)v, ρ(t)v')`. -/
theorem integral_sqrt_modularCharacter_mul_inner {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S] (N : Subgroup S) [N.Normal]
    (hN : IsClosed (N : Set S)) (hNc : N ≤ Subgroup.center S) [MeasurableSpace (S ⧸ N)]
    [BorelSpace (S ⧸ N)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : S →* (E →L[ℂ] E)) (hρ : ∀ x a b, ⟪ρ x a, ρ x b⟫_ℂ = ⟪a, b⟫_ℂ) (hρN : ∀ a ∈ N, ρ a = 1)
    (s t : S) (v v' : E) :
    ∫ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪ρ (Quotient.out q) (ρ t v'), ρ s v⟫_ℂ ∂haar =
      ((√(modularCharacter s : ℝ) * √(modularCharacter t : ℝ) : ℝ) : ℂ) *
        ∫ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
          ⟪ρ (Quotient.out q) v', v⟫_ℂ ∂haar := by
  let f : S → ℂ := fun x => ((√(modularCharacter x : ℝ) : ℝ) : ℂ) * ⟪ρ x v', v⟫_ℂ
  have hf : ∀ x, ∀ a ∈ N, f (x * a) = f x := fun x a ha => by
    simp only [f]
    rw [map_mul, map_mul, hρN a ha, TauCeti.modularCharacter_eq_one_of_mem_center (hNc ha),
      mul_one, mul_one]
  have ht : 0 < (modularCharacter t : ℝ) := modularCharacterFun_pos t
  have e : ∀ x : S, ((√(modularCharacter x : ℝ) : ℝ) : ℂ) * ⟪ρ x (ρ t v'), ρ s v⟫_ℂ =
      ((√(modularCharacter s : ℝ) * (√(modularCharacter t : ℝ))⁻¹ : ℝ) : ℂ) * f (s⁻¹ * x * t) := by
    intro x
    have h1 : ⟪ρ x (ρ t v'), ρ s v⟫_ℂ = ⟪ρ (s⁻¹ * x * t) v', v⟫_ℂ := by
      rw [← hρ s (ρ (s⁻¹ * x * t) v')]
      have h : ρ s (ρ (s⁻¹ * x * t) v') = ρ x (ρ t v') := by
        change (ρ s * ρ (s⁻¹ * x * t)) v' = (ρ x * ρ t) v'
        rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
      rw [h]
    have h2 : √(modularCharacter x : ℝ) = √(modularCharacter s : ℝ) *
        (√(modularCharacter t : ℝ))⁻¹ * √(modularCharacter (s⁻¹ * x * t) : ℝ) := by
      have hs : 0 < (modularCharacter s : ℝ) := modularCharacterFun_pos s
      rw [← Real.sqrt_inv, ← Real.sqrt_mul hs.le, ← Real.sqrt_mul (by positivity), map_mul, map_mul,
        map_inv, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_inv]
      congr 1
      field_simp
    rw [h1, h2]
    push_cast
    exact mul_assoc _ _ _
  simp only [e]
  rw [integral_const_mul, integral_out_mul_mul_of_invariant N hN hNc hf, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  rw [mul_assoc, inv_mul_eq_div, Real.div_sqrt]

/-- For a unitary representation `ρ` of `S` and `L(v, v') = ∫_{S/N} (v, ρ(q)v') δ_S(q)^{1/2} d_L q`:
if each of `u`, `u'` is `0` or `δ_S(s)^{1/2} ρ(s)` applied to `v`, `v'`, then
`L(u, u') ‖v‖² ‖v'‖² = ‖u‖² ‖u'‖² L(v, v')`. -/
theorem integral_inner_mul_norm_sq {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S] (N : Subgroup S) [N.Normal]
    (hN : IsClosed (N : Set S)) (hNc : N ≤ Subgroup.center S) [MeasurableSpace (S ⧸ N)]
    [BorelSpace (S ⧸ N)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : S →* (E →L[ℂ] E)) (hρ : ∀ x a b, ⟪ρ x a, ρ x b⟫_ℂ = ⟪a, b⟫_ℂ) (hρN : ∀ a ∈ N, ρ a = 1)
    {v v' u u' : E} (hu : u = 0 ∨ ∃ s, u = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v)
    (hu' : u' = 0 ∨ ∃ s, u' = ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v') :
    (∫ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪ρ (Quotient.out q) u', u⟫_ℂ ∂haar) * ((‖v‖ ^ 2 * ‖v'‖ ^ 2 : ℝ) : ℂ) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) * ((‖u'‖ ^ 2 : ℝ) : ℂ) *
        ∫ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
          ⟪ρ (Quotient.out q) v', v⟫_ℂ ∂haar := by
  have hn : ∀ s v, ‖((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v‖ ^ 2 =
      √(modularCharacter s : ℝ) ^ 2 * ‖v‖ ^ 2 := fun s v => by
    have h : ‖ρ s v‖ = ‖v‖ := by
      rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ E _ _ _ v, hρ]
    rw [norm_smul, h, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases hu with rfl | ⟨s, rfl⟩
  · simp
  rcases hu' with rfl | ⟨t, rfl⟩
  · simp
  have e : ∀ q : S ⧸ N, ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪ρ (Quotient.out q) (((√(modularCharacter t : ℝ) : ℝ) : ℂ) • ρ t v'),
        ((√(modularCharacter s : ℝ) : ℝ) : ℂ) • ρ s v⟫_ℂ =
      ((√(modularCharacter s : ℝ) : ℝ) : ℂ) * ((√(modularCharacter t : ℝ) : ℝ) : ℂ) *
        (((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
          ⟪ρ (Quotient.out q) (ρ t v'), ρ s v⟫_ℂ) := fun q => by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  simp only [e]
  rw [integral_const_mul, integral_sqrt_modularCharacter_mul_inner N hN hNc ρ hρ hρN, hn, hn]
  push_cast
  ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A weight for `(H ∩ P)\H`: `w ≥ 0` with `∫_{H ∩ P} w(s h) δ_{H ∩ P}(s) d_L s = 1` for all `h`.
For `φ` on `H` with `φ(s h) = δ_{H ∩ P}(s) φ(h)`, the integral `∫_H w φ` is the invariant integral
of `φ` over `(H ∩ P)\H`. This is Tau Ceti's `IsOrbitCutoff` for a finite-valued function on `H` and
the measure `δ_{H ∩ P}(s) d_L s` (`isCosetWeight_iff_isOrbitCutoff`), stated without an action of
`H ∩ P` on `H`. -/
structure IsCosetWeight (H P : Subgroup G) [LocallyCompactSpace ↥(H ⊓ P)] (w : ↥H → ℝ≥0) :
    Prop where
  measurable : Measurable w
  lintegral_eq_one (h : ↥H) :
    ∫⁻ s : ↥(H ⊓ P), (modularCharacter s : ℝ≥0∞) * w (⟨s, s.2.1⟩ * h) ∂haar = 1

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- `∫_{H ∩ P} w(s h) d_R s = ∫_{H ∩ P} δ(s) w(s h) d_L s`, with `d_R = haar.inv`. -/
private theorem lintegral_weight_inv_haar {H P : Subgroup G} [LocallyCompactSpace ↥(H ⊓ P)]
    (w : ↥H → ℝ≥0) (h : ↥H) :
    ∫⁻ s : ↥(H ⊓ P), (w (Subgroup.inclusion inf_le_left s * h) : ℝ≥0∞) ∂haar.inv =
      ∫⁻ s : ↥(H ⊓ P), (modularCharacter s : ℝ≥0∞) * w (⟨s, s.2.1⟩ * h) ∂haar := by
  rw [inv_eq_withDensity_modularCharacter_of_regular,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal
      (.of_forall fun _ => ENNReal.coe_lt_top)]
  rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- A coset weight is an orbit cutoff (Tau Ceti) for the action of `H ∩ P` on `H` by left
translation and the right Haar measure of `H ∩ P`. -/
theorem isCosetWeight_iff_isOrbitCutoff {H P : Subgroup G} [LocallyCompactSpace ↥(H ⊓ P)]
    {w : ↥H → ℝ≥0} :
    IsCosetWeight H P w ↔
      letI := MulAction.compHom ↥H (Subgroup.inclusion (inf_le_left : H ⊓ P ≤ H))
      IsOrbitCutoff (haar : Measure ↥(H ⊓ P)).inv fun h => (w h : ℝ≥0∞) :=
  let _ : MulAction ↥(H ⊓ P) ↥H := MulAction.compHom _ (Subgroup.inclusion inf_le_left)
  ⟨fun h => ⟨h.1.coe_nnreal_ennreal, fun x => (lintegral_weight_inv_haar w x).trans (h.2 x)⟩,
    fun h => ⟨measurable_coe_nnreal_ennreal_iff.1 h.1, fun x =>
      (lintegral_weight_inv_haar w x).symm.trans (h.2 x)⟩⟩

omit [LocallyCompactSpace G] [T2Space G] in
/-- **Unfolding along `H ∩ P`**: `(h, s) ↦ s h` carries `w(h) dh × d_L s` on `H × (H ∩ P)` to the
Haar measure of `H`. -/
theorem IsCosetWeight.measurePreserving_mul {H P : Subgroup G} [LocallyCompactSpace ↥H]
    [LocallyCompactSpace ↥(H ⊓ P)] {w : ↥H → ℝ≥0} (hw : IsCosetWeight H P w) :
    MeasurePreserving (fun x : ↥H × ↥(H ⊓ P) => Subgroup.inclusion inf_le_left x.2 * x.1)
      (((haar : Measure ↥H).withDensity fun h => w h).prod haar) haar := by
  let _ : MulAction ↥(H ⊓ P) ↥H := MulAction.compHom _ (Subgroup.inclusion inf_le_left)
  have hι : Continuous (Subgroup.inclusion (inf_le_left : H ⊓ P ≤ H)) :=
    continuous_subtypeVal.subtype_mk _
  have : MeasurableSMul₂ ↥(H ⊓ P) ↥H :=
    ⟨((hι.comp continuous_fst).mul continuous_snd).measurable⟩
  have : SMulInvariantMeasure ↥(H ⊓ P) ↥H haar :=
    ⟨fun s _ _ => measure_preimage_mul haar (Subgroup.inclusion inf_le_left s) _⟩
  have h := measurePreserving_smul_prod_withDensity (ν := (haar : Measure ↥(H ⊓ P)))
    (μ := (haar : Measure ↥H)) hw.measurable.coe_nnreal_ennreal
  have e : (fun h : ↥H => ∫⁻ s : ↥(H ⊓ P), (w (s • h) : ℝ≥0∞) ∂haar.inv) = 1 :=
    funext fun h => (lintegral_weight_inv_haar w h).trans (hw.lintegral_eq_one h)
  rwa [e, withDensity_one] at h

/-- Weights exist. -/
theorem exists_isCosetWeight {H P : Subgroup G} [LocallyCompactSpace ↥(H ⊓ P)]
    (hH : IsClosed (H : Set G)) (hP : IsClosed (P : Set G)) :
    ∃ w : ↥H → ℝ≥0, IsCosetWeight H P w := by
  obtain ⟨b, hb, hb1⟩ := exists_lintegral_modularCharacter_mul_eq_one (H ⊓ P) (hH.inter hP)
  refine ⟨fun h => (b h).toNNReal, (hb.comp measurable_subtypeVal).ennreal_toNNReal, fun h => ?_⟩
  have hm : Measurable fun s : ↥(H ⊓ P) => (modularCharacter s : ℝ≥0∞) * b (s * h) :=
    TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal.mul
      (hb.comp (continuous_subtypeVal.mul continuous_const).measurable)
  refine Eq.trans (lintegral_congr_ae ?_) (hb1 h)
  -- `b` is finite almost everywhere on each orbit
  filter_upwards [ae_lt_top hm (by rw [hb1]; exact ENNReal.one_ne_top)] with s hs
  have h0 : (modularCharacter s : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (modularCharacterFun_pos s).ne'
  have : b (s * h) ≠ ⊤ := fun ht => hs.ne (by rw [ht, ENNReal.mul_top h0])
  exact congrArg _ (ENNReal.coe_toNNReal this)

/-- `∫_{P\G} φ = c ∫_{(H ∩ P)\H} φ` for measurable `φ ≥ 0`. -/
theorem IwasawaDecomp.exists_lintegral_K_eq_lintegral_weight (I : IwasawaDecomp G) (H : Subgroup G)
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ I.P)] (hH : IsClosed (H : Set G))
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure ↥H).IsMulRightInvariant]
    (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    (hnull : (haar : Measure G) ((H : Set G) * (I.P : Set G))ᶜ = 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H I.P w → ∀ φ : G → ℝ≥0∞,
      Measurable φ → (∀ (p : ↥I.P) (x : G), φ (p * x) = modularCharacter p * φ x) →
      ∫⁻ k : ↥I.K, φ k ∂haar = c * ∫⁻ h : ↥H, w h * φ h ∂haar := by
  obtain ⟨c, hc0, hct, hc⟩ := I.exists_lintegral_K_eq_lintegral H hH hopen hnull
  refine ⟨c, hc0, hct, fun w hw φ hφ hφP => hc φ _ hφ
    (hw.measurable.coe_nnreal_ennreal.mul (hφ.comp measurable_subtypeVal)) hφP fun h => ?_⟩
  have e : ∀ s : ↥(H ⊓ I.P), (w (⟨s, s.2.1⟩ * h) : ℝ≥0∞) * φ ((⟨s, s.2.1⟩ * h : ↥H) : G) =
      modularCharacter s * w (⟨s, s.2.1⟩ * h) * φ h := fun s => by
    have : φ ((⟨s, s.2.1⟩ * h : ↥H) : G) = modularCharacter s * φ h := by
      rw [← modularCharacter_inf_eq I.P H I.isClosed_P hH hopen s, ← hφP]; rfl
    rw [this]; ring
  have hm : Measurable fun s : ↥(H ⊓ I.P) =>
      (modularCharacter s : ℝ≥0∞) * w (⟨s, s.2.1⟩ * h) :=
    TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal.mul
      (hw.measurable.comp ((continuous_subtypeVal.subtype_mk _).mul
        continuous_const).measurable).coe_nnreal_ennreal
  simp only [e]
  rw [lintegral_mul_const _ hm, hw.lintegral_eq_one, one_mul]

/-- `∫_K g = c ∫_H w g` for real-valued `g`, from its positive and negative parts. -/
private theorem integral_eq_mul_integral_weight_of_lintegral {K H : Type*} [MeasurableSpace K]
    [MeasurableSpace H] {κ : Measure K} {μ : Measure H} {w : H → ℝ≥0} {c : ℝ≥0∞} {g : K → ℝ}
    {g' : H → ℝ} (hg : Integrable g κ) (hg' : Integrable (fun h => (w h : ℝ) * g' h) μ)
    (hpos : ∫⁻ k, ENNReal.ofReal (g k) ∂κ = c * ∫⁻ h, w h * ENNReal.ofReal (g' h) ∂μ)
    (hneg : ∫⁻ k, ENNReal.ofReal (-g k) ∂κ = c * ∫⁻ h, w h * ENNReal.ofReal (-g' h) ∂μ) :
    ∫ k, g k ∂κ = c.toReal * ∫ h, (w h : ℝ) * g' h ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg', hpos, hneg, ENNReal.toReal_mul,
    ENNReal.toReal_mul, mul_sub]
  simp only [← mul_neg, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]

/-- `∫_{P\G} φ = c ∫_{(H ∩ P)\H} φ` for continuous complex-valued `φ`. -/
theorem IwasawaDecomp.exists_integral_K_eq_integral_weight (I : IwasawaDecomp G) (H : Subgroup G)
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ I.P)] (hH : IsClosed (H : Set G))
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure ↥H).IsMulRightInvariant]
    (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    (hnull : (haar : Measure G) ((H : Set G) * (I.P : Set G))ᶜ = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H I.P w → ∀ φ : G → ℂ, Continuous φ →
      (∀ (p : ↥I.P) (x : G), φ (p * x) = ((modularCharacter p : ℝ) : ℂ) * φ x) →
      Integrable (fun h : ↥H => (w h : ℂ) * φ h) haar ∧
        ∫ k : ↥I.K, φ k ∂haar = c * ∫ h : ↥H, (w h : ℂ) * φ h ∂haar := by
  obtain ⟨c, hc0, hct, hc⟩ := I.exists_lintegral_K_eq_lintegral_weight H hH hopen hnull
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have : CompactSpace ↥I.K := isCompact_iff_compactSpace.1 I.isCompact_K
  have hK : ∀ {E : Type} [NormedAddCommGroup E] {f : G → E}, Continuous f →
      Integrable (fun k : ↥I.K => f k) haar := fun hf =>
    (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨c.toReal, hcpos, fun w hw φ hφ hφP => ?_⟩
  have hint : Integrable (fun h : ↥H => (w h : ℂ) * φ h) haar := by
    refine ⟨((continuous_algebraMap ℝ ℂ).measurable.comp hw.measurable.coe_nnreal_real).mul
      (hφ.comp continuous_subtypeVal).measurable |>.aestronglyMeasurable, ?_⟩
    have h := hc w hw (fun x => ‖φ x‖ₑ) hφ.eNorm.measurable fun p x => by
      rw [hφP, eNorm_mul, ← ofReal_norm, Complex.norm_real, NNReal.norm_eq,
        ENNReal.ofReal_coe_nnreal]
    have hlt : ∫⁻ h : ↥H, w h * ‖φ h‖ₑ ∂haar ≠ ⊤ := fun ht =>
      (hK hφ).2.ne (h.trans (by rw [ht, ENNReal.mul_top hc0]))
    refine lt_of_eq_of_lt (lintegral_congr fun h => ?_) hlt.lt_top
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, NNReal.norm_eq,
      ENNReal.ofReal_coe_nnreal]
  refine ⟨hint, ?_⟩
  have hP : ∀ g : G → ℝ, Continuous g →
      (∀ (p : ↥I.P) (x : G), g (p * x) = (modularCharacter p : ℝ) * g x) →
      ∫⁻ k : ↥I.K, ENNReal.ofReal (g k) ∂haar = c * ∫⁻ h : ↥H, w h * ENNReal.ofReal (g h) ∂haar :=
    fun g hg hgP => hc w hw (fun x => ENNReal.ofReal (g x)) hg.measurable.ennreal_ofReal
      fun p x => by rw [hgP, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
  have hreal : ∀ g : G → ℝ, Continuous g →
      (∀ (p : ↥I.P) (x : G), g (p * x) = (modularCharacter p : ℝ) * g x) →
      Integrable (fun h : ↥H => (w h : ℝ) * g h) haar →
      ∫ k : ↥I.K, g k ∂haar = c.toReal * ∫ h : ↥H, (w h : ℝ) * g h ∂haar := fun g hg hgP hgi =>
    integral_eq_mul_integral_weight_of_lintegral (hK hg) hgi (hP g hg hgP)
      (hP (fun x => -g x) hg.neg fun p x => by rw [hgP, mul_neg])
  have hre : ∀ h : ↥H, RCLike.re ((w h : ℂ) * φ h) = (w h : ℝ) * (φ h).re := fun h =>
    Complex.re_ofReal_mul _ _
  have him : ∀ h : ↥H, RCLike.im ((w h : ℂ) * φ h) = (w h : ℝ) * (φ h).im := fun h =>
    Complex.im_ofReal_mul _ _
  rw [← integral_re_add_im (hK hφ), ← integral_re_add_im hint]
  have h1 := hreal (fun x => (φ x).re) (Complex.continuous_re.comp hφ)
    (fun p x => by rw [hφP, Complex.re_ofReal_mul]) (by simpa only [hre] using hint.re)
  have h2 := hreal (fun x => (φ x).im) (Complex.continuous_im.comp hφ)
    (fun p x => by rw [hφP, Complex.im_ofReal_mul]) (by simpa only [him] using hint.im)
  simp only [hre, him]
  refine (congrArg₂ (fun a b : ℝ => (a : ℂ) + b * Complex.I) h1 h2).trans ?_
  simp only [Complex.ofReal_mul]
  rw [mul_add, mul_assoc]
  rfl

omit [LocallyCompactSpace G] in
/-- `∫_J v f = c ∫_{J/A} f` for a closed central subgroup `A`, `f ≥ 0` right `A`-invariant on `J`,
and a weight `v ≥ 0` with `∫_A v(a j) da = 1` for all `j ∈ J`. -/
private theorem exists_lintegral_weight_mul_eq (J A : Subgroup G) [LocallyCompactSpace ↥J]
    (hA : IsClosed (A : Set G)) [LocallyCompactSpace ↥A] (hAJ : A ≤ J)
    (hAc : A ≤ Subgroup.center G) [(A.subgroupOf J).Normal]
    [MeasurableSpace (↥J ⧸ A.subgroupOf J)] [BorelSpace (↥J ⧸ A.subgroupOf J)] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ v f : ↥J → ℝ≥0∞, Measurable v → Measurable f →
      (∀ j, ∫⁻ a : ↥A, v (⟨a, hAJ a.2⟩ * j) ∂haar = 1) →
      (∀ j, ∀ a ∈ A.subgroupOf J, f (j * a) = f j) →
      ∫⁻ j, v j * f j ∂haar = c * ∫⁻ q : ↥J ⧸ A.subgroupOf J, f (Quotient.out q) ∂haar := by
  have hA' : IsClosed (A.subgroupOf J : Set ↥J) := hA.preimage continuous_subtypeVal
  have : LocallyCompactSpace ↥(A.subgroupOf J) := hA'.locallyCompactSpace
  have hc' : A.subgroupOf J ≤ Subgroup.center ↥J := fun a ha =>
    Subgroup.mem_center_iff.2 fun j => Subtype.ext (Subgroup.mem_center_iff.1 (hAc ha) j)
  obtain ⟨c₁, h₁, h₁', hc₁⟩ :=
    exists_lintegral_eq_lintegral_central_quotient (A.subgroupOf J) hA' hc'
  -- the Haar measures of `A` and of `A`, as a subgroup of `J`, are proportional
  let e : ↥(A.subgroupOf J) ≃ₜ* ↥A := Subgroup.subgroupOfContinuousMulEquivOfLe hAJ
  obtain ⟨c₂, h₂, h₂', hc₂⟩ := exists_lintegral_comp_eq e
  refine ⟨c₁ * c₂, mul_ne_zero h₁ h₂, ENNReal.mul_ne_top h₁' h₂', fun v f hv hf hv1 hfA => ?_⟩
  have hvm : ∀ j, Measurable fun a : ↥(A.subgroupOf J) => v (a * j) := fun j =>
    hv.comp (measurable_subtypeVal.mul_const _)
  have hv2 : ∀ j, ∫⁻ a : ↥(A.subgroupOf J), v (a * j) ∂haar = c₂ := fun j =>
    (hc₂ (fun a : ↥A => v (⟨a, hAJ a.2⟩ * j)) (hv.comp
      ((continuous_subtypeVal.subtype_mk _).mul continuous_const).measurable)).trans
        (by rw [hv1, mul_one])
  refine (hc₁ (fun j => v j * f j) (hv.mul hf)).trans ?_
  rw [mul_assoc, ← lintegral_const_mul' _ _ h₂']
  refine congrArg _ (lintegral_congr fun q => ?_)
  have hf1 : ∀ a : ↥(A.subgroupOf J), f (a * Quotient.out q) = f (Quotient.out q) := fun a => by
    rw [← Subgroup.mem_center_iff.1 (hc' a.2), hfA _ _ a.2]
  simp only [hf1]
  rw [lintegral_mul_const _ (hvm _), hv2]

/-- `∫_Z Φ dm = c⁻¹ ∫_Y w(y) ∫_X Φ(T(x, y)) dx dy` if `T` carries `dx × w(y) dy` to `c m`. -/
private theorem integral_eq_of_measurePreserving_prod_withDensity {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} [SFinite μ]
    {ν : Measure Y} [SFinite ν] {m : Measure Z} {w : Y → ℝ≥0} (hw : Measurable w) {c : ℝ≥0}
    (hc : 0 < c) {T : X × Y → Z}
    (hT : MeasurePreserving T (μ.prod (ν.withDensity fun y => w y)) (c • m)) {Φ : Z → ℂ}
    (hΦ : Integrable Φ m) :
    ∫ z, Φ z ∂m = ((c⁻¹ : ℝ≥0) : ℝ) * ∫ y, (w y : ℂ) * ∫ x, Φ (T (x, y)) ∂μ ∂ν := by
  have hi := hΦ.smul_measure_nnreal (c := c)
  have h := (hT.comp measurePreserving_swap).integral_integral_comp hi
  rw [integral_smul_nnreal_measure, integral_withDensity_eq_integral_smul hw] at h
  simp only [NNReal.smul_def, Complex.real_smul] at h
  refine ((inv_smul_smul₀ hc.ne' (∫ z, Φ z ∂m)).symm.trans (congrArg _ h.symm)).trans ?_
  rw [NNReal.smul_def, Complex.real_smul]
  rfl

/-- If `k(x, y a) = k(x, y)` for `a ∈ A`, then the substitution `q ↦ x⁻¹ q` gives
`∫_{H × H/A} k(x, x q) = ∫_{H × H/A} k(x, q)`, and absolute convergence of the second integral. -/
private theorem integral_kernel_mul_out {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (A : Subgroup H) [A.Normal] (hA : IsClosed (A : Set H))
    [MeasurableSpace (H ⧸ A)] [BorelSpace (H ⧸ A)] {μ : Measure H} [SFinite μ] {k : H → H → ℂ}
    (hk : ∀ x y, ∀ a ∈ A, k x (y * a) = k x y)
    (hi : Integrable (fun z : H × (H ⧸ A) => k z.1 (z.1 * Quotient.out z.2)) (μ.prod haar)) :
    Integrable (fun z : H × (H ⧸ A) => k z.1 (Quotient.out z.2)) (μ.prod haar) ∧
      ∫ z : H × (H ⧸ A), k z.1 (z.1 * Quotient.out z.2) ∂(μ.prod haar) =
        ∫ z : H × (H ⧸ A), k z.1 (Quotient.out z.2) ∂(μ.prod haar) := by
  have : IsClosed (A : Set H) := hA
  have hmk : Measurable (QuotientGroup.mk : H → H ⧸ A) :=
    (QuotientGroup.continuous_mk (N := A)).measurable
  have hΘ : MeasurePreserving (fun z : H × (H ⧸ A) =>
      (z.1, (QuotientGroup.mk z.1⁻¹ : H ⧸ A) * z.2)) (μ.prod haar) (μ.prod haar) :=
    (MeasurePreserving.id μ).skew_product (g := fun x q => (QuotientGroup.mk x⁻¹ : H ⧸ A) * q)
      ((hmk.comp measurable_fst.inv).mul measurable_snd)
      (.of_forall fun x => map_mul_left_eq_self _ _)
  have e : ((fun z : H × (H ⧸ A) => k z.1 (z.1 * Quotient.out z.2)) ∘ fun z : H × (H ⧸ A) =>
      (z.1, (QuotientGroup.mk z.1⁻¹ : H ⧸ A) * z.2)) = fun z => k z.1 (Quotient.out z.2) := by
    funext ⟨x, q⟩
    induction q using QuotientGroup.induction_on with
    | H y =>
      refine (comp_out_mk_of_invariant A (f := fun y => k x (x * y))
        (fun y a ha => by rw [← mul_assoc, hk _ _ a ha]) (x⁻¹ * y)).trans ?_
      rw [mul_inv_cancel_left]
      exact (comp_out_mk_of_invariant A (hk x) y).symm
  exact ⟨e ▸ hΘ.integrable_comp_of_integrable hi,
    (hΘ.hasLaw.integral_comp hi.aestronglyMeasurable).symm.trans
      (congrArg (fun f => ∫ z, f z ∂(μ.prod (haar : Measure (H ⧸ A)))) e)⟩

/-- If `T` carries `dμ_Y × dν` to `c dq` on `H/A`, and `k(x, y a) = k(x, y)` for `a ∈ A`, then
`∫_{H/A} ∫_H k(x, x q) dμ(x) dq = c⁻¹ ∫_H ∫_H ∫_Y k(x, T(s, y)) ds dν(y) dμ(x)`. -/
private theorem integral_kernel_eq_of_measurePreserving {H Y : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (A : Subgroup H) [A.Normal] (hA : IsClosed (A : Set H))
    [MeasurableSpace (H ⧸ A)] [BorelSpace (H ⧸ A)] [MeasurableSpace Y] {μY : Measure Y}
    [SFinite μY] {μ ν : Measure H} [SFinite μ] [SFinite ν] {c : ℝ≥0} (hc : 0 < c)
    {T : Y × H → H ⧸ A}
    (hT : MeasurePreserving T (μY.prod ν) (c • haar)) {k : H → H → ℂ}
    (hk : ∀ x y, ∀ a ∈ A, k x (y * a) = k x y)
    (hi : Integrable (fun z : H × (H ⧸ A) => k z.1 (z.1 * Quotient.out z.2)) (μ.prod haar)) :
    Integrable (fun z : H × H => ∫ s, k z.1 (Quotient.out (T (s, z.2))) ∂μY) (μ.prod ν) ∧
      ∫ q : H ⧸ A, ∫ x, k x (x * Quotient.out q) ∂μ ∂haar =
        ((c⁻¹ : ℝ≥0) : ℝ) * ∫ x, ∫ y, ∫ s, k x (Quotient.out (T (s, y))) ∂μY ∂ν ∂μ := by
  have : IsClosed (A : Set H) := hA
  obtain ⟨hi1, h1⟩ := integral_kernel_mul_out A hA hk hi
  -- pull back along `(x, (s, y)) ↦ (x, T(s, y))`, and reorder the variables
  have hT' : MeasurePreserving (fun z : (H × H) × Y => (z.1.1, T (z.2, z.1.2)))
      ((μ.prod ν).prod μY) (c • μ.prod haar) := by
    have h2 := (((MeasurePreserving.id μ).prod (hT.comp measurePreserving_swap)).comp
      (measurePreserving_prodAssoc μ ν μY))
    rwa [prod_smul_right] at h2
  have hi2 := hi1.smul_measure_nnreal (c := c)
  have hi3 := hT'.integrable_comp_of_integrable hi2
  have h3 := (hT'.hasLaw.integral_comp hi2.aestronglyMeasurable).symm
  rw [integral_smul_nnreal_measure] at h3
  have hi4 := hi3.integral_prod_left
  refine ⟨hi4, ?_⟩
  have h4 := (h3.trans (integral_prod _ hi3)).trans (integral_prod _ hi4)
  rw [← integral_prod_symm _ hi, h1]
  rw [NNReal.smul_def, Complex.real_smul] at h4
  refine Eq.trans ?_ (congrArg _ h4)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← NNReal.coe_mul, inv_mul_cancel₀ hc.ne',
    NNReal.coe_one, Complex.ofReal_one, one_mul]

section Quotient

variable (H P A : Subgroup G) [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ P)]
    (hA : IsClosed (A : Set G)) (hAH : A ≤ H) (hAP : A ≤ P) (hAc : A ≤ Subgroup.center G)
    [(A.subgroupOf H).Normal] [(A.subgroupOf (H ⊓ P)).Normal]
    [MeasurableSpace (↥H ⧸ A.subgroupOf H)] [BorelSpace (↥H ⧸ A.subgroupOf H)]
    [MeasurableSpace (↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P))]
    [BorelSpace (↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P))]
include hA hAH hAP hAc

/-- `∫_{H/A} Ψ = c ∫_{(H ∩ P)\H} ∫_{(H ∩ P)/A} Ψ(s h) d_L s dh`, `A` central; `Ψ ≥ 0`. -/
theorem exists_lintegral_quotient_eq_lintegral_weight :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H P w → ∀ Ψ : ↥H → ℝ≥0∞, Measurable Ψ →
      (∀ h, ∀ a ∈ A.subgroupOf H, Ψ (h * a) = Ψ h) →
      ∫⁻ q : ↥H ⧸ A.subgroupOf H, Ψ (Quotient.out q) ∂haar =
        c * ∫⁻ h : ↥H, w h * ∫⁻ q : ↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P),
          Ψ (Subgroup.inclusion inf_le_left (Quotient.out q) * h) ∂haar ∂haar := by
  have : LocallyCompactSpace ↥A := hA.locallyCompactSpace
  obtain ⟨c₁, h₁, h₁', hc₁⟩ := exists_lintegral_weight_mul_eq H A hA hAH hAc
  obtain ⟨c₂, h₂, h₂', hc₂⟩ := exists_lintegral_weight_mul_eq (H ⊓ P) A hA
    (le_inf hAH hAP) hAc
  obtain ⟨u, hu, hu1⟩ := exists_lintegral_modularCharacter_mul_eq_one A hA
  have hδ : ∀ a : ↥A, modularCharacter a = 1 := fun a =>
    TauCeti.modularCharacter_eq_one_of_mem_center (Subgroup.mem_center_iff.2 fun b =>
      Subtype.ext (Subgroup.mem_center_iff.1 (hAc a.2) b))
  simp only [hδ, ENNReal.coe_one, one_mul] at hu1
  have hc0 : c₁⁻¹ * c₂ ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 h₁') h₂
  have hct : c₁⁻¹ * c₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h₁) h₂'
  refine ⟨(c₁⁻¹ * c₂).toNNReal, ENNReal.toNNReal_pos hc0 hct, fun w hw Ψ hΨ hΨA => ?_⟩
  rw [ENNReal.coe_toNNReal hct]
  let ι : ↥(H ⊓ P) →* ↥H := Subgroup.inclusion inf_le_left
  have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
  -- `g = u Ψ`, with `∫_H g = c₁ ∫_{H/A} Ψ` and `∫_{H ∩ P} g(s h) ds = c₂ ∫_{(H ∩ P)/A} Ψ(s h) ds`
  let g : ↥H → ℝ≥0∞ := fun h => u h * Ψ h
  have hg : Measurable g := (hu.comp measurable_subtypeVal).mul hΨ
  have hl : ∫⁻ h, g h ∂haar = c₁ * ∫⁻ q : ↥H ⧸ A.subgroupOf H, Ψ (Quotient.out q) ∂haar :=
    hc₁ _ _ (hu.comp measurable_subtypeVal) hΨ (fun j => hu1 j) hΨA
  have hr : ∀ h : ↥H, ∫⁻ s, g (ι s * h) ∂haar =
      c₂ * ∫⁻ q : ↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P), Ψ (ι (Quotient.out q) * h) ∂haar := fun h => by
    have hm : Measurable fun s => ι s * h := (hι.mul continuous_const).measurable
    refine hc₂ (fun s => u (ι s * h : ↥H)) (fun s => Ψ (ι s * h))
      (hu.comp (measurable_subtypeVal.comp hm)) (hΨ.comp hm) (fun j => ?_) fun j a ha => ?_
    · refine Eq.trans (lintegral_congr fun a => ?_) (hu1 (ι j * h : ↥H))
      exact congrArg u (mul_assoc (a : G) j h)
    · have hah : ι a * h = h * ι a :=
        Subtype.ext (Subgroup.mem_center_iff.1 (hAc ha) h).symm
      rw [map_mul, mul_assoc, hah, ← mul_assoc]
      exact hΨA _ _ ha
  -- unfold `∫_H g` along `H ∩ P`
  have hT := hw.measurePreserving_mul
  have hgT := hg.comp hT.measurable
  have key : ∫⁻ h, g h ∂haar = ∫⁻ h : ↥H, w h * ∫⁻ s, g (ι s * h) ∂haar ∂haar :=
    (hT.lintegral_comp hg).symm.trans ((lintegral_prod _ hgT.aemeasurable).trans
      (lintegral_withDensity_eq_lintegral_mul _ hw.measurable.coe_nnreal_ennreal
        hgT.lintegral_prod_right'))
  calc _ = c₁⁻¹ * (c₁ * ∫⁻ q : ↥H ⧸ A.subgroupOf H, Ψ (Quotient.out q) ∂haar) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h₁ h₁', one_mul]
    _ = _ := by
        rw [← hl, key, mul_assoc]
        simp only [hr, mul_left_comm (w _ : ℝ≥0∞) c₂]
        rw [lintegral_const_mul' _ _ h₂']

/-- The map `(s, h) ↦ s h` carries `d_L s × w(h) dh` on `(H ∩ P)/A × H` to a multiple of the Haar
measure of `H/A`. -/
theorem exists_measurePreserving_quotient_weight :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H P w →
      MeasurePreserving (fun x : (↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P)) × ↥H =>
        (QuotientGroup.mk (Subgroup.inclusion inf_le_left (Quotient.out x.1) * x.2) :
          ↥H ⧸ A.subgroupOf H))
        ((haar : Measure (↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P))).prod
          ((haar : Measure ↥H).withDensity fun h => w h)) (c • haar) := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_quotient_eq_lintegral_weight H P A hA hAH hAP hAc
  have : IsClosed (A.subgroupOf (H ⊓ P) : Set ↥(H ⊓ P)) := hA.preimage continuous_subtypeVal
  have hmk : Measurable (QuotientGroup.mk : ↥H → ↥H ⧸ A.subgroupOf H) :=
    (QuotientGroup.continuous_mk (N := A.subgroupOf H)).measurable
  have hι : Continuous (Subgroup.inclusion (inf_le_left : H ⊓ P ≤ H)) :=
    continuous_subtypeVal.subtype_mk _
  have hinv : ∀ (h : ↥H) (s : ↥(H ⊓ P)), ∀ a ∈ A.subgroupOf (H ⊓ P),
      (QuotientGroup.mk (Subgroup.inclusion inf_le_left (s * a) * h) : ↥H ⧸ A.subgroupOf H) =
        QuotientGroup.mk (Subgroup.inclusion inf_le_left s * h) := fun h s a ha => by
    have hah : Subgroup.inclusion inf_le_left a * h = h * Subgroup.inclusion inf_le_left a :=
      Subtype.ext (Subgroup.mem_center_iff.1 (hAc ha) h).symm
    rw [map_mul, mul_assoc, hah, ← mul_assoc]
    exact QuotientGroup.mk_mul_of_mem _ ha
  have hT : Measurable fun x : (↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P)) × ↥H =>
      (QuotientGroup.mk (Subgroup.inclusion inf_le_left (Quotient.out x.1) * x.2) :
        ↥H ⧸ A.subgroupOf H) := by
    refine (measurable_iff_comp_prodMap_of_surjective
      (QuotientGroup.continuous_mk (N := A.subgroupOf (H ⊓ P))).measurable
      QuotientGroup.mk_surjective measurable_id Function.surjective_id).2 ?_
    convert hmk.comp ((hι.comp continuous_fst).mul continuous_snd).measurable using 1
    funext x
    exact comp_out_mk_of_invariant _ (f := fun s => (QuotientGroup.mk
      (Subgroup.inclusion inf_le_left s * x.2) : ↥H ⧸ A.subgroupOf H)) (hinv x.2) x.1
  refine ⟨c⁻¹, inv_pos.2 hc, fun w hw => ⟨hT, Measure.ext fun s hs => ?_⟩⟩
  have hΦ : Measurable (s.indicator (1 : ↥H ⧸ A.subgroupOf H → ℝ≥0∞)) :=
    measurable_one.indicator hs
  have h1 := h w hw (fun x => s.indicator 1 (QuotientGroup.mk x)) (hΦ.comp hmk) fun x a ha =>
    congrArg _ (QuotientGroup.mk_mul_of_mem x ha)
  simp only [QuotientGroup.out_eq'] at h1
  rw [lintegral_indicator_one hs] at h1
  let f : (↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P)) × ↥H → ℝ≥0∞ := fun x => s.indicator 1
    (QuotientGroup.mk (Subgroup.inclusion inf_le_left (Quotient.out x.1) * x.2) :
      ↥H ⧸ A.subgroupOf H)
  have hf : Measurable f := hΦ.comp hT
  have h2 : ∫⁻ x, f x ∂(haar.prod ((haar : Measure ↥H).withDensity fun h => w h)) =
      ∫⁻ h : ↥H, w h * ∫⁻ q, f (q, h) ∂haar ∂haar :=
    (lintegral_prod_symm' f hf).trans (lintegral_withDensity_eq_lintegral_mul _
      hw.measurable.coe_nnreal_ennreal hf.lintegral_prod_left')
  rw [← lintegral_indicator_one hs, lintegral_map hΦ hT, smul_apply, h1, ENNReal.smul_def,
    smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one, one_mul]
  exact h2

/-- The same for an integrable complex-valued `Ψ`. -/
theorem exists_integral_quotient_eq_integral_weight :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H P w → ∀ Ψ : ↥H → ℂ,
      (∀ h, ∀ a ∈ A.subgroupOf H, Ψ (h * a) = Ψ h) →
      Integrable (fun q : ↥H ⧸ A.subgroupOf H => Ψ (Quotient.out q)) haar →
      ∫ q : ↥H ⧸ A.subgroupOf H, Ψ (Quotient.out q) ∂haar =
        c * ∫ h : ↥H, (w h : ℂ) * ∫ q : ↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P),
          Ψ (Subgroup.inclusion inf_le_left (Quotient.out q) * h) ∂haar ∂haar := by
  obtain ⟨c, hc, hT⟩ := exists_measurePreserving_quotient_weight H P A hA hAH hAP hAc
  refine ⟨(c⁻¹ : ℝ≥0), inv_pos.2 hc, fun w hw Ψ hΨA hi => ?_⟩
  refine (integral_eq_of_measurePreserving_prod_withDensity hw.measurable hc (hT w hw) hi).trans ?_
  refine congrArg _ (integral_congr_ae (.of_forall fun h => congrArg _
    (integral_congr_ae (.of_forall fun q => ?_))))
  exact comp_out_mk_of_invariant _ hΨA _

/-- **The kernel formula.** Let `k` be a kernel on `H × H` with `k(x, y a) = k(x, y)` for `a ∈ A`,
and `μ` a measure on `H`. If `(x, h) ↦ k(x, x h)` is integrable on `H × H/A`, then
`∫_{H/A} ∫_H k(x, x h) dμ(x) dh = c ∫_H ∫_H w(y) ∫_{(H ∩ P)/A} k(x, s y) d_L s dy dμ(x)`, and the
integral over `(x, y)` converges absolutely. -/
theorem exists_integral_integral_quotient_eq :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H P w → ∀ (μ : Measure ↥H) [SFinite μ]
      (k : ↥H → ↥H → ℂ), (∀ x y, ∀ a ∈ A.subgroupOf H, k x (y * a) = k x y) →
      Integrable (fun z : ↥H × (↥H ⧸ A.subgroupOf H) => k z.1 (z.1 * Quotient.out z.2))
        (μ.prod haar) →
      Integrable (fun z : ↥H × ↥H => ∫ q : ↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P),
        k z.1 (Subgroup.inclusion inf_le_left (Quotient.out q) * z.2) ∂haar)
          (μ.prod ((haar : Measure ↥H).withDensity fun h => w h)) ∧
      ∫ q : ↥H ⧸ A.subgroupOf H, ∫ x, k x (x * Quotient.out q) ∂μ ∂haar =
        c * ∫ x, ∫ y, ∫ q : ↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P),
          k x (Subgroup.inclusion inf_le_left (Quotient.out q) * y) ∂haar
            ∂(haar : Measure ↥H).withDensity (fun h => w h) ∂μ := by
  obtain ⟨c, hc, hT⟩ := exists_measurePreserving_quotient_weight H P A hA hAH hAP hAc
  refine ⟨(c⁻¹ : ℝ≥0), inv_pos.2 hc, fun w hw μ _ k hk hi => ?_⟩
  have h := integral_kernel_eq_of_measurePreserving (A.subgroupOf H)
    (hA.preimage continuous_subtypeVal) hc (hT w hw) hk hi
  have e : ∀ (x y : ↥H) (q : ↥(H ⊓ P) ⧸ A.subgroupOf (H ⊓ P)),
      k x (Quotient.out (QuotientGroup.mk (Subgroup.inclusion inf_le_left (Quotient.out q) * y) :
        ↥H ⧸ A.subgroupOf H)) = k x (Subgroup.inclusion inf_le_left (Quotient.out q) * y) :=
    fun x y q => comp_out_mk_of_invariant _ (hk x) _
  simpa only [e] using h

end Quotient

/-! ## Double integrals over `(H ∩ P)\H` of scalar products -/

/-- `∫ φ w dμ`: integrability and value for the measure with density `w`. -/
private theorem integrable_withDensity_iff_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0} (hw : Measurable w) {φ : X → ℂ} :
    Integrable φ (μ.withDensity fun x => w x) ↔ Integrable (fun x => (w x : ℂ) * φ x) μ := by
  rw [integrable_withDensity_iff_integrable_smul hw]
  simp only [NNReal.smul_def, Complex.real_smul]

private theorem integral_withDensity_eq_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0} (hw : Measurable w) (φ : X → ℂ) :
    ∫ x, φ x ∂(μ.withDensity fun x => w x) = ∫ x, (w x : ℂ) * φ x ∂μ := by
  rw [integral_withDensity_eq_integral_smul hw]
  simp only [NNReal.smul_def, Complex.real_smul]

/-- From `∫ u dν = c ∫ w φ dμ` in `ℂ` to the same identity of real integrals. -/
private theorem integral_eq_mul_integral_of_ofReal {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {w : X → ℝ≥0} (hw : Measurable w) {c : ℝ}
    (u : Y → ℝ) (φ : X → ℝ) (h : ∫ y, (u y : ℂ) ∂ν = c * ∫ x, (w x : ℂ) * (φ x : ℂ) ∂μ) :
    ∫ y, u y ∂ν = c * ∫ x, φ x ∂(μ.withDensity fun x => w x) := by
  rw [← integral_withDensity_eq_mul hw, integral_complex_ofReal, integral_complex_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  exact h

/-- A double integral for the measure `w dμ` in both variables, written with the density. -/
private theorem integral_integral_withDensity_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {w : X → ℝ≥0} (hw : Measurable w) (L : X → X → ℂ) :
    (Integrable (fun z : X × X => L z.1 z.2)
        ((μ.withDensity fun x => w x).prod (μ.withDensity fun x => w x)) →
      Integrable (fun z : X × X => ((w z.1 : ℂ) * w z.2) * L z.1 z.2) (μ.prod μ)) ∧
    ∫ x, ∫ y, L x y ∂(μ.withDensity fun x => w x) ∂(μ.withDensity fun x => w x) =
      ∫ x, ∫ y, ((w x : ℂ) * w y) * L x y ∂μ ∂μ := by
  constructor
  · intro h
    rw [prod_withDensity hw.coe_nnreal_ennreal hw.coe_nnreal_ennreal] at h
    simp only [← ENNReal.coe_mul] at h
    have h' := (integrable_withDensity_iff_integrable_smul (f := fun z : X × X => w z.1 * w z.2)
      ((hw.comp measurable_fst).mul (hw.comp measurable_snd))).1 h
    refine h'.congr (.of_forall fun z => ?_)
    change ((w z.1 * w z.2 : ℝ≥0) : ℝ) • L z.1 z.2 = _
    rw [Complex.real_smul]; push_cast; rfl
  · rw [integral_withDensity_eq_integral_smul hw]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change w x • ∫ y, L x y ∂(μ.withDensity fun x => w x) = _
    rw [integral_withDensity_eq_integral_smul hw, NNReal.smul_def, Complex.real_smul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change (w x : ℂ) * ((w y : ℝ) • L x y) = _
    rw [Complex.real_smul]
    exact (mul_assoc _ _ _).symm

/-- `(x, q) ↦ f(x q)` is continuous on `S × S/N` for `f` continuous and right `N`-invariant. -/
private theorem continuous_mul_out_of_invariant {S Y : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [TopologicalSpace Y] (N : Subgroup S) {f : S → Y}
    (hf : Continuous f) (hinv : ∀ x, ∀ a ∈ N, f (x * a) = f x) :
    Continuous fun z : S × (S ⧸ N) => f (z.1 * Quotient.out z.2) := by
  refine (IsOpenQuotientMap.id.prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.continuous_iff.2 ?_
  refine (hf.comp continuous_mul).congr fun z => (comp_out_mk_of_invariant N
    (f := fun y => f (z.1 * y)) (fun y a ha => ?_) z.2).symm
  rw [← mul_assoc, hinv _ a ha]

/-- Fubini's criterion with a bound of `c ∫ ‖k(x, q)‖ dμ(x)`. -/
private theorem integrable_prod_of_integral_norm_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {c : ℝ} (hc : 0 < c)
    {k : X × Y → ℂ} (hk : AEStronglyMeasurable k (μ.prod ν))
    (hi : ∀ q, Integrable (fun x => k (x, q)) μ) {Ξ : Y → ℝ}
    (hle : ∀ q, c * ∫ x, ‖k (x, q)‖ ∂μ ≤ Ξ q) (hΞ : Integrable Ξ ν) :
    Integrable k (μ.prod ν) := by
  refine (integrable_prod_iff' hk).2 ⟨.of_forall hi, ?_⟩
  refine (hΞ.const_mul c⁻¹).mono' hk.norm.prod_swap.integral_prod_right' (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← div_eq_inv_mul,
    le_div_iff₀' hc]
  exact hle q

/-- If `L(x, y) N = a(x) b(y) l` with `N, l ≠ 0` and `∫ w a, ∫ w b ≠ 0`, then
`∫∫ w(x) w(y) L(x, y) ≠ 0`. -/
theorem integral_integral_ne_zero_of_mul_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w : X → ℝ≥0) (L : X → X → ℂ) (a b : X → ℂ) {N l : ℂ} (hN : N ≠ 0) (hl : l ≠ 0)
    (h : ∀ x y, L x y * N = a x * b y * l) (ha : ∫ x, (w x : ℂ) * a x ∂μ ≠ 0)
    (hb : ∫ x, (w x : ℂ) * b x ∂μ ≠ 0) :
    ∫ x, ∫ y, ((w x : ℂ) * w y) * L x y ∂μ ∂μ ≠ 0 := by
  have e : ∀ x y, ((w x : ℂ) * w y) * L x y =
      ((w x : ℂ) * a x * (l / N)) * ((w y : ℂ) * b y) := fun x y => by
    rw [eq_div_of_mul_eq hN (h x y)]; ring
  simp only [e, integral_const_mul, integral_mul_const]
  exact mul_ne_zero (mul_ne_zero ha (div_ne_zero hl hN)) hb

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `∫_K (f(k), f'(k h)) dk = c ∫_H w(x) (f(x), f'(x h)) dx` for functions `f`, `f'` on `P\G` with
values in a Hilbert space, twisted by `δ_P^{1/2}`; the same for absolute values. -/
private theorem IwasawaDecomp.exists_integral_K_inner_eq (I : IwasawaDecomp G) (H : Subgroup G)
    [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ I.P)] (hH : IsClosed (H : Set G))
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure ↥H).IsMulRightInvariant]
    (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    (hnull : (haar : Measure G) ((H : Set G) * (I.P : Set G))ᶜ = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H I.P w → ∀ f f' : G → E,
      Continuous f → Continuous f' →
      (∀ (p : ↥I.P) (x g : G), ⟪f' (p * x * g), f (p * x)⟫_ℂ =
        ((modularCharacter p : ℝ) : ℂ) * ⟪f' (x * g), f x⟫_ℂ) → ∀ h : G,
      Integrable (fun x : ↥H => ⟪f' (x * h), f x⟫_ℂ)
        ((haar : Measure ↥H).withDensity fun x => w x) ∧
      ∫ k : ↥I.K, ⟪f' (k * h), f k⟫_ℂ ∂haar =
        c * ∫ x : ↥H, ⟪f' (x * h), f x⟫_ℂ ∂((haar : Measure ↥H).withDensity fun x => w x) ∧
      ∫ k : ↥I.K, ‖⟪f' (k * h), f k⟫_ℂ‖ ∂haar =
        c * ∫ x : ↥H, ‖⟪f' (x * h), f x⟫_ℂ‖ ∂((haar : Measure ↥H).withDensity fun x => w x) := by
  obtain ⟨c, hc, h₁⟩ := I.exists_integral_K_eq_integral_weight H hH hopen hnull
  refine ⟨c, hc, fun w hw f f' hf hf' hP h => ?_⟩
  have hcont : Continuous fun x : G => ⟪f' (x * h), f x⟫_ℂ :=
    (hf'.comp (continuous_mul_const _)).inner hf
  obtain ⟨hi, he⟩ := h₁ w hw _ hcont fun p x => hP p x h
  refine ⟨(integrable_withDensity_iff_mul hw.measurable).2 hi, ?_, ?_⟩
  · rw [integral_withDensity_eq_mul hw.measurable]
    exact he
  · exact integral_eq_mul_integral_of_ofReal hw.measurable _ _
      (h₁ w hw (fun x => (‖⟪f' (x * h), f x⟫_ℂ‖ : ℂ)) (Complex.continuous_ofReal.comp hcont.norm)
        fun p x => by
          rw [hP, norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
            Complex.ofReal_mul]).2

/-- The integral `∫_{H/A} ∫_H w(x) (f(x), f'(x h)) dx dh` converges absolutely if
`c ∫_H w(x) |(f(x), f'(x h))| dx ≤ Ξ(h)` with `Ξ` integrable on `H/A`. -/
private theorem integrable_inner_mul_out {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (A : Subgroup H) [A.Normal] (hA : IsClosed (A : Set H))
    [MeasurableSpace (H ⧸ A)] [BorelSpace (H ⧸ A)] {μ : Measure H} [SFinite μ] {c : ℝ}
    (hc : 0 < c) {f f' : H → E} (hf : Continuous f) (hf' : Continuous f')
    (hinv : ∀ x, ∀ a ∈ A, f' (x * a) = f' x)
    (hi : ∀ h, Integrable (fun x => ⟪f' (x * h), f x⟫_ℂ) μ) {Ξ : H → ℝ}
    (hle : ∀ h, c * ∫ x, ‖⟪f' (x * h), f x⟫_ℂ‖ ∂μ ≤ Ξ h)
    (hΞ : Integrable (fun q : H ⧸ A => Ξ (Quotient.out q)) haar) :
    Integrable (fun z : H × (H ⧸ A) => ⟪f' (z.1 * Quotient.out z.2), f z.1⟫_ℂ)
      (μ.prod haar) := by
  have : IsClosed (A : Set H) := hA
  exact integrable_prod_of_integral_norm_le hc
    ((continuous_mul_out_of_invariant A hf' hinv).inner
      (hf.comp continuous_fst)).aestronglyMeasurable
    (fun q => hi (Quotient.out q)) (fun q => hle (Quotient.out q)) hΞ

/-- **The double integral**: for functions `f`, `f'` on `P\G` with values in a Hilbert space,
twisted by `δ_P^{1/2}`, with `f'` invariant under the central subgroup `A`, and with
`∫_K |(f(k), f'(k g))| dk ≤ Ξ(g)` where `Ξ` is integrable on `H/A`,
`∫_{H/A} ∫_K (f(k), f'(k h)) dk dh = c ∫∫_{((H ∩ P)\H)²} ∫_{(H ∩ P)/A} (f(x), f'(s y)) d_L s dy dx`,
with absolute convergence. -/
theorem IwasawaDecomp.exists_integral_quotient_integral_K_inner_eq (I : IwasawaDecomp G)
    (H A : Subgroup G) [LocallyCompactSpace ↥H] [LocallyCompactSpace ↥(H ⊓ I.P)]
    (hH : IsClosed (H : Set G)) (hA : IsClosed (A : Set G)) (hAH : A ≤ H) (hAP : A ≤ I.P)
    (hAc : A ≤ Subgroup.center G) [(A.subgroupOf H).Normal] [(A.subgroupOf (H ⊓ I.P)).Normal]
    [MeasurableSpace (↥H ⧸ A.subgroupOf H)] [BorelSpace (↥H ⧸ A.subgroupOf H)]
    [MeasurableSpace (↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P))]
    [BorelSpace (↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P))]
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure ↥H).IsMulRightInvariant]
    (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    (hnull : (haar : Measure G) ((H : Set G) * (I.P : Set G))ᶜ = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ↥H → ℝ≥0, IsCosetWeight H I.P w → ∀ f f' : G → E,
      Continuous f → Continuous f' →
      (∀ (p : ↥I.P) (x g : G), ⟪f' (p * x * g), f (p * x)⟫_ℂ =
        ((modularCharacter p : ℝ) : ℂ) * ⟪f' (x * g), f x⟫_ℂ) →
      (∀ x, ∀ a ∈ A, f' (x * a) = f' x) → ∀ Ξ : G → ℝ,
      (∀ g, ∫ k : ↥I.K, ‖⟪f' (k * g), f k⟫_ℂ‖ ∂haar ≤ Ξ g) →
      Integrable (fun q : ↥H ⧸ A.subgroupOf H => Ξ (Quotient.out q : ↥H)) haar →
      Integrable (fun z : ↥H × ↥H => ((w z.1 : ℂ) * w z.2) *
        ∫ q : ↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P),
          ⟪f' ((Quotient.out q : ↥(H ⊓ I.P)) * z.2), f z.1⟫_ℂ ∂haar) (haar.prod haar) ∧
      ∫ q : ↥H ⧸ A.subgroupOf H, ∫ k : ↥I.K, ⟪f' (k * (Quotient.out q : ↥H)), f k⟫_ℂ ∂haar ∂haar =
        c * ∫ x : ↥H, ∫ y : ↥H, ((w x : ℂ) * w y) *
          ∫ q : ↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P),
            ⟪f' ((Quotient.out q : ↥(H ⊓ I.P)) * y), f x⟫_ℂ ∂haar ∂haar ∂haar := by
  obtain ⟨c₁, hc₁, h₁⟩ := I.exists_integral_K_inner_eq (E := E) H hH hopen hnull
  obtain ⟨c₂, hc₂, h₂⟩ := exists_integral_integral_quotient_eq H I.P A hA hAH hAP hAc
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun w hw f f' hf hf' hP hfA Ξ hΞ hΞi => ?_⟩
  have hK := h₁ w hw f f' hf hf' hP
  have hinv : ∀ x : ↥H, ∀ a ∈ A.subgroupOf H, f' ((x * a : ↥H) : G) = f' x :=
    fun x a ha => hfA x a ha
  -- absolute convergence of the integral over `H × H/A`
  have hint := integrable_inner_mul_out (A.subgroupOf H) (hA.preimage continuous_subtypeVal) hc₁
    (μ := (haar : Measure ↥H).withDensity fun x => w x) (Ξ := fun h => Ξ h)
    (hf.comp continuous_subtypeVal) (hf'.comp continuous_subtypeVal) hinv
    (fun h => (hK h).1) (fun h => (hK h).2.2.symm.trans_le (hΞ h)) hΞi
  -- the quotient formula
  obtain ⟨h3, h4⟩ := h₂ w hw _ (fun x y : ↥H => ⟪f' y, f x⟫_ℂ)
    (fun x y a ha => by rw [hinv y a ha]) hint
  obtain ⟨h5, h6⟩ := integral_integral_withDensity_mul (μ := (haar : Measure ↥H)) hw.measurable
    fun x y => ∫ q : ↥(H ⊓ I.P) ⧸ A.subgroupOf (H ⊓ I.P),
      ⟪f' ((Quotient.out q : ↥(H ⊓ I.P)) * y), f x⟫_ℂ ∂haar
  refine ⟨h5 h3, ?_⟩
  simp only [(hK _).2.1]
  rw [integral_const_mul, Complex.ofReal_mul, mul_assoc, ← h6]
  exact congrArg _ h4

end Inner

end GSpinGGP
