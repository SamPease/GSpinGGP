/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenProductHaar
import GSpinGGP.HarmonicAnalysis.HarishChandraXi
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

/-!
# Integration over `P\G` and over `(H ∩ P)\H`

Let `G = P K` be an Iwasawa decomposition of a unimodular group `G`, `H ⊆ G` a closed unimodular
subgroup with `H P` open, and `φ ≥ 0` a function on `G` with `φ(p x) = δ_P(p) φ(x)`. The integral
of `φ` over `P\G` is `∫_K φ(k) dk`. Since `δ_P = δ_{H ∩ P}` on `H ∩ P` (`modularCharacter_inf_eq`),
`φ` also has an integral over `(H ∩ P)\H`; as `H ∩ P` need not be unimodular, this is not the
integral against a measure. It is `∫_H β(h) dh` for any `β ≥ 0` on `H` with
`∫_{H ∩ P} β(s h) d_L s = φ(h)`.

* `IwasawaDecomp.exists_lintegral_K_eq_lintegral`: if `H P` has null complement, then
  `∫_{P\G} φ = c ∫_{(H ∩ P)\H} φ` (Thesis, proof of Prop. 8.5.1(iii); Beuzart-Plessis,
  Astérisque 418, proof of Prop. 6.8.1(iii), pp. 155–157);
* `IwasawaDecomp.exists_setLIntegral_H_le_lintegral_K`: `∫_C φ(h) dh ≤ c ∫_K φ(k) dk` for
  `C ⊆ H` compact;
* `IwasawaDecomp.exists_lintegral_eq_lintegral_K`: `∫_G f(g) dg = c ∫_K ∫_P f(p k) d_L p dk` for
  every measurable `f ≥ 0`.
-/

open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace GSpinGGP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

namespace IwasawaDecomp

variable (I : IwasawaDecomp G)

/-- **Integration in the coordinates `G = P K`**: `∫_G f(g) dg = c ∫_K ∫_P f(p k) d_L p dk` for
every measurable `f ≥ 0`, with `0 < c < ∞`. -/
theorem exists_lintegral_eq_lintegral_K [(haar : Measure G).IsMulRightInvariant] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂haar = c * ∫⁻ k : ↥I.K, ∫⁻ p : ↥I.P, f (p * k) ∂haar ∂haar := by
  have hK := I.isCompact_K.isClosed
  have hS : IsCompact ((I.K ⊓ I.P : Subgroup G) : Set G) :=
    I.isCompact_K.inter_right I.isClosed_P
  have : CompactSpace ↥(I.K ⊓ I.P) := isCompact_iff_compactSpace.1 hS
  have := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haar : Measure ↥I.K)
  have : SecondCountableTopology ↥I.P :=
    TopologicalSpace.Subtype.secondCountableTopology (I.P : Set G)
  have huniv : (I.P : Set G) * (I.K : Set G) = univ := eq_univ_of_forall fun g => by
    obtain ⟨p, hp, k, hk, rfl⟩ := I.mul_eq g
    exact mul_mem_mul hp hk
  obtain ⟨c, hc0, hct, hc⟩ := exists_setLIntegral_mul_eq I.P I.K I.isClosed_P hK
    (huniv ▸ isOpen_univ)
  rw [huniv] at hc
  -- `H ∩ P` is compact, so constant functions have finite integral over it
  set v := (haar : Measure ↥(I.K ⊓ I.P)).inv univ with hv
  have hv' : v = (haar : Measure ↥(I.K ⊓ I.P)) univ := by rw [hv, Measure.inv_apply, inv_univ]
  have hv0 : v ≠ 0 := hv' ▸ (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
  have hvt : v ≠ ⊤ := hv' ▸ measure_ne_top _ _
  refine ⟨c * v⁻¹, mul_ne_zero hc0 (ENNReal.inv_ne_zero.2 hvt),
    ENNReal.mul_ne_top hct (ENNReal.inv_ne_top.2 hv0), fun f hf => ?_⟩
  have hm : Measurable fun x : ↥I.P × ↥I.K => f (x.1 * x.2) :=
    hf.comp ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).measurable
  have h := hc (fun x => v⁻¹ * f (x.1 * x.2)) f (hm.const_mul _) fun p k => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
    rw [lintegral_const, ← hv, mul_right_comm, ENNReal.inv_mul_cancel hv0 hvt, one_mul]
  rw [setLIntegral_univ] at h
  simp only [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hv0)] at h
  rw [h, mul_assoc]

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] in
/-- `∫_P f(p) δ_P(p)⁻¹ d_R p = ∫_P f(p) d_L p`, as `d_R p = δ_P(p) d_L p`. -/
private theorem lintegral_inv_modularCharacter_mul {P : Subgroup G} [LocallyCompactSpace ↥P]
    {f : ↥P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : ↥P, (modularCharacter p : ℝ≥0∞)⁻¹ * f p ∂(haar : Measure ↥P).inv =
      ∫⁻ p : ↥P, f p ∂haar := by
  have hδ : Measurable fun p : ↥P => (modularCharacter p : ℝ≥0∞) :=
    TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal
  rw [inv_eq_withDensity_modularCharacter_of_regular]
  refine (lintegral_withDensity_eq_lintegral_mul _ hδ
    (g := fun p => (modularCharacter p : ℝ≥0∞)⁻¹ * f p) (hδ.inv.mul hf)).trans
      (lintegral_congr fun p => ?_)
  rw [Pi.mul_apply, ← mul_assoc, ENNReal.mul_inv_cancel, one_mul]
  · exact ENNReal.coe_ne_zero.2 (modularCharacterFun_pos p).ne'
  · exact ENNReal.coe_ne_top

/-- **A weight for `P\G`**: there are `b ≥ 0` measurable on `G` with
`∫_P b(p x) δ_P(p) d_L p = 1` for all `x`, and `0 < c < ∞` with `∫_G b(g) φ(g) dg = c ∫_K φ(k) dk`
for every measurable `φ ≥ 0` with `φ(p x) = δ_P(p) φ(x)`. -/
private theorem exists_weight [(haar : Measure G).IsMulRightInvariant] :
    ∃ b : G → ℝ≥0∞, Measurable b ∧
      (∀ x a, ∫⁻ p : ↥I.P, modularCharacter p * b (p * x) * a ∂haar = a) ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : G → ℝ≥0∞, Measurable φ →
        (∀ (p : ↥I.P) x, φ (p * x) = modularCharacter p * φ x) →
        ∫⁻ g, b g * φ g ∂haar = c * ∫⁻ k : ↥I.K, φ k ∂haar := by
  -- `b` is an orbit cutoff for the action of `P` on `G` and right Haar measure on `P`
  have : SecondCountableTopology ↥I.P :=
    TopologicalSpace.Subtype.secondCountableTopology (I.P : Set G)
  have : ProperSMul ↥I.P G := properSMul_of_isClosedEmbedding I.P.subtype
    I.isClosed_P.isClosedEmbedding_subtypeVal fun _ _ => rfl
  have : MeasurableSMul₂ ↥I.P G :=
    ⟨((continuous_subtypeVal.comp continuous_fst).mul continuous_snd).measurable⟩
  have : NeZero (haar : Measure ↥I.P).inv := ⟨fun h => by
    have h1 := congrArg (fun μ : Measure ↥I.P => μ univ) h
    simp only [Measure.inv_apply, inv_univ, FunLike.coe_zero, Pi.zero_apply] at h1
    exact (Measure.measure_univ_pos.2 (NeZero.ne (haar : Measure ↥I.P))).ne' h1⟩
  obtain ⟨b, hb⟩ := (inferInstance : HasOrbitCutoff (haar : Measure ↥I.P).inv G)
    |>.exists_isOrbitCutoff
  have hδ : Measurable fun p : ↥I.P => (modularCharacter p : ℝ≥0∞) :=
    TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal
  have hmul : ∀ x : G, Measurable fun p : ↥I.P => b (p * x) := fun x =>
    hb.measurable.comp (continuous_subtypeVal.mul continuous_const).measurable
  have hb1 : ∀ x a, ∫⁻ p : ↥I.P, modularCharacter p * b (p * x) * a ∂haar = a := fun x a => by
    have hm : Measurable fun p : ↥I.P => modularCharacter p * b (p * x) := hδ.mul (hmul x)
    have h1 : ∫⁻ p : ↥I.P, modularCharacter p * b (p * x) ∂haar = 1 := by
      refine Eq.trans ?_ (hb.lintegral_smul x)
      rw [inv_eq_withDensity_modularCharacter_of_regular]
      exact (lintegral_withDensity_eq_lintegral_mul _ hδ (hmul x)).symm
    rw [lintegral_mul_const _ hm, h1, one_mul]
  obtain ⟨c, hc0, hct, hc⟩ := I.exists_lintegral_eq_lintegral_K
  refine ⟨b, hb.measurable, hb1, c, hc0, hct, fun φ hφ hφP => ?_⟩
  refine (hc (fun g => b g * φ g) (hb.measurable.mul hφ)).trans ?_
  congr 1
  refine lintegral_congr fun k => ?_
  simp only [hφP, mul_left_comm (b _), ← mul_assoc]
  exact hb1 k _

variable {I} {H : Subgroup G}

/-- `δ_P(p s⁻¹) = δ_P(p) δ_{H ∩ P}(s)⁻¹` for `s ∈ H ∩ P`, in `[0, ∞]`. -/
private theorem coe_modularCharacter_mul_inv [LocallyCompactSpace ↥H]
    [LocallyCompactSpace ↥(H ⊓ I.P)] (hH : IsClosed (H : Set G))
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure ↥H).IsMulRightInvariant]
    (hopen : IsOpen ((H : Set G) * (I.P : Set G))) (p : ↥I.P) (s : ↥(H ⊓ I.P)) :
    (modularCharacter (p * (⟨s, s.2.2⟩ : ↥I.P)⁻¹) : ℝ≥0∞) =
      modularCharacter p * (modularCharacter s : ℝ≥0∞)⁻¹ := by
  rw [map_mul, map_inv, modularCharacter_inf_eq I.P H I.isClosed_P hH hopen s, ENNReal.coe_mul,
    ENNReal.coe_inv (r := modularCharacter s) (modularCharacterFun_pos s).ne']

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem isOpen_mul_comm {P : Subgroup G} (hopen : IsOpen ((H : Set G) * (P : Set G))) :
    IsOpen ((P : Set G) * (H : Set G)) := by
  simpa only [mul_inv_rev, inv_coe_set] using hopen.inv

variable (I)

/-- **`∫_{P\G} φ = c ∫_{(H ∩ P)\H} φ`** (Thesis, proof of Prop. 8.5.1(iii); Beuzart-Plessis,
Astérisque 418, proof of Prop. 6.8.1(iii)): let `G = P K` be unimodular and `H` a closed unimodular
subgroup such that `H P` is open with null complement. Then there is `0 < c < ∞` such that, for
`φ ≥ 0` with `φ(p x) = δ_P(p) φ(x)`,
`∫_K φ(k) dk = c ∫_H β(h) dh` whenever `∫_{H ∩ P} β(s h) d_L s = φ(h)` for `h ∈ H`.

The right side is the integral of `φ` over `(H ∩ P)\H`; it is written in this way because `H ∩ P`
need not be unimodular. -/
theorem exists_lintegral_K_eq_lintegral (H : Subgroup G) [LocallyCompactSpace ↥H]
    [LocallyCompactSpace ↥(H ⊓ I.P)] (hH : IsClosed (H : Set G))
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure ↥H).IsMulRightInvariant]
    (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    (hnull : (haar : Measure G) ((H : Set G) * (I.P : Set G))ᶜ = 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ (φ : G → ℝ≥0∞) (β : ↥H → ℝ≥0∞), Measurable φ → Measurable β →
      (∀ (p : ↥I.P) (x : G), φ (p * x) = modularCharacter p * φ x) →
      (∀ h : ↥H, ∫⁻ s : ↥(H ⊓ I.P), β (⟨s, s.2.1⟩ * h) ∂haar = φ h) →
      ∫⁻ k : ↥I.K, φ k ∂haar = c * ∫⁻ h, β h ∂haar := by
  have : SecondCountableTopology ↥I.P :=
    TopologicalSpace.Subtype.secondCountableTopology (I.P : Set G)
  have : SecondCountableTopology ↥H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hopen' := isOpen_mul_comm hopen
  have hnull' : (haar : Measure G) ((I.P : Set G) * (H : Set G))ᶜ = 0 := by
    have : (haar : Measure G).IsInvInvariant := isInvInvariant_of_isMulRightInvariant _
    rw [← measure_inv, compl_inv, mul_inv_rev, inv_coe_set, inv_coe_set]
    exact hnull
  obtain ⟨b, hbm, hb1, c₁, hc₁0, hc₁t, hc₁⟩ := I.exists_weight
  obtain ⟨c₂, hc₂0, hc₂t, hc₂⟩ := exists_setLIntegral_mul_eq I.P H I.isClosed_P hH hopen'
  refine ⟨c₁⁻¹ * c₂, mul_ne_zero (ENNReal.inv_ne_zero.2 hc₁t) hc₂0,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc₁0) hc₂t, fun φ β hφ hβ hφP hβφ => ?_⟩
  have hδ : Measurable fun p : ↥I.P => (modularCharacter p : ℝ≥0∞) :=
    TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal
  have hbm' : Measurable fun x : ↥I.P × ↥H => b (x.1 * x.2) := hbm.comp
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).measurable
  -- `E(p, h) = δ_P(p) b(p h) β(h)`
  have h := hc₂ (fun x => modularCharacter x.1 * b (x.1 * x.2) * β x.2) (fun g => b g * φ g)
    (((hδ.comp measurable_fst).mul hbm').mul (hβ.comp measurable_snd)) fun p h => by
      have h1 : ∀ s : ↥(H ⊓ I.P), modularCharacter (p * (⟨s, s.2.2⟩ : ↥I.P)⁻¹) *
          b (((p * (⟨s, s.2.2⟩ : ↥I.P)⁻¹ : ↥I.P) : G) * ((⟨s, s.2.1⟩ * h : ↥H) : G)) *
            β (⟨s, s.2.1⟩ * h) = modularCharacter p * b (p * h) *
              ((modularCharacter s : ℝ≥0∞)⁻¹ * β (⟨s, s.2.1⟩ * h)) := fun s => by
        have e : ((p * (⟨s, s.2.2⟩ : ↥I.P)⁻¹ : ↥I.P) : G) * ((⟨s, s.2.1⟩ * h : ↥H) : G) =
            p * h := by simp [mul_assoc]
        rw [e, coe_modularCharacter_mul_inv hH hopen]
        ring
      have h2 : Measurable fun s : ↥(H ⊓ I.P) => β (⟨s, s.2.1⟩ * h) :=
        hβ.comp ((continuous_subtypeVal.subtype_mk _).mul continuous_const).measurable
      have h3 : Measurable fun s : ↥(H ⊓ I.P) =>
          (modularCharacter s : ℝ≥0∞)⁻¹ * β (⟨s, s.2.1⟩ * h) :=
        TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal.inv.mul h2
      refine Eq.trans ?_ (lintegral_congr h1).symm
      rw [lintegral_const_mul _ h3, lintegral_inv_modularCharacter_mul h2, hβφ, hφP]
      ring
  have h3 : ∀ h : ↥H, ∫⁻ p : ↥I.P, modularCharacter p * b (p * h) * β h ∂haar = β h :=
    fun h => hb1 h _
  simp only [h3] at h
  rw [restrict_eq_self_of_ae_mem (mem_ae_iff.2 hnull'), hc₁ φ hφ hφP] at h
  rw [mul_assoc, ← h, ← mul_assoc, ENNReal.inv_mul_cancel hc₁0 hc₁t, one_mul]

/-- **`∫_C φ(h) dh ≤ B ∫_K φ(k) dk`** for `C ⊆ H` compact and `φ ≥ 0` with
`φ(p x) = δ_P(p) φ(x)`, where `G = P K` is unimodular and `H` is a closed unimodular subgroup with
`H P` open. The constant does not depend on `φ`. -/
theorem exists_setLIntegral_H_le_lintegral_K (H : Subgroup G) [LocallyCompactSpace ↥H]
    (hH : IsClosed (H : Set G)) [(haar : Measure G).IsMulRightInvariant]
    [(haar : Measure ↥H).IsMulRightInvariant] (hopen : IsOpen ((H : Set G) * (I.P : Set G)))
    {C : Set ↥H} (hC : IsCompact C) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ φ : G → ℝ≥0∞, Measurable φ →
      (∀ (p : ↥I.P) (x : G), φ (p * x) = modularCharacter p * φ x) →
      ∫⁻ h in C, φ h ∂haar ≤ B * ∫⁻ k : ↥I.K, φ k ∂haar := by
  have : LocallyCompactSpace ↥(H ⊓ I.P) := (hH.inter I.isClosed_P).locallyCompactSpace
  have : SecondCountableTopology ↥I.P :=
    TopologicalSpace.Subtype.secondCountableTopology (I.P : Set G)
  have : SecondCountableTopology ↥H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : SecondCountableTopology ↥(H ⊓ I.P) :=
    TopologicalSpace.Subtype.secondCountableTopology ((H ⊓ I.P : Subgroup G) : Set G)
  obtain ⟨b, hbm, hb1, c₁, hc₁0, hc₁t, hc₁⟩ := I.exists_weight
  obtain ⟨c₂, hc₂t, hc₂⟩ := exists_lintegral_lintegral_le_setLIntegral_mul I.P H I.isClosed_P hH
    (isOpen_mul_comm hopen)
  have hemb : IsClosedEmbedding (Subgroup.inclusion (inf_le_left : H ⊓ I.P ≤ H)) :=
    (IsClosedEmbedding.of_comp_iff hH.isClosedEmbedding_subtypeVal).1
      (hH.inter I.isClosed_P).isClosedEmbedding_subtypeVal
  obtain ⟨B, hB, hBC⟩ := exists_measure_mul_mem_le hemb (haar : Measure ↥(H ⊓ I.P)).inv hC
  refine ⟨c₂ * B * c₁, ENNReal.mul_ne_top (ENNReal.mul_ne_top hc₂t hB) hc₁t, fun φ hφ hφP => ?_⟩
  have hδ : Measurable fun p : ↥I.P => (modularCharacter p : ℝ≥0∞) :=
    TauCeti.continuous_modularCharacter.measurable.coe_nnreal_ennreal
  have hCm : Measurable (C.indicator (1 : ↥H → ℝ≥0∞)) := measurable_one.indicator hC.measurableSet
  have hbm' : Measurable fun x : ↥I.P × ↥H => b (x.1 * x.2) := hbm.comp
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).measurable
  have hφ' : Measurable fun h : ↥H => φ h := hφ.comp measurable_subtypeVal
  -- `E(p, h) = δ_P(p) b(p h) 1_C(h) φ(h)`
  have h := hc₂ (fun x => modularCharacter x.1 * b (x.1 * x.2) * (C.indicator 1 x.2 * φ x.2))
    (fun g => B * (b g * φ g)) (((hδ.comp measurable_fst).mul hbm').mul
      ((hCm.comp measurable_snd).mul (hφ'.comp measurable_snd))) fun p h => by
      have h1 : ∀ s : ↥(H ⊓ I.P), modularCharacter (p * (⟨s, s.2.2⟩ : ↥I.P)⁻¹) *
          b (((p * (⟨s, s.2.2⟩ : ↥I.P)⁻¹ : ↥I.P) : G) * ((⟨s, s.2.1⟩ * h : ↥H) : G)) *
            (C.indicator 1 (⟨s, s.2.1⟩ * h) * φ ((⟨s, s.2.1⟩ * h : ↥H) : G)) =
          b (p * h) * φ (p * h) * C.indicator 1 (⟨s, s.2.1⟩ * h) := fun s => by
        have e : ((p * (⟨s, s.2.2⟩ : ↥I.P)⁻¹ : ↥I.P) : G) * ((⟨s, s.2.1⟩ * h : ↥H) : G) =
            p * h := by simp [mul_assoc]
        have e' : φ ((⟨s, s.2.1⟩ * h : ↥H) : G) = modularCharacter s * φ h := by
          rw [← modularCharacter_inf_eq I.P H I.isClosed_P hH hopen s, ← hφP]
          rfl
        have e'' : (modularCharacter s : ℝ≥0∞)⁻¹ * modularCharacter s = 1 :=
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (modularCharacterFun_pos s).ne')
            ENNReal.coe_ne_top
        rw [e, e', coe_modularCharacter_mul_inv hH hopen, hφP]
        calc _ = ((modularCharacter s : ℝ≥0∞)⁻¹ * modularCharacter s) *
              (b (p * h) * (modularCharacter p * φ h) * C.indicator 1 (⟨s, s.2.1⟩ * h)) := by ring
          _ = _ := by rw [e'', one_mul]
      have hs : Continuous fun s : ↥(H ⊓ I.P) => (⟨s, s.2.1⟩ * h : ↥H) :=
        (continuous_subtypeVal.subtype_mk _).mul continuous_const
      have h2 : Measurable fun s : ↥(H ⊓ I.P) => C.indicator (1 : ↥H → ℝ≥0∞) (⟨s, s.2.1⟩ * h) :=
        hCm.comp hs.measurable
      refine (lintegral_congr h1).trans_le ?_
      rw [lintegral_const_mul _ h2, mul_comm]
      gcongr
      refine le_trans (le_of_eq ?_) (hBC h)
      exact lintegral_indicator_one (hC.measurableSet.preimage hs.measurable)
  have h3 : ∀ h : ↥H, ∫⁻ p : ↥I.P, modularCharacter p * b (p * h) *
      (C.indicator 1 h * φ h) ∂haar = C.indicator (fun h => φ h) h := fun h => by
    rw [hb1]
    by_cases hh : h ∈ C <;> simp [hh]
  simp only [h3] at h
  rw [lintegral_indicator hC.measurableSet] at h
  calc _ ≤ _ := h
    _ ≤ c₂ * ∫⁻ g, B * (b g * φ g) ∂haar := by exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = _ := by rw [lintegral_const_mul' _ _ hB, hc₁ φ hφ hφP]; ring

end IwasawaDecomp

end GSpinGGP
