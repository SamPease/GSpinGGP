/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CosetSpaceTranslate
import GSpinGGP.Foundations.TestFnProd
import GSpinGGP.Foundations.WeilMeasureSES
import GSpinGGP.Foundations.HaarNormalQuotient
import TauCeti.MeasureTheory.Measure.Haar.IntegralUnique

/-!
# Weil's formula for short exact sequences: normalization, products and stages

For a short exact sequence `1 → A → B → C → 1` of locally compact groups, Haar measures `μA`,
`μB`, `μC` are *compatible* (`IsWeilSES`) if `∫_B f = ∫_C ∫_A f(s(y) a) da dy` for `f ∈ C_c(B)` and
every section `s`.  Given two of the measures the third is determined.  This file computes it:

* `IsWeilSES.of_integral_eq`: it suffices to check the formula for one section and one `f` with
  `∫ f ≠ 0`;
* `IsWeilSES.unique_right`: `μA` and `μB` determine `μC`;
* `IsWeilSES.of_isCompact_isOpen`: the measures are compatible if some compact open subgroup
  `U ≤ B`, its preimage in `A` and its image in `C` all have measure `1`;
* `IsWeilSES.prod`: products of compatible measures are compatible;
* `IsWeilSES.stages`: for `K ≤ E ≤ D` normal, compatibility for `D/K`, `D/E` and `E/K` gives
  compatibility for `1 → E/K → D/K → D/E → 1` (Bourbaki, *Intégration*, VII §2 no. 7).
-/

open MeasureTheory Measure Topology
open scoped ENNReal

namespace GSpinGGP

/-- **Compatible measures on a short exact sequence** `1 → A → B → C → 1`: Weil's formula
`∫_B f dμB = ∫_C ∫_A f(s(y) φ(a)) dμA(a) dμC(y)` for every `f ∈ C_c(B)` and every section `s`. -/
def IsWeilSES {A B C : Type*} [Group A] [Group B] [Group C] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (φ : A →* B) (ψ : B →* C) (μA : Measure A) (μB : Measure B) (μC : Measure C) : Prop :=
  ∀ s : C → B, (∀ y, ψ (s y) = y) → ∀ f : B → ℝ, Continuous f → HasCompactSupport f →
    ∫ b, f b ∂μB = ∫ y, ∫ a, f (s y * φ a) ∂μA ∂μC

section Basic

variable {A B C : Type*} [Group A] [Group B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
  [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace C] [BorelSpace C]
  {φ : A →* B} {ψ : B →* C}
  {μA : Measure A} [μA.IsHaarMeasure] {μB : Measure B} [μB.IsHaarMeasure]
  {μC : Measure C} [μC.IsHaarMeasure]

/-- **One test function is enough**: Haar measures on a short exact sequence are compatible as soon
as Weil's formula holds for one section and one `f ∈ C_c(B)` with `∫ f ≠ 0`. -/
theorem IsWeilSES.of_integral_eq [SecondCountableTopology C]
    (H : TopologicalGroup.IsSES φ ψ) {s : C → B} (hs : ∀ y, ψ (s y) = y)
    {f : B → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (h0 : ∫ b, f b ∂μB ≠ 0)
    (h : ∫ b, f b ∂μB = ∫ y, ∫ a, f (s y * φ a) ∂μA ∂μC) : IsWeilSES φ ψ μA μB μC := by
  obtain ⟨c, hc0, hct, hc⟩ := H.exists_integral_eq_integral_smul_haar μA μB
  have : (c • (haar : Measure C)).IsHaarMeasure := IsHaarMeasure.smul _ hc0 hct
  have h1 := hc s hs f hf hfc
  have e : c • (haar : Measure C) = μC :=
    Measure.eq_haar_of_integral_eq (h1.symm.trans h) (by rw [← h]; exact h0)
  rw [← e]
  exact hc

/-- The measure on the quotient is determined by those on `A` and `B`. -/
theorem IsWeilSES.unique_right [SecondCountableTopology C] (H : TopologicalGroup.IsSES φ ψ)
    {μC' : Measure C} [μC'.IsHaarMeasure] (h : IsWeilSES φ ψ μA μB μC)
    (h' : IsWeilSES φ ψ μA μB μC') : μC = μC' := by
  have hs := Function.surjInv_eq H.isOpenQuotientMap.surjective
  obtain ⟨f, hf, hfc, h0⟩ := exists_integral_pos_of_isOpenPosMeasure μB
  obtain ⟨c, hc0, hct, hc⟩ := H.exists_integral_eq_integral_smul_haar μA μB
  have : (c • (haar : Measure C)).IsHaarMeasure := IsHaarMeasure.smul _ hc0 hct
  have h1 := hc _ hs f hf hfc
  have key : ∀ (ν : Measure C) [ν.IsHaarMeasure], IsWeilSES φ ψ μA μB ν →
      c • (haar : Measure C) = ν := fun ν _ hν => by
    have h2 := hν _ hs f hf hfc
    exact Measure.eq_haar_of_integral_eq (h1.symm.trans h2) (by rw [← h2]; exact h0.ne')
  exact (key μC h).symm.trans (key μC' h')

/-- **Compatibility from a compact open subgroup**: if `U ≤ B` is a compact open subgroup and `U`,
`U ∩ A` and the image of `U` in `C` have measure `1`, the three Haar measures are compatible. -/
theorem IsWeilSES.of_isCompact_isOpen [SecondCountableTopology C]
    (H : TopologicalGroup.IsSES φ ψ) (U : Subgroup B)
    (hUc : IsCompact (U : Set B)) (hUo : IsOpen (U : Set B)) (hA : μA (φ ⁻¹' U) = 1)
    (hB : μB U = 1) (hC : μC (ψ '' U) = 1) : IsWeilSES φ ψ μA μB μC := by
  have hs := Function.surjInv_eq H.isOpenQuotientMap.surjective
  have hUcl : IsClopen (U : Set B) := ⟨U.isClosed_of_isOpen hUo, hUo⟩
  have hUm : MeasurableSet (U : Set B) := hUo.measurableSet
  have hCm : MeasurableSet (ψ '' U) := (H.isOpenQuotientMap.isOpenMap _ hUo).measurableSet
  have hBint : ∫ b, (U : Set B).indicator (1 : B → ℝ) b ∂μB = 1 := by
    rw [integral_indicator_one hUm, measureReal_def, hB, ENNReal.toReal_one]
  refine .of_integral_eq H hs (f := (U : Set B).indicator 1)
    ((continuous_one).indicator (by simp [hUcl.frontier_eq]))
    (HasCompactSupport.of_support_subset_isCompact hUc Set.support_indicator_subset)
    (by rw [hBint]; exact one_ne_zero) ?_
  -- the fibre integral of `1_U` is the indicator of the image of `U`
  have hfib : ∀ y, ∫ a, (U : Set B).indicator (1 : B → ℝ)
      (Function.surjInv H.isOpenQuotientMap.surjective y * φ a) ∂μA =
        (ψ '' U).indicator (1 : C → ℝ) y := fun y => by
    set b := Function.surjInv H.isOpenQuotientMap.surjective y
    have hb : ψ b = y := hs y
    by_cases hy : y ∈ ψ '' (U : Set B)
    · obtain ⟨u, hu, hu'⟩ := hy
      obtain ⟨a₀, ha₀⟩ := (H.mulExact (b⁻¹ * u)).1 (by rw [map_mul, map_inv, hb, hu',
        inv_mul_cancel])
      have e : ∀ a, (U : Set B).indicator (1 : B → ℝ) (b * φ a) =
          (φ ⁻¹' (U : Set B)).indicator 1 (a₀⁻¹ * a) := fun a => by
        have : b * φ a = u * φ (a₀⁻¹ * a) := by rw [map_mul, map_inv, ha₀]; group
        have hiff : b * φ a ∈ U ↔ φ (a₀⁻¹ * a) ∈ U := by
          rw [this]; exact U.mul_mem_cancel_left hu
        classical
        simp only [Set.indicator_apply, SetLike.mem_coe, Set.mem_preimage, hiff, Pi.one_apply]
      simp_rw [e]
      rw [integral_mul_left_eq_self (fun a => (φ ⁻¹' (U : Set B)).indicator (1 : A → ℝ) a),
        integral_indicator_one (hUo.preimage H.isClosedEmbedding.continuous).measurableSet,
        measureReal_def, hA, ENNReal.toReal_one,
        Set.indicator_of_mem (show y ∈ ψ '' (U : Set B) from ⟨u, hu, hu'⟩), Pi.one_apply]
    · rw [Set.indicator_of_notMem hy]
      have h : ∀ a, b * φ a ∉ (U : Set B) := fun a ha => hy
        ⟨_, ha, by rw [map_mul, H.mulExact.apply_apply_eq_one, mul_one, hb]⟩
      simp [Set.indicator_of_notMem (h _)]
  simp_rw [hfib]
  rw [hBint, integral_indicator_one hCm, measureReal_def, hC, ENNReal.toReal_one]

omit [TopologicalSpace A] [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
  [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B] [BorelSpace A] [BorelSpace B]
  [μA.IsHaarMeasure] [μB.IsHaarMeasure] [μC.IsHaarMeasure] in
/-- Compatibility is preserved by an isomorphism of the quotient. -/
theorem IsWeilSES.map_right {C' : Type*} [Group C'] [TopologicalSpace C'] [MeasurableSpace C']
    [BorelSpace C'] (h : IsWeilSES φ ψ μA μB μC) (e : C ≃ₜ* C') {ψ' : B →* C'}
    (hψ : ∀ b, ψ' b = e (ψ b)) : IsWeilSES φ ψ' μA μB (μC.map e) := fun s hs f hf hfc => by
  have he : MeasurableEmbedding (e : C → C') := e.toHomeomorph.measurableEmbedding
  rw [he.integral_map]
  exact h (fun y => s (e y)) (fun y => e.injective ((hψ _).symm.trans (hs _))) f hf hfc

omit [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace C] [IsTopologicalGroup B]
  [IsTopologicalGroup C] [LocallyCompactSpace B] [LocallyCompactSpace C] [T2Space B] [BorelSpace A]
  [BorelSpace C] [μA.IsHaarMeasure] [μB.IsHaarMeasure] [μC.IsHaarMeasure] in
/-- Compatibility is preserved by an isomorphism of the middle group. -/
theorem IsWeilSES.map_middle {B' : Type*} [Group B'] [TopologicalSpace B'] [MeasurableSpace B']
    [BorelSpace B'] (h : IsWeilSES φ ψ μA μB μC) (e : B ≃ₜ* B') {φ' : A →* B'} {ψ' : B' →* C}
    (hφ : ∀ a, φ' a = e (φ a)) (hψ : ∀ b, ψ' (e b) = ψ b) :
    IsWeilSES φ' ψ' μA (μB.map e) μC := fun s hs f hf hfc => by
  have he : MeasurableEmbedding (e : B → B') := e.toHomeomorph.measurableEmbedding
  rw [he.integral_map]
  refine (h (fun y => e.symm (s y)) (fun y => ?_) _ (hf.comp e.continuous)
    (hfc.comp_homeomorph e.toHomeomorph)).trans ?_
  · rw [← hψ, e.apply_symm_apply, hs]
  · refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun a => ?_))
    change f (e (e.symm (s y) * φ a)) = f (s y * φ' a)
    rw [map_mul, e.apply_symm_apply, hφ]

end Basic

section Prod

variable {A₁ B₁ C₁ A₂ B₂ C₂ : Type*} [Group A₁] [Group B₁] [Group C₁] [Group A₂] [Group B₂]
  [Group C₂] [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace C₁]
  [TopologicalSpace A₂] [TopologicalSpace B₂] [TopologicalSpace C₂]
  {φ₁ : A₁ →* B₁} {ψ₁ : B₁ →* C₁} {φ₂ : A₂ →* B₂} {ψ₂ : B₂ →* C₂}

/-- The product of two short exact sequences of topological groups. -/
theorem _root_.TopologicalGroup.IsSES.prodMap (H₁ : TopologicalGroup.IsSES φ₁ ψ₁)
    (H₂ : TopologicalGroup.IsSES φ₂ ψ₂) :
    TopologicalGroup.IsSES (φ₁.prodMap φ₂) (ψ₁.prodMap ψ₂) where
  isClosedEmbedding := H₁.isClosedEmbedding.prodMap H₂.isClosedEmbedding
  isOpenQuotientMap := H₁.isOpenQuotientMap.prodMap H₂.isOpenQuotientMap
  mulExact b := by
    refine Prod.ext_iff.trans (((H₁.mulExact b.1).and (H₂.mulExact b.2)).trans ?_)
    exact ⟨fun ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩ => ⟨(a₁, a₂), Prod.ext h₁ h₂⟩,
      fun ⟨a, h⟩ => ⟨⟨a.1, congrArg Prod.fst h⟩, ⟨a.2, congrArg Prod.snd h⟩⟩⟩

variable [IsTopologicalGroup A₁] [IsTopologicalGroup B₁] [IsTopologicalGroup C₁]
  [IsTopologicalGroup A₂] [IsTopologicalGroup B₂] [IsTopologicalGroup C₂]
  [LocallyCompactSpace B₁] [LocallyCompactSpace C₁] [T2Space B₁]
  [LocallyCompactSpace B₂] [LocallyCompactSpace C₂] [T2Space B₂]
  [SecondCountableTopology A₁] [SecondCountableTopology B₁] [SecondCountableTopology C₁]
  [SecondCountableTopology A₂] [SecondCountableTopology B₂] [SecondCountableTopology C₂]
  [MeasurableSpace A₁] [BorelSpace A₁] [MeasurableSpace B₁] [BorelSpace B₁]
  [MeasurableSpace C₁] [BorelSpace C₁] [MeasurableSpace A₂] [BorelSpace A₂]
  [MeasurableSpace B₂] [BorelSpace B₂] [MeasurableSpace C₂] [BorelSpace C₂]
  {μA₁ : Measure A₁} [μA₁.IsHaarMeasure] {μB₁ : Measure B₁} [μB₁.IsHaarMeasure]
  {μC₁ : Measure C₁} [μC₁.IsHaarMeasure] {μA₂ : Measure A₂} [μA₂.IsHaarMeasure]
  {μB₂ : Measure B₂} [μB₂.IsHaarMeasure] {μC₂ : Measure C₂} [μC₂.IsHaarMeasure]

/-- **Products of compatible measures are compatible.** -/
theorem IsWeilSES.prod (H₁ : TopologicalGroup.IsSES φ₁ ψ₁) (H₂ : TopologicalGroup.IsSES φ₂ ψ₂)
    (h₁ : IsWeilSES φ₁ ψ₁ μA₁ μB₁ μC₁) (h₂ : IsWeilSES φ₂ ψ₂ μA₂ μB₂ μC₂) :
    IsWeilSES (φ₁.prodMap φ₂) (ψ₁.prodMap ψ₂) (μA₁.prod μA₂) (μB₁.prod μB₂)
      (μC₁.prod μC₂) := by
  have : LocallyCompactSpace A₁ := H₁.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace A₂ := H₂.isClosedEmbedding.locallyCompactSpace
  have hs₁ := Function.surjInv_eq H₁.isOpenQuotientMap.surjective
  have hs₂ := Function.surjInv_eq H₂.isOpenQuotientMap.surjective
  -- compare both sides on a tensor `f₁ ⊗ f₂` with positive integral
  obtain ⟨f₁, hf₁, hc₁, hp₁⟩ := exists_integral_pos_of_isOpenPosMeasure μB₁
  obtain ⟨f₂, hf₂, hc₂, hp₂⟩ := exists_integral_pos_of_isOpenPosMeasure μB₂
  have hprod : ∫ b, f₁ b.1 * f₂ b.2 ∂(μB₁.prod μB₂) = (∫ b, f₁ b ∂μB₁) * ∫ b, f₂ b ∂μB₂ :=
    integral_prod_mul f₁ f₂
  refine .of_integral_eq (H₁.prodMap H₂)
    (s := fun y => (Function.surjInv H₁.isOpenQuotientMap.surjective y.1,
      Function.surjInv H₂.isOpenQuotientMap.surjective y.2))
    (fun y => Prod.ext (hs₁ y.1) (hs₂ y.2)) (f := fun b => f₁ b.1 * f₂ b.2)
    ((hf₁.comp continuous_fst).mul (hf₂.comp continuous_snd)) (hc₁.mul_prod hc₂)
    (by rw [hprod]; exact (mul_pos hp₁ hp₂).ne') ?_
  rw [hprod, h₁ _ hs₁ f₁ hf₁ hc₁, h₂ _ hs₂ f₂ hf₂ hc₂, ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact (integral_prod_mul (μ := μA₁) (ν := μA₂)
    (fun a => f₁ (Function.surjInv H₁.isOpenQuotientMap.surjective y.1 * φ₁ a))
    (fun a => f₂ (Function.surjInv H₂.isOpenQuotientMap.surjective y.2 * φ₂ a))).symm

end Prod

section Stages

variable {K E D A G Q : Type*} [Group K] [Group E] [Group D] [Group A] [Group G] [Group Q]
  [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace G]
  [IsTopologicalGroup K] [IsTopologicalGroup D] [IsTopologicalGroup G]
  [LocallyCompactSpace D] [T2Space D]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace A]
  [MeasurableSpace G] [MeasurableSpace Q]
  {μK : Measure K} [μK.IsHaarMeasure] {μE : Measure E} {μD : Measure D} {μA : Measure A}
  {μG : Measure G} {μQ : Measure Q}

/-- **Weil's formula in stages** (Bourbaki, *Intégration*, VII §2 no. 7).  Let `K → E → D` be
closed normal subgroups, `G = D/K`, `Q = D/E`, `A = E/K`.  If the measures are compatible for
`1 → K → D → G → 1`, `1 → E → D → Q → 1` and `1 → K → E → A → 1`, they are compatible for
`1 → A → G → Q → 1`. -/
theorem IsWeilSES.stages {ιK : K →* D} {π : D →* G} {κ : K →* E} {ρ : E →* A} {ιE : E →* D}
    {ιA : A →* G} {p : G →* Q} (H : TopologicalGroup.IsSES ιK π) (hιE : IsClosedEmbedding ιE)
    (hρ : Function.Surjective ρ) (hK : ∀ k, ιE (κ k) = ιK k) (hA : ∀ e, ιA (ρ e) = π (ιE e))
    (hG : IsWeilSES ιK π μK μD μG) (hQ : IsWeilSES ιE (p.comp π) μE μD μQ)
    (hE : IsWeilSES κ ρ μK μE μA) : IsWeilSES ιA p μA μG μQ := by
  intro s hs f hf hfc
  obtain ⟨Φ, hΦ, hΦc, hΦf⟩ := exists_pushforward_eq_of_isSES H μK hf hfc
  have ht := Function.surjInv_eq H.isOpenQuotientMap.surjective
  set t := Function.surjInv H.isOpenQuotientMap.surjective
  calc ∫ g, f g ∂μG = ∫ g, ∫ k, Φ (t g * ιK k) ∂μK ∂μG := by simp_rw [hΦf, ht]
    _ = ∫ x, Φ x ∂μD := (hG t ht Φ hΦ hΦc).symm
    _ = ∫ y, ∫ e, Φ (t (s y) * ιE e) ∂μE ∂μQ :=
        hQ (fun y => t (s y)) (fun y => (congrArg p (ht _)).trans (hs y)) Φ hΦ hΦc
    _ = ∫ y, ∫ a, f (s y * ιA a) ∂μA ∂μQ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        have hemb : IsClosedEmbedding fun e : E => t (s y) * ιE e :=
          (Homeomorph.mulLeft _).isClosedEmbedding.comp hιE
        have hσ := Function.surjInv_eq hρ
        refine (hE _ hσ _ (hΦ.comp hemb.continuous) (hΦc.comp_isClosedEmbedding hemb)).trans ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
        simp only [Function.comp_apply, map_mul, hK, ← mul_assoc]
        rw [hΦf, map_mul, ht, ← hA, hσ]

end Stages

end GSpinGGP
