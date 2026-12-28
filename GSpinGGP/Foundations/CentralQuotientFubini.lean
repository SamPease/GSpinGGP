/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralQuotientIntegrable
import GSpinGGP.Foundations.SemidirectHaar
import TauCeti.MeasureTheory.Group.OrbitCutoff.CosetMeasure

/-!
# Iterated integrals modulo a central subgroup

If integrals over `G` are iterated integrals over a group `A` and a measure space `N`, and a closed
central subgroup `S` of `G` corresponds to a closed central subgroup `Z` of `A`, then integrals over
`G ⧸ S` are iterated integrals over `A ⧸ Z` and `N` (`exists_lintegral_central_quotient_fubini`).

The result is for general locally compact groups.
-/

noncomputable section

open MeasureTheory Measure Topology
open scoped ENNReal

namespace GSpinGGP

variable {G A N : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace N]

/-- **Iterated integrals modulo a central subgroup.** Let `S ≤ G` and `Z ≤ A` be closed central
subgroups of unimodular groups, identified by a continuous homomorphism `p : G → A`, and suppose
`∫_G f = c ∫_A ∫_N f(j(a, n)) dn da`, where `p(j(a, n)) = a` and `j(p(s)a, n) = s j(a, n)` for
`s ∈ S`. Then `∫_{G/S} f = c' ∫_{A/Z} ∫_N f(j(a, n)) dn da` for `S`-invariant measurable `f ≥ 0`.

Proof: test the hypothesis on `f · (β ∘ p)`, with `β` a weight on `A` of integral `1` on every
coset of `Z` (Tau Ceti's orbit cutoff). -/
theorem exists_lintegral_central_quotient_fubini
    [(haar : Measure G).IsMulRightInvariant] [(haar : Measure A).IsMulRightInvariant]
    (S : Subgroup G) [S.Normal] (hS : IsClosed (S : Set G)) (hSc : S ≤ Subgroup.center G)
    [MeasurableSpace (G ⧸ S)] [BorelSpace (G ⧸ S)]
    (Z : Subgroup A) [Z.Normal] (hZ : IsClosed (Z : Set A)) (hZc : Z ≤ Subgroup.center A)
    [MeasurableSpace (A ⧸ Z)] [BorelSpace (A ⧸ Z)]
    {p : G →* A} (hp : Continuous p) (e : S ≃ₜ* Z) (he : ∀ s : S, (e s : A) = p s)
    {ν : Measure N} [SFinite ν] {j : A × N → G} (hj : Measurable j) (hpj : ∀ x, p (j x) = x.1)
    (hjS : ∀ (s : S) (a : A) (n : N), j (p s * a, n) = s * j (a, n))
    (hG : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂(haar : Measure G) = c * ∫⁻ a, ∫⁻ n, f (j (a, n)) ∂ν ∂(haar : Measure A)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      (∀ s ∈ S, ∀ g, f (s * g) = f g) →
      ∫⁻ q : G ⧸ S, f (Quotient.out q) ∂haar =
        c * ∫⁻ q : A ⧸ Z, ∫⁻ n, f (j (Quotient.out q, n)) ∂ν ∂haar := by
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨c₀, h₀, h₀', hc₀⟩ := hG
  obtain ⟨c₁, h₁, h₁', hc₁⟩ := exists_lintegral_eq_lintegral_central_quotient S hS hSc
  obtain ⟨c₂, h₂, h₂', hc₂⟩ := exists_lintegral_eq_lintegral_central_quotient Z hZ hZc
  -- the weight `β` on `A`, and its integral `c₃⁻¹` over `S`
  have : ProperSMul Z A :=
    properSMul_of_isClosedEmbedding Z.subtype hZ.isClosedEmbedding_subtypeVal fun _ _ ↦ rfl
  have := isMulRightInvariant_of_le_center hZc (haar : Measure Z)
  have hβ : IsOrbitCutoff (haar : Measure Z) ((haar : Measure Z).orbitCutoff : A → ℝ≥0∞) :=
    isOrbitCutoff_orbitCutoff _
  set β : A → ℝ≥0∞ := (haar : Measure Z).orbitCutoff
  have hβ1 : ∀ a : A, ∫⁻ z : Z, β (z * a) ∂haar = 1 := hβ.lintegral_smul
  have := e.isHaarMeasure_map (haar : Measure S)
  obtain ⟨c₃, h₃, h₃', hc₃⟩ := exists_lintegral_haar_eq ((haar : Measure S).map e)
  have hβS : ∀ a : A, ∫⁻ s : S, β (p s * a) ∂haar = c₃⁻¹ := fun a => by
    have h := hc₃ fun z : Z => β (z * a)
    have hm : Measurable fun z : Z => β (z * a) :=
      hβ.measurable.comp (measurable_subtypeVal.mul_const a)
    rw [hβ1, lintegral_map hm (show Measurable e from e.continuous.measurable)] at h
    simp only [he] at h
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← h])
  refine ⟨c₁⁻¹ * c₃ * (c₀ * c₂), by simp [*], by finiteness, fun f hf hfS => ?_⟩
  -- the two computations of `∫_G f · (β ∘ p)`
  have hF : Measurable fun g => f g * β (p g) := hf.mul (hβ.measurable.comp hp.measurable)
  have hΦ : Measurable fun a => ∫⁻ n, f (j (a, n)) ∂ν := (hf.comp hj).lintegral_prod_right'
  have hl : ∫⁻ g, f g * β (p g) ∂haar =
      c₁ * ((∫⁻ q : G ⧸ S, f (Quotient.out q) ∂haar) * c₃⁻¹) := by
    rw [hc₁ _ hF, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h₃)]
    refine congrArg _ (lintegral_congr fun q => ?_)
    simp_rw [hfS _ (Subtype.prop _), map_mul]
    have hm : Measurable fun s : S => β (p s * p (Quotient.out q)) :=
      hβ.measurable.comp ((hp.measurable.comp measurable_subtypeVal).mul_const _)
    rw [lintegral_const_mul _ hm, hβS]
  have hr : ∫⁻ g, f g * β (p g) ∂haar =
      c₀ * (c₂ * ∫⁻ q : A ⧸ Z, ∫⁻ n, f (j (Quotient.out q, n)) ∂ν ∂haar) := by
    rw [hc₀ _ hF]
    simp_rw [hpj]
    have h : ∀ a, ∫⁻ n, f (j (a, n)) * β a ∂ν = (∫⁻ n, f (j (a, n)) ∂ν) * β a := fun a =>
      lintegral_mul_const _ (hf.comp (hj.comp measurable_prodMk_left))
    simp_rw [h]
    refine congrArg _ ((hc₂ _ (hΦ.mul hβ.measurable)).trans
      (congrArg _ (lintegral_congr fun q => ?_)))
    have hinv : ∀ z : Z, ∫⁻ n, f (j ((z : A) * Quotient.out q, n)) ∂ν =
        ∫⁻ n, f (j (Quotient.out q, n)) ∂ν := fun z => lintegral_congr fun n => by
      rw [← e.apply_symm_apply z, he, hjS, hfS _ (Subtype.prop _)]
    have hm : Measurable fun z : Z => β (z * Quotient.out q) :=
      hβ.measurable.comp (measurable_subtypeVal.mul_const _)
    simp only [Pi.mul_apply, hinv]
    rw [lintegral_const_mul _ hm, hβ1, mul_one]
  have h := hl.symm.trans hr
  set I := ∫⁻ q : G ⧸ S, f (Quotient.out q) ∂haar
  calc I = c₁⁻¹ * c₃ * (c₁ * (I * c₃⁻¹)) := by
        rw [show c₁⁻¹ * c₃ * (c₁ * (I * c₃⁻¹)) = c₁⁻¹ * c₁ * (c₃⁻¹ * c₃) * I by ring,
          ENNReal.inv_mul_cancel h₁ h₁', ENNReal.inv_mul_cancel h₃ h₃', one_mul, one_mul]
    _ = _ := by rw [h]; ring

end GSpinGGP
