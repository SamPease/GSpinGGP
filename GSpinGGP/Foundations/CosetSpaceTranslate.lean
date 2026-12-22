/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilQuotient

/-!
# Right translation on a coset space

Right translation `ι(S)γ' ↦ ι(S)γ'γ` is a homeomorphism of the coset space `ι(S)\Γ`
(`CosetSpace.mulRight`). If `ν` on `Γ` and `μ` on `S` are right invariant, the push-forward of a
Weil measure under it is again a Weil measure (`IsWeilMeasure.map_mulRight`). With the uniqueness
of the Weil measure this gives its right invariance (Bourbaki, *Intégration* VII §2 no. 6,
Thm 3), `IsWeilMeasure.isInvariantQuotient` in `TraceFormula/Basic.lean`.

Transport along isomorphisms: `integrable_map_mapHomeomorph_iff` (integrability of a left
invariant function against a measure pushed forward along `CosetSpace.mapHomeomorph`) and
`integrable_of_isWeilMeasure` (integrability does not depend on the choice of Weil measure).
-/

open MeasureTheory Set Topology

noncomputable section

namespace GSpinGGP

namespace CosetSpace

variable {S Γ : Type*} [Group S] [Group Γ] (ι : S →* Γ)

/-- Right translation by `γ` on `ι(S)\Γ` (as a map). -/
def mulRightFun (γ : Γ) : CosetSpace ι → CosetSpace ι :=
  Quotient.map' (· * γ) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    have e : b * γ * (a * γ)⁻¹ = b * a⁻¹ := by group
    rwa [e]

@[simp] theorem mulRightFun_mk (γ x : Γ) : mulRightFun ι γ (mk ι x) = mk ι (x * γ) := rfl

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- Right translation by `γ` on `ι(S)\Γ`, as a homeomorphism. -/
def mulRight (γ : Γ) : CosetSpace ι ≃ₜ CosetSpace ι where
  toFun := mulRightFun ι γ
  invFun := mulRightFun ι γ⁻¹
  left_inv q := by induction q using CosetSpace.ind with | h x => simp
  right_inv q := by induction q using CosetSpace.ind with | h x => simp
  continuous_toFun := continuous_of_comp_mk ι
    (by
      have : mulRightFun ι γ ∘ mk ι = mk ι ∘ (· * γ) := rfl
      rw [this]; exact (continuous_mk ι).comp (by fun_prop : Continuous fun x : Γ => x * γ))
  continuous_invFun := continuous_of_comp_mk ι
    (by
      have : mulRightFun ι γ⁻¹ ∘ mk ι = mk ι ∘ (· * γ⁻¹) := rfl
      rw [this]; exact (continuous_mk ι).comp (by fun_prop : Continuous fun x : Γ => x * γ⁻¹))

@[simp] theorem mulRight_mk (γ x : Γ) : mulRight ι γ (mk ι x) = mk ι (x * γ) := rfl

@[simp] theorem mulRight_symm (γ : Γ) : (mulRight ι γ).symm = mulRight ι γ⁻¹ :=
  Homeomorph.ext fun _ => rfl

end CosetSpace

section Weil

variable {S Γ : Type*} [Group S] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableSpace S] [MeasurableMul S]
  {ι : S →* Γ} {ν : Measure Γ} {μ : Measure S} {m : Measure (CosetSpace ι)}

/-- **The push-forward of a Weil measure under right translation is a Weil measure**, when `ν`
and `μ` are right invariant: `∫_{ι(S)\Γ} ∫_S φ(ι(s) out(qγ)) = ∫_Γ φ(gγ) dν = ∫_Γ φ dν`. -/
theorem IsWeilMeasure.map_mulRight [ν.IsMulRightInvariant] [μ.IsMulRightInvariant]
    (h : IsWeilMeasure ι ν μ m) (γ : Γ) :
    IsWeilMeasure ι ν μ (m.map (CosetSpace.mulRight ι γ)) := by
  intro φ hφ hφc
  have hmap : m.map (CosetSpace.mulRight ι γ) = m.map (CosetSpace.mulRight ι γ).toMeasurableEquiv :=
    rfl
  rw [hmap, integral_map_equiv]
  have hfib : ∀ q : CosetSpace ι,
      ∫ s, φ (ι s * CosetSpace.out ι ((CosetSpace.mulRight ι γ).toMeasurableEquiv q)) ∂μ =
        ∫ s, (fun x => φ (x * γ)) (ι s * CosetSpace.out ι q) ∂μ := by
    intro q
    have e : (CosetSpace.mulRight ι γ).toMeasurableEquiv q =
        CosetSpace.mk ι (CosetSpace.out ι q * γ) := by
      conv_lhs => rw [← CosetSpace.mk_out ι q]
      rfl
    rw [e, integral_fibre_out_mk ι μ φ]
    simp only [mul_assoc]
  simp_rw [hfib]
  rw [← h (fun x => φ (x * γ)) (hφ.comp (by fun_prop : Continuous fun x : Γ => x * γ))
    (hφc.comp_homeomorph (Homeomorph.mulRight γ))]
  exact (integral_mul_right_eq_self φ γ).symm

end Weil

section NonZero

variable {S Γ : Type*} [Group S] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [MeasurableSpace S] {ι : S →* Γ} {ν : Measure Γ} [ν.IsOpenPosMeasure] {μ : Measure S}
  {m : Measure (CosetSpace ι)}

/-- A continuous compactly supported `φ ≥ 0` with `∫ φ dν > 0`, for `ν` positive on open sets. -/
theorem exists_integral_pos_of_isOpenPosMeasure (ν : Measure Γ) [ν.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] :
    ∃ φ : Γ → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ 0 < ∫ g, φ g ∂ν := by
  obtain ⟨φ, hφ1, -, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : Γ))) isClosed_empty (Set.disjoint_empty _)
  exact ⟨φ, φ.continuous, hφc, φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφc
    (fun g => (hφ01 g).1) (x := 1) (by rw [hφ1 rfl]; exact one_ne_zero)⟩

/-- **A Weil measure for `ν` positive on open sets is nonzero.** -/
theorem IsWeilMeasure.ne_zero [IsFiniteMeasureOnCompacts ν] (h : IsWeilMeasure ι ν μ m) :
    m ≠ 0 := by
  rintro rfl
  obtain ⟨φ, hφ, hφc, hp⟩ := exists_integral_pos_of_isOpenPosMeasure ν
  rw [h φ hφ hφc, integral_zero_measure] at hp
  exact lt_irrefl _ hp

/-- **There is no Weil measure for the zero measure on `S`** (when `ν` is positive on open sets). -/
theorem not_isWeilMeasure_zero [IsFiniteMeasureOnCompacts ν] : ¬ IsWeilMeasure ι ν 0 m := by
  intro h
  obtain ⟨φ, hφ, hφc, hp⟩ := exists_integral_pos_of_isOpenPosMeasure ν
  rw [h φ hφ hφc] at hp
  simp at hp

end NonZero

section Transport

/-- Integrability of a left `ι'(S')`-invariant function on `CosetSpace ι'` against a pushed-forward
measure along `CosetSpace.mapHomeomorph` reduces to integrability on `CosetSpace ι`. -/
theorem integrable_map_mapHomeomorph_iff {S Γ S' Γ' : Type*} [Group S] [Group Γ] [Group S']
    [Group Γ'] [TopologicalSpace Γ] [TopologicalSpace Γ']
    {ι : S →* Γ} {ι' : S' →* Γ'} (eS : S ≃* S') (eΓ : Γ ≃ₜ* Γ')
    (h : ∀ s, ι' (eS s) = eΓ (ι s)) (m : Measure (CosetSpace ι))
    {E : Type*} [NormedAddCommGroup E] (K : Γ' → E)
    (hK : ∀ s' x, K (ι' s' * x) = K x) :
    Integrable (fun q => K (CosetSpace.out ι' q))
        (m.map (CosetSpace.mapHomeomorph ι ι' eS eΓ h)) ↔
      Integrable (fun q => K (eΓ (CosetSpace.out ι q))) m := by
  let ē := CosetSpace.mapHomeomorph ι ι' eS eΓ h
  have hme : MeasurableEmbedding (ē : CosetSpace ι → CosetSpace ι') := ē.measurableEmbedding
  rw [hme.integrable_map_iff]
  have hcomp : ((fun q => K (CosetSpace.out ι' q)) ∘ ē) =
      fun q => K (eΓ (CosetSpace.out ι q)) := by
    funext q
    obtain ⟨s, hs⟩ := CosetSpace.exists_out_mapHomeomorph eS eΓ h q
    simp only [Function.comp_apply]
    change K (CosetSpace.out ι' (CosetSpace.mapHomeomorph ι ι' eS eΓ h q)) = _
    rw [hs, map_mul, ← h s, hK]
  rw [hcomp]

/-- Any two Weil measures for Haar measures on unimodular groups differ by a positive scalar, so
integrability against one is equivalent to integrability against the other. -/
theorem integrable_of_isWeilMeasure {S Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {ι : S →* Γ} (hι : Continuous ι) (hemb : IsClosedEmbedding ι)
    {ν₁ ν₂ : Measure Γ} [ν₁.IsHaarMeasure] [ν₁.IsMulRightInvariant]
    [ν₂.IsHaarMeasure] [ν₂.IsMulRightInvariant]
    {μ₁ μ₂ : Measure S} [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant]
    [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    {m₁ m₂ : Measure (CosetSpace ι)} (h₁ : IsWeilMeasure ι ν₁ μ₁ m₁)
    (h₂ : IsWeilMeasure ι ν₂ μ₂ m₂) {E : Type*} [NormedAddCommGroup E]
    {f : CosetSpace ι → E} (hf : Integrable f m₁) : Integrable f m₂ := by
  set cΓ : NNReal := Measure.haarScalarFactor ν₂ ν₁
  set cS : NNReal := Measure.haarScalarFactor μ₂ μ₁
  have hcS0 : cS ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μ₂ μ₁).ne'
  have hν : ν₂ = (cΓ : ENNReal) • ν₁ := Measure.isMulLeftInvariant_eq_smul ν₂ ν₁
  have hμ : μ₂ = (cS : ENNReal) • μ₁ := Measure.isMulLeftInvariant_eq_smul μ₂ μ₁
  have h1' : IsWeilMeasure ι ((cΓ : ENNReal) • ν₁) ((cS : ENNReal) • μ₁)
      ((cS : ENNReal)⁻¹ • ((cΓ : ENNReal) • m₁)) :=
    (h₁.smul_left (cΓ : ENNReal)).smul_right (by exact_mod_cast hcS0) ENNReal.coe_ne_top
  rw [← hν, ← hμ] at h1'
  have hm : m₂ = (cS : ENNReal)⁻¹ • ((cΓ : ENNReal) • m₁) :=
    h₂.unique hι hemb h1'
  rw [hm]
  exact (hf.smul_measure ENNReal.coe_ne_top).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hcS0))

end Transport

end GSpinGGP
