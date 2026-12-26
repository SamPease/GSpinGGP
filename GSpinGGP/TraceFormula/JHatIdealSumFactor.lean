/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SliceIntegral
import GSpinGGP.TraceFormula.JHatCentralRestrict
import GSpinGGP.TraceFormula.JHatIdealSum
import GSpinGGP.TraceFormula.ZeroOrbitAux

/-!
# `ĵ` on a summand of a sum of two commuting ideals

Let `𝔥 = 𝔪₁ ⊕ 𝔪₂` be a sum of two commuting ideals (`IsIdealSum`), `b` an invariant form,
nondegenerate on `𝔥`, with `𝔪₁ ⊥ 𝔪₂`, and `O₂` a nilpotent orbit of `𝔪₂`. If the distribution
`f ↦ μ_{0+O₂}(f̂)` on `𝔥` is represented by a function `j` (`IsJHat`), then
`f₂ ↦ μ_{O₂}(f̂₂)` on `𝔪₂` is represented by the average

  `j₂(Y₂) = vol(K₁)⁻¹ ∫_{K₁} j(Y₁ + Y₂) dY₁`

over a compact open set `K₁` of regular semisimple elements of `𝔪₁`
(`IsIdealSum.exists_isJHat_right`). Indeed `μ_{0+O₂}((f₁ ⊗ f₂)^) = μ_0(f̂₁) μ_{O₂}(f̂₂)` with
`μ_0 = δ_0` and `f̂₁(0) = ∫ f₁ = 1` for `f₁ = vol(K₁)⁻¹ 1_{K₁}`, and Fubini turns
`∫ (f₁ ⊗ f₂) j` into `∫ f₂ j₂`. The set `K₁` consists of regular elements so that `j(Y₁ + Y₂)` is
continuous near `K₁ × {Y₂}` for `Y₂` regular, which gives the continuity of `j₂` on the regular
set. (Beuzart-Plessis, Astérisque 418, §1.8; Thesis §4.1.1.)

As a consequence the product formula `ĵ(O₁ + O₂, Y₁ + Y₂) = ĵ(O₁, Y₁) ĵ(O₂, Y₂)`
(`IsIdealSum.jHat_sumEquiv`) needs representatives on `𝔥` only
(`IsIdealSum.jHat_sumEquiv_of_forall`).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

open HypVAux

variable {A : Type*} [Ring A]

namespace IsIdealSum

section General

variable {F : Type*} [NontriviallyNormedField F] [Algebra F A] {G : Subgroup Aˣ}
  {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A} (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂)
include h

/-- **A sum of regular semisimple elements of the summands is regular semisimple** in `𝔥` (the
direction of `isRegularSS_add_iff` that needs no hypothesis on semisimplicity of the summands:
commuting semisimple elements have a semisimple sum, `F` being perfect). -/
theorem isRegularSS_add [PerfectField F] [FiniteDimensional F A] {Y₁ Y₂ : A} (hY₁ : Y₁ ∈ 𝔪₁)
    (hY₂ : Y₂ ∈ 𝔪₂) (r₁ : IsRegularSS 𝔪₁ Y₁) (r₂ : IsRegularSS 𝔪₂ Y₂) :
    IsRegularSS 𝔥 (Y₁ + Y₂) := by
  unfold IsRegularSS at *
  rw [h.isLieAbelian_lieCentralizer_add_iff hY₁ hY₂]
  exact ⟨isSS_add_of_commute (h.commute₁₂ hY₁ hY₂) r₁.1 r₂.1, r₁.2, r₂.2⟩

/-- `O₂ + O₁` for the swapped sum `𝔥 = 𝔪₂ ⊕ 𝔪₁` is `O₁ + O₂`. -/
theorem symm_nilOrbitEquiv (O₁ : NilOrbit G 𝔪₁) (O₂ : NilOrbit G 𝔪₂) :
    h.symm.nilOrbitEquiv (O₂, O₁) = h.nilOrbitEquiv (O₁, O₂) := by
  induction O₁ using Quotient.inductionOn with | h a => ?_
  induction O₂ using Quotient.inductionOn with | h c => ?_
  rw [nilOrbitEquiv_mk, nilOrbitEquiv_mk]
  exact congrArg (Quotient.mk _) (Subtype.ext (add_comm _ _))

end General

/-! The rest of the file uses `zeroOrbit`, which is stated for `F : Type`. -/

section Fourier

variable {F : Type} [NontriviallyNormedField F] [Algebra F A] {G : Subgroup Aˣ}
  {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A} (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂)
include h

variable [PAdicField F] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]
  {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F}

/-- **Orbit measures on the second summand from the sum**: an orbit measure of `0 + O₂` on `𝔥`
restricts to an orbit measure of `O₂` on `𝔪₂` (`isOrbitMeasure_comap_of_commute_in`, `𝔪₁`
commuting with `𝔪₂`), the two orbits being the same set. -/
theorem exists_isOrbitMeasure_right {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (zeroOrbit G 𝔪₁, O₂)) μ) :
    ∃ μ₂, IsOrbitMeasure G 𝔪₂ b ψ O₂ μ₂ := by
  obtain ⟨μ, hμ⟩ := hμ
  have hOO : (Subtype.val '' nilOrbitSet (h.nilOrbitEquiv (zeroOrbit G 𝔪₁, O₂)) : Set A) =
      Subtype.val '' nilOrbitSet O₂ := by
    rw [h.image_val_nilOrbitSet_nilOrbitEquiv, nilOrbitSet_zeroOrbit]
    ext x; simp
  exact ⟨_, isOrbitMeasure_comap_of_commute_in ψ h.sum
    (fun _ hZ _ ha => h.commute₁₂ hZ ha) h.le₂ hOO hμ⟩

/-- **Orbit measures on the first summand from the sum** (`exists_isOrbitMeasure_right` for the
swapped sum). -/
theorem exists_isOrbitMeasure_left {O₁ : NilOrbit G 𝔪₁}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, zeroOrbit G 𝔪₂)) μ) :
    ∃ μ₁, IsOrbitMeasure G 𝔪₁ b ψ O₁ μ₁ := by
  rw [← h.symm_nilOrbitEquiv] at hμ
  exact h.symm.exists_isOrbitMeasure_right hμ

/-- **`ĵ` on the second summand from `ĵ` on the sum**: if `f ↦ μ_{0+O₂}(f̂)` on `𝔥` is
represented by a function (`hj`) and the regular semisimple set of `𝔥` is open (`hopen`), then
`f₂ ↦ μ_{O₂}(f̂₂)` on `𝔪₂` is represented by a function. It is
`Y₂ ↦ vol(K₁)⁻¹ ∫_{K₁} j(Y₁ + Y₂) dY₁` for a compact open `K₁` inside a nonempty open set `V₁` of
regular semisimple elements of `𝔪₁`: the defining identity is
`integral_fourierLie_orbitMeasure_tensor` with `μ_0 = δ_0` (`orbitMeasure_zeroOrbit`) and Fubini
(`LocallyIntegrable.integral_mul_setIntegral_prod_right`); local integrability is
`LocallyIntegrable.setIntegral_prod_right`; continuity on the regular set of `𝔪₂` is
`continuousAt_setIntegral_prod_right`, since `j(Y₁ + Y₂)` is continuous near `K₁ × {Y₂}` for `Y₂`
regular (`isRegularSS_add`). The set `V₁` is needed for that continuity only. -/
theorem exists_isJHat_right
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)})
    {V₁ : Set ↥𝔪₁} (hV₁ : IsOpen V₁) (hV₁ne : V₁.Nonempty)
    (hV₁reg : V₁ ⊆ {Y | IsRegularSS 𝔪₁ (Y : A)}) {O₂ : NilOrbit G 𝔪₂}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (zeroOrbit G 𝔪₁, O₂)) μ)
    (hj : ∃ j, IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (zeroOrbit G 𝔪₁, O₂)) j) :
    ∃ j₂, IsJHat G 𝔪₂ b ψ O₂ j₂ := by
  have hμ₂ := h.exists_isOrbitMeasure_right hμ
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₁
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪₂
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₁
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪₂
  have hnd₁ := h.restrictForm_nondegenerate_left horth hnd
  have hnd₂ := h.restrictForm_nondegenerate_right horth hnd
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₁ hnd₁ ψ).1
  haveI := (isSelfDual_selfDualHaar_of_nondegenerate 𝔪₂ hnd₂ ψ).1
  have hsd : selfDualHaar 𝔥 b ψ =
      ((selfDualHaar 𝔪₁ b ψ).prod (selfDualHaar 𝔪₂ b ψ)).map h.sumHomeomorph :=
    selfDualHaar_eq_map_prod h.sum h.disj h.coe_sumEquiv_apply horth hnd₁ hnd₂ ψ
  obtain ⟨j, hj⟩ := hj
  obtain ⟨Y₁, hY₁⟩ := hV₁ne
  obtain ⟨K, hKc, hKk, hY₁K, hKV⟩ := exists_isClopen_isCompact_subset hV₁ hY₁
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  set sd₁ := selfDualHaar 𝔪₁ b ψ
  set sd₂ := selfDualHaar 𝔪₂ b ψ
  have hK0 : sd₁.real K ≠ 0 :=
    (ENNReal.toReal_ne_zero).mpr ⟨hKc.isOpen.measure_ne_zero sd₁ ⟨Y₁, hY₁K⟩,
      hKk.measure_lt_top.ne⟩
  set c : ℂ := ((sd₁.real K : ℝ) : ℂ)⁻¹
  set Φ : ↥𝔪₁ × ↥𝔪₂ → ℂ := fun p => j (h.sumEquiv p)
  have hΦ : LocallyIntegrable Φ (sd₁.prod sd₂) := by
    have := hj.2.1
    rw [hsd, locallyIntegrable_map_homeomorph] at this
    exact this
  refine ⟨fun Y => c * ∫ x in K, Φ (x, Y) ∂sd₁, ?_, ?_, fun f₂ hf₂ => ?_⟩
  · -- continuity on the regular set
    intro y₀ hy₀
    have hR : IsOpen (h.sumHomeomorph ⁻¹' {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)}) :=
      hopen.preimage h.sumHomeomorph.continuous
    have hΦc : ContinuousOn Φ (h.sumHomeomorph ⁻¹' {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)}) :=
      hj.1.comp h.sumHomeomorph.continuous.continuousOn fun _ hp => hp
    refine (continuousAt_const.mul (continuousAt_setIntegral_prod_right hR hΦc hKk hKm
      fun x hx => ?_)).continuousWithinAt
    change IsRegularSS 𝔥 ((h.sumEquiv (x, y₀) : ↥𝔥) : A)
    rw [h.coe_sumEquiv_apply]
    exact h.isRegularSS_add x.property y₀.property (hV₁reg (hKV hx)) hy₀
  · -- local integrability
    exact (hΦ.setIntegral_prod_right hKk).smul c
  · -- the defining identity
    have hcK : c * (sd₁.real K : ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hK0)
    set f₁ : ↥𝔪₁ → ℂ := K.indicator fun _ => c
    have hf₁ : IsTestFn f₁ := by
      refine ⟨?_, HasCompactSupport.intro hKk fun x hx => Set.indicator_of_notMem hx _⟩
      exact (LocallyConstant.indicator (LocallyConstant.const _ c) hKc).isLocallyConstant
    have hμ₀ : ∫ X, fourierLie 𝔪₁ b ψ f₁ X ∂(orbitMeasure G 𝔪₁ b ψ (zeroOrbit G 𝔪₁)) = 1 := by
      haveI := measurableSingletonClass_lie 𝔪₁
      rw [orbitMeasure_zeroOrbit, integral_dirac]
      simp only [fourierLie, fourierWRT, map_zero, NontrivialAddChar.map_zero, mul_one]
      rw [integral_indicator_const _ hKm]
      simpa [mul_comm] using hcK
    set F : ↥𝔥 → ℂ := fun Z => f₁ (h.sumEquiv.symm Z).1 * f₂ (h.sumEquiv.symm Z).2
    have hT := h.integral_fourierLie_orbitMeasure_tensor horth hinv hnd hsurj hμ
      ⟨_, isOrbitMeasure_zeroOrbit G 𝔪₁ b ψ⟩ hμ₂ (f := F) (f₁ := f₁) (f₂ := f₂)
      fun p => by simp [F]
    have hJ := hj.2.2 F (h.isTestFn_tensor hf₁ hf₂)
    have hg : Continuous fun y => c * f₂ y := continuous_const.mul hf₂.1.continuous
    have hgc : HasCompactSupport fun y => c * f₂ y := hf₂.2.mul_left
    have e2 := hΦ.integral_mul_setIntegral_prod_right hKk hKm hg hgc
    rw [hμ₀, one_mul] at hT
    rw [← hT, hJ, hsd, ← h.sumHomeomorph.toMeasurableEquiv_coe, integral_map_equiv]
    simp only [mul_left_comm (f₂ _) c, ← mul_assoc]
    rw [e2]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [F, Φ, Homeomorph.toMeasurableEquiv_coe, coe_sumHomeomorph,
      LinearEquiv.symm_apply_apply]
    by_cases hp : p.1 ∈ K <;> simp [f₁, hp]

/-- **`ĵ` on the first summand from `ĵ` on the sum**: `exists_isJHat_right` for the swapped sum
`𝔥 = 𝔪₂ ⊕ 𝔪₁`, averaging over regular semisimple elements of `𝔪₂`. -/
theorem exists_isJHat_left
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)})
    {V₂ : Set ↥𝔪₂} (hV₂ : IsOpen V₂) (hV₂ne : V₂.Nonempty)
    (hV₂reg : V₂ ⊆ {Y | IsRegularSS 𝔪₂ (Y : A)}) {O₁ : NilOrbit G 𝔪₁}
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ (h.nilOrbitEquiv (O₁, zeroOrbit G 𝔪₂)) μ)
    (hj : ∃ j, IsJHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, zeroOrbit G 𝔪₂)) j) :
    ∃ j₁, IsJHat G 𝔪₁ b ψ O₁ j₁ := by
  rw [← h.symm_nilOrbitEquiv] at hμ hj
  exact h.symm.exists_isJHat_right (fun a ha c hc => (horth c hc a ha).symm) hinv hnd hsurj
    hopen hV₂ hV₂ne hV₂reg hμ hj

/-- **The product formula `ĵ(O₁ + O₂, Y₁ + Y₂) = ĵ(O₁, Y₁) ĵ(O₂, Y₂)` from `ĵ` on `𝔥` alone**:
`jHat_sumEquiv`, with the representatives on the summands supplied by `exists_isJHat_left` and
`exists_isJHat_right` from those of `O₁ + 0` and `0 + O₂` on `𝔥` (`hJ`), and the orbit measures
on the summands by `exists_isOrbitMeasure_left` and `exists_isOrbitMeasure_right`. The open sets
of regular elements they need are slices of the regular set of `𝔥` through `Y₁ + Y₂`. -/
theorem jHat_sumEquiv_of_forall
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hnd : (restrictForm 𝔥 b).Nondegenerate)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c)
    (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)})
    (hJ : ∀ O : NilOrbit G 𝔥, (∃ μ, IsOrbitMeasure G 𝔥 b ψ O μ) ∧ ∃ j, IsJHat G 𝔥 b ψ O j)
    {O₁ : NilOrbit G 𝔪₁} {O₂ : NilOrbit G 𝔪₂}
    (p : ↥𝔪₁ × ↥𝔪₂) (hp : IsRegularSS 𝔥 (h.sumEquiv p : A)) :
    jHat G 𝔥 b ψ (h.nilOrbitEquiv (O₁, O₂)) ((p.1 : A) + p.2) =
      jHat G 𝔪₁ b ψ O₁ (p.1 : A) * jHat G 𝔪₂ b ψ O₂ (p.2 : A) := by
  have hreg := fun q => (h.isRegularSS_sumEquiv_iff hss q).mp
  have hμ₁ := h.exists_isOrbitMeasure_left (hJ (h.nilOrbitEquiv (O₁, zeroOrbit G 𝔪₂))).1
  have hμ₂ := h.exists_isOrbitMeasure_right (hJ (h.nilOrbitEquiv (zeroOrbit G 𝔪₁, O₂))).1
  have hj₁ : ∃ j₁, IsJHat G 𝔪₁ b ψ O₁ j₁ :=
    h.exists_isJHat_left horth hinv hnd hsurj hopen
      (V₂ := {Y | IsRegularSS 𝔥 (h.sumEquiv (p.1, Y) : A)})
      (hopen.preimage (h.sumHomeomorph.continuous.comp (Continuous.prodMk_right p.1)))
      ⟨p.2, hp⟩ (fun Y hY => (hreg _ hY).2) (hJ _).1 (hJ _).2
  have hj₂ : ∃ j₂, IsJHat G 𝔪₂ b ψ O₂ j₂ :=
    h.exists_isJHat_right horth hinv hnd hsurj hopen
      (V₁ := {Y | IsRegularSS 𝔥 (h.sumEquiv (Y, p.2) : A)})
      (hopen.preimage (h.sumHomeomorph.continuous.comp (Continuous.prodMk_left p.2)))
      ⟨p.1, hp⟩ (fun Y hY => (hreg _ hY).1) (hJ _).1 (hJ _).2
  exact h.jHat_sumEquiv horth hinv hnd hsurj hss hopen (hJ _).1 hμ₁ hμ₂ (hJ _).2 hj₁ hj₂ p hp

end Fourier

end IsIdealSum

/-! ## Bundled `ĵ` datum on an ideal sum and regularity with a central summand -/

section JHatDatumSection

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]

/-- The hypotheses under which `ĵ` on `(G, 𝔥)` is defined and factors over ideal sums: a
nondegenerate form, local orbit charts, an open nonempty regular semisimple locus, and existence
of orbit measures and `ĵ` for every nilpotent orbit. -/
structure JHatDatum (G : Subgroup Aˣ) (𝔥 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) : Prop where
  nondeg : (restrictForm 𝔥 b).Nondegenerate
  chart : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
    IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
    ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
      ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A)
  isOpen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)}
  exists_reg : ∃ Z : ↥𝔥, IsRegularSS 𝔥 (Z : A)
  exists_jHat : ∀ O : NilOrbit G 𝔥,
    (∃ μ, IsOrbitMeasure G 𝔥 b ψ O μ) ∧ ∃ j, IsJHat G 𝔥 b ψ O j

/-- Openness and nonemptiness of the regular semisimple locus pass from an ideal sum
`𝔥 = 𝔪₁ ⊕ 𝔪₂` to the right summand `𝔪₂`. -/
theorem IsIdealSum.isOpen_isRegularSS_right {G : Subgroup Aˣ} {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A}
    (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂)
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c)
    (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)})
    (hex : ∃ Z : ↥𝔥, IsRegularSS 𝔥 (Z : A)) :
    IsOpen {Z : ↥𝔪₂ | IsRegularSS 𝔪₂ (Z : A)} ∧ ∃ Z : ↥𝔪₂, IsRegularSS 𝔪₂ (Z : A) := by
  obtain ⟨Z, hZ⟩ := hex
  obtain ⟨⟨A₀, B₀⟩, rfl⟩ := h.sumEquiv.surjective Z
  have hr := (h.isRegularSS_sumEquiv_iff hss _).mp hZ
  refine ⟨?_, ⟨B₀, hr.2⟩⟩
  convert hopen.preimage (h.sumHomeomorph.continuous.comp (Continuous.prodMk_right A₀)) using 1
  ext B
  exact ⟨fun hB => (h.isRegularSS_sumEquiv_iff hss (A₀, B)).mpr ⟨hr.1, hB⟩,
    fun hB => ((h.isRegularSS_sumEquiv_iff hss (A₀, B)).mp hB).2⟩

/-- `JHatDatum` passes from an ideal sum `𝔥 = 𝔪₁ ⊕ 𝔪₂` to the right summand `𝔪₂`. -/
theorem JHatDatum.right {G : Subgroup Aˣ} {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} (D : JHatDatum G 𝔥 b ψ)
    (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂) (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c) :
    JHatDatum G 𝔪₂ b ψ := by
  obtain ⟨Z, hZ⟩ := D.exists_reg
  obtain ⟨⟨A₀, B₀⟩, rfl⟩ := h.sumEquiv.surjective Z
  have hr := (h.isRegularSS_sumEquiv_iff hss _).mp hZ
  refine ⟨h.restrictForm_nondegenerate_right horth D.nondeg, fun X C hC U hU =>
    eventually_conj_eq_orbitMap_of_commute_in h.sum (fun Z hZ a ha => h.commute₁₂ hZ ha) h.le₂
      D.chart X C hC hU, (h.isOpen_isRegularSS_right hss D.isOpen D.exists_reg).1, ⟨B₀, hr.2⟩,
      fun O =>
    ⟨h.exists_isOrbitMeasure_right (D.exists_jHat _).1,
      h.exists_isJHat_right horth hinv D.nondeg D.chart D.isOpen
        (D.isOpen.preimage (h.sumHomeomorph.continuous.comp (Continuous.prodMk_left B₀)))
        ⟨A₀, hZ⟩ (fun A hA => ((h.isRegularSS_sumEquiv_iff hss _).mp hA).1)
        (D.exists_jHat _).1 (D.exists_jHat _).2⟩⟩

/-- `JHatDatum` passes from an ideal sum `𝔥 = 𝔪₁ ⊕ 𝔪₂` to the left summand `𝔪₁`. -/
theorem JHatDatum.left {G : Subgroup Aˣ} {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} (D : JHatDatum G 𝔥 b ψ)
    (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂) (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y))
    (hss : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, IsSS F (a + c) → IsSS F a ∧ IsSS F c) :
    JHatDatum G 𝔪₁ b ψ :=
  D.right h.symm (fun a ha c hc => (horth c hc a ha).symm) hinv fun a ha c hc hac =>
    (hss c hc a ha (by rwa [add_comm])).symm

/-- `Z + S` is regular semisimple in `𝔥 = 𝔷 ⊕ 𝔪` iff `S` is in `𝔪` (`𝔷` central, semisimple). -/
theorem isRegularSS_central_add_iff {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a)
    (hss : ∀ Z ∈ 𝔷, IsSS F Z) {Z S : A} (hZ : Z ∈ 𝔷) (hS : S ∈ 𝔪) :
    IsRegularSS 𝔥 (Z + S) ↔ IsRegularSS 𝔪 S :=
  ⟨isRegularSS_of_central_add (fun _ h => mem_of_toSubmodule_eq_sup_right hsum h) (hcen Z hZ)
      (hss _ (neg_mem hZ)),
    isRegularSS_central_add_of_isRegularSS_in hsum (fun Z hZ a _ => hcen Z hZ a)
      hZ (hss Z hZ) hS⟩

/-- Openness of the regular semisimple locus passes from `𝔪` to `𝔥 = 𝔷 ⊕ 𝔪` (`𝔷` central,
semisimple). -/
theorem isOpen_setOf_isRegularSS_of_central {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A}
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a : A, Commute Z a) (hss : ∀ Z ∈ 𝔷, IsSS F Z)
    (hopen : IsOpen {S : ↥𝔪 | IsRegularSS 𝔪 (S : A)}) :
    IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)} := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_isCompl hsum hdisj
  have := isTopologicalRing_of_moduleTopology F A
  have := isModuleTopology_lieSubalgebra 𝔥
  have := isModuleTopology_lieSubalgebra 𝔪
  have hc : Continuous fun Z : ↥𝔥 => (Φ.symm Z).2 :=
    IsModuleTopology.continuous_of_linearMap ((LinearMap.snd F _ _).comp Φ.symm.toLinearMap)
  convert hopen.preimage hc using 1
  ext Z
  have h := hΦ (Φ.symm Z)
  rw [Φ.apply_symm_apply] at h
  change IsRegularSS 𝔥 (Z : A) ↔ _
  rw [h]
  exact isRegularSS_central_add_iff hsum hcen hss (Φ.symm Z).1.property (Φ.symm Z).2.property

end JHatDatumSection

end GSpinGGP
