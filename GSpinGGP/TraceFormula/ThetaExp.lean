/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.AGExpHaar
import GSpinGGP.TraceFormula.LiftLie
import GSpinGGP.TraceFormula.CentralCharKer

/-!
# `θ_{f_ω} = (θ_f)_ω` near `1` (Thesis §12.4)

For a descent neighbourhood `ω ⊆ 𝔤⁰(F)` with `exp : ω ≃ Ω₀` and `f ∈ 𝒞_scusp(G, χ⁻¹)`, the lift
`(θ_f)_ω` of Beuzart-Plessis' `θ_f` (`θ_f(e^X)` on `ω`, `0` off `ω`) represents the orbital pairing
of `f_ω` on `𝔤⁰(F)`: `θ_{f_ω} = (θ_f)_ω`.

* `integral_liftLie_thetaF_mul_eq_orbitalPairingLie`: the pairing identity
  `∫_{𝔤⁰} (θ_f)_ω f' dX = ⟨f_ω, f'⟩` for test functions `f'` supported in `ω`, under abstract
  hypotheses on the chart `(a, X) ↦ a e^X` of `A_G(F)·Ω₀` (an open embedding carrying
  `c · da dX` to `dg`).  Proof: the test function `F'(a e^X) = 1_K(a) f'(X)` on `A_G(F)·Ω₀`
  (`K ⊆ ker χ` compact open) satisfies `∫_G h F' dg = c · vol(K) · ∫_ω h(e^X) f'(X) dX` for every
  `χ⁻¹`-equivariant `h` (`exists_testFn_integral_mul_eq`); apply it to `h = θ_f` and to
  `h = f(x⁻¹ · x)` and use `∫_G θ_f F' = ⟨f, F'⟩`.
* `isThetaFLie_liftLie_thetaF`: for small descent neighbourhoods, `(θ_f)_ω` represents the
  orbital pairing of `f_ω` (`IsThetaFLie`): local integrability and continuity on `𝔤⁰_reg(F)` are
  carried from `θ_f` by the chart, using `exp(ω ∩ 𝔤⁰_reg) ⊆ G_reg`
  (`exists_nhds_expA_mem_regularSet_of_conj`).
* `thetaFLie_liftLie_eq`: hence `θ_{f_ω}(X) = θ_f(e^X)` for `X ∈ ω` regular.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-! ## 1. The chart test function -/

/-- `dX|_ω`, pulled back to the subtype `ω`, is `σ`-finite. -/
theorem sigmaFinite_comap_measLie0 {ω : Set ↥d.lieZero} (hω : MeasurableSet ω) :
    SigmaFinite ((d.measLie0 ψ).comap (Subtype.val : ↥ω → ↥d.lieZero)) := by
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalAddGroup_lieSubalgebra d.lieZero
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lieZero
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lieZero
  haveI := d.isAddHaarMeasure_measLie0 ψ
  have hvalm : MeasurableEmbedding (Subtype.val : ↥ω → ↥d.lieZero) :=
    MeasurableEmbedding.subtypeVal hω
  exact
    { out' := ⟨{ set := fun n => Subtype.val ⁻¹' compactCovering ↥d.lieZero n
                 set_mem := fun _ => trivial
                 finite := fun n => by
                   rw [hvalm.comap_apply]
                   exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
                     (isCompact_compactCovering _ n).measure_lt_top
                 spanning := by
                   rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ] }⟩ }

/-- **The chart test function** (Thesis §12.4): for an open embedding `(a, X) ↦ a e^X` of
`A_G(F) × ω` into `G(F)` carrying `c · da dX` to `dg` on its image `A_G(F)·Ω₀`, and a test
function `f'` on `𝔤⁰(F)` supported in `ω`, there are a test function `F'` on `G(F)` and `r ≠ 0`
with `∫_G h F' dg = r ∫_ω h(e^X) f'(X) dX` for every `χ⁻¹`-equivariant `h`.  Take
`F'(a e^X) = 1_K(a) f'(X)` on `A_G(F)·Ω₀` and `0` elsewhere, `K ⊆ ker χ` compact open
(`CentralCharOn.exists_compact_open_le_ker`), and `r = c · da(K)`. -/
theorem exists_testFn_integral_mul_eq (χ : CentralCharOn d)
    {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (e : ↥ω ≃ₜ ↥Ω₀) (hω : IsOpen ω)
    (hopen : IsOpenEmbedding fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G))
    (μA : Measure ↥d.AG) [μA.IsHaarMeasure] (c : ENNReal) (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hmeas : (Measure.haar : Measure ↥d.G).restrict ((d.AG : Set ↥d.G) * Ω₀) =
      c • Measure.map (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G))
        (μA.prod ((d.measLie0 ψ).comap Subtype.val)))
    (f' : ↥d.lieZero → ℂ) (hf' : IsTestFn f') (hf'ω : Function.support f' ⊆ ω) :
    ∃ F' ∈ testFunctions ↥d.G, ∃ r : ℝ, r ≠ 0 ∧ ∀ h : ↥d.G → ℂ, IsChiEquivariant d χ h →
      ∫ g, h g * F' g ∂Measure.haar =
        r * ∫ X : ↥ω, h (e X : ↥d.G) * f' X ∂(d.measLie0 ψ).comap Subtype.val := by
  classical
  haveI := d.sigmaFinite_comap_measLie0 ψ hω.measurableSet
  obtain ⟨K, hKc, hKo, hKχ⟩ := χ.exists_compact_open_le_ker
  set Ψ : ↥d.AG × ↥ω → ↥d.G := fun p => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) with hΨdef
  set φ : ↥d.AG × ↥ω → ℂ :=
    fun p => (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) p.1 * f' p.2 with hφdef
  set F' : ↥d.G → ℂ := Function.extend Ψ φ 0 with hF'def
  have hΨi : Function.Injective Ψ := hopen.injective
  have hF'Ψ : ∀ p, F' (Ψ p) = φ p := fun p => hΨi.extend_apply φ 0 p
  have hF'off : ∀ g, g ∉ Set.range Ψ → F' g = 0 := fun g hg => by
    rw [hF'def, Function.extend_apply' _ _ _ (by simpa using hg)]
    rfl
  -- `F'` is supported in the compact set `C = Ψ (K × S)`, `S = supp f'`
  have hsuppc : IsCompact (Function.support f') := by
    have he : Function.support f' = {x | f' x = 0}ᶜ := by ext; simp
    have hcl : IsClosed (Function.support f') := by
      rw [he]; exact (hf'.1.isClopen_fiber 0).compl.isClosed
    exact IsCompact.of_isClosed_subset hf'.2 hcl (subset_tsupport f')
  set S : Set ↥ω := {X | f' X ≠ 0} with hSdef
  have hS : IsCompact S := by
    rw [Subtype.isCompact_iff]
    convert hsuppc using 1
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩; exact hY
    · intro hX; exact ⟨⟨X, hf'ω hX⟩, hX, rfl⟩
  set C : Set ↥d.G := Ψ '' ((K : Set ↥d.AG) ×ˢ S) with hCdef
  have hC : IsCompact C := (hKc.prod hS).image hopen.continuous
  have hF'C : ∀ g, g ∉ C → F' g = 0 := by
    intro g hg
    by_cases hr : g ∈ Set.range Ψ
    · obtain ⟨p, rfl⟩ := hr
      rw [hF'Ψ]
      by_contra hne
      apply hg
      refine ⟨p, ⟨?_, ?_⟩, rfl⟩
      · by_contra hK
        exact hne (by simp only [hφdef, Set.indicator_of_notMem hK, zero_mul])
      · intro h0
        exact hne (by simp only [hφdef, h0, mul_zero])
    · exact hF'off g hr
  -- `F'` is locally constant
  have hind : IsLocallyConstant
      fun a : ↥d.AG => (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) a := by
    intro s
    have h := Set.indicator_const_preimage (K : Set ↥d.AG) s (1 : ℂ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h <;> rw [h]
    · exact isOpen_univ
    · exact hKo
    · exact (Subgroup.isClosed_of_isOpen K hKo).isOpen_compl
    · exact isOpen_empty
  have hφl : IsLocallyConstant φ :=
    (hind.comp_continuous _root_.continuous_fst).mul
      (hf'.1.comp_continuous (continuous_subtypeVal.comp _root_.continuous_snd))
  have hF'l : IsLocallyConstant F' := by
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    by_cases hr : g ∈ Set.range Ψ
    · obtain ⟨p, rfl⟩ := hr
      refine ⟨Ψ '' {q | φ q = φ p}, hopen.isOpenMap _ (hφl.isOpen_fiber _), ⟨p, rfl, rfl⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      rw [hF'Ψ, hF'Ψ]
      exact hq
    · have hgC : g ∉ C := fun h => hr (Set.image_subset_range _ _ h)
      refine ⟨Cᶜ, hC.isClosed.isOpen_compl, hgC, fun g' hg' => ?_⟩
      rw [hF'C g' hg', hF'C g hgC]
  have hF'test : F' ∈ testFunctions ↥d.G := ⟨hF'l, HasCompactSupport.intro hC hF'C⟩
  -- the integral
  have hrange : Set.range Ψ = (d.AG : Set ↥d.G) * Ω₀ := by
    ext g
    constructor
    · rintro ⟨⟨a, X⟩, rfl⟩
      exact ⟨a, a.property, _, (e X).property, rfl⟩
    · rintro ⟨a, ha, y, hy, rfl⟩
      exact ⟨(⟨a, ha⟩, e.symm ⟨y, hy⟩), by simp [hΨdef]⟩
  have hΨm : MeasurableEmbedding Ψ := hopen.measurableEmbedding
  refine ⟨F', hF'test, c.toReal * μA.real (K : Set ↥d.AG), ?_, fun h hh => ?_⟩
  · refine mul_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hc0, hctop⟩) ?_
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2
      ⟨hKo.measure_ne_zero μA ⟨1, K.one_mem⟩, hKc.measure_ne_top⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (d.AG : Set ↥d.G) * Ω₀)
      (fun g hg => by rw [hF'off g (by rwa [hrange]), mul_zero]), hmeas, integral_smul_measure,
      hΨm.integral_map]
    have hpt : ∀ p : ↥d.AG × ↥ω, h (Ψ p) * F' (Ψ p) =
        (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) p.1 * (h (e p.2 : ↥d.G) * f' p.2) := by
      rintro ⟨a, X⟩
      rw [hF'Ψ]
      change h ((a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G)) * φ (a, X) = _
      rw [hh a]
      by_cases ha : a ∈ (K : Set ↥d.AG)
      · have h1 : χ.toHom a = 1 := hKχ ha
        simp only [hφdef, Set.indicator_of_mem ha, h1, inv_one, Circle.coe_one]
        ring
      · simp only [hφdef, Set.indicator_of_notMem ha]
        ring
    simp_rw [hpt]
    rw [integral_prod_mul (fun a : ↥d.AG => (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) a)
      (fun X : ↥ω => h (e X : ↥d.G) * f' X), integral_indicator_const _ hKo.measurableSet]
    simp only [mul_one, Complex.real_smul, Complex.ofReal_mul]
    ring

/-! ## 2. The pairing identity -/

/-- **`∫_{𝔤⁰} (θ_f)_ω f' dX = ⟨f_ω, f'⟩`** for `f'` supported in `ω` (Thesis §12.4; BP §3.3): for
`f ∈ 𝒞_scusp(G, χ⁻¹)`, `exp : ω ≃ Ω₀` with `ω` open and `Ad(G)`-stable, and the chart
`(a, X) ↦ a e^X` an open embedding of `A_G(F) × ω` carrying `c · da dX` to `dg` on
`A_G(F)·Ω₀`.  Here `(θ_f)_ω = liftLie ω (thetaF d f)` and `f_ω = liftLie ω f`.  No support condition
on `f` is needed: `f_ω` only sees `f` on `Ω₀`. -/
theorem integral_liftLie_thetaF_mul_eq_orbitalPairingLie (χ : CentralCharOn d) {f : ↥d.G → ℂ}
    (hf : f ∈ ScuspTestFn d χ) (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G) (e : ↥ω ≃ₜ ↥Ω₀)
    (he : ∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F ((X : ↥d.lieZero) : d.ambient))
    (hω : IsOpen ω) (had : ∀ (g : ↥d.G) X, X ∈ ω → d.adLie0 g X ∈ ω)
    (hopen : IsOpenEmbedding fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G))
    (μA : Measure ↥d.AG) [μA.IsHaarMeasure] (c : ENNReal) (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hmeas : (Measure.haar : Measure ↥d.G).restrict ((d.AG : Set ↥d.G) * Ω₀) =
      c • Measure.map (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G))
        (μA.prod ((d.measLie0 ψ).comap Subtype.val)))
    (f' : ↥d.lieZero → ℂ) (hf' : IsTestFn f') (hf'ω : Function.support f' ⊆ ω) :
    ∫ X, d.liftLie ω (thetaF d f) X * f' X ∂d.measLie0 ψ =
      d.orbitalPairingLie ψ (d.liftLie ω f) f' := by
  obtain ⟨F', hF', r, hr, hint⟩ :=
    d.exists_testFn_integral_mul_eq ψ χ e hω hopen μA c hc0 hctop hmeas f' hf' hf'ω
  have hωm : MeasurableSet ω := hω.measurableSet
  have hf'0 : ∀ X, X ∉ ω → f' X = 0 := fun X hX =>
    Function.notMem_support.1 fun h => hX (hf'ω h)
  -- the subtype integral over `ω` is the integral over `𝔤⁰` of a function vanishing off `ω`
  have hsub : ∀ (ρ : ↥d.lieZero → ℂ) (σ : ↥ω → ℂ), (∀ X : ↥ω, σ X = ρ X) →
      ∫ X : ↥ω, σ X * f' X ∂(d.measLie0 ψ).comap Subtype.val =
        ∫ X, ρ X * f' X ∂d.measLie0 ψ := by
    intro ρ σ hσ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ω)
      (fun X hX => by rw [hf'0 X hX, mul_zero]), ← integral_subtype_comap hωm]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only [hσ])
  -- the `θ_f` side
  have hθ := (thetaF_spec d χ hf).1.2.2 F' hF'
  rw [hint _ (thetaF_mul_AG_of_isChiEquivariant χ hf.2.1),
    hsub (d.liftLie ω (thetaF d f)) _ (fun X => (d.liftLie_eq _ X.property (he X)).symm)] at hθ
  -- the orbital pairing side
  have hconj : ∀ y : ↥d.G,
      ∫ g, f (y⁻¹ * g * y) * F' g ∂Measure.haar =
        r * ∫ X, d.liftLie ω f (d.adLie0 y⁻¹ X) * f' X ∂d.measLie0 ψ := by
    intro y
    have heq : IsChiEquivariant d χ fun g => f (y⁻¹ * g * y) := by
      intro a g
      have hcent := Subgroup.mem_center_iff.mp (d.AG_le_center a.property)
      have e1 : y⁻¹ * ((a : ↥d.G) * g) * y = (a : ↥d.G) * (y⁻¹ * g * y) := by
        simp only [mul_assoc]
        rw [← mul_assoc y⁻¹ (a : ↥d.G), hcent y⁻¹, mul_assoc]
      simp only
      rw [e1, hf.2.1 a]
    rw [hint _ heq]
    congr 1
    refine hsub _ _ fun X => ?_
    have hX : d.adLie0 y⁻¹ X ∈ ω := had y⁻¹ X X.property
    refine (d.liftLie_eq f hX ?_).symm
    rw [coe_adLie0, expA_conj_G, ← he X]
    simp [mul_assoc]
  have hpair : orbitalPairing d f F' = r * d.orbitalPairingLie ψ (d.liftLie ω f) f' := by
    rw [orbitalPairing, orbitalPairingLie, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => hconj (Quotient.out x))
  rw [hpair] at hθ
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) hθ

/-! ## 3. `exp(ω ∩ 𝔤⁰_reg) ⊆ G_reg` -/

/-- The regular semisimple set of a Lie algebra `𝔤` is stable under conjugation by a group `G`
normalizing `𝔤` (Thesis §2.1; the Lie algebra analogue of `conj_mem_regularSet_of_ad`). -/
theorem isRegularSS_conj_of_ad {A : Type*} [Ring A] [Algebra F A] (G : Subgroup Aˣ)
    (𝔤 : LieSubalgebra F A)
    (hAd : ∀ g : ↥G, ∀ X ∈ 𝔤, ((g : Aˣ) : A) * X * ((g⁻¹ : Aˣ) : A) ∈ 𝔤)
    (g : ↥G) {z : A} (hz : IsRegularSS 𝔤 z) :
    IsRegularSS 𝔤 (((g : Aˣ) : A) * z * ((g⁻¹ : Aˣ) : A)) := by
  obtain ⟨hss, hab⟩ := hz
  set u : Aˣ := (g : Aˣ)
  refine ⟨(isSS_units_conj u z).2 hss, ⟨fun X Y => ?_⟩⟩
  obtain ⟨X, hX⟩ := X
  obtain ⟨Y, hY⟩ := Y
  rw [mem_lieCentralizer] at hX hY
  have hmem : ∀ W : A, W ∈ 𝔤 → (u : A) * z * ((u⁻¹ : Aˣ) : A) * W =
      W * ((u : A) * z * ((u⁻¹ : Aˣ) : A)) →
      ((u⁻¹ : Aˣ) : A) * W * (u : A) ∈ lieCentralizer 𝔤 z := by
    intro W hW hWc
    rw [mem_lieCentralizer]
    refine ⟨?_, ?_⟩
    · have := hAd g⁻¹ W hW
      simpa using this
    · have h2 := congrArg (fun T => ((u⁻¹ : Aˣ) : A) * T * (u : A)) hWc
      simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] at h2
      simpa [mul_assoc] using h2
  have h0 := hab.trivial ⟨_, hmem X hX.1 hX.2⟩ ⟨_, hmem Y hY.1 hY.2⟩
  rw [Subtype.ext_iff, LieSubalgebra.coe_bracket] at h0
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  simp only [Ring.lie_def, ZeroMemClass.coe_zero] at h0 ⊢
  have h3 := congrArg (fun T => (u : A) * T * ((u⁻¹ : Aˣ) : A)) h0
  simp only [mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one,
    mul_zero, zero_mul] at h3
  simpa [mul_assoc] using h3

/-- **`e^X` is regular for `X` regular and conjugate into a small neighbourhood of `0`**
(Harish-Chandra; Thesis §12.4): there is a neighbourhood `ω₀` of `0` such that if
`X = g Y g⁻¹` with `Y ∈ ω₀`, `X ∈ 𝔤` regular semisimple and `y = e^X ∈ G(F)`, then `y ∈ G_reg(F)`.
Reduce to `Y` by conjugation and apply `exists_nhds_mul_expA_mem_regularSet` at `1`. -/
theorem exists_nhds_expA_mem_regularSet_of_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (X : d.ambient), X ∈ d.lie → IsRegularSS d.lie X →
      (∃ g : ↥d.G, ∃ Y ∈ ω₀,
        X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = expA F X → y ∈ regularSet d.G d.lie := by
  have hss1 : IsSS F (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    unfold IsSS
    rw [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  obtain ⟨ω₀, hω₀, h⟩ := exists_nhds_mul_expA_mem_regularSet d 1 hss1
  refine ⟨ω₀, hω₀, fun X hXl hXr ⟨g, Y, hY, hXY⟩ y hy => ?_⟩
  -- `Y = g⁻¹ X g`
  have hYX : Y = (((g⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) * X *
      ((((g⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) := by
    rw [hXY, Subgroup.coe_inv, inv_inv]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hYl : Y ∈ d.lie := by rw [hYX]; exact d.conj_mem_lie g⁻¹ hXl
  have hYr : IsRegularSS d.lie Y := by
    rw [hYX]
    exact isRegularSS_conj_of_ad d.G d.lie (fun g _ hX => d.conj_mem_lie g hX) g⁻¹ hXr
  have hy' : (((g⁻¹ * y * g : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((1 : ↥d.G) : d.ambientˣ) : d.ambient) * expA F Y := by
    rw [OneMemClass.coe_one, Units.val_one, one_mul, hYX, expA_conj_G d g⁻¹ X, ← hy]
    simp
  have hreg := h Y hY (by rw [OneMemClass.coe_one, Units.val_one, lieCentralizer_one]; exact hYl)
    (by rw [OneMemClass.coe_one, Units.val_one, lieCentralizer_one]; exact hYr) _ hy'
  have := conj_mem_regularSet d g _ hreg
  rwa [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at this

/-! ## 4. `(θ_f)_ω` represents the orbital pairing of `f_ω` -/

/-- **`θ_{f_ω} = (θ_f)_ω`** (Thesis §12.4; BP §3.3, §11.7): there is a neighbourhood `ω₀` of `0`
such that for every descent neighbourhood `ω` with `exp : ω ≃ Ω₀` whose elements are conjugate
into `ω₀` and every `f ∈ 𝒞_scusp(G, χ⁻¹)`, the lift `(θ_f)_ω` of `θ_f` (`liftLie ω (thetaF d f)`)
represents the orbital pairing of `f_ω = liftLie ω f` on `𝔤⁰(F)`.

Proof.  Take `ω₀` inside the neighbourhoods of `exists_nhds_isOpenEmbedding_AG_mul_exp`,
`exists_nhds_haar_restrict_AG_mul_exp_eq` and `exists_nhds_expA_mem_regularSet_of_conj`.
* Pairing: `(θ_f)_ω f' = (θ_f)_ω (1_ω f')` and `f_ω(x⁻¹Xx) f'(X) = f_ω(x⁻¹Xx) (1_ω f')(X)` (`ω` is
  invariant), and `1_ω f'` is a test function supported in `ω` (`ω` is open and closed); apply
  `integral_liftLie_thetaF_mul_eq_orbitalPairingLie`.
* Local integrability: on a compact `V ⊆ ω`, `θ_f` is integrable on the compact `K·e^V`, so by the
  chart `(a, X) ↦ θ_f(a e^X) = θ_f(e^X)` is integrable on `K × V` (`K ⊆ ker χ` compact open), and
  integrating over `a ∈ K` gives `da(K) θ_f(e^X)` integrable on `V`.
* Continuity on `𝔤⁰_reg(F)`: `exp` maps `ω ∩ 𝔤⁰_reg` into `G_reg(F)`, where `θ_f` is continuous;
  off `ω` the lift vanishes on the open set `𝔤⁰ ∖ ω`. -/
theorem isThetaFLie_liftLie_thetaF (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, d.IsThetaFLie ψ (d.liftLie ω f) (d.liftLie ω (thetaF d f)) := by
  classical
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalAddGroup_lieSubalgebra d.lieZero
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lieZero
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lieZero
  obtain ⟨ω₀T, hω₀T, hT⟩ := d.exists_nhds_isOpenEmbedding_AG_mul_exp
  obtain ⟨ω₀H, hω₀H, hH⟩ := d.exists_nhds_haar_restrict_AG_mul_exp_eq ψ
  obtain ⟨ω₀R, hω₀R, hR⟩ := d.exists_nhds_expA_mem_regularSet_of_conj
  refine ⟨ω₀T ∩ ω₀H ∩ ω₀R, inter_mem (inter_mem hω₀T hω₀H) hω₀R,
    fun ω Ω₀ hω hs f hf => ?_⟩
  obtain ⟨e, he⟩ := hω.exp_homeo
  have hopen := hT ω Ω₀ hω (hs.mono _ fun _ h => h.1.1) e he
  obtain ⟨c, hc0, hctop, hmeas⟩ :=
    hH ω Ω₀ hω (hs.mono _ fun _ h => h.1.2) e he (Measure.haar : Measure ↥d.AG)
  have hωm : MeasurableSet ω := hω.isOpen.measurableSet
  haveI := d.sigmaFinite_comap_measLie0 ψ hωm
  set Ψ : ↥d.AG × ↥ω → ↥d.G := fun p => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) with hΨdef
  have hΨm : MeasurableEmbedding Ψ := hopen.measurableEmbedding
  obtain ⟨hli, hcont, -⟩ := (thetaF_spec d χ hf).1
  have hθω : ∀ X : ↥ω, d.liftLie ω (thetaF d f) X = thetaF d f (e X : ↥d.G) := fun X =>
    d.liftLie_eq _ X.property (he X)
  have hθoff : ∀ X, X ∉ ω → d.liftLie ω (thetaF d f) X = 0 := fun X hX =>
    d.liftLie_of_notMem _ hX
  have hreg : ∀ X : ↥ω, IsRegularSS d.lieZero ((X : ↥d.lieZero) : d.ambient) →
      ((e X : ↥Ω₀) : ↥d.G) ∈ regularSet d.G d.lie := by
    intro X hX
    obtain ⟨g, Y, hY, hXY⟩ := hs X X.property
    exact hR _ (d.lieZero_le_lie (X : ↥d.lieZero).property) (d.isRegularSS_lieZero_iff.1 hX)
      ⟨g, Y, hY.2, hXY⟩ _ (he X)
  refine ⟨?_, ?_, ?_⟩
  · -- local integrability
    obtain ⟨K, hKc, hKo, hKχ⟩ := χ.exists_compact_open_le_ker
    have hon : ∀ V : Set ↥d.lieZero, IsCompact V → V ⊆ ω →
        IntegrableOn (d.liftLie ω (thetaF d f)) V (d.measLie0 ψ) := by
      intro V hVc hVω
      set S' : Set ↥ω := Subtype.val ⁻¹' V with hS'def
      have hS' : IsCompact S' := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hVω]
        exact hVc
      have hS'm : MeasurableSet S' := hS'.isClosed.measurableSet
      set T : Set (↥d.AG × ↥ω) := (K : Set ↥d.AG) ×ˢ S' with hTdef
      have hTm : MeasurableSet T := hKo.measurableSet.prod hS'm
      have h1 : IntegrableOn (thetaF d f) (Ψ '' T)
          ((Measure.haar : Measure ↥d.G).restrict ((d.AG : Set ↥d.G) * Ω₀)) :=
        (hli.integrableOn_isCompact ((hKc.prod hS').image hopen.continuous)).mono_measure
          Measure.restrict_le_self
      rw [hmeas, IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc0 hctop,
        ← IntegrableOn, hΨm.integrableOn_map_iff, hopen.injective.preimage_image] at h1
      have h2 := ((integrable_indicator_iff hTm).2 h1).integral_prod_right
      have h3 : (fun X : ↥ω => ∫ a, T.indicator (thetaF d f ∘ Ψ) (a, X)
          ∂(Measure.haar : Measure ↥d.AG)) = fun X =>
            (Measure.haar : Measure ↥d.AG).real (K : Set ↥d.AG) •
              S'.indicator (fun X => thetaF d f (e X : ↥d.G)) X := by
        funext X
        rw [← integral_indicator_const _ hKo.measurableSet]
        congr 1
        funext a
        by_cases ha : a ∈ (K : Set ↥d.AG)
        · have hχa : χ.toHom a = 1 := hKχ ha
          by_cases hX : X ∈ S'
          · rw [Set.indicator_of_mem (Set.mk_mem_prod ha hX), Set.indicator_of_mem ha,
              Set.indicator_of_mem hX, Function.comp_apply, hΨdef,
              thetaF_mul_AG_of_isChiEquivariant χ hf.2.1, hχa, inv_one, Circle.coe_one, one_mul]
          · rw [Set.indicator_of_notMem (fun h => hX (Set.mem_prod.1 h).2), Set.indicator_of_mem ha,
              Set.indicator_of_notMem hX]
        · rw [Set.indicator_of_notMem (fun h => ha (Set.mem_prod.1 h).1),
            Set.indicator_of_notMem ha]
      rw [h3] at h2
      have hne : (Measure.haar : Measure ↥d.AG).real (K : Set ↥d.AG) ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.2
          ⟨hKo.measure_ne_zero _ ⟨1, K.one_mem⟩, hKc.measure_ne_top⟩
      have h4 : IntegrableOn (fun X : ↥ω => thetaF d f (e X : ↥d.G)) S'
          ((d.measLie0 ψ).comap Subtype.val) := by
        rw [← integrable_indicator_iff hS'm]
        exact (integrable_smul_iff hne _).1 h2
      rw [(MeasurableEmbedding.subtypeVal hωm).integrableOn_iff_comap
        (by rwa [Subtype.range_coe])]
      exact h4.congr_fun (fun X _ => (hθω X).symm) hS'm
    intro X
    by_cases hX : X ∈ ω
    · obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds X
      exact ⟨N ∩ ω, inter_mem hN (hω.isOpen.mem_nhds hX),
        hon _ (hNc.inter_right hω.isClosed) Set.inter_subset_right⟩
    · refine ⟨ωᶜ, hω.isClosed.isOpen_compl.mem_nhds hX, ?_⟩
      exact (integrableOn_zero).congr_fun (fun Y hY => (hθoff Y hY).symm)
        hω.isClosed.isOpen_compl.measurableSet
  · -- continuity on the regular set
    set Reg : Set ↥d.lieZero := {X | IsRegularSS d.lieZero (X : d.ambient)} with hRegdef
    have hon : ContinuousOn (d.liftLie ω (thetaF d f)) (Reg ∩ ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      set m : ↥(Reg ∩ ω) → ↥(regularSet d.G d.lie) := fun p =>
        ⟨(e ⟨p.val, p.property.2⟩ : ↥d.G), hreg ⟨p.val, p.property.2⟩ p.property.1⟩ with hmdef
      have hm : Continuous m :=
        (continuous_subtypeVal.comp (e.continuous.comp
          (continuous_subtypeVal.subtype_mk _))).subtype_mk _
      have := (continuousOn_iff_continuous_domRestrict.1 hcont).comp hm
      convert this using 1
      funext p
      exact hθω ⟨p.val, p.property.2⟩
    intro X hX
    by_cases hXω : X ∈ ω
    · exact (continuousWithinAt_inter (hω.isOpen.mem_nhds hXω)).1 (hon X ⟨hX, hXω⟩)
    · refine ((continuousAt_const (y := (0 : ℂ))).congr ?_).continuousWithinAt
      filter_upwards [hω.isClosed.isOpen_compl.mem_nhds hXω] with Y hY
      exact (hθoff Y hY).symm
  · -- the pairing
    intro f' hf'
    have hindω : IsLocallyConstant (ω.indicator fun _ => (1 : ℂ)) := by
      intro s
      have h := Set.indicator_const_preimage ω s (1 : ℂ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h | h <;> rw [h]
      · exact isOpen_univ
      · exact hω.isOpen
      · exact hω.isClosed.isOpen_compl
      · exact isOpen_empty
    set f'' : ↥d.lieZero → ℂ := fun X => ω.indicator (fun _ => (1 : ℂ)) X * f' X with hf''def
    have hf''t : IsTestFn f'' := ⟨hindω.mul hf'.1, hf'.2.mul_left⟩
    have hf''ω : Function.support f'' ⊆ ω := fun X hX => by
      by_contra h
      exact hX (by simp only [hf''def, Set.indicator_of_notMem h, zero_mul])
    have hL : ∀ ρ : ↥d.lieZero → ℂ, (∀ X, X ∉ ω → ρ X = 0) →
        (fun X => ρ X * f' X) = fun X => ρ X * f'' X := by
      intro ρ hρ
      funext X
      by_cases hX : X ∈ ω
      · simp only [hf''def, Set.indicator_of_mem hX, one_mul]
      · simp only [hρ X hX, zero_mul]
    have hR' : d.orbitalPairingLie ψ (d.liftLie ω f) f' =
        d.orbitalPairingLie ψ (d.liftLie ω f) f'' := by
      unfold orbitalPairingLie
      congr 1
      funext x
      rw [hL _ fun X hX => d.liftLie_of_notMem f fun h => hX ?_]
      have := hω.adLie0_mem (Quotient.out x) _ h
      convert this using 1
      apply Subtype.ext
      simp [mul_assoc]
    rw [hL _ hθoff, hR']
    exact d.integral_liftLie_thetaF_mul_eq_orbitalPairingLie ψ χ hf ω Ω₀ e he hω.isOpen
      hω.adLie0_mem hopen _ c hc0 hctop hmeas f'' hf''t hf''ω

/-- **`θ_{f_ω}(X) = θ_f(e^X)`** for `X` regular semisimple in `𝔤⁰` (Thesis §12.4): pointwise form of
`isThetaFLie_liftLie_thetaF`, for the chosen representative `thetaFLie` (unique on `𝔤⁰_reg(F)`,
`isThetaFLie_eqOn_regular`). -/
theorem thetaFLie_liftLie_eq (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, ∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
        d.thetaFLie ψ (d.liftLie ω f) X = d.liftLie ω (thetaF d f) X := by
  obtain ⟨ω₀, hω₀, h⟩ := d.isThetaFLie_liftLie_thetaF ψ χ
  refine ⟨ω₀, hω₀, fun ω Ω₀ hω hs f hf X hX => ?_⟩
  have h1 := h ω Ω₀ hω hs f hf
  exact d.isThetaFLie_eqOn_regular ψ (d.isThetaFLie_thetaFLie_of_exists ψ ⟨_, h1⟩) h1 X hX

end GGPData

end GSpinGGP
