/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ThetaExp

/-!
# The chart test function for an abstract chart `(a, X) ↦ a κ(X)`

`exists_testFn_integral_mul_eq_of_chart`: the construction of `exists_testFn_integral_mul_eq`
(`TraceFormula/ThetaExp.lean`) for any parameter space `P` and any map `κ : P → G(F)` such that
`(a, X) ↦ a κ(X)` is an open embedding of `A_G(F) × P` carrying `c · da dν` to `dg` on its image.
Used for the slice chart `X ↦ e^{σ X}` on `σ⁻¹(ω) ⊆ so(V)` when `W` is a hyperbolic plane.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **The chart test function for an abstract chart** (Thesis §12.4): for an open embedding
`Ψ(a, X) = a κ(X)` of `A_G(F) × P` into `G(F)` carrying `c · da dν` to `dg` on its range, and a
locally constant compactly supported `f'` on `P`, there are a test function `F'` on `G(F)` and
`r ≠ 0` with `∫_G h F' dg = r ∫_P h(κ X) f'(X) dν` for every `χ⁻¹`-equivariant `h`.  Take
`F'(a κ(X)) = 1_K(a) f'(X)` on the range and `0` elsewhere, `K ⊆ ker χ` compact open, and
`r = c · da(K)`. -/
theorem exists_testFn_integral_mul_eq_of_chart (χ : CentralCharOn d) {P : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] (κ : P → ↥d.G)
    (hopen : IsOpenEmbedding fun p : ↥d.AG × P => (p.1 : ↥d.G) * κ p.2)
    (ν : Measure P) [SigmaFinite ν]
    (μA : Measure ↥d.AG) [μA.IsHaarMeasure] (c : ENNReal) (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hmeas : (Measure.haar : Measure ↥d.G).restrict
        (Set.range fun p : ↥d.AG × P => (p.1 : ↥d.G) * κ p.2) =
      c • Measure.map (fun p : ↥d.AG × P => (p.1 : ↥d.G) * κ p.2) (μA.prod ν))
    (f' : P → ℂ) (hf' : IsLocallyConstant f') (hcs : HasCompactSupport f') :
    ∃ F' ∈ testFunctions ↥d.G, ∃ r : ℝ, r ≠ 0 ∧ ∀ h : ↥d.G → ℂ, IsChiEquivariant d χ h →
      ∫ g, h g * F' g ∂Measure.haar = r * ∫ X, h (κ X) * f' X ∂ν := by
  classical
  obtain ⟨K, hKc, hKo, hKχ⟩ := χ.exists_compact_open_le_ker
  set Ψ : ↥d.AG × P → ↥d.G := fun p => (p.1 : ↥d.G) * κ p.2 with hΨdef
  set φ : ↥d.AG × P → ℂ :=
    fun p => (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) p.1 * f' p.2 with hφdef
  set F' : ↥d.G → ℂ := Function.extend Ψ φ 0 with hF'def
  have hΨi : Function.Injective Ψ := hopen.injective
  have hF'Ψ : ∀ p, F' (Ψ p) = φ p := fun p => hΨi.extend_apply φ 0 p
  have hF'off : ∀ g, g ∉ Set.range Ψ → F' g = 0 := fun g hg => by
    rw [hF'def, Function.extend_apply' _ _ _ (by simpa using hg)]
    rfl
  -- `F'` is supported in the compact set `C = Ψ (K × tsupport f')`
  set S : Set P := tsupport f' with hSdef
  have hS : IsCompact S := hcs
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
      · refine subset_tsupport f' fun h0 => hne ?_
        simp only [hφdef, h0, mul_zero]
    · exact hF'off g hr
  -- `F'` is locally constant
  have hind : IsLocallyConstant
      fun a : ↥d.AG => (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) a :=
    (LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ))
      ⟨Subgroup.isClosed_of_isOpen K hKo, hKo⟩).isLocallyConstant
  have hφl : IsLocallyConstant φ :=
    (hind.comp_continuous _root_.continuous_fst).mul (hf'.comp_continuous _root_.continuous_snd)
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
  have hΨm : MeasurableEmbedding Ψ := hopen.measurableEmbedding
  refine ⟨F', hF'test, c.toReal * μA.real (K : Set ↥d.AG), ?_, fun h hh => ?_⟩
  · refine mul_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hc0, hctop⟩) ?_
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2
      ⟨hKo.measure_ne_zero μA ⟨1, K.one_mem⟩, hKc.measure_ne_top⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.range Ψ)
      (fun g hg => by rw [hF'off g hg, mul_zero]), hmeas, integral_smul_measure,
      hΨm.integral_map]
    have hpt : ∀ p : ↥d.AG × P, h (Ψ p) * F' (Ψ p) =
        (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) p.1 * (h (κ p.2) * f' p.2) := by
      rintro ⟨a, X⟩
      rw [hF'Ψ]
      change h ((a : ↥d.G) * κ X) * φ (a, X) = _
      rw [hh a]
      by_cases ha : a ∈ (K : Set ↥d.AG)
      · have h1 : χ.toHom a = 1 := hKχ ha
        simp only [hφdef, Set.indicator_of_mem ha, h1, inv_one, Circle.coe_one]
        ring
      · simp only [hφdef, Set.indicator_of_notMem ha]
        ring
    simp_rw [hpt]
    rw [integral_prod_mul (fun a : ↥d.AG => (K : Set ↥d.AG).indicator (fun _ => (1 : ℂ)) a)
      (fun X : P => h (κ X) * f' X), integral_indicator_const _ hKo.measurableSet]
    simp only [mul_one, Complex.real_smul, Complex.ofReal_mul]
    ring

end GGPData

end GSpinGGP
