/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-!
# Maps that are unipotent for a filtration preserve Haar measure

Let `E = E₀ ⊇ E₁ ⊇ ⋯ ⊇ Eₙ = 0` be a decreasing filtration of a finite-dimensional vector space over
a locally compact nontrivially normed field, and `T : E → E` a continuous map such that
`T (x + y) - T x - y ∈ E_{k+1}` for every `x` and every `y ∈ E_k`.  Then `T` preserves every
additive Haar measure of `E` (`measurePreserving_of_filtration`).

This is the change of variables used for unipotent groups and their Lie algebras: in coordinates
adapted to the filtration, `T` is triangular with identity diagonal blocks, so `T` is a skew product
of a translation of `E / E₁` with maps of `E₁` of the same kind, and the proof is an induction on
the length of the filtration (Fubini for skew products, `MeasurePreserving.skew_product`).
Example: `N ↦ log (e^{N₀} e^{N})` on the Lie algebra of a unipotent group, filtered by the
lower central series.
-/

open MeasureTheory Measure

namespace MeasureTheory

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]

/-- **A map that is unipotent for a filtration preserves Haar measure.**  If
`E = Fil 0 ⊇ Fil 1 ⊇ ⋯ ⊇ Fil n = 0` and `T` is continuous with
`T (x + y) - T x - y ∈ Fil (k + 1)` for all `x` and all `y ∈ Fil k`, then `T` preserves every
additive Haar measure of `E`. -/
theorem measurePreserving_of_filtration {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (Fil : ℕ → Submodule 𝕜 E) (hanti : Antitone Fil) (h0 : Fil 0 = ⊤)
    (hn : Fil n = ⊥) {T : E → E} (hT : Continuous T)
    (hTk : ∀ k x, ∀ y ∈ Fil k, T (x + y) - T x - y ∈ Fil (k + 1))
    (μ : Measure E) [μ.IsAddHaarMeasure] : MeasurePreserving T μ μ := by
  induction n generalizing E with
  | zero =>
    have hsub : ∀ x : E, x = 0 := fun x => by
      have : x ∈ Fil 0 := h0 ▸ Submodule.mem_top
      rwa [hn, Submodule.mem_bot] at this
    have : T = id := funext fun x => (hsub _).trans (hsub x).symm
    rw [this]
    exact MeasurePreserving.id μ
  | succ n ih =>
    have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
    have := FiniteDimensional.proper 𝕜 E
    -- the pieces `G ⊕ E₁ = E`
    set E₁ := Fil 1 with hE₁
    obtain ⟨G, hG⟩ := Submodule.exists_isCompl E₁
    have hGc : IsCompl G E₁ := hG.symm
    have := FiniteDimensional.proper 𝕜 G
    have := FiniteDimensional.proper 𝕜 E₁
    let ec : (G × E₁) ≃L[𝕜] E :=
      (Submodule.prodEquivOfIsCompl G E₁ hGc).toContinuousLinearEquiv
    have hec : ∀ p : G × E₁, ec p = (p.1 : E) + (p.2 : E) := fun p =>
      Submodule.coe_prodEquivOfIsCompl' G E₁ hGc p
    have hsym1 : ∀ z ∈ E₁, (ec.symm z).1 = 0 := fun z hz =>
      (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero G E₁ hGc).2 hz
    have hsym2 : ∀ z : E₁, ec.symm (z : E) = (0, z) := fun z =>
      Submodule.prodEquivOfIsCompl_symm_apply_right G E₁ hGc z
    -- the filtration of `E₁`
    set Fil' : ℕ → Submodule 𝕜 E₁ := fun k => (Fil (k + 1)).comap E₁.subtype with hFil'
    have hanti' : Antitone Fil' := fun a b hab => Submodule.comap_mono (hanti (by omega))
    have h0' : Fil' 0 = ⊤ := Submodule.comap_subtype_self _
    have hn' : Fil' n = ⊥ := by
      simp only [hFil', hn, Submodule.comap_bot, Submodule.ker_subtype]
    -- `ec⁻¹ ∘ T ∘ ec = (g, x) ↦ (g + c, R g x)`
    set c : G := (ec.symm (T 0)).1
    set R : G → E₁ → E₁ := fun g x => (ec.symm (T (ec (g, x)))).2 with hR
    have hfst : ∀ p : G × E₁, (ec.symm (T (ec p))).1 = p.1 + c := by
      intro p
      have hmem : T (ec p) - T 0 - ec p ∈ E₁ := by
        simpa only [zero_add] using hTk 0 0 (ec p) (h0 ▸ Submodule.mem_top)
      have := hsym1 _ hmem
      rw [map_sub, map_sub, ContinuousLinearEquiv.symm_apply_apply, Prod.fst_sub,
        Prod.fst_sub, sub_sub, sub_eq_zero] at this
      rw [this, add_comm]
    have hRc : ∀ g, Continuous (R g) := fun g =>
      continuous_snd.comp (ec.symm.continuous.comp (hT.comp (ec.continuous.comp
        (Continuous.prodMk_right g))))
    have hRk : ∀ g k (x : E₁), ∀ y ∈ Fil' k, R g (x + y) - R g x - y ∈ Fil' (k + 1) := by
      intro g k x y hy
      have hD := hTk (k + 1) (ec (g, x)) (y : E) hy
      have hD1 : T (ec (g, x) + y) - T (ec (g, x)) - y ∈ E₁ :=
        hanti (by omega : 1 ≤ k + 1 + 1) hD
      have heq : ec (g, x + y) = ec (g, x) + y := by
        rw [hec, hec]; push_cast; abel
      have key : R g (x + y) - R g x - y = ⟨_, hD1⟩ := by
        have h2 := hsym2 ⟨_, hD1⟩
        simp only [map_sub] at h2
        have h3 := congrArg Prod.snd h2
        simp only [Prod.snd_sub, hsym2 y] at h3
        simp only [hR, heq]
        exact h3
      rw [key]
      exact hD
    have hS : (fun p : G × E₁ => ec.symm (T (ec p))) = fun p => (p.1 + c, R p.1 p.2) :=
      funext fun p => Prod.ext (hfst p) rfl
    -- `S` preserves a product Haar measure
    have hRu : Continuous (Function.uncurry R) :=
      continuous_snd.comp (ec.symm.continuous.comp (hT.comp ec.continuous))
    set m : Measure (G × E₁) := (addHaar : Measure G).prod (addHaar : Measure E₁)
    have hSm : MeasurePreserving (fun p : G × E₁ => ec.symm (T (ec p))) m m := by
      rw [hS]
      exact (measurePreserving_add_right (addHaar : Measure G) c).skew_product
        hRu.measurable (Filter.Eventually.of_forall fun g =>
          (ih (E := E₁) Fil' hanti' h0' hn' (hRc g) (hRk g) addHaar).map_eq)
    -- transport to `μ`
    set ν : Measure (G × E₁) := μ.map ec.symm
    have : ν.IsAddHaarMeasure := ec.symm.isAddHaarMeasure_map μ
    have hν : ν = addHaarScalarFactor ν m • m := isAddLeftInvariant_eq_smul ν m
    have hSν : MeasurePreserving (fun p : G × E₁ => ec.symm (T (ec p))) ν ν := by
      refine ⟨hSm.measurable, ?_⟩
      rw [hν, Measure.map_smul, hSm.map_eq]
      exact hSm.measurable.aemeasurable
    have h1 : MeasurePreserving ec.symm μ ν := ⟨ec.symm.continuous.measurable, rfl⟩
    have h2 : MeasurePreserving ec ν μ := by
      refine ⟨ec.continuous.measurable, ?_⟩
      rw [Measure.map_map ec.continuous.measurable ec.symm.continuous.measurable]
      simp
    convert (h2.comp hSν).comp h1 using 1
    funext x
    simp

/-- `measurePreserving_of_filtration` for a finite-dimensional Hausdorff topological vector space
(for example a subspace of an algebra with its module topology): transport through a continuous
linear equivalence with `Fin d → 𝕜`. -/
theorem measurePreserving_of_filtration_of_t2 {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (Fil : ℕ → Submodule 𝕜 E) (hanti : Antitone Fil) (h0 : Fil 0 = ⊤)
    (hn : Fil n = ⊥) {T : E → E} (hT : Continuous T)
    (hTk : ∀ k x, ∀ y ∈ Fil k, T (x + y) - T x - y ∈ Fil (k + 1))
    (μ : Measure E) [μ.IsAddHaarMeasure] : MeasurePreserving T μ μ := by
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  let e : E ≃L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) :=
    (Module.finBasis 𝕜 E).equivFun.toContinuousLinearEquiv
  let : MeasurableSpace (Fin (Module.finrank 𝕜 E) → 𝕜) := borel _
  have : BorelSpace (Fin (Module.finrank 𝕜 E) → 𝕜) := ⟨rfl⟩
  set Fil' : ℕ → Submodule 𝕜 (Fin (Module.finrank 𝕜 E) → 𝕜) :=
    fun k => (Fil k).map (e : E →ₗ[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜)) with hFil'
  have hanti' : Antitone Fil' := fun a b hab => Submodule.map_mono (hanti hab)
  have h0' : Fil' 0 = ⊤ := by
    simp only [hFil', h0, Submodule.map_top]
    exact LinearMap.range_eq_top.2 e.surjective
  have hn' : Fil' n = ⊥ := by simp only [hFil', hn, Submodule.map_bot]
  set T' := fun x => e (T (e.symm x)) with hT'
  have hTc : Continuous T' := e.continuous.comp (hT.comp e.symm.continuous)
  have hTk' : ∀ k x, ∀ y ∈ Fil' k, T' (x + y) - T' x - y ∈ Fil' (k + 1) := by
    rintro k x _ ⟨y, hy, rfl⟩
    refine ⟨_, hTk k (e.symm x) y hy, ?_⟩
    simp [hT', map_add]
  set ν : Measure (Fin (Module.finrank 𝕜 E) → 𝕜) := μ.map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hS := measurePreserving_of_filtration n Fil' hanti' h0' hn' hTc hTk' ν
  have h1 : MeasurePreserving e μ ν := ⟨e.continuous.measurable, rfl⟩
  have h2 : MeasurePreserving e.symm ν μ := by
    refine ⟨e.symm.continuous.measurable, ?_⟩
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  convert (h2.comp hS).comp h1 using 1
  funext x
  simp [hT']

end MeasureTheory
