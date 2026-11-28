/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.NilpotentConj
import GSpinGGP.Foundations.FiltrationHaar
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# The exponential of a unipotent group and its Haar measure

Let `A` be an associative `ℚ`-algebra with a ring topology, `𝔫` a subspace of `A` whose elements
are killed by a common power, and `j : 𝒰 →* Aˣ` a topological embedding of a group `𝒰` whose image
consists of unipotent elements with the same bound.  Suppose that `exp` maps `𝔫` into `j(𝒰)` and
`log` maps `j(𝒰)` into `𝔫` (`IsNilpotent.exp`, `IsNilpotent.log`: finite sums).

* `exists_homeomorph_exp_of_unipotent`: `exp : 𝔫 → 𝒰` is a homeomorphism with inverse `log`.
* `isMulLeftInvariant_map_of_unipotent`, `isHaarMeasure_map_of_unipotent`: if moreover `𝔫` lies in
  the weight `≥ 1` part of a finite decreasing multiplicative filtration of `A`, the image under
  `exp` of an additive Haar measure of `𝔫` is a Haar measure of `𝒰`.  Left translation by
  `e^{N₀}` reads `N ↦ log(e^{N₀} e^N)` in exponential coordinates, which is triangular for the
  filtration (`log_exp_mul_exp_add_sub_mem_of_filtration`), hence preserves additive Haar measure
  (`MeasureTheory.measurePreserving_of_filtration_of_t2`).
* `isAddHaarMeasure_map_symm_of_unipotent`: conversely, a Haar measure of `𝒰` read in exponential
  coordinates is an additive Haar measure of `𝔫` (`𝒰` second countable).

This is the standard description of the Haar measure of a unipotent group over a field of
characteristic `0` (e.g. Bourbaki, *Groupes et algèbres de Lie*, Ch. III §6.4; Waldspurger 2010
§1.2 uses it to transport measures between `𝔲(F)` and `U(F)`).
-/

noncomputable section

open IsNilpotent MeasureTheory Topology

namespace GSpinGGP

variable {A : Type*} [Ring A] [Algebra ℚ A]
  [TopologicalSpace A] [IsTopologicalRing A] {𝒰 : Type*} [Group 𝒰] [TopologicalSpace 𝒰]

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The inverse of a unit whose value is `e^N` is `e^{−N}` (`N` nilpotent). -/
theorem Units.val_inv_eq_exp_neg {u : Aˣ} {N : A} (hN : IsNilpotent N) (hu : (u : A) = exp N) :
    ((u⁻¹ : Aˣ) : A) = exp (-N) := by
  rw [← mul_one ((u⁻¹ : Aˣ) : A), ← exp_mul_exp_neg_self hN, ← hu, ← mul_assoc, Units.inv_mul,
    one_mul]

/-- **`exp : 𝔫 → 𝒰` is a homeomorphism with inverse `log`**, for a subspace `𝔫` of nilpotent
elements and a group `𝒰` of unipotent elements (embedded in `Aˣ`) with a common nilpotency bound,
`exp(𝔫) ⊆ 𝒰` and `log(𝒰) ⊆ 𝔫`. -/
theorem exists_homeomorph_exp_of_unipotent {R : Type*} [Ring R] [Module R A] (𝔫 : Submodule R A) (j : 𝒰 →* Aˣ)
    (hj : IsEmbedding j) {n : ℕ} (hn : ∀ N ∈ 𝔫, N ^ n = 0) (hU : ∀ u, ((j u : A) - 1) ^ n = 0)
    (hexp : ∀ N ∈ 𝔫, ∃ u, (j u : A) = exp N) (hlog : ∀ u, log (j u : A) ∈ 𝔫) :
    ∃ e : ↥𝔫 ≃ₜ 𝒰, (∀ N, (j (e N) : A) = exp (N : A)) ∧
      ∀ u, ((e.symm u : ↥𝔫) : A) = log (j u : A) := by
  choose f hf using fun N : ↥𝔫 => hexp N N.2
  have hinv : ∀ N : ↥𝔫, ((j (f N))⁻¹ : Aˣ) = exp (-(N : A)) := fun N =>
    Units.val_inv_eq_exp_neg ⟨n, hn N N.2⟩ (hf N)
  have hcf : Continuous f := by
    rw [hj.continuous_iff, Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have : (Units.val ∘ j ∘ f) = fun N : ↥𝔫 => exp (N : A) := funext hf
      rw [this]
      exact (continuousOn_exp n).comp_continuous continuous_subtypeVal fun N => hn N N.2
    · simp only [Function.comp_apply, hinv]
      exact (continuousOn_exp n).comp_continuous continuous_subtypeVal.neg
        fun N => hn _ (𝔫.neg_mem N.2)
  refine ⟨{
    toFun := f
    invFun := fun u => ⟨log (j u : A), hlog u⟩
    left_inv := fun N => Subtype.ext (by simp only [hf]; exact log_exp ⟨n, hn N N.2⟩)
    right_inv := fun u => hj.injective (Units.ext (by
      simp only [hf]; exact exp_log ⟨n, hU u⟩))
    continuous_toFun := hcf
    continuous_invFun := ?_ }, hf, fun u => rfl⟩
  refine Continuous.subtype_mk ?_ _
  exact (continuousOn_log n).comp_continuous (Units.continuous_val.comp hj.continuous) hU

section Haar

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [LocallyCompactSpace 𝕜]
  [Algebra 𝕜 A] [IsScalarTower ℚ 𝕜 A] [ContinuousSMul 𝕜 A] [T2Space A] [FiniteDimensional 𝕜 A]
  [IsTopologicalGroup 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰]

/-- **Left translation in exponential coordinates preserves additive Haar measure**, hence the
image under `exp` of an additive Haar measure of `𝔫` is left invariant on `𝒰`.  Hypotheses: those
of `exists_homeomorph_exp_of_unipotent` (with `e` the homeomorphism), and a decreasing
multiplicative filtration `I` of `A` with `𝔫 ⊆ I 1` and `I m = 0`. -/
theorem isMulLeftInvariant_map_of_unipotent
    (𝔫 : Submodule 𝕜 A) [MeasurableSpace ↥𝔫] [BorelSpace ↥𝔫]
    (j : 𝒰 →* Aˣ) {n : ℕ} (hn : ∀ N ∈ 𝔫, N ^ n = 0) (hU : ∀ u, ((j u : A) - 1) ^ n = 0)
    (e : ↥𝔫 ≃ₜ 𝒰) (he : ∀ N, (j (e N) : A) = exp (N : A))
    (he' : ∀ u, ((e.symm u : ↥𝔫) : A) = log (j u : A))
    (I : ℤ → Submodule 𝕜 A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    (h𝔫 : 𝔫 ≤ I 1) (m : ℕ) (hm : I m = ⊥) (μ : Measure ↥𝔫) [μ.IsAddHaarMeasure] :
    (μ.map e).IsMulLeftInvariant := by
  have hnil : ∀ N ∈ 𝔫, IsNilpotent N := fun N hN => ⟨n, hn N hN⟩
  refine ⟨fun u₀ => ?_⟩
  set N₀ : ↥𝔫 := e.symm u₀
  have hu₀ : (j u₀ : A) = exp (N₀ : A) := by rw [← he, Homeomorph.apply_symm_apply]
  set T : ↥𝔫 → ↥𝔫 := fun N => e.symm (u₀ * e N)
  have hTc : Continuous T := e.symm.continuous.comp (continuous_const.mul e.continuous)
  have hTv : ∀ N : ↥𝔫, (T N : A) = log (exp (N₀ : A) * exp (N : A)) := fun N => by
    simp only [T, he', map_mul, Units.val_mul, hu₀, he]
  -- the filtration of `𝔫`
  set Fil : ℕ → Submodule 𝕜 ↥𝔫 := fun k => (I ((k : ℤ) + 1)).comap 𝔫.subtype
  have hFanti : Antitone Fil := fun a b hab x hx =>
    hanti (by omega) hx
  have hF0 : Fil 0 = ⊤ := by
    ext x; simpa [Fil] using h𝔫 x.2
  have hFm : Fil m = ⊥ := by
    ext x
    simp only [Fil, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot]
    constructor
    · intro hx
      have := hanti (show (m : ℤ) ≤ m + 1 by omega) hx
      rw [hm, Submodule.mem_bot] at this
      exact Subtype.ext this
    · rintro rfl; simp
  have hTk : ∀ k x, ∀ y ∈ Fil k, T (x + y) - T x - y ∈ Fil (k + 1) := by
    intro k x y hy
    change ((T (x + y) - T x - y : ↥𝔫) : A) ∈ I (((k + 1 : ℕ) : ℤ) + 1)
    rw [Submodule.coe_sub, Submodule.coe_sub, hTv, hTv, Submodule.coe_add]
    have hk : (((k + 1 : ℕ) : ℤ) + 1) = ((k : ℤ) + 1) + 1 := by push_cast; ring
    rw [hk]
    have hb : ∀ N : ↥𝔫, IsNilpotent (exp (N₀ : A) * exp (N : A) - 1) := fun N => by
      rw [← hu₀, ← he, ← Units.val_mul, ← map_mul]; exact ⟨n, hU _⟩
    exact log_exp_mul_exp_add_sub_mem_of_filtration I hanti hmul hone (by omega)
      (h𝔫 N₀.2) (h𝔫 x.2) hy (hnil _ N₀.2) (hnil _ x.2) (hnil _ (x + y).2) (hb x) (hb (x + y))
  have hT : MeasurePreserving T μ μ :=
    measurePreserving_of_filtration_of_t2 m Fil hFanti hF0 hFm hTc hTk μ
  have hcomp : (fun u => u₀ * u) ∘ e = e ∘ T := by
    funext N; simp [T]
  rw [Measure.map_map (measurable_const_mul u₀) e.continuous.measurable,
    hcomp, ← Measure.map_map e.continuous.measurable hTc.measurable, hT.map_eq]

/-- **`exp` carries additive Haar measure of `𝔫` to Haar measure of `𝒰`** (hypotheses of
`isMulLeftInvariant_map_of_unipotent`). -/
theorem isHaarMeasure_map_of_unipotent
    (𝔫 : Submodule 𝕜 A) [MeasurableSpace ↥𝔫] [BorelSpace ↥𝔫]
    (j : 𝒰 →* Aˣ) {n : ℕ} (hn : ∀ N ∈ 𝔫, N ^ n = 0) (hU : ∀ u, ((j u : A) - 1) ^ n = 0)
    (e : ↥𝔫 ≃ₜ 𝒰) (he : ∀ N, (j (e N) : A) = exp (N : A))
    (he' : ∀ u, ((e.symm u : ↥𝔫) : A) = log (j u : A))
    (I : ℤ → Submodule 𝕜 A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    (h𝔫 : 𝔫 ≤ I 1) (m : ℕ) (hm : I m = ⊥) (μ : Measure ↥𝔫) [μ.IsAddHaarMeasure] :
    (μ.map e).IsHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map μ e
    toIsMulLeftInvariant :=
      isMulLeftInvariant_map_of_unipotent 𝔫 j hn hU e he he' I hanti hmul hone h𝔫 m hm μ
    toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }

/-- **A Haar measure of `𝒰` in exponential coordinates is an additive Haar measure of `𝔫`**
(hypotheses of `isMulLeftInvariant_map_of_unipotent`, `𝒰` locally compact and second countable):
`μ_𝒰 ∘ exp` is a positive multiple of the image of any additive Haar measure. -/
theorem isAddHaarMeasure_map_symm_of_unipotent [LocallyCompactSpace 𝒰]
    [SecondCountableTopology 𝒰] (𝔫 : Submodule 𝕜 A) [MeasurableSpace ↥𝔫] [BorelSpace ↥𝔫]
    [LocallyCompactSpace ↥𝔫]
    (j : 𝒰 →* Aˣ) {n : ℕ} (hn : ∀ N ∈ 𝔫, N ^ n = 0) (hU : ∀ u, ((j u : A) - 1) ^ n = 0)
    (e : ↥𝔫 ≃ₜ 𝒰) (he : ∀ N, (j (e N) : A) = exp (N : A))
    (he' : ∀ u, ((e.symm u : ↥𝔫) : A) = log (j u : A))
    (I : ℤ → Submodule 𝕜 A) (hanti : Antitone I)
    (hmul : ∀ a b x y, x ∈ I a → y ∈ I b → x * y ∈ I (a + b)) (hone : (1 : A) ∈ I 0)
    (h𝔫 : 𝔫 ≤ I 1) (m : ℕ) (hm : I m = ⊥) (μU : Measure 𝒰) [μU.IsHaarMeasure] :
    (μU.map e.symm).IsAddHaarMeasure := by
  let μ : Measure ↥𝔫 := Measure.addHaar
  have hH := isHaarMeasure_map_of_unipotent 𝔫 j hn hU e he he' I hanti hmul hone h𝔫 m hm μ
  have hsm := Measure.isMulLeftInvariant_eq_smul μU (μ.map e)
  set c := Measure.haarScalarFactor μU (μ.map e)
  have hc : (c : ENNReal) ≠ 0 := by
    simpa [c] using (Measure.haarScalarFactor_pos_of_isHaarMeasure μU (μ.map e)).ne'
  have e1 : μU.map e.symm = (c : ENNReal) • μ := by
    rw [hsm, Measure.map_smul, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    · simp only [Homeomorph.symm_comp_self, Measure.map_id]
      rfl
    · exact e.symm.continuous.measurable.aemeasurable
  rw [e1]
  exact Measure.IsAddHaarMeasure.smul _ hc ENNReal.coe_ne_top

end Haar

end GSpinGGP
