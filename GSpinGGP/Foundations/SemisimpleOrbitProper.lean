/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ConjLocalSurj
import GSpinGGP.Foundations.CosetSpaceTopology
import GSpinGGP.Foundations.ExpHaar
import GSpinGGP.Foundations.SemisimpleTaylor

/-!
# Orbit maps of semisimple elements are proper

Let `A` be a finite-dimensional algebra over a local field `F` and `H ⊆ Aˣ` a locally compact
subgroup with exponential and logarithm onto a Lie subalgebra `𝔥 ⊆ A` near `1`, `𝔥` stable under
`Ad H`.

* `eventually_eq_conj_of_aeval_eq_zero`: for a squarefree `P ∈ F[X]`, near a root `y₀ ∈ H` of `P`
  the roots of `P` in `H` are the `h y₀ h⁻¹` with `h ∈ H` near `1`.  Since `y₀` is semisimple,
  `1 − Ad y₀` is injective on `𝔥/𝔥_{y₀}`, so every `g ∈ H` near `y₀` is `h (y₀ e^Y) h⁻¹` with `h`
  near `1` and `Y ∈ 𝔥_{y₀}` near `0`; if `P(g) = 0` then `P(y₀ e^Y) = 0`, and `y₀ e^Y = y₀` because
  `P'(y₀)` is invertible.
* `exists_isCompact_conj_mem_of_isSS`: for `x ∈ H` semisimple in `A` and `C ⊆ H` compact, the `g`
  with `g⁻¹ x g ∈ C` lie in `Z_H(x) C'` for a compact `C'`.  The proof uses neither the closedness
  of geometric conjugacy classes nor the finiteness of Galois cohomology.

The binder `[IsUltrametricDist F]` comes from the exponential chart; the statements hold over every
local field.
-/

open Filter Topology Polynomial

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]
  {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}

/-- **The roots of a squarefree polynomial `P` in `H` are locally one conjugacy class**: if
`P(y₀) = 0`, every `g ∈ H` near `y₀` with `P(g) = 0` is `h y₀ h⁻¹` with `h` in a prescribed
neighbourhood `N` of `1` in `H`. -/
theorem eventually_eq_conj_of_aeval_eq_zero
    (hexp : ∀ᶠ Y in 𝓝 (0 : A), Y ∈ 𝔥 → ∃ g ∈ H, (g : A) = expA F Y)
    (hlog : ∀ᶠ Y in 𝓝 (0 : A), ∀ g ∈ H, (g : A) = expA F Y → Y ∈ 𝔥)
    (hAd : ∀ h ∈ H, ∀ X ∈ 𝔥, (h : A) * X * ((h⁻¹ : Aˣ) : A) ∈ 𝔥)
    {P : F[X]} (hP : Squarefree P) {y₀ : ↥H} (hy₀ : aeval ((y₀ : Aˣ) : A) P = 0)
    {N : Set ↥H} (hN : N ∈ 𝓝 (1 : ↥H)) :
    ∀ᶠ g : ↥H in 𝓝 y₀, aeval ((g : Aˣ) : A) P = 0 → ∃ h ∈ N, g = h * y₀ * h⁻¹ := by
  have := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  have hemb : IsEmbedding fun g : ↥H => ((g : Aˣ) : A) :=
    (isEmbedding_units_val F (A := A)).comp IsEmbedding.subtypeVal
  -- `y₀` is the only root of `P` commuting with `y₀` near `y₀`
  have hroot : ∀ᶠ a in 𝓝 ((y₀ : Aˣ) : A), Commute ((y₀ : Aˣ) : A) a → aeval a P = 0 →
      a = ((y₀ : Aˣ) : A) := by
    filter_upwards [(tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually
      (eventually_eq_zero_of_aeval_add_eq_zero P hy₀
        (isUnit_aeval_derivative_of_squarefree hP hy₀))] with a ha hc ha0
    exact sub_eq_zero.1 (ha (hc.sub_right (Commute.refl _)) (by rwa [id, add_sub_cancel]))
  obtain ⟨V, hV, hVN⟩ := (hemb.isInducing.nhds_eq_comap (1 : ↥H)) ▸ hN
  filter_upwards [(hemb.continuous.tendsto y₀).eventually
    (eventually_eq_conj_of_descentJac_ne_zero hexp hlog y₀.2 (Commute.refl _) (hAd y₀ y₀.2)
      (descentJac_self_ne_zero (isSS_of_aeval_eq_zero hP hy₀) (hAd y₀ y₀.2)) hroot hV)]
    with g hg hg0
  obtain ⟨h, hh, hhV, y, -, hyc, hyO, e⟩ := hg g g.2 rfl
  have hy : y = y₀ := Units.ext (hyO hyc.symm (aeval_eq_zero_of_aeval_conj h
    (by rw [← Units.val_mul, ← Units.val_mul, ← e]; exact hg0)))
  exact ⟨⟨h, hh⟩, hVN hhV, Subtype.ext (by rw [e, hy]; rfl)⟩

/-- **The orbit map of a semisimple element is proper**: for `x ∈ H` semisimple in `A` and `C ⊆ H`
compact, the `g ∈ H` with `g⁻¹ x g ∈ C` lie in `Z_H(x) C'` for a compact `C' ⊆ H`.

The conjugates of `x` are roots of its minimal polynomial `P`, which is squarefree; near a root
`y₀` of `P` the roots of `P` are the `h y₀ h⁻¹` with `h` in a compact neighbourhood of `1`
(`eventually_eq_conj_of_aeval_eq_zero`), and near any other point there are none; conclude by
`exists_isCompact_of_locally_conj`. -/
theorem exists_isCompact_conj_mem_of_isSS [LocallyCompactSpace ↥H]
    (hexp : ∀ᶠ Y in 𝓝 (0 : A), Y ∈ 𝔥 → ∃ g ∈ H, (g : A) = expA F Y)
    (hlog : ∀ᶠ Y in 𝓝 (0 : A), ∀ g ∈ H, (g : A) = expA F Y → Y ∈ 𝔥)
    (hAd : ∀ h ∈ H, ∀ X ∈ 𝔥, (h : A) * X * ((h⁻¹ : Aˣ) : A) ∈ 𝔥)
    {x : ↥H} (hx : IsSS F ((x : Aˣ) : A)) {C : Set ↥H} (hC : IsCompact C) :
    ∃ C' : Set ↥H, IsCompact C' ∧
      ∀ g : ↥H, g⁻¹ * x * g ∈ C → ∃ c ∈ Subgroup.centralizer {x}, ∃ c' ∈ C', g = c * c' := by
  have := isTopologicalRing_of_moduleTopology F A
  have := t2Space_of_moduleTopology F A
  have := IsModuleTopology.toContinuousSMul F A
  set P := minpoly F ((x : Aˣ) : A)
  have hP : Squarefree P := (isSS_iff_squarefree_minpoly _).1 hx
  -- conjugates of `x` are roots of `P`
  have hconj : ∀ g : ↥H, aeval (((g⁻¹ * x * g : ↥H) : Aˣ) : A) P = 0 :=
    fun g => aeval_eq_zero_of_aeval_conj (g : Aˣ) (by
      have e : ((g : Aˣ) : A) * (((g⁻¹ * x * g : ↥H) : Aˣ) : A) * (((g : Aˣ)⁻¹ : Aˣ) : A) =
          ((x : Aˣ) : A) := by simp [mul_assoc]
      rw [e]; exact minpoly.aeval F _)
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds (1 : ↥H)
  refine exists_isCompact_of_locally_conj hC fun y₀ _ => ?_
  by_cases hy₀ : aeval ((y₀ : Aˣ) : A) P = 0
  · refine ⟨N, hNc, ?_⟩
    filter_upwards [eventually_eq_conj_of_aeval_eq_zero hexp hlog hAd hP hy₀ hN] with y hy g hg
    subst hg
    exact hy (hconj g)
  · have hc : Continuous fun y : ↥H => aeval ((y : Aˣ) : A) P :=
      (Polynomial.continuous_aeval P).comp (Units.continuous_val.comp continuous_subtypeVal)
    refine ⟨∅, isCompact_empty, ?_⟩
    filter_upwards [hc.continuousAt.eventually_ne hy₀] with y hy g hg
    subst hg
    exact absurd (hconj g) hy

end GSpinGGP
