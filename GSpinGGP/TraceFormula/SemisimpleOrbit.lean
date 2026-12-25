/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodDomainSat
import GSpinGGP.Foundations.SemisimpleTaylor

/-!
# Conjugacy classes of semisimple elements are locally cut out by a polynomial

Let `P ∈ F[X]` be squarefree.  Near a root `y₀ ∈ G(F)` of `P`, the roots of `P` in `G(F)` are the
`h y₀ h⁻¹` with `h` near `1` (`GGPData.eventually_eq_conj_of_aeval_eq_zero`).  Since `y₀` is
semisimple, `1 − Ad y₀` is injective on `𝔤/𝔤_{y₀}`, so every `g` near `y₀` is `h y h⁻¹` with `h`
near `1` and `y` near `y₀` commuting with `y₀`; if `P(g) = 0` then `P(y) = 0`, and `y = y₀` because
`P'(y₀)` is invertible.

With `P` the minimal polynomial of a semisimple `x`, this gives the properness of the orbit map of
`x` (`GGPData.exists_isCompact_conj_mem`, `TraceFormula/WeightedOrbital.lean`) without the
closedness of geometric conjugacy classes or the finiteness of Galois cohomology.
-/

noncomputable section

open Filter Topology Polynomial

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `η_s^G(s) ≠ 0` for `s ∈ G(F)` semisimple: `1 − Ad s` is injective on `𝔤/𝔤_s`. -/
private theorem descentJac_self_ne_zero {s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) :
    descentJac d.lie (s : d.ambientˣ) (s : d.ambientˣ) ≠ 0 := by
  obtain ⟨S, -, hsS, -, hS⟩ := exists_isOpen_descentJac_ne_zero d.lie hs
  exact hS _ hsS (Commute.refl _) fun X hX => d.conj_mem_lie s hX

/-- **The roots of a squarefree polynomial `P` in `G(F)` are locally one conjugacy class**: if
`P(y₀) = 0`, every `g ∈ G(F)` near `y₀` with `P(g) = 0` is `h y₀ h⁻¹` with `h` in a prescribed
neighbourhood `N` of `1`. -/
theorem eventually_eq_conj_of_aeval_eq_zero {P : F[X]} (hP : Squarefree P) {y₀ : ↥d.G}
    (hy₀ : aeval ((y₀ : d.ambientˣ) : d.ambient) P = 0) {N : Set ↥d.G} (hN : N ∈ 𝓝 (1 : ↥d.G)) :
    ∀ᶠ g : ↥d.G in 𝓝 y₀, aeval ((g : d.ambientˣ) : d.ambient) P = 0 →
      ∃ h ∈ N, g = h * y₀ * h⁻¹ := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have := t2Space_of_moduleTopology F d.ambient
  have := IsModuleTopology.toContinuousSMul F d.ambient
  let ι : ↥d.G → d.ambient := fun g => ((g : d.ambientˣ) : d.ambient)
  have hι : Continuous ι := Units.continuous_val.comp continuous_subtypeVal
  -- `y₀` is the only root of `P` commuting with `y₀` in an open neighbourhood `O` of `y₀`
  have hroot : ∀ᶠ a in 𝓝 (ι y₀), Commute (ι y₀) a → aeval a P = 0 → a = ι y₀ := by
    have ht : Tendsto (fun a => a - ι y₀) (𝓝 (ι y₀)) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 tendsto_id
    filter_upwards [ht.eventually (eventually_eq_zero_of_aeval_add_eq_zero P hy₀
      (isUnit_aeval_derivative_of_squarefree hP hy₀))] with a ha hc ha0
    exact sub_eq_zero.1 (ha (hc.sub_right (Commute.refl _)) (by rwa [add_sub_cancel]))
  obtain ⟨O, hO, hOo, hy₀O⟩ := eventually_nhds_iff.1 hroot
  -- apply the local surjectivity of conjugation to `Ω = Z_G(y₀)(F) ∩ O`
  let Ω : Set ↥d.G := {y | y * y₀ = y₀ * y ∧ ι y ∈ O}
  have hΩo : IsOpen (Subtype.val ⁻¹' Ω : Set ↥(Subgroup.centralizer {y₀})) := by
    convert hOo.preimage (hι.comp continuous_subtypeVal) using 1
    ext c
    exact and_iff_right (Subgroup.mem_centralizer_singleton_iff.1 c.property)
  filter_upwards [eventually_conj_mem_nhds_of_descentJac_lie_ne_zero (Ω := Ω)
    (fun y hy => hy.1) hΩo (y₀ := y₀) ⟨rfl, hy₀O⟩
    (descentJac_self_ne_zero (isSS_of_aeval_eq_zero hP hy₀)) hN] with g hg hg0
  obtain ⟨h, hhN, y, ⟨hyc, hyO⟩, rfl⟩ := hg
  have hy0 : aeval (ι y) P = 0 := aeval_eq_zero_of_aeval_conj (h : d.ambientˣ) hg0
  have hy : y = y₀ := Subtype.ext (Units.ext (hO _ hyO (congrArg ι hyc).symm hy0))
  exact ⟨h, hhN, by rw [hy]⟩

end GGPData

end GSpinGGP
