/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodDomainSat
import GSpinGGP.Foundations.SemisimpleOrbitProper

/-!
# Conjugacy classes of semisimple elements are locally cut out by a polynomial

Let `P ∈ F[X]` be squarefree.  Near a root `y₀ ∈ G(F)` of `P`, the roots of `P` in `G(F)` are the
`h y₀ h⁻¹` with `h` near `1` (`GGPData.eventually_eq_conj_of_aeval_eq_zero`): the case of
`G(F) ⊆ (C(W) × C(V))^×` of the general statement in `Foundations/SemisimpleOrbitProper.lean`,
which also gives the properness of the orbit map of a semisimple `x`.
-/

noncomputable section

open Filter Topology Polynomial

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **The roots of a squarefree polynomial `P` in `G(F)` are locally one conjugacy class**: if
`P(y₀) = 0`, every `g ∈ G(F)` near `y₀` with `P(g) = 0` is `h y₀ h⁻¹` with `h` in a prescribed
neighbourhood `N` of `1`. -/
theorem eventually_eq_conj_of_aeval_eq_zero {P : F[X]} (hP : Squarefree P) {y₀ : ↥d.G}
    (hy₀ : aeval ((y₀ : d.ambientˣ) : d.ambient) P = 0) {N : Set ↥d.G} (hN : N ∈ 𝓝 (1 : ↥d.G)) :
    ∀ᶠ g : ↥d.G in 𝓝 y₀, aeval ((g : d.ambientˣ) : d.ambient) P = 0 →
      ∃ h ∈ N, g = h * y₀ * h⁻¹ :=
  GSpinGGP.eventually_eq_conj_of_aeval_eq_zero
    ((eventually_expA_mem_G d).mono fun _ h hY => let ⟨g, hg⟩ := h hY; ⟨g, g.property, hg⟩)
    ((eventually_mem_lie_of_expA_mem d).mono fun _ h g hg => h ⟨g, hg⟩)
    (fun h hh _ hX => d.conj_mem_lie ⟨h, hh⟩ hX) hP hy₀ hN

end GGPData

end GSpinGGP
