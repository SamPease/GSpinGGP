/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieQCScale

/-!
# Sanity checks for `HasCompactSupportModConjLie`

`HasCompactSupportModConjLie θ` (support compact modulo conjugation, Thesis §4.1, `QC_c`) is
satisfied by functions supported in a compact set, e.g. the indicator of a compact set `C`, which
is nonzero as soon as `C` is nonempty, and by the indicator of the conjugation saturation
`Ad(G)·C` of a compact set; the property survives `M_λ`
(`HasCompactSupportModConjLie.lieScale`).
-/

noncomputable section

namespace GSpinGGP.GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- A function vanishing off a compact set has support compact modulo conjugation (`g = 1`). -/
theorem hasCompactSupportModConjLie_of_isCompact {θ : ↥d.lieZero → ℂ} {C : Set ↥d.lieZero}
    (hC : IsCompact C) (hθ : ∀ X, θ X ≠ 0 → X ∈ C) : d.HasCompactSupportModConjLie θ :=
  ⟨C, hC, fun X _ hX => ⟨1, X, hθ X hX, Subtype.ext (by simp)⟩⟩

/-- The indicator of a compact set `C` has support compact modulo conjugation; it is nonzero
when `C` is nonempty. -/
example {C : Set ↥d.lieZero} (hC : IsCompact C) :
    d.HasCompactSupportModConjLie (C.indicator (1 : ↥d.lieZero → ℂ)) :=
  d.hasCompactSupportModConjLie_of_isCompact hC fun X hX => by
    by_contra h
    exact hX (Set.indicator_of_notMem h _)

example {C : Set ↥d.lieZero} {X : ↥d.lieZero} (hX : X ∈ C) :
    C.indicator (1 : ↥d.lieZero → ℂ) ≠ 0 :=
  fun h => by simpa [Set.indicator_of_mem hX] using congrFun h X

/-- The indicator of the conjugation saturation `Ad(G)·C` of a compact set `C` (not compact in
general) has support compact modulo conjugation. -/
example {C : Set ↥d.lieZero} (hC : IsCompact C) :
    d.HasCompactSupportModConjLie
      (Set.indicator {X | ∃ g : ↥d.G, ∃ Y ∈ C, X = d.adLie0 g Y} (1 : ↥d.lieZero → ℂ)) := by
  refine ⟨C, hC, fun X _ hX => ?_⟩
  by_contra h
  exact hX (Set.indicator_of_notMem (s := {X | ∃ g : ↥d.G, ∃ Y ∈ C, X = d.adLie0 g Y})
    (fun hm => h (by simpa using hm)) _)

/-- `M_λ` keeps such functions in the class. -/
example {C : Set ↥d.lieZero} (hC : IsCompact C) {c : F} (hc : c ≠ 0) :
    d.HasCompactSupportModConjLie (GSpinGGP.lieScale c (C.indicator (1 : ↥d.lieZero → ℂ))) :=
  HasCompactSupportModConjLie.lieScale d (d.hasCompactSupportModConjLie_of_isCompact hC
    fun X hX => by
      by_contra h
      exact hX (Set.indicator_of_notMem h _)) hc

end GSpinGGP.GGPData
