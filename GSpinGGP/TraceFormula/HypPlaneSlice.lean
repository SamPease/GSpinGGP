/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneQuot
import GSpinGGP.TraceFormula.Interface

/-!
# Invariant neighbourhoods of `A_G(F)` from `SO(V)(F)` when `W` is a hyperbolic plane

When `W` is a hyperbolic plane, `G(F)/A_G(F) ≅ SO(V)(F)` (`toSOV`, kernel `A_G(F)`), so a
neighbourhood of `A_G(F)` in `G(F)` of the kind used for the descent to the Lie algebra
(Thesis §12.4) is the preimage of a neighbourhood of `1` in `SO(V)(F)`:

* `isInvariantClopen_preimage_toSOV`: the preimage under `toSOV` of an open, closed,
  conjugation-invariant subset of `SO(V)(F)` is open, closed, conjugation-invariant and
  `A_G(F)`-stable (`IsInvariantClopen`).
-/

noncomputable section

open Topology

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **Invariant clopen sets of `G(F)` from `SO(V)(F)`** when `W` is a hyperbolic plane: the
preimage under `toSOV` of an open, closed, conjugation-invariant `Ω_V ⊆ SO(V)(F)` is open and
closed (`toSOV` is continuous), conjugation-invariant (`toSOV` is a homomorphism) and
`A_G(F)`-stable (`A_G(F)` is the kernel of `toSOV`, `toSOV_eq_one_iff`). -/
theorem isInvariantClopen_preimage_toSOV (hW : IsHypPlane d.QW) {ΩV : Set ↥d.luoOf.SOV}
    (ho : IsOpen ΩV) (hc : IsClosed ΩV) (hinv : ∀ x g : ↥d.luoOf.SOV, g ∈ ΩV → x * g * x⁻¹ ∈ ΩV) :
    IsInvariantClopen d (d.toSOV ⁻¹' ΩV) := by
  refine ⟨ho.preimage d.continuous_toSOV, hc.preimage d.continuous_toSOV, fun x g hg => ?_,
    fun a g hg => ?_⟩
  · show d.toSOV (x * g * x⁻¹) ∈ ΩV
    rw [map_mul, map_mul, map_inv]
    exact hinv _ _ hg
  · show d.toSOV ((a : ↥d.G) * g) ∈ ΩV
    rw [map_mul, (d.toSOV_eq_one_iff hW).2 a.2, one_mul]
    exact hg

end GGPData

end GSpinGGP
