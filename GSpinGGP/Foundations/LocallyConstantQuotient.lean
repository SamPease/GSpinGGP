/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Local constancy through a quotient map

A function `f` on `Y` is locally constant as soon as `f ∘ π` is, for a quotient map
`π : X → Y`: the preimage of any set under `f` is open since its preimage under `π` is.
-/

namespace Topology.IsQuotientMap

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}

/-- **Local constancy descends along quotient maps.** -/
theorem isLocallyConstant_of_comp (hπ : IsQuotientMap π) {f : Y → α}
    (h : IsLocallyConstant (f ∘ π)) : IsLocallyConstant f :=
  fun s => hπ.isOpen_preimage.1 (h s)

/-- `f` is locally constant iff `f ∘ π` is, for a quotient map `π`. -/
theorem isLocallyConstant_comp_iff (hπ : IsQuotientMap π) {f : Y → α} :
    IsLocallyConstant (f ∘ π) ↔ IsLocallyConstant f :=
  ⟨hπ.isLocallyConstant_of_comp, fun h => h.comp_continuous hπ.continuous⟩

end Topology.IsQuotientMap
