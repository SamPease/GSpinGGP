/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Atoms of a family of sets

For sets `Ω_m ⊆ X`, `m ∈ M`, and `s : M → Bool`, the *atom* of `s` is
`⋂ m, if s m then Ω_m else (Ω_m)ᶜ`.

* `mem_iInter_ite_compl_iff`: `x` lies in the atom of `s` iff `s m` records whether `x ∈ Ω_m`; so
  the atoms are pairwise disjoint and cover `X`.
* `iInter_ite_compl_of_forall`: a property of sets that is stable under intersections indexed by
  `M` and holds for every `Ω_m` and `(Ω_m)ᶜ` holds for the atoms (for example open and closed, or
  measurable, `M` finite).
-/

namespace GSpinGGP

/-- `x` lies in the atom of `s` iff `s` is the membership pattern of `x`. -/
theorem mem_iInter_ite_compl_iff {X M : Type*} (Ω : M → Set X) [∀ x m, Decidable (x ∈ Ω m)]
    (s : M → Bool) (x : X) :
    x ∈ ⋂ m, (if s m then Ω m else (Ω m)ᶜ) ↔ s = fun m => decide (x ∈ Ω m) := by
  rw [Set.mem_iInter, funext_iff]
  refine forall_congr' fun m => ?_
  cases s m <;> simp

/-- A property stable under intersections indexed by `M` passes from the `Ω_m` and their
complements to the atoms. -/
theorem iInter_ite_compl_of_forall {X M : Type*} {p : Set X → Prop} {Ω : M → Set X}
    (hI : ∀ f : M → Set X, (∀ m, p (f m)) → p (⋂ m, f m)) (hc : ∀ m, p (Ω m)ᶜ)
    (h : ∀ m, p (Ω m)) (s : M → Bool) : p (⋂ m, if s m then Ω m else (Ω m)ᶜ) :=
  hI _ fun m => by split_ifs; exacts [h m, hc m]

end GSpinGGP
