/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.RepresentationTheory.Smooth.Admissible

/-!
# Admissibility over a field, written out

`isAdmissible_iff`: a representation over a field is admissible iff it is smooth and `V^K` is
finite-dimensional for every compact open subgroup `K`. This is the definition of Cartier,
*Representations of p-adic groups: a survey*, PSPUM 33 Part 1 (1979), §1.5, Definition 1.2, p. 119,
and of Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, AMS ULS 16
(1999), preface, p. ix.
-/

namespace GSpinGGP.Sanity

/-- Over a field `k`, `ρ` is admissible iff it is smooth and `dim_k V^K < ∞` for every compact open
subgroup `K`. -/
theorem isAdmissible_iff {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} :
    ρ.IsAdmissible ↔ ρ.IsSmooth ∧ ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
      FiniteDimensional k ↥(Representation.invariants (ρ.comp K.subtype)) :=
  Representation.isAdmissible_iff.trans <| and_congr_right fun _ =>
    ⟨fun h K hKo hKc => h ⟨K, hKo⟩ hKc, fun h U hUc => h U U.isOpen hUc⟩

end GSpinGGP.Sanity
