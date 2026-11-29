/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ThetaF
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

/-!
# The kernel of a central character is open

A continuous character `χ : A_G(F) → S¹` of the split centre is trivial on an open subgroup:
`ker χ` is open in `A_G(F)` (`CentralCharOn.isOpen_ker`).  The circle has no small subgroups
(it embeds in `ℂˣ`, `TauCeti.hasNoSmallSubgroups_units`), so `χ` restricted to the compact open,
totally disconnected subgroup `A_G(F) ∩ ker H_G` has open kernel
(`ContinuousMonoidHom.isOpen_ker_of_hasNoSmallSubgroups`).

Consequences: `ker χ` contains a compact open subgroup of `A_G(F)`
(`CentralCharOn.exists_compact_open_le_ker`), and `χ ∘ exp = 1` near `0` on any subspace that
`exp` maps into `A_G(F)`.  This is what makes `χ`-equivariant functions on `G(F)` locally
invariant under `A_G(F)`, as used when a test function on `G(F)` is built from one on `𝔤⁰(F)` and
a cut-off on `A_G(F)`.
-/

noncomputable section

open Topology Filter

namespace GSpinGGP

/-- **The circle has no small subgroups** (it is a subgroup of `ℂˣ` with the induced topology). -/
theorem hasNoSmallSubgroups_circle : TauCeti.HasNoSmallSubgroups Circle := by
  refine (TauCeti.hasNoSmallSubgroups_units ℂ).of_injective Circle.toUnits ?_ ?_
  · refine Continuous.continuousAt (Units.continuous_iff.mpr ⟨?_, ?_⟩)
    · exact continuous_subtypeVal
    · have : (fun z : Circle => ((Circle.toUnits z)⁻¹ : ℂˣ).val) = fun z => ((z⁻¹ : Circle) : ℂ) := by
        funext z; simp [Circle.toUnits]; rfl
      rw [this]
      exact continuous_subtypeVal.comp continuous_inv
  · intro z w h
    exact Circle.ext (congrArg Units.val h)

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace CentralCharOn

variable {d : GGPData F} (χ : CentralCharOn d)

/-- **`ker χ` is open in `A_G(F)`** for every continuous character `χ` of `A_G(F)`. -/
theorem isOpen_ker : IsOpen (χ.toHom.ker : Set ↥d.AG) := by
  set K : Subgroup ↥d.AG := d.hcA.ker
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp d.isCompact_ker_hcA
  have : TotallyDisconnectedSpace ↥K := inferInstance
  let f : ↥K →ₜ* Circle :=
    { toMonoidHom := χ.toHom.comp K.subtype
      continuous_toFun := χ.continuous.comp continuous_subtypeVal }
  have hf := f.isOpen_ker_of_hasNoSmallSubgroups hasNoSmallSubgroups_circle
  -- `ker χ ⊇ ker (χ|_K)`, which is open in the open subgroup `K`
  have hopen : IsOpen (Subtype.val '' (f.ker : Set ↥K)) :=
    d.isOpen_ker_hcA.isOpenMap_subtypeVal _ hf
  refine Subgroup.isOpen_mono (H₁ := (f.ker).map K.subtype) ?_ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact hk
  · exact hopen

/-- `ker χ` contains a compact open subgroup of `A_G(F)`: `ker χ ∩ (A_G(F) ∩ ker H_G)`. -/
theorem exists_compact_open_le_ker :
    ∃ K : Subgroup ↥d.AG, IsCompact (K : Set ↥d.AG) ∧ IsOpen (K : Set ↥d.AG) ∧ K ≤ χ.toHom.ker := by
  set K : Subgroup ↥d.AG := χ.toHom.ker ⊓ d.hcA.ker
  have hKo : IsOpen (K : Set ↥d.AG) := χ.isOpen_ker.inter d.isOpen_ker_hcA
  exact ⟨K, d.isCompact_ker_hcA.of_isClosed_subset (Subgroup.isClosed_of_isOpen K hKo)
    inf_le_right, hKo, inf_le_left⟩

/-- `χ = 1` near `1`. -/
theorem eventually_eq_one : ∀ᶠ a in 𝓝 (1 : ↥d.AG), χ.toHom a = 1 :=
  χ.isOpen_ker.mem_nhds χ.toHom.ker.one_mem

end CentralCharOn

end GSpinGGP
