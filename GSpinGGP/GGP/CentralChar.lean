/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Triple
import GSpinGGP.Foundations.UnitarySchur

/-!
# The central character of an irreducible tempered representation

For an irreducible unitary representation `π` of `G(F)`, Schur's lemma (`schur_central`, Dixmier)
gives a continuous unitary character of the split centre `A_G(F) ⊆ Z_G(F)`
(`CentralCharOn.ofScalars`, for any nonzero representation of `A_G(F)` by scalars).
When `π` is tempered and trivial on `A_{G,H}(F)`, this yields a `CentralCharOn d`
(`centralCharOf`, Thesis §3.1.2 and §7.1) with `IsTempCC d (centralCharOf d π hπ h1) π`
(`centralCharOf_spec`).
-/

noncomputable section

namespace GSpinGGP

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- `π` has *some* central character on `A_G(F)`: Schur's lemma (`schur_central`, Dixmier) for
the centre of `G(F)`, restricted to `A_G(F) ⊆ Z_G(F)` (`AG_le_center`). -/
theorem exists_hasCentralChar_AG (π : UnitaryRep ↥d.G) (hπ : π.IsIrreducible) :
    ∃ c : ↥d.AG → ℂ, HasCentralChar π d.AG c := by
  obtain ⟨χ, hχ⟩ := schur_central π hπ
  exact ⟨fun a => χ ⟨a, d.AG_le_center a.property⟩, fun a => hχ ⟨a, d.AG_le_center a.property⟩⟩

/-- The scalar by which `A_G(F)` acts in an irreducible `π` (chosen; `0` if `π` is reducible). -/
def centralScalar (π : UnitaryRep ↥d.G) : ↥d.AG → ℂ := by
  classical
  exact if hπ : π.IsIrreducible then (exists_hasCentralChar_AG d π hπ).choose else 0

theorem hasCentralChar_centralScalar (π : UnitaryRep ↥d.G) (hπ : π.IsIrreducible) :
    HasCentralChar π d.AG (centralScalar d π) := by
  classical
  unfold centralScalar
  rw [dite_eq_left_of_eq_true (eq_true hπ)]
  exact (exists_hasCentralChar_AG d π hπ).choose_spec

section Scalars

variable {d}

/-- **A representation of `A_G(F)` by scalars, trivial on `A_{G,H}(F)`, as a `CentralCharOn d`**:
on a nonzero space the scalars are unitary, multiplicative and continuous.  Unified: every local
field. -/
def CentralCharOn.ofScalars (π : UnitaryRep ↥d.AG) [Nontrivial π.H] {z : ↥d.AG → ℂ}
    (h : ∀ a, π.ρ a = z a • 1) (h1 : ∀ a (ha : a ∈ d.AGH), π.ρ ⟨a, d.AGH_le_AG ha⟩ = 1) :
    CentralCharOn d :=
  have hz : HasCentralChar π ⊤ fun a => z a := fun a => h a
  { toHom :=
      { toFun := fun a => ⟨z a, mem_sphere_zero_iff_norm.2 (hz.norm_eq_one ⟨a, trivial⟩)⟩
        map_one' := Circle.ext hz.map_one
        map_mul' := fun a b => Circle.ext (hz.mul ⟨a, trivial⟩ ⟨b, trivial⟩) }
    continuous := Continuous.subtype_mk
      (hz.continuous.comp (continuous_id.subtype_mk fun _ => trivial)) _
    trivial_AGH := fun a ha => Circle.ext <| by
      obtain ⟨v, hv⟩ := exists_ne (0 : π.H)
      have h2 := congrArg (fun T : π.H →L[ℂ] π.H => T v) ((h _).symm.trans (h1 a ha))
      exact smul_left_injective ℂ hv (h2.trans (one_smul ℂ v).symm) }

/-- A representation of `A_G(F)` by scalars, trivial on `A_{G,H}(F)`, is given by a
`CentralCharOn d`; the space may be zero.  Unified: every local field. -/
theorem exists_centralCharOn_of_forall (π : UnitaryRep ↥d.AG) (h : ∀ a, ∃ z : ℂ, π.ρ a = z • 1)
    (h1 : ∀ a (ha : a ∈ d.AGH), π.ρ ⟨a, d.AGH_le_AG ha⟩ = 1) :
    ∃ χ : CentralCharOn d, ∀ a, π.ρ a = (χ.toHom a : ℂ) • 1 := by
  choose z hz using h
  rcases subsingleton_or_nontrivial π.H with hH | hH
  · exact ⟨.one d, fun a => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
  · exact ⟨.ofScalars π hz h1, hz⟩

end Scalars

open Classical in
/-- **The central character of an irreducible tempered `π`, trivial on `A_{G,H}(F)`, as a
`CentralCharOn d`** (Thesis §3.1.2 and §7.1).  Its values are the
scalars of Schur's lemma (`schur_central`), which are unitary (`π` is unitary), multiplicative and
continuous (strong continuity of `π`); it is trivial on `A_{G,H}(F)` by hypothesis.  (Temperedness
includes irreducibility; without it the construction would fall back to the trivial character.) -/
def centralCharOf (π : UnitaryRep ↥d.G) (hπ : IsTempered π)
    (h1 : IsTrivialOn π (d.AGH : Set ↥d.G)) : CentralCharOn d :=
  have : Nontrivial (π.comap d.AG.subtype continuous_subtypeVal).H := hπ.1.1
  .ofScalars (π.comap d.AG.subtype continuous_subtypeVal)
    (hasCentralChar_centralScalar d π hπ.1) h1

end LocalField

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- `π` lies in `Temp(G, η)` for `η = centralCharOf π`: it is tempered with central character `η`
on `A_G(F)`. -/
theorem centralCharOf_spec (π : UnitaryRep ↥d.G) (hπ : IsTempered π)
    (h1 : IsTrivialOn π (d.AGH : Set ↥d.G)) :
    IsTempCC d (centralCharOf d π hπ h1) π := by
  refine ⟨hπ, ?_⟩
  have hirr : π.IsIrreducible := hπ.1
  exact hasCentralChar_centralScalar d π hirr

end PAdic

end GSpinGGP
