/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Triple
import GSpinGGP.Foundations.UnitarySchur

/-!
# The central character of an irreducible tempered representation

For an irreducible unitary representation `π` of `G(F)`, Schur's lemma (`schur_central`, Dixmier)
gives a continuous unitary character of the split centre `A_G(F) ⊆ Z_G(F)` (`centralCharHom`).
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

theorem norm_centralScalar (π : UnitaryRep ↥d.G) (hπ : π.IsIrreducible) (a : ↥d.AG) :
    ‖centralScalar d π a‖ = 1 :=
  (hasCentralChar_centralScalar d π hπ).norm_eq_one_of_irreducible hπ a

/-- If `π` is trivial on `A_{G,H}(F)`, its central scalar is `1` there. -/
theorem centralScalar_eq_one_of_mem_AGH (π : UnitaryRep ↥d.G) (hπ : π.IsIrreducible)
    (h1 : IsTrivialOn π (d.AGH : Set ↥d.G)) (a : ↥d.G) (ha : a ∈ d.AGH) :
    centralScalar d π ⟨a, d.AGH_le_AG ha⟩ = 1 := by
  have := hπ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.H)
  have hc := hasCentralChar_centralScalar d π hπ ⟨a, d.AGH_le_AG ha⟩
  have h2 : π.ρ a = 1 := h1 a ha
  have h3 : (centralScalar d π ⟨a, d.AGH_le_AG ha⟩ • (1 : π.H →L[ℂ] π.H)) v =
      (1 : π.H →L[ℂ] π.H) v := by
    rw [← hc]; exact congrArg (fun T : π.H →L[ℂ] π.H => T v) h2
  simp at h3
  exact smul_left_injective ℂ hv (h3.trans (one_smul ℂ v).symm)

/-- The central character of an irreducible `π` on `A_G(F)` as a continuous homomorphism to the
unit circle: the scalars of Schur's lemma are unitary, multiplicative and continuous. -/
def centralCharHom (π : UnitaryRep ↥d.G) (hirr : π.IsIrreducible) : ↥d.AG →* Circle where
  toFun a := ⟨centralScalar d π a, by
    simp [Submonoid.unitSphere, norm_centralScalar d π hirr a]⟩
  map_one' := by
    have := hirr.1
    exact Circle.ext ((hasCentralChar_centralScalar d π hirr).map_one)
  map_mul' a b :=
    Circle.ext ((hasCentralChar_centralScalar d π hirr).mul_of_irreducible hirr a b)

@[simp] theorem coe_centralCharHom (π : UnitaryRep ↥d.G) (hirr : π.IsIrreducible) (a : ↥d.AG) :
    ((centralCharHom d π hirr a : Circle) : ℂ) = centralScalar d π a := rfl

theorem continuous_centralCharHom (π : UnitaryRep ↥d.G) (hirr : π.IsIrreducible) :
    Continuous (centralCharHom d π hirr) :=
  Continuous.subtype_mk ((hasCentralChar_centralScalar d π hirr).continuous_of_irreducible hirr) _

open Classical in
/-- **The central character of an irreducible tempered `π`, trivial on `A_{G,H}(F)`, as a
`CentralCharOn d`** (Thesis §3.1.2 and §7.1).  Its values are the
scalars of Schur's lemma (`schur_central`), which are unitary (`π` is unitary), multiplicative and
continuous (strong continuity of `π`); it is trivial on `A_{G,H}(F)` by hypothesis.  (Temperedness
includes irreducibility; without it the construction would fall back to the trivial character.) -/
def centralCharOf (π : UnitaryRep ↥d.G) (hπ : IsTempered π)
    (h1 : IsTrivialOn π (d.AGH : Set ↥d.G)) : CentralCharOn d where
  toHom := centralCharHom d π hπ.1
  continuous := continuous_centralCharHom d π hπ.1
  trivial_AGH a ha := Circle.ext (centralScalar_eq_one_of_mem_AGH d π hπ.1 h1 a ha)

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
