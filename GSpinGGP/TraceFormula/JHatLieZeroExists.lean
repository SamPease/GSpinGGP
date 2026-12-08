/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatCentralRestrict
import GSpinGGP.TraceFormula.GermExp
import GSpinGGP.Literature.HarishChandra
import GSpinGGP.GGP.Germs

/-!
# Orbit measures and `ĵ` on `(Z_G(X), 𝔤_X)` and `(Z_G(X), 𝔤⁰_X)`

For `X ∈ 𝔤(F)` semisimple, every nilpotent orbit of `𝔤_X` under `Z_G(X)` carries an orbit measure
and a function `ĵ` (`GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer`): a semisimple
`g ∈ G(F)` with the same commutant as `X` (`exists_commute_iff`) has `Z_G(X) = G_g` and
`𝔤_X = 𝔤_g`, so Harish-Chandra's existence statement (`hc_exists_isOrbitMeasure_isJHat`) applies.

For `X ∈ 𝔤⁰(F)` semisimple, every nilpotent orbit of `𝔤⁰_X` under `Z_G(X)` carries an orbit
measure and a function `ĵ` (`GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`):
`𝔤_X = 𝔷 ⊕ 𝔤⁰_X` with `𝔷` the centre of `𝔤`, Harish-Chandra's existence statement
(`hc_exists_isOrbitMeasure_isJHat`) applies to `(Z_G(X), 𝔤_X)`, and
`exists_isOrbitMeasure_isJHat_of_central_in` passes it to `𝔤⁰_X`.
-/

noncomputable section

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- Orbit measures and `ĵ` exist on `(Z_G(X), 𝔤_X)` for `X ∈ 𝔤(F)` semisimple: Harish-Chandra's
existence statement at a semisimple `g ∈ G(F)` with the same commutant (`exists_commute_iff`). -/
theorem GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer (d : GGPData F)
    (ψ : NontrivialAddChar F) {X : d.ambient} (hX : X ∈ d.lie) (hss : IsSS F X)
    (O : NilOrbit (lieGrpCentralizer d.G X) (lieCentralizer d.lie X)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer d.G X) (lieCentralizer d.lie X) d.bilin ψ O μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer d.G X) (lieCentralizer d.lie X) d.bilin ψ O j := by
  obtain ⟨g, hgss, hcomm⟩ := d.exists_commute_iff hX hss
  have hG : lieGrpCentralizer d.G X = grpCentralizer d.G (g : d.ambientˣ) :=
    (grpCentralizer_eq_lieGrpCentralizer hcomm).symm
  have h𝔤 : lieCentralizer d.lie X = lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) :=
    (lieCentralizer_eq_of_commute_iff hcomm).symm
  exact (exists_isOrbitMeasure_nilOrbitCongr_iff hG h𝔤 d.bilin ψ O).mp
    (hc_exists_isOrbitMeasure_isJHat d ψ g hgss _)

/-- **Orbit measures and `ĵ` exist on `(Z_G(X), 𝔤⁰_X)`**, for `X ∈ 𝔤⁰(F)` semisimple and every
nilpotent orbit `O'` of `𝔤⁰_X`.  For a semisimple `g ∈ G` with the same commutant as `X`
(`exists_commute_iff`), `Z_G(X) = G_g` and `𝔤_X = 𝔤_g`, so Harish-Chandra's existence statement
(`hc_exists_isOrbitMeasure_isJHat`, BP §1.8) gives the orbit measure and `ĵ` for the orbit of
`𝔤_X` with the same elements as `O'` (every nilpotent element of `𝔤_X` lies in `𝔤⁰_X`).  Then
`𝔤_X = 𝔷 ⊕ 𝔤⁰_X` (`lieCentralizer_lie_eq_lieCenter_sup`), and
`exists_isOrbitMeasure_isJHat_of_central_in` passes existence down to `𝔤⁰_X`. -/
theorem GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero (d : GGPData F)
    (ψ : NontrivialAddChar F) {X : d.ambient} (hX : X ∈ d.lieZero) (hss : IsSS F X)
    (O' : NilOrbit (lieGrpCentralizer d.G X) (lieCentralizer d.lieZero X)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer d.G X) (lieCentralizer d.lieZero X) d.bilin ψ O' μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer d.G X) (lieCentralizer d.lieZero X) d.bilin ψ O' j := by
  have hXl : X ∈ d.lie := d.lieZero_le_lie hX
  obtain ⟨g, hgss, hcomm⟩ := d.exists_commute_iff hXl hss
  have hG : lieGrpCentralizer d.G X = grpCentralizer d.G (g : d.ambientˣ) :=
    (grpCentralizer_eq_lieGrpCentralizer hcomm).symm
  have h𝔤 : lieCentralizer d.lie X = lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) :=
    (lieCentralizer_eq_of_commute_iff hcomm).symm
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup X
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero X
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a ∈ lieCentralizer d.lie X, Commute Z a :=
    fun Z hZ a _ => d.commute_of_mem_lieCenter hZ a
  have horth : ∀ Z ∈ d.lieCenter, ∀ Y ∈ lieCentralizer d.lieZero X, d.bilin Z Y = 0 :=
    fun Z hZ Y hY => by
      rw [GGPData.bilin_apply, d.commute_of_mem_lieCenter hZ Y, ← GGPData.bilin_apply]
      exact d.bilin_lieCentralizer_lieZero_lieCenter hY hZ
  have hnd𝔥 : (restrictForm (lieCentralizer d.lie X) d.bilin).Nondegenerate := by
    rw [h𝔤]; exact restrictForm_lieCentralizer_nondegenerate d g hgss
  have hnd𝔪 := d.restrictForm_lieCentralizer_lieZero_nondegenerate hX hss
  have hG𝔪 : ∀ u ∈ lieGrpCentralizer d.G X, ∀ Y ∈ lieCentralizer d.lieZero X,
      (u : d.ambient) * Y * (↑u⁻¹ : d.ambient) ∈ lieCentralizer d.lieZero X :=
    conj_mem_lieCentralizer_of_mem_lieGrpCentralizer
      (fun u hu Y hY => d.conj_mem_lie0 ⟨u, hu⟩ hY) X
  have key : ∀ (G' : Subgroup d.ambientˣ) (𝔤' : LieSubalgebra F d.ambient),
      G' = grpCentralizer d.G (g : d.ambientˣ) →
      𝔤' = lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) →
      ∀ (O : NilOrbit G' 𝔤') (μ ν : Measure ↥𝔤'), IsOrbitMeasure G' 𝔤' d.bilin ψ O μ →
        IsOrbitMeasure G' 𝔤' d.bilin ψ O ν → μ = ν := by
    rintro G' 𝔤' rfl rfl
    exact isOrbitMeasure_unique d ψ g hgss
  have hle : lieCentralizer d.lieZero X ≤ lieCentralizer d.lie X :=
    fun W hW => mem_of_toSubmodule_eq_sup_right hsum hW
  have hnil : ∀ N ∈ lieCentralizer d.lie X, IsNilpotent N → N ∈ lieCentralizer d.lieZero X :=
    fun N hN hn => by
      obtain ⟨hNl, hNy⟩ := mem_lieCentralizer.mp hN
      exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hNy⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := lieGrpCentralizer d.G X) hle hnil
  have hex := (exists_isOrbitMeasure_nilOrbitCongr_iff hG h𝔤 d.bilin ψ (E O')).mp
    (hc_exists_isOrbitMeasure_isJHat d ψ g hgss _)
  exact exists_isOrbitMeasure_isJHat_of_central_in ψ hsum hdisj hcen
    (fun Z hZ => d.isSS_of_mem_lieCenter hZ) horth hnd𝔥 hnd𝔪 hG𝔪 (key _ _ hG h𝔤) (hE O')
    hex.1 hex.2

end GSpinGGP
