/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandra
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.GGP.LieRegular

/-!
# Checks of `hc_exists_isOrbitMeasure_isJHat`

The axiom gives, for every `d : GGPData F`, every semisimple `x ∈ G(F)` and every nilpotent orbit
`O` of `𝔤_x`, an orbit measure (`IsOrbitMeasure`) and a function `ĵ(O, ·)` (`IsJHat`).

* (V) The zero orbit, on any datum and any `x` (semisimple or not): both exist, without the axiom
  (`exists_isOrbitMeasure_isJHat_zeroOrbit`); the measure is `δ_0` and `ĵ(0, ·) = 1`.
* (V) The toy datum `toyD` (`W = 0`, `V` a line, `G ≅ F^× × F^×`): every nilpotent orbit of every
  `𝔤_x` is the zero orbit, so the conclusion holds for all `x` and `O` without the axiom
  (`toyD_exists_isOrbitMeasure_isJHat`); the axiom's instance there is this statement
  (`toyD_hc_exists_isOrbitMeasure_isJHat_check`).
* (C) Regular orbits: the conclusion follows from `germ_unique` alone
  (`exists_isOrbitMeasure_isJHat_of_mem_nilReg_germ_unique`), so on `Nil_reg(𝔤_x)` the new axiom
  says nothing that the axioms already in place do not force.
* (P) With the axiom, `ĵ(O, ·)` is never the junk value: on the regular set it is the value of a
  genuine representative (`jHat_eq_of_isJHat`), and for the zero orbit the chosen measure is
  `δ_0` (`orbitMeasure_zeroOrbit`, which does not use the axiom).

No lemma of the project proves the nonexistence of an orbit measure or of `ĵ(O, ·)` for any orbit:
the only statements with `¬ ∃ μ, IsOrbitMeasure …` or `¬ ∃ j, IsJHat …` are case splits
(`jHat_eq_zero_of_not_exists` and the transport lemmas, which take the negation as a hypothesis).

Not covered: nonzero non-regular nilpotent orbits (they do not occur in `toyD`).
-/

open MeasureTheory Topology Filter GSpinGGP GSpinGGP.Sanity

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section ZeroOrbit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- (V) The zero orbit carries an orbit measure and a function `ĵ(0, ·)`, for any datum and any `x`,
without the axiom. -/
theorem exists_isOrbitMeasure_isJHat_zeroOrbit (d : GGPData F) (ψ : NontrivialAddChar F)
    (x : ↥d.G) :
    (∃ μ, IsOrbitMeasure (grpCentralizer d.G x)
        (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ (zeroOrbit _ _) μ) ∧
      ∃ j, IsJHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
        d.bilin ψ (zeroOrbit _ _) j :=
  ⟨⟨_, isOrbitMeasure_zeroOrbit _ _ _ ψ⟩, exists_isJHat_zeroOrbit _ _ _ ψ⟩

end ZeroOrbit

section Toy

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-- (V) On the toy datum the conclusion of the axiom holds for every `x` and every orbit, without
the axiom: the only nilpotent orbit is `0`. -/
theorem toyD_exists_isOrbitMeasure_isJHat (ψ : NontrivialAddChar F) (x : ↥(𝕋).G)
    (O : NilOrbit (grpCentralizer (𝕋).G x)
      (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient))) :
    (∃ μ, IsOrbitMeasure (grpCentralizer (𝕋).G x)
        (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) (𝕋).bilin ψ O μ) ∧
      ∃ j, IsJHat (grpCentralizer (𝕋).G x)
        (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) (𝕋).bilin ψ O j := by
  rw [toyD_nilOrbit_eq_zero _ _ inf_le_left O]
  exact exists_isOrbitMeasure_isJHat_zeroOrbit (𝕋) ψ x

/-- (C) The axiom's instance at the toy datum is the statement verified without it. -/
theorem toyD_hc_exists_isOrbitMeasure_isJHat_check (ψ : NontrivialAddChar F) (x : ↥(𝕋).G)
    (hx : IsSS F ((x : (𝕋).ambientˣ) : (𝕋).ambient))
    (O : NilOrbit (grpCentralizer (𝕋).G x)
      (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient))) :
    hc_exists_isOrbitMeasure_isJHat (𝕋) ψ x hx O = toyD_exists_isOrbitMeasure_isJHat ψ x O :=
  rfl

end Toy

section General

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- (C) **The regular case is already forced by `germ_unique`**: for `O ∈ Nil_reg(𝔤_x)` the
conclusion of `hc_exists_isOrbitMeasure_isJHat` follows without it. Otherwise `ĵ(O, ·) = 0` on the
regular set (`jHat_eq_zero_of_not_exists`; the form is nondegenerate on `𝔤_x` and the regular set
is open), against `germ_unique_forces_jHat_ne_zero`. -/
theorem exists_isOrbitMeasure_isJHat_of_mem_nilReg_germ_unique (d : GGPData F)
    (ψ : NontrivialAddChar F) (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    (hO : O ∈ NilReg (grpCentralizer d.G x)
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    (∃ μ, IsOrbitMeasure (grpCentralizer d.G x)
        (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ O μ) ∧
      ∃ j, IsJHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
        d.bilin ψ O j := by
  by_contra hbad
  obtain ⟨X, -, hX, hXr, hne⟩ :=
    germ_unique_forces_jHat_ne_zero d ψ x hx O hO Set.univ Filter.univ_mem
  exact hne (jHat_eq_zero_of_not_exists ψ (restrictForm_lieCentralizer_nondegenerate d x hx)
    (isOpen_setOf_isRegularSS_lieCentralizer d x hx) hbad hX hXr)

/-- (P) With the axiom, `ĵ(O, X)` at a regular semisimple `X ∈ 𝔤_x` is the value at `X` of *any*
function representing the Fourier transform of the orbit measure: the junk branches of `jHat` and
`orbitMeasure` are never taken. -/
theorem jHat_eq_of_isJHat (d : GGPData F) (ψ : NontrivialAddChar F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    {j : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) → ℂ}
    (hj : IsJHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
      d.bilin ψ O j)
    (X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    (hX : IsRegularSS (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) (X : d.ambient)) :
    jHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ O
      X = j X := by
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
  haveI := isTopologicalAddGroup_lieSubalgebra
    (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology
    (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
  have hex := (hc_exists_isOrbitMeasure_isJHat d ψ x hx O).2
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate _
    (restrictForm_lieCentralizer_nondegenerate d x hx) ψ
  haveI := hsd.1
  have heq := eqOn_of_isJHat hsd hex.choose_spec hj
    (isOpen_setOf_isRegularSS_lieCentralizer d x hx) le_rfl
    (show X ∈ {Z : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) |
      IsRegularSS (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) (Z : d.ambient)} from hX)
  simp only [jHat, hex, X.property, ↓reduceDIte]
  exact heq

end General

end GSpinGGP.AxiomRedTeam
