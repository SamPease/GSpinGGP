/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandra
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.GGP.LieRegular
import GSpinGGP.TraceFormula.CThetaTransport

/-!
# Checks of `hc_exists_isOrbitMeasure_isJHat`

The axiom gives, for every `d : GGPData F`, every semisimple `x ∈ G(F)` and every nilpotent orbit
`O` of `𝔤_x`, an orbit measure (`IsOrbitMeasure`) and a function `ĵ(O, ·)` (`IsJHat`).

* (V) The zero orbit, on any datum and any `x` (semisimple or not): both exist, without the axiom
  (`exists_isOrbitMeasure_isJHat_zeroOrbit`); the measure is `δ_0` and `ĵ(0, ·) = 1`.
* (V) The toy datum `toyD` (`W = 0`, `V` a line, `G ≅ F^× × F^×`): every nilpotent orbit of every
  `𝔤_x` is the zero orbit, so the conclusion holds for all `x` and `O` without the axiom
  (`toyD_exists_isOrbitMeasure_isJHat`); (P) the measure the axiom supplies there is `δ_0`
  (`toyD_hc_exists_isOrbitMeasure_isJHat_pinned`).
* (C) Regular orbits: the conclusion follows from `germ_unique` alone
  (`exists_isOrbitMeasure_isJHat_of_mem_nilReg_germ_unique`), so on `Nil_reg(𝔤_x)` the new axiom
  says nothing that the axioms already in place do not force.
* (P) With the axiom, the junk branches are never taken: `orbitMeasure` satisfies
  `IsOrbitMeasure` (`isOrbitMeasure_orbitMeasure`) and `jHat` itself satisfies `IsJHat`
  (`isJHat_jHat`).

No lemma of the project proves the nonexistence of an orbit measure or of `ĵ(O, ·)` for any orbit:
the only statements with `¬ ∃ μ, IsOrbitMeasure …` or `¬ ∃ j, IsJHat …` are case splits
(`jHat_eq_zero_of_not_exists` and the transport lemmas, which take the negation as a hypothesis).

Coverage of the Lie-side pairs: for semisimple `X ∈ 𝔤`, the pair `(Z_G(X), 𝔤_X)` is the pair
`(G_g, 𝔤_g)` of a semisimple `g ∈ G(F)` with the same commutant (`exists_commute_iff`), so it
is an instance of the axiom (`exists_isOrbitMeasure_isJHat_lieGrpCentralizer`).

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

/-- (P) The orbit measure the axiom supplies at the toy datum is pinned: it is `δ_0`, the measure
computed without the axiom (`eq_dirac_of_isOrbitMeasure_zeroOrbit`). -/
theorem toyD_hc_exists_isOrbitMeasure_isJHat_pinned (ψ : NontrivialAddChar F) (x : ↥(𝕋).G)
    (hx : IsSS F ((x : (𝕋).ambientˣ) : (𝕋).ambient)) :
    (hc_exists_isOrbitMeasure_isJHat (𝕋) ψ x hx (zeroOrbit _ _)).1.choose = Measure.dirac 0 :=
  eq_dirac_of_isOrbitMeasure_zeroOrbit
    (hc_exists_isOrbitMeasure_isJHat (𝕋) ψ x hx (zeroOrbit _ _)).1.choose_spec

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

/-- (P) With the axiom, the chosen orbit measure is never the junk value: `orbitMeasure` satisfies
`IsOrbitMeasure`. -/
theorem isOrbitMeasure_orbitMeasure (d : GGPData F) (ψ : NontrivialAddChar F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    IsOrbitMeasure (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
      d.bilin ψ O (orbitMeasure (grpCentralizer d.G x)
        (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ O) := by
  have h := (hc_exists_isOrbitMeasure_isJHat d ψ x hx O).1
  unfold orbitMeasure
  rw [dite_eq_left h]
  exact h.choose_spec

/-- (P) With the axiom, `ĵ(O, ·)` itself (restricted to `𝔤_x`) represents `f ↦ μ_O(f̂)`: the junk
branch of `jHat` is never taken. -/
theorem isJHat_jHat (d : GGPData F) (ψ : NontrivialAddChar F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    IsJHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ O
      (fun X => jHat (grpCentralizer d.G x)
        (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ O X) := by
  have h := (hc_exists_isOrbitMeasure_isJHat d ψ x hx O).2
  have e : (fun X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) =>
      jHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ O
        X) = h.choose := by
    funext X
    simp only [jHat, h, X.property, ↓reduceDIte]
  rw [e]
  exact h.choose_spec

/-- (C) **Coverage of the Lie-side pairs.** For semisimple `X ∈ 𝔤` the pair `(Z_G(X), 𝔤_X)` is a
group-centralizer pair: some semisimple `g ∈ G(F)` has the same commutant as `X`
(`exists_commute_iff`), so `Z_G(X) = G_g` and `𝔤_X = 𝔤_g`, and the axiom applies. -/
theorem exists_isOrbitMeasure_isJHat_lieGrpCentralizer (d : GGPData F) (ψ : NontrivialAddChar F)
    {X : d.ambient} (hX : X ∈ d.lie) (hss : IsSS F X)
    (O : NilOrbit (lieGrpCentralizer d.G X) (lieCentralizer d.lie X)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer d.G X) (lieCentralizer d.lie X) d.bilin ψ O μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer d.G X) (lieCentralizer d.lie X) d.bilin ψ O j := by
  obtain ⟨g, hg, hcomm⟩ := d.exists_commute_iff hX hss
  have hG : lieGrpCentralizer d.G X = grpCentralizer d.G (g : d.ambientˣ) := by
    ext u
    change (u ∈ d.G ∧ (u : d.ambient) * X = X * u) ↔ u ∈ d.G ∧ u ∈ Subgroup.centralizer _
    rw [Subgroup.mem_centralizer_singleton_iff, ← Commute.units_val_iff]
    exact and_congr_right fun _ => (hcomm u).symm
  have h𝔤 : lieCentralizer d.lie X = lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) := by
    ext W
    rw [mem_lieCentralizer, mem_lieCentralizer]
    exact and_congr_right fun _ => by
      rw [eq_comm (a := X * W), eq_comm (a := ((g : d.ambientˣ) : d.ambient) * W)]
      exact (hcomm W).symm
  exact (exists_isOrbitMeasure_nilOrbitCongr_iff hG h𝔤 d.bilin ψ O).mp
    (hc_exists_isOrbitMeasure_isJHat d ψ g hg _)

end General

end GSpinGGP.AxiomRedTeam
