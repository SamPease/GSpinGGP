/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.GLTempered
import GSpinGGP.HarmonicAnalysis.SmoothInd
import GSpinGGP.Literature.GLParabolicInduction

/-!
# Checks of `waldspurger2010_isIrreducible_unitaryInd_gl`

* **(V) `P = GL_k`.**  For a single block the conclusion is proved without the axiom, for every `σ`
  that satisfies the hypotheses (`isIrreducible_unitaryInd_of_const`): `δ = 1`, and the induced
  representation is `σ`.
* **(V) The hypotheses at a proper parabolic subgroup.**  They hold for the upper triangular
  subgroup of `GL_2` and `σ = 1` (`gl2_borel_hypotheses`), so the axiom is not vacuous there.  The
  conclusion is the irreducibility of the unramified principal series at the trivial character,
  which is true.
* **(N) "Irreducible" cannot be dropped from `hσ`.**  On `GL_1` with `σ = 1 ⊕ 1`, which is weakly
  contained in the regular representation, the conclusion fails (`gl1_not_isIrreducible`).
* **Automation.**  `simp_all` and `aesop` on `False`, with instances of the axiom at `GL_1` and
  `GL_2` in context, find nothing (`automation_probe`).

Remarks.  The statement is special to `GL_k`: on `SL_2(F)`, induction of a quadratic character is
reducible.  "Tempered" is not sharp: on `GL_k`, induction from every irreducible unitary
representation is irreducible; this stronger theorem is not claimed.

Not covered: the conclusion of the axiom at a proper parabolic subgroup, proved independently.  For
`GL_2` and a unitary character this can be done on `L²(F)`, by restriction of sections to the
opposite unipotent subgroup: an operator which commutes with translations is a Fourier multiplier
`m(ξ)`, and if it commutes with the action of `diag(a, 1)`, then `m(aξ) = m(ξ)` for all `a ∈ F^×`,
so `m` is constant.  This needs the theorem on multipliers of `L²(F)`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix

namespace GSpinGGP.AxiomRedTeam.GLParabolicInductionCheck

section Top

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(haar : Measure G).IsMulRightInvariant]

/-- The map `G → P` for `P = G`. -/
private def toP {P : Subgroup G} (hP : P = ⊤) : G →* ↥P :=
  (MonoidHom.id G).codRestrict P fun g => hP ▸ Subgroup.mem_top g

/-- For `P = G`, `i_P^G(σ)` is `σ`. -/
private theorem isEquivalent_unitaryInd_of_top {J : IwasawaDecomp G} (hP : J.P = ⊤)
    (σ : UnitaryRep ↥J.P) :
    (σ.comap (toP hP) (continuous_id.subtype_mk _)).IsEquivalent (unitaryInd J σ) := by
  obtain ⟨S, hS, hSs⟩ := UnitaryInd.exists_isometry_of_delta_eq_one J σ
    (J.delta_eq_one_of_P_eq_top hP) (π := σ.comap (toP hP) (continuous_id.subtype_mk _))
    LinearIsometry.id fun _ _ => rfl
  exact ⟨LinearIsometryEquiv.ofSurjective S (hSs hP Function.surjective_id), hS⟩

end Top

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **(V) `P = GL_k`**: for a single block the conclusion of the axiom holds, without the axiom. -/
theorem isIrreducible_unitaryInd_of_const {k s : ℕ} {b : Fin k → Fin s} (hb : ∀ i l, b i = b l)
    (J : IwasawaDecomp (GL (Fin k) F)) (hJ : J.P = blockTriangularGroup F b)
    [MeasurableSpace (GL (Fin k) F)] [BorelSpace (GL (Fin k) F)]
    [SecondCountableTopology (GL (Fin k) F)] [(haar : Measure (GL (Fin k) F)).IsMulRightInvariant]
    (σ : UnitaryRep ↥J.P)
    (hσ : IsTempered (σ.comap
      (Subgroup.inclusion (leviSubgroup_le_blockTriangularGroup.trans hJ.ge))
      (continuous_inclusion (leviSubgroup_le_blockTriangularGroup.trans hJ.ge)))) :
    (unitaryInd J σ).IsIrreducible := by
  have hL : ∀ g : GL (Fin k) F, g ∈ leviSubgroup b F := fun g i l h => (h (hb i l)).elim
  have hP : J.P = ⊤ := eq_top_iff.2 fun g _ =>
    hJ.ge (leviSubgroup_le_blockTriangularGroup (hL g))
  refine UnitaryRep.IsIrreducible.of_equiv ?_ (isEquivalent_unitaryInd_of_top hP σ)
  exact ⟨hσ.1.1, fun W hW hi => hσ.1.2 W hW fun g => hi g⟩

/-- **(V) The hypotheses hold for the upper triangular subgroup of `GL_2` and `σ = 1`.** -/
theorem gl2_borel_hypotheses :
    let J := glIwasawaDecomp (F := F) (b := (id : Fin 2 → Fin 2)) monotone_id
    ∃ σ : UnitaryRep ↥J.P,
      (∀ p : ↥J.P, (p : GL (Fin 2) F) ∈ unitriangularSubgroup (id : Fin 2 → Fin 2) F → σ.ρ p = 1) ∧
      IsTempered (σ.comap (Subgroup.inclusion
          (leviSubgroup_le_blockTriangularGroup (τ := (id : Fin 2 → Fin 2)) (R := F)))
        (continuous_inclusion leviSubgroup_le_blockTriangularGroup)) :=
  ⟨trivialRep _, fun p _ => ContinuousLinearMap.ext (trivialRep_ρ_apply _ p),
    isTempered_trivialRep_diagonal 2⟩

/-- The representation `1 ⊕ 1`. -/
private def twoTrivialRep (G : Type) [Group G] [TopologicalSpace G] : UnitaryRep G where
  H := EuclideanSpace ℂ (Fin 2)
  toContRepresentation := .trivial ℂ G _
  isUnitary := ContRepresentation.isUnitary_trivial
  strongCont _ := continuous_const

private theorem twoTrivialRep_ρ_apply (G : Type) [Group G] [TopologicalSpace G] (g : G)
    (v : (twoTrivialRep G).H) : (twoTrivialRep G).ρ g v = v := rfl

private theorem not_isIrreducible_twoTrivialRep (G : Type) [Group G] [TopologicalSpace G] :
    ¬ (twoTrivialRep G).IsIrreducible := fun h => by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).toLinearMap
  rcases h.2 W W.isClosed_of_finiteDimensional fun _ _ hv => hv with h0 | h0
  · have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ W := by
      change EuclideanSpace.single (0 : Fin 2) (1 : ℂ) 1 = 0
      simp
    have h2 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).1 (h0.le h1)
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h2
  · have h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ W := h0.ge Submodule.mem_top
    have h2 : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) 1 = 0 := h1
    simp at h2

/-- **(N) "Irreducible" cannot be dropped from `hσ`**: on `GL_1` with `σ = 1 ⊕ 1`, which is weakly
contained in the regular representation, the conclusion fails. -/
theorem gl1_not_isIrreducible [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]
    [SecondCountableTopology (GL (Fin 1) F)]
    [(haar : Measure (GL (Fin 1) F)).IsMulRightInvariant] :
    let J := glIwasawaDecomp (F := F) (b := (id : Fin 1 → Fin 1)) monotone_id
    ∃ σ : UnitaryRep ↥J.P,
      (∀ p : ↥J.P, (p : GL (Fin 1) F) ∈ unitriangularSubgroup (id : Fin 1 → Fin 1) F → σ.ρ p = 1) ∧
      WeaklyContainedIn (σ.comap (Subgroup.inclusion
          (leviSubgroup_le_blockTriangularGroup (τ := (id : Fin 1 → Fin 1)) (R := F)))
        (continuous_inclusion leviSubgroup_le_blockTriangularGroup)) (leftRegular _) ∧
      ¬ (unitaryInd J σ).IsIrreducible := by
  intro J
  have hP : J.P = ⊤ := eq_top_iff.2 fun g _ i l h => (h.ne (Subsingleton.elim _ _)).elim
  refine ⟨twoTrivialRep _, fun p _ => rfl, weaklyContainedIn_leftRegular_diagonal fun _ _ => rfl,
    fun h => not_isIrreducible_twoTrivialRep (GL (Fin 1) F) ?_⟩
  exact h.of_equiv (isEquivalent_unitaryInd_of_top hP (twoTrivialRep _)).symm

/-- Automation probe on `False`: instances of the axiom at `GL_2` (upper triangular subgroup) and at
`GL_1`, with the negative check, in context. -/
theorem automation_probe (F : Type) [NontriviallyNormedField F] [PAdicField F]
    [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
    [SecondCountableTopology (GL (Fin 2) F)] [(haar : Measure (GL (Fin 2) F)).IsMulRightInvariant]
    [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]
    [SecondCountableTopology (GL (Fin 1) F)]
    [(haar : Measure (GL (Fin 1) F)).IsMulRightInvariant] : True := by
  obtain ⟨σ, hU, hσ⟩ := gl2_borel_hypotheses (F := F)
  have _h1 := waldspurger2010_isIrreducible_unitaryInd_gl monotone_id _ rfl σ hU hσ
  have _h2 := fun σ => waldspurger2010_isIrreducible_unitaryInd_gl (F := F) (k := 1) monotone_id
    (glIwasawaDecomp (b := (id : Fin 1 → Fin 1)) monotone_id) rfl σ
  have _h3 := gl1_not_isIrreducible (F := F)
  fail_if_success (exfalso; simp_all; done)
  fail_if_success (exfalso; aesop (config := { terminal := true }))
  trivial

end GSpinGGP.AxiomRedTeam.GLParabolicInductionCheck
