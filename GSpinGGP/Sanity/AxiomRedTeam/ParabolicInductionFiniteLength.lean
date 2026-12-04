/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.SmoothRepresentationsLevi
import GSpinGGP.TraceFormula.ParIndSmoothFiniteLength

/-!
# Checks of `casselman_isFiniteLength_smoothInd` (parabolic induction preserves finite length)

What was tried, and the outcome:

* **Against the printed form.** Casselman's hypothesis is "admissible of finite length". The
  axiom's hypotheses (`σ^∞` irreducible and admissible) imply it
  (`Representation.IsIrreducible.isFiniteLength`), so the statement in the printed form implies the
  axiom's statement, without the axiom (`of_printForm`): the axiom is no stronger than the print.
* **Junk values / degenerate representations.** `IsFiniteLength` is an inductive `Prop`, without
  junk value; it holds for the zero module (`isFiniteLength_of_subsingleton`). The hypotheses
  exclude `σ^∞ = 0`: an irreducible representation is nonzero (`nontrivial_of_isIrreducible`).
  A `σ` whose smooth part is reducible, not admissible, or of infinite length is not covered: the
  hypotheses are exactly irreducibility and admissibility, which the use supplies.
* **Non-vacuity and a verified instance.** For any GGP datum the empty flags give an induction
  datum (`emptyFlagData`, `P = G`), and at `toyD` with `σ` the trivial representation the
  hypotheses hold without any axiom (`toyD_hypotheses_check`), so the axiom applies there
  (`toyD_conclusion`, which uses it). Its conclusion there is also proved without the axiom
  (`toyD_conclusion_axiomFree`): for `P = G` and finite-dimensional `σ`, `f ↦ f(1)` embeds
  `i_P^G(σ^∞)` into `σ^∞` (`finiteDimensional_smoothIndV_of_top`), and a finite-dimensional
  representation has finite length (`isFiniteLength_smoothInd_of_top`).
* **Conflicts.** With `ParIndData.smoothIndEquivParInd` and `GGPData.isAdmissible_parInd`: for a
  tempered induction datum the smooth vectors of the unitary induction `i_P^G(σ)` have finite length
  (`isFiniteLength_smoothRep_parInd_of_isTempIndData`) and some compact open `K` sees every nonzero
  closed invariant subspace (`exists_fixed_parInd_of_isTempIndData`): both true. These two are
  consequences derived under the hypothesis `IsTempIndData`, which no datum in `Sanity/` inhabits;
  they are not instantiated here, so they are an argument, not a check. With
  `cartier_admissible_leviQuot`: it supplies the admissibility hypothesis (through
  `GGPData.smoothRep_isIrreducible_isAdmissible_leviQuot`); the two talk about different objects
  (`σ^∞` on `M`, `i_P^G(σ^∞)` on `G`). With `cartier_smoothVectors_dense_admissible`,
  `hc_character_exists_admissible`, `panYan_mult_le_one`: only through the finite decomposition of
  `i_P^G(σ)` into irreducible unitary representations, which is true.
* **Hidden existence.** The statement contains no object defined by choice; its conclusion is a
  property of `i_P^G(σ^∞)`.
* **Automation.** `exact?` and `aesop` on `False`, with `toyD_conclusion` and
  `toyD_hypotheses_check` in context, found nothing (2026-12-04).

Not covered: a proper parabolic subgroup, and an infinite-dimensional `σ` (no such datum can be
built here); at `P = G` with infinite-dimensional `σ`, the conclusion without the axiom
(`i_P^G(σ^∞) ≅ σ^∞ δ^{1/2}` by `f ↦ f(1)`, not formalized).
-/

open Topology GSpinGGP GSpinGGP.Sanity

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false

section General

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- An irreducible representation is nonzero. -/
theorem nontrivial_of_isIrreducible {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
  apply Subrepresentation.ext
  exact Subsingleton.elim (α := Submodule k V) _ _

/-- The zero module has finite length. -/
theorem isFiniteLength_of_subsingleton (ρ : Representation k G V) [Subsingleton V] :
    IsFiniteLength (MonoidAlgebra k G) ρ.asModule :=
  have : Subsingleton ρ.asModule := inferInstanceAs (Subsingleton V)
  .of_subsingleton

end General

section Levi

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **(C) The printed form implies the axiom's statement** (without the axiom): Casselman's
hypotheses "admissible of finite length" follow from irreducible and admissible. -/
theorem of_printForm {d : GGPData F} (D : d.ParIndData)
    (hprint : (smoothRep D.σ).IsAdmissible →
      IsFiniteLength (MonoidAlgebra ℂ (d.LeviQuot D.FW D.FV)) (smoothRep D.σ).asModule →
      IsFiniteLength (MonoidAlgebra ℂ ↥d.G) D.smoothInd.asModule)
    (hirr : (smoothRep D.σ).IsIrreducible) (hadm : (smoothRep D.σ).IsAdmissible) :
    IsFiniteLength (MonoidAlgebra ℂ ↥d.G) D.smoothInd.asModule :=
  hprint hadm hirr.isFiniteLength

/-- **With `smoothIndEquivParInd`**: the smooth vectors of `i_P^G(σ)` have finite length for
a tempered induction datum. A consequence derived under `IsTempIndData`, which no datum in
`Sanity/` inhabits; not instantiated here (an argument, not a check). -/
theorem isFiniteLength_smoothRep_parInd_of_isTempIndData (d : GGPData F) {η : CentralCharOn d}
    {D : d.ParIndData} (hD : d.IsTempIndData η D) :
    IsFiniteLength (MonoidAlgebra ℂ ↥d.G) (smoothRep (d.parInd D)).asModule :=
  d.isFiniteLength_smoothRep_parInd_of_smoothInd D hD.isAdmissible_σ
    (casselman_isFiniteLength_smoothInd D hD.isIrreducible_smoothRep_σ
      (cartier_admissible_leviQuot d D.FW D.FV D.σ hD.tempered.1))

/-- **With `isAdmissible_parInd`**: one compact open subgroup sees every nonzero closed
invariant subspace of `i_P^G(σ)` (true: `i_P^G(σ)` is a finite sum of irreducibles). A
consequence derived under `IsTempIndData`, not instantiated here (an argument, not a check). -/
theorem exists_fixed_parInd_of_isTempIndData (d : GGPData F) {η : CentralCharOn d}
    {D : d.ParIndData} (hD : d.IsTempIndData η D) :
    ∃ K : Subgroup ↥d.G, IsOpen (K : Set ↥d.G) ∧ IsCompact (K : Set ↥d.G) ∧
      ∀ X : Submodule ℂ (d.parInd D).H, X ≤ smoothVectors (d.parInd D) →
        (∀ g, ∀ x ∈ X, (d.parInd D).ρ g x ∈ X) → X ≠ ⊥ →
          X ⊓ fixedSpace (d.parInd D) K ≠ ⊥ := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  exact (d.parInd D).exists_fixed_of_isFiniteLength
    (exists_compactOpenSubgroup_subset (G₀ := ↥d.G))
    (isFiniteLength_smoothRep_parInd_of_isTempIndData d hD)

variable (d : GGPData F)

/-- **The induction datum with empty flags** (`P = G`, `U = 1`) for any `σ` on `P/U`. -/
def emptyFlagData (σ : UnitaryRep (d.LeviQuot (emptyFlag d.QW) (emptyFlag d.QV))) :
    d.ParIndData where
  FW := emptyFlag d.QW
  FV := emptyFlag d.QV
  K := (by
    have := subgroup_t2Space F d.ambient d.G
    have := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
    have := totallyDisconnectedSpace_subgroup F d.ambient d.G
    exact (exists_compactOpenSubgroup_subset (G₀ := ↥d.G) Set.univ Filter.univ_mem).choose)
  isOpen_K := by
    have := subgroup_t2Space F d.ambient d.G
    have := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
    have := totallyDisconnectedSpace_subgroup F d.ambient d.G
    exact (exists_compactOpenSubgroup_subset (G₀ := ↥d.G) Set.univ Filter.univ_mem).choose_spec.1
  isCompact_K := by
    have := subgroup_t2Space F d.ambient d.G
    have := subgroup_locallyCompactSpace_of_isClosed F d.ambient d.G d.isClosed_G
    have := totallyDisconnectedSpace_subgroup F d.ambient d.G
    exact (exists_compactOpenSubgroup_subset (G₀ := ↥d.G) Set.univ
      Filter.univ_mem).choose_spec.2.1
  mul_eq g := ⟨g, by rw [whittB_emptyFlag]; trivial, 1, Subgroup.one_mem _, (mul_one g).symm⟩
  σ := σ

/-- **(V) The hypotheses hold at `toyD`, empty flags, `σ = 1`**, without any axiom:
the trivial representation is finite-dimensional, so `σ^∞` is admissible, and irreducible by the
general `isIrreducible_smoothRep`. -/
theorem toyD_hypotheses_check :
    (smoothRep (emptyFlagData (toyD (F := F))
      (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).σ).IsIrreducible ∧
    (smoothRep (emptyFlagData (toyD (F := F))
      (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).σ).IsAdmissible := by
  set π := trivialRep ((toyD (F := F)).LeviQuot (emptyFlag (toyD (F := F)).QW)
    (emptyFlag (toyD (F := F)).QV))
  show (smoothRep π).IsIrreducible ∧ (smoothRep π).IsAdmissible
  have : FiniteDimensional ℂ π.H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have hadm := isAdmissible_smoothRep_of_finiteDimensional π
  have hvd := (toyD (F := F)).exists_compactOpenSubgroup_subset_leviQuot (emptyFlag _) (emptyFlag _)
  have hπ := trivialRep_isIrreducible ((toyD (F := F)).LeviQuot (emptyFlag (toyD (F := F)).QW)
    (emptyFlag (toyD (F := F)).QV))
  have hdense : Dense (smoothVectors π : Set π.H) := π.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := hvd N hN
    exact ⟨K, hKo, hKN⟩
  have := hπ.1
  exact ⟨isIrreducible_smoothRep hvd hπ (smoothVectors_ne_bot_of_dense hdense)
    ((isAdmissible_iff_isAdmissible_smoothRep π).2 hadm), hadm⟩

/-- **The axiom's instance at `toyD`, empty flags, `σ = 1`** (uses the axiom). -/
theorem toyD_conclusion :
    IsFiniteLength (MonoidAlgebra ℂ ↥(toyD (F := F)).G)
      (emptyFlagData (toyD (F := F))
        (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).smoothInd.asModule :=
  casselman_isFiniteLength_smoothInd _ toyD_hypotheses_check.1 toyD_hypotheses_check.2

/-- **`P = G`: `i_P^G(σ^∞)` is finite-dimensional when `σ` is.** `f ↦ f(1)` is injective,
since `f(g) = δ(g)^{1/2} σ(g) f(1)` for `g ∈ P = G`. -/
theorem finiteDimensional_smoothIndV_of_top {d : GGPData F} (D : d.ParIndData) (hP : D.P = ⊤)
    [FiniteDimensional ℂ D.σ.H] : FiniteDimensional ℂ D.SmoothIndV := by
  let ev : D.SmoothIndV →ₗ[ℂ] ↥(smoothVectors D.σ) :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : ↥d.G => ↥(smoothVectors D.σ)) (1 : ↥d.G)).comp
      ((Representation.coindV D.P.subtype (D.normTwist (smoothRep D.σ))).subtype.comp
        ((D.normTwist (smoothRep D.σ)).coind D.P.subtype).smoothVectors.toSubmodule.subtype)
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 : f.1.1 1 = 0 := hf
    apply Subtype.ext; apply Subtype.ext
    funext g
    have hg : g ∈ D.P := hP ▸ Subgroup.mem_top g
    have := (Representation.mem_coindV _ _ _).1 f.1.2 ⟨g, hg⟩ 1
    simp only [Subgroup.coe_subtype, mul_one] at this
    rw [this, h1, map_zero]
    rfl
  exact Module.Finite.of_injective ev hinj

/-- **(V) The axiom's conclusion at `P = G` for finite-dimensional `σ`, without the axiom**: a
finite-dimensional representation has finite length. -/
theorem isFiniteLength_smoothInd_of_top {d : GGPData F} (D : d.ParIndData) (hP : D.P = ⊤)
    [FiniteDimensional ℂ D.σ.H] :
    IsFiniteLength (MonoidAlgebra ℂ ↥d.G) D.smoothInd.asModule := by
  have := finiteDimensional_smoothIndV_of_top D hP
  have : IsNoetherian ℂ D.smoothInd.asModule := inferInstanceAs (IsNoetherian ℂ D.SmoothIndV)
  have : IsArtinian ℂ D.smoothInd.asModule := inferInstanceAs (IsArtinian ℂ D.SmoothIndV)
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨isNoetherian_of_tower ℂ inferInstance, isArtinian_of_tower ℂ inferInstance⟩

/-- **(V) The axiom's instance at `toyD`, empty flags, `σ = 1`, without the axiom.** -/
theorem toyD_conclusion_axiomFree :
    IsFiniteLength (MonoidAlgebra ℂ ↥(toyD (F := F)).G)
      (emptyFlagData (toyD (F := F))
        (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).smoothInd.asModule :=
  have : FiniteDimensional ℂ (emptyFlagData (toyD (F := F))
      (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).σ.H :=
    inferInstanceAs (FiniteDimensional ℂ ℂ)
  isFiniteLength_smoothInd_of_top _ (whittB_emptyFlag _)

end Levi

end GSpinGGP.AxiomRedTeam
