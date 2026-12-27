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
* **A compact `K` that is not open.** The induction datum asks only for a compact `K` with
  `G = PK`. `i_P^G(σ^∞)` does not depend on `K` (`rfl` on `SmoothIndV`, `smoothInd`, `smoothSpace`),
  and two compact `K` give proportional inner products on the induced space
  (`exists_preInner_eq_mul`). At `P = G` the trivial subgroup is such a `K` (`emptyFlagBotData`), and
  it is not open (`not_isOpen_bot_G`); at `toyD` the hypotheses and the conclusion hold there without
  the axiom (`toyD_botK_check`), the axiom applies (`toyD_botK_conclusion`), and `simp_all` on `False`
  with both in context finds nothing (`toyD_botK_probe`).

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
  casselman_isFiniteLength_smoothInd (F := F) _ toyD_hypotheses_check.1 toyD_hypotheses_check.2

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
    have := Representation.mem_coindV.1 f.1.2 ⟨g, hg⟩ 1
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

section CheckSmoothIndIndepOfK

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `ParIndData.SmoothIndV` is definitionally independent of `K`, `isCompact_K`, `mul_eq`. -/
example (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (K₁ K₂ : Subgroup ↥d.G) (hK₁ : IsCompact (K₁ : Set ↥d.G)) (hK₂ : IsCompact (K₂ : Set ↥d.G))
    (hm₁ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₁, g = p * k)
    (hm₂ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₂, g = p * k)
    (σ : UnitaryRep (d.LeviQuot FW FV)) :
    (GGPData.ParIndData.mk FW FV K₁ hK₁ hm₁ σ).SmoothIndV =
    (GGPData.ParIndData.mk FW FV K₂ hK₂ hm₂ σ).SmoothIndV := rfl

/-- `ParIndData.smoothInd` is definitionally independent of `K`, `isCompact_K`, `mul_eq`. -/
example (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (K₁ K₂ : Subgroup ↥d.G) (hK₁ : IsCompact (K₁ : Set ↥d.G)) (hK₂ : IsCompact (K₂ : Set ↥d.G))
    (hm₁ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₁, g = p * k)
    (hm₂ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₂, g = p * k)
    (σ : UnitaryRep (d.LeviQuot FW FV)) :
    (GGPData.ParIndData.mk FW FV K₁ hK₁ hm₁ σ).smoothInd =
    (GGPData.ParIndData.mk FW FV K₂ hK₂ hm₂ σ).smoothInd := rfl

/-- `ParIndData.smoothSpace` is definitionally independent of `K`, `isCompact_K`, `mul_eq`. -/
example (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (K₁ K₂ : Subgroup ↥d.G) (hK₁ : IsCompact (K₁ : Set ↥d.G)) (hK₂ : IsCompact (K₂ : Set ↥d.G))
    (hm₁ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₁, g = p * k)
    (hm₂ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₂, g = p * k)
    (σ : UnitaryRep (d.LeviQuot FW FV)) :
    (GGPData.ParIndData.mk FW FV K₁ hK₁ hm₁ σ).smoothSpace =
    (GGPData.ParIndData.mk FW FV K₂ hK₂ hm₂ σ).smoothSpace := rfl

/-- `ParIndData.contSpace` is definitionally independent of `K`, `isCompact_K`, `mul_eq`. -/
example (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (K₁ K₂ : Subgroup ↥d.G) (hK₁ : IsCompact (K₁ : Set ↥d.G)) (hK₂ : IsCompact (K₂ : Set ↥d.G))
    (hm₁ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₁, g = p * k)
    (hm₂ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₂, g = p * k)
    (σ : UnitaryRep (d.LeviQuot FW FV)) :
    (GGPData.ParIndData.mk FW FV K₁ hK₁ hm₁ σ).contSpace =
    (GGPData.ParIndData.mk FW FV K₂ hK₂ hm₂ σ).contSpace := rfl

/-- For two `ParIndData` with the same `FW`, `FV`, `σ` and different compact `K₁`, `K₂`,
`preInner` differs by a positive constant `c > 0` (from `IwasawaDecomp.exists_integral_K_eq_mul`). -/
theorem exists_preInner_eq_mul (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (K₁ K₂ : Subgroup ↥d.G) (hK₁ : IsCompact (K₁ : Set ↥d.G)) (hK₂ : IsCompact (K₂ : Set ↥d.G))
    (hm₁ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₁, g = p * k)
    (hm₂ : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K₂, g = p * k)
    (σ : UnitaryRep (d.LeviQuot FW FV)) :
    let D₁ : d.ParIndData := ⟨FW, FV, K₁, hK₁, hm₁, σ⟩
    let D₂ : d.ParIndData := ⟨FW, FV, K₂, hK₂, hm₂, σ⟩
    ∃ c : ℝ, 0 < c ∧ ∀ (f₁ f₂ : D₁.Pre),
      D₁.preInner f₁ f₂ = (c : ℂ) * D₂.preInner f₁ f₂ := by
  intro D₁ D₂
  obtain ⟨c, hc, h⟩ := D₁.toIwasawaDecomp.exists_integral_K_eq_mul D₂.toIwasawaDecomp rfl
  refine ⟨c, hc, fun f₁ f₂ => ?_⟩
  have hc₁ := D₁.continuous_toFun f₁
  have hc₂ := D₁.continuous_toFun f₂
  exact h (fun x => inner ℂ (D₁.toFun f₁ x) (D₁.toFun f₂ x)) (hc₁.inner hc₂)
    (fun p x => D₁.inner_toFun_mul f₁ f₂ p x)

end CheckSmoothIndIndepOfK

section CheckTrivialK

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- Non-open compact `K = ⊥` in `ParIndData` (at `P = G`). -/
def emptyFlagBotData (d : GGPData F)
    (σ : UnitaryRep (d.LeviQuot (emptyFlag d.QW) (emptyFlag d.QV))) : d.ParIndData where
  FW := emptyFlag d.QW
  FV := emptyFlag d.QV
  K := ⊥
  isCompact_K := by simp
  mul_eq g := ⟨g, by rw [whittB_emptyFlag]; trivial, 1, Subgroup.one_mem _, (mul_one g).symm⟩
  σ := σ

/-- `K = ⊥` is NOT open in `d.G` for any `GGPData F` (since `Fˣ` embeds continuously into `d.G`
via diagonal scalars and `F` is a nondiscrete normed field). -/
theorem not_isOpen_bot_G (d : GGPData F) : ¬ IsOpen ((⊥ : Subgroup ↥d.G) : Set ↥d.G) := by
  intro hopen
  have h1 : ({(1 : ↥d.G)} : Set ↥d.G) ∈ nhds (1 : ↥d.G) := by
    simpa [Subgroup.coe_bot] using hopen.mem_nhds (Subgroup.one_mem _)
  let ψ : Fˣ → ↥d.G := fun c => d.pair (scalarGSpin d.QW c, 1)
  have hcont : Continuous ψ :=
    d.continuous_pair.comp ((continuous_scalarGSpin d.QW).prodMk continuous_const)
  have hpre : ψ ⁻¹' {(1 : ↥d.G)} ∈ nhds (1 : Fˣ) := by
    have : ψ 1 = 1 := by dsimp [ψ]; rw [map_one]; exact map_one d.pair
    exact hcont.continuousAt.preimage_mem_nhds (this.symm ▸ h1)
  have hsub : ψ ⁻¹' {(1 : ↥d.G)} ⊆ {(1 : Fˣ)} := by
    intro c hc
    have hEq : d.pair (scalarGSpin d.QW c, 1) = 1 := hc
    have hW : scalarGSpin d.QW c = 1 := by
      have := congrArg d.fst hEq
      rwa [d.fst_pair, map_one] at this
    have hA : algebraMap F (CliffordAlgebra d.QW) (c : F) = 1 :=
      congrArg (fun g : ↥(GSpin d.QW) => ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) hW
    have hc1 : (c : F) = 1 := by
      rw [← map_one (algebraMap F (CliffordAlgebra d.QW))] at hA
      exact (algebraMap F (CliffordAlgebra d.QW)).injective hA
    exact Set.mem_singleton_iff.2 (Units.ext hc1)
  have h1u : ({(1 : Fˣ)} : Set Fˣ) ∈ nhds (1 : Fˣ) := Filter.mem_of_superset hpre hsub
  have h1F : ({(1 : F)} : Set F) ∈ nhds (1 : F) := by
    have hopenU : IsOpen ({(1 : Fˣ)} : Set Fˣ) := by
      rw [isOpen_singleton_iff_nhds_eq_pure]
      exact le_antisymm (by rwa [Filter.le_pure_iff]) (pure_le_nhds _)
    have hopen_img := (Units.isOpenEmbedding_val (R := F)).isOpenMap _ hopenU
    rw [Set.image_singleton, Units.val_one] at hopen_img
    exact hopen_img.mem_nhds rfl
  rw [Metric.mem_nhds_iff] at h1F
  obtain ⟨ε, hε, hball⟩ := h1F
  obtain ⟨x, hx0, hxε⟩ := NormedField.exists_norm_lt F hε
  have hmem : 1 + x ∈ Metric.ball (1 : F) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hxε
  have : 1 + x = 1 := hball hmem
  have hx : x = 0 := by linear_combination this
  rw [hx, norm_zero] at hx0
  exact lt_irrefl 0 hx0

/-- At `toyD` with non-open `K = ⊥`, the hypotheses and conclusion of
`casselman_isFiniteLength_smoothInd` hold without the axiom, and `K = ⊥` is genuinely non-open. -/
theorem toyD_botK_check :
    let D := emptyFlagBotData (toyD (F := F))
      (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))
    ¬ IsOpen (D.K : Set ↥(toyD (F := F)).G) ∧
    (smoothRep D.σ).IsIrreducible ∧
    (smoothRep D.σ).IsAdmissible ∧
    IsFiniteLength (MonoidAlgebra ℂ ↥(toyD (F := F)).G) D.smoothInd.asModule := by
  refine ⟨not_isOpen_bot_G _, toyD_hypotheses_check.1, toyD_hypotheses_check.2, ?_⟩
  have : FiniteDimensional ℂ (emptyFlagBotData (toyD (F := F))
      (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).σ.H :=
    inferInstanceAs (FiniteDimensional ℂ ℂ)
  exact isFiniteLength_smoothInd_of_top _ (whittB_emptyFlag _)

/-- The axiom applied at non-open `K = ⊥` on `toyD`. -/
theorem toyD_botK_conclusion :
    IsFiniteLength (MonoidAlgebra ℂ ↥(toyD (F := F)).G)
      (emptyFlagBotData (toyD (F := F))
        (trivialRep ((toyD (F := F)).LeviQuot (emptyFlag _) (emptyFlag _)))).smoothInd.asModule :=
  casselman_isFiniteLength_smoothInd (F := F) _ toyD_botK_check.2.1 toyD_botK_check.2.2.1

/-- Automation probe on `False` at `toyD` with non-open `K = ⊥`. -/
theorem toyD_botK_probe (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  have _h1 := toyD_botK_check (F := F)
  have _h2 := toyD_botK_conclusion (F := F)
  fail_if_success (exfalso; simp_all; done)
  trivial

end CheckTrivialK

end GSpinGGP.AxiomRedTeam
