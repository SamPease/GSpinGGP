/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OuterTensorAssoc
import GSpinGGP.HarmonicAnalysis.ParabolicQuotient

/-!
# Induction in stages with an outer tensor factor

* `ParQuot.outerTensor_ind_isEquivalent`: `μ ⊠ i(τ) = i(μ ⊠ τ)`.
* `ParQuot.ind_outerTensor_ind_isEquivalent`: if the Levi quotient of `R ⊆ G` is `A × C'`, that of
  `R' ⊆ C'` is `A' × C`, that of `R'' ⊆ G` is `N × C` and that of `B ⊆ N` is `A × A'`, and both
  ways from `G` to `A × A' × C` agree, then `i_R(μ' ⊠ i_{R'}(μ ⊠ ρ)) = i_{R''}(i_B(μ' ⊠ μ) ⊠ ρ)`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti

universe u

namespace GSpinGGP.ParQuot

/-- **`μ ⊠ i(τ) = i(μ ⊠ τ)`**, up to equivalence. -/
theorem outerTensor_ind_isEquivalent {G M A : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [(haar : Measure G).IsMulRightInvariant] [Group M] [TopologicalSpace M]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [(haar : Measure A).IsMulRightInvariant] [(haar : Measure (A × G)).IsMulRightInvariant]
    (R : ParQuot G M) (μ : UnitaryRep A) (τ : UnitaryRep M) :
    (μ.outerTensor (R.ind τ)).IsEquivalent ((R.prodLeft A).ind (μ.outerTensor τ)) := by
  obtain ⟨B, hB⟩ := R.exists_isOuterTensor_ind (isOuterTensor_outerTensor μ τ)
  exact (isOuterTensor_outerTensor μ (R.ind τ)).isEquivalent Function.surjective_id hB
    (.refl μ) (.refl _)

variable {G A A' N C C' : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(haar : Measure G).IsMulRightInvariant]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [(haar : Measure A).IsMulRightInvariant]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [T2Space N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [(haar : Measure N).IsMulRightInvariant]
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C] [T2Space C]
  [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  [(haar : Measure C).IsMulRightInvariant]
  [Group C'] [TopologicalSpace C'] [IsTopologicalGroup C'] [LocallyCompactSpace C'] [T2Space C']
  [SecondCountableTopology C'] [MeasurableSpace C'] [BorelSpace C']
  [(haar : Measure C').IsMulRightInvariant]
  [Group A'] [TopologicalSpace A']
  [(haar : Measure (A × C')).IsMulRightInvariant] [(haar : Measure (C × N)).IsMulRightInvariant]

omit [(haar : Measure (A × C')).IsMulRightInvariant] [(haar : Measure A).IsMulRightInvariant]
  [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] in
/-- `i_{R''}(i_B(β) ⊠ ρ)` as one induction, from the composite of `R''` and `B`. -/
private theorem ind_ind_outerTensor_isEquivalent (R'' : ParQuot G (N × C)) (B : ParQuot N (A × A'))
    (I : IwasawaDecomp G)
    (hI : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ (R''.postEquiv (swapCME N C)).P,
      (R''.postEquiv (swapCME N C)).q ⟨g, h⟩ ∈ (B.prodLeft C).P)
    (β : UnitaryRep (A × A')) (ρ : UnitaryRep C) :
    (R''.ind ((B.ind β).outerTensor ρ)).IsEquivalent
      (((R''.postEquiv (swapCME N C)).comp (B.prodLeft C) I hI).ind
        (ρ.outerTensor β)) := by
  obtain ⟨U, hU⟩ := (isOuterTensor_outerTensor (B.ind β) ρ).exists_comm
    (isOuterTensor_outerTensor ρ (B.ind β))
  have h1 : (R''.ind ((B.ind β).outerTensor ρ)).IsEquivalent
      ((R''.postEquiv (swapCME N C)).ind (ρ.outerTensor (B.ind β))) :=
    R''.ind_isEquivalent (R''.postEquiv (swapCME N C)) rfl (τ' := ρ.outerTensor (B.ind β)) U
      fun g h _ v => hU (R''.q ⟨g, h⟩).1 (R''.q ⟨g, h⟩).2 v
  exact (h1.trans (ind_congr _ (B.outerTensor_ind_isEquivalent ρ β))).trans
    (ind_comp_isEquivalent _ _ I hI _).symm

/-- **Induction in stages with an outer tensor factor.**  The hypotheses `hI`, `hI'` say that the
subgroup of `I` is the preimage of `A × P(R')` and also of `P(B) × C`; `hq`, `hq'` say that the two
projections to `A × A' × C` agree. -/
theorem ind_outerTensor_ind_isEquivalent (R : ParQuot G (A × C')) (R' : ParQuot C' (A' × C))
    (R'' : ParQuot G (N × C)) (B : ParQuot N (A × A')) (I : IwasawaDecomp G)
    (hI : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R.P, (R.q ⟨g, h⟩).2 ∈ R'.P)
    (hI' : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R''.P, (R''.q ⟨g, h⟩).1 ∈ B.P)
    (hq : ∀ g (h : g ∈ R.P) (h' : (R.q ⟨g, h⟩).2 ∈ R'.P) (h'' : g ∈ R''.P)
      (hB : (R''.q ⟨g, h''⟩).1 ∈ B.P),
      B.q ⟨_, hB⟩ = ((R.q ⟨g, h⟩).1, (R'.q ⟨_, h'⟩).1))
    (hq' : ∀ g (h : g ∈ R.P) (h' : (R.q ⟨g, h⟩).2 ∈ R'.P) (h'' : g ∈ R''.P),
      (R''.q ⟨g, h''⟩).2 = (R'.q ⟨_, h'⟩).2)
    (μ' : UnitaryRep A) (μ : UnitaryRep A') (ρ : UnitaryRep C) :
    (R.ind (μ'.outerTensor (R'.ind (μ.outerTensor ρ)))).IsEquivalent
      (R''.ind ((B.ind (μ'.outerTensor μ)).outerTensor ρ)) := by
  have hI₁ : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R.P, R.q ⟨g, h⟩ ∈ (R'.prodLeft A).P := fun g =>
    (hI g).trans ⟨fun ⟨h, h'⟩ => ⟨h, trivial, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'.2⟩⟩
  have hI₂ : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ (R''.postEquiv (swapCME N C)).P,
      (R''.postEquiv (swapCME N C)).q ⟨g, h⟩ ∈ (B.prodLeft C).P := fun g =>
    (hI' g).trans ⟨fun ⟨h, h'⟩ => ⟨h, trivial, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'.2⟩⟩
  have h1 := (R.ind_congr (R'.outerTensor_ind_isEquivalent μ' (μ.outerTensor ρ))).trans
    (ind_comp_isEquivalent R (R'.prodLeft A) I hI₁ _).symm
  refine h1.trans (UnitaryRep.IsEquivalent.trans ?_
    (ind_ind_outerTensor_isEquivalent R'' B I hI₂ (μ'.outerTensor μ) ρ).symm)
  -- `μ' ⊠ (μ ⊠ ρ) = (μ' ⊠ μ) ⊠ ρ = ρ ⊠ (μ' ⊠ μ)`
  obtain ⟨U₁, hU₁⟩ := (isOuterTensor_outerTensor μ ρ).exists_assoc
    (isOuterTensor_outerTensor μ' (μ.outerTensor ρ)) (isOuterTensor_outerTensor μ' μ)
    (isOuterTensor_outerTensor (μ'.outerTensor μ) ρ)
  obtain ⟨U₂, hU₂⟩ := (isOuterTensor_outerTensor (μ'.outerTensor μ) ρ).exists_comm
    (isOuterTensor_outerTensor ρ (μ'.outerTensor μ))
  refine ind_isEquivalent (R.comp (R'.prodLeft A) I hI₁)
    ((R''.postEquiv (swapCME N C)).comp (B.prodLeft C) I hI₂) rfl
    (τ := μ'.outerTensor (μ.outerTensor ρ))
    (τ' := ρ.outerTensor (μ'.outerTensor μ)) (U₁.trans U₂) fun g h _ v => ?_
  obtain ⟨hR, hR'⟩ := (hI g).1 h
  obtain ⟨hR'', hB⟩ := (hI' g).1 h
  have e := (congrArg U₂ (hU₁ (R.q ⟨g, hR⟩).1 (R'.q ⟨_, hR'⟩).1 (R'.q ⟨_, hR'⟩).2 v)).trans
    (hU₂ ((R.q ⟨g, hR⟩).1, (R'.q ⟨_, hR'⟩).1) (R'.q ⟨_, hR'⟩).2 (U₁ v))
  refine e.trans (congrArg (fun m => (ρ.outerTensor (μ'.outerTensor μ)).ρ m (U₂ (U₁ v))) ?_)
  exact Prod.ext (hq' g hR hR' hR'').symm (hq g hR hR' hR'' hB).symm

end GSpinGGP.ParQuot
