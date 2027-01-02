/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.ParabolicStages
import GSpinGGP.GGP.OuterTensorComap

/-!
# Two commuting inductions with outer tensor factors

* `UnitaryRep.outerTensor_congr`: `μ ⊠ π` depends only on the classes of `μ` and `π`.
* `ParQuot.preEquiv`, `ParQuot.comapCME_ind_isEquivalent`: transport of a parabolic subgroup and of
  the induced representation along an isomorphism of `G`.
* `ParQuot.ind_outerTensor_ind_comm`: `i_R(μ ⊠ i_{R'}(μ' ⊠ ρ)) = i_S(μ' ⊠ i_{S'}(μ ⊠ ρ))` if both
  ways from `G` to `A × A' × D` have the same subgroup and agree.

Unified: no field occurs.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti

universe u

namespace GSpinGGP

/-- `μ ⊠ π` depends only on the classes of `μ` and `π`. -/
theorem UnitaryRep.outerTensor_congr {A C : Type u} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] {μ μ' : UnitaryRep A} {π π' : UnitaryRep C} (hμ : μ.IsEquivalent μ')
    (hπ : π.IsEquivalent π') : (μ.outerTensor π).IsEquivalent (μ'.outerTensor π') :=
  (isOuterTensor_outerTensor μ π).isEquivalent Function.surjective_id
    (isOuterTensor_outerTensor μ' π') hμ hπ

namespace ParQuot

section Pre

variable {G G' M : Type u} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [Group M] [TopologicalSpace M]

/-- The preimage of `R` under an isomorphism `e : G ≃ G'`, with the projection `R.q ∘ e`. -/
def preEquiv (R : ParQuot G' M) (e : G ≃ₜ* G') : ParQuot G M where
  P := R.P.comap e.toMulEquiv.toMonoidHom
  K := R.K.comap e.toMulEquiv.toMonoidHom
  isClosed_P := R.isClosed_P.preimage e.continuous
  isCompact_K := e.toHomeomorph.isCompact_preimage.2 R.isCompact_K
  mul_eq g := by
    obtain ⟨p, hp, k, hk, h⟩ := R.mul_eq (e g)
    refine ⟨e.symm p, ?_, e.symm k, ?_, ?_⟩
    · change e (e.symm p) ∈ R.P
      rwa [e.apply_symm_apply]
    · change e (e.symm k) ∈ R.K
      rwa [e.apply_symm_apply]
    · rw [← map_mul, ← h, e.symm_apply_apply]
  q := R.q.comp ((e.toMulEquiv.toMonoidHom.comp (Subgroup.subtype _)).codRestrict R.P fun g => g.2)
  isOpenQuotientMap_q := R.isOpenQuotientMap_q.comp
    (e.toHomeomorph.subtype fun _ => Iff.rfl).isOpenQuotientMap

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [(haar : Measure G).IsMulRightInvariant]
  [IsTopologicalGroup G'] [LocallyCompactSpace G'] [T2Space G'] [SecondCountableTopology G']
  [MeasurableSpace G'] [BorelSpace G'] [(haar : Measure G').IsMulRightInvariant]

/-- **Transport of `R.ind τ` along `e : G ≃ G'`** is the induction from the preimage of `R`. -/
theorem comapCME_ind_isEquivalent (R : ParQuot G' M) (e : G ≃ₜ* G') (τ : UnitaryRep M) :
    ((R.ind τ).comapCME e).IsEquivalent ((R.preEquiv e).ind τ) :=
  ((R.preEquiv e).ind_comap_isEquivalent R e (fun _ => Iff.rfl) (.refl ℂ τ.H)
    fun _ _ _ _ => rfl).symm

end Pre

variable {G A A' C D D' E : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(haar : Measure G).IsMulRightInvariant]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [(haar : Measure A).IsMulRightInvariant]
  [Group A'] [TopologicalSpace A'] [IsTopologicalGroup A'] [LocallyCompactSpace A'] [T2Space A']
  [SecondCountableTopology A'] [MeasurableSpace A'] [BorelSpace A']
  [(haar : Measure A').IsMulRightInvariant]
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C] [T2Space C]
  [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  [(haar : Measure C).IsMulRightInvariant]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [(haar : Measure E).IsMulRightInvariant]
  [Group D] [TopologicalSpace D] [Group D'] [TopologicalSpace D']

omit [IsTopologicalGroup A'] [LocallyCompactSpace A'] [T2Space A'] [SecondCountableTopology A']
  [MeasurableSpace A'] [BorelSpace A'] [(haar : Measure A').IsMulRightInvariant] in
/-- `i_R(μ ⊠ i_{R'}(β))` as one induction, from the composite of `R` and `A × R'`. -/
theorem ind_outerTensor_ind_isEquivalent_comp (R : ParQuot G (A × C)) (R' : ParQuot C A')
    (I : IwasawaDecomp G) (hI : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R.P, R.q ⟨g, h⟩ ∈ (R'.prodLeft A).P)
    (μ : UnitaryRep A) (β : UnitaryRep A') :
    (R.ind (μ.outerTensor (R'.ind β))).IsEquivalent
      ((R.comp (R'.prodLeft A) I hI).ind (μ.outerTensor β)) :=
  have := isMulRightInvariant_haar_prod (G := A) (H := C)
  (R.ind_congr (R'.outerTensor_ind_isEquivalent μ β)).trans
    (ind_comp_isEquivalent R (R'.prodLeft A) I hI _).symm

omit [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [(haar : Measure A).IsMulRightInvariant]
  [IsTopologicalGroup A'] [LocallyCompactSpace A'] [T2Space A'] [SecondCountableTopology A']
  [MeasurableSpace A'] [BorelSpace A'] [(haar : Measure A').IsMulRightInvariant] in
/-- `μ ⊠ (μ' ⊠ ρ) = μ' ⊠ (μ ⊠ ρ)`, over the exchange of `A` and `A'` and `s : D ≃ D'`. -/
theorem _root_.GSpinGGP.UnitaryRep.outerTensor_left_comm (μ : UnitaryRep A) (μ' : UnitaryRep A')
    (s : D ≃ₜ* D') (ρ : UnitaryRep D') :
    ∃ U : (μ.outerTensor (μ'.outerTensor (ρ.comapCME s))).H ≃ₗᵢ[ℂ]
        (μ'.outerTensor (μ.outerTensor ρ)).H, ∀ a a' x v,
      U ((μ.outerTensor (μ'.outerTensor (ρ.comapCME s))).ρ (a, a', x) v) =
        (μ'.outerTensor (μ.outerTensor ρ)).ρ (a', a, s x) (U v) := by
  -- `μ ⊠ (μ' ⊠ ρ) = (μ' ⊠ ρ) ⊠ μ = μ' ⊠ (ρ ⊠ μ) = μ' ⊠ (μ ⊠ ρ)`
  obtain ⟨U₁, h₁⟩ := μ.outerTensor_comm (μ'.outerTensor (ρ.comapCME s))
  obtain ⟨U₂, h₂⟩ := μ'.outerTensor_assoc (ρ.comapCME s) μ
  let e : D × A ≃ₜ* A × D' := (swapCME D A).trans ((ContinuousMulEquiv.refl A).prodCongr s)
  have h : ((ρ.comapCME s).outerTensor μ).IsEquivalent ((μ.outerTensor ρ).comapCME e) := by
    obtain ⟨V, hV⟩ := (ρ.comapCME s).outerTensor_comm μ
    have hB := (isOuterTensor_outerTensor μ ρ).comapCME_right (i := s)
      (T := (ContinuousMulEquiv.refl A).prodCongr s) (Θ := MonoidHom.id (A × D)) fun _ => rfl
    obtain ⟨W, hW⟩ := (isOuterTensor_outerTensor μ (ρ.comapCME s)).isEquivalent
      Function.surjective_id hB (.refl _) (.refl _)
    exact ⟨V.trans W, fun g v => (congrArg W (hV g.1 g.2 v)).trans (hW _ _)⟩
  have h' := (isOuterTensor_outerTensor μ' ((ρ.comapCME s).outerTensor μ)).isEquivalent
    Function.surjective_id ((isOuterTensor_outerTensor μ' (μ.outerTensor ρ)).comapCME_right (i := e)
      (T := (ContinuousMulEquiv.refl A').prodCongr e) (Θ := MonoidHom.id (A' × (D × A)))
      fun _ => rfl) (.refl _) h
  obtain ⟨U₃, h₃⟩ := h'
  refine ⟨(U₁.trans U₂.symm).trans U₃, fun a a' x v => ?_⟩
  have h4 : U₂.symm (U₁ ((μ.outerTensor (μ'.outerTensor (ρ.comapCME s))).ρ (a, a', x) v)) =
      (μ'.outerTensor ((ρ.comapCME s).outerTensor μ)).ρ (a', x, a) (U₂.symm (U₁ v)) := by
    rw [U₂.symm_apply_eq, h₂, U₂.apply_symm_apply, h₁]
  exact (congrArg U₃ h4).trans (h₃ (a', x, a) _)

/-- **Two commuting inductions.**  The hypotheses say that the two towers from `G` to
`A × A' × D'` have the same subgroup, that of `I`, and the same projection. -/
theorem ind_outerTensor_ind_comm (R : ParQuot G (A × C)) (R' : ParQuot C (A' × D))
    (S : ParQuot G (A' × E)) (S' : ParQuot E (A × D')) (s : D ≃ₜ* D') (I : IwasawaDecomp G)
    (hI : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R.P, (R.q ⟨g, h⟩).2 ∈ R'.P)
    (hI' : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ S.P, (S.q ⟨g, h⟩).2 ∈ S'.P)
    (hq : ∀ g (h : g ∈ R.P) (h' : (R.q ⟨g, h⟩).2 ∈ R'.P) (k : g ∈ S.P)
      (k' : (S.q ⟨g, k⟩).2 ∈ S'.P), (S.q ⟨g, k⟩).1 = (R'.q ⟨_, h'⟩).1 ∧
        S'.q ⟨_, k'⟩ = ((R.q ⟨g, h⟩).1, s (R'.q ⟨_, h'⟩).2))
    (μ : UnitaryRep A) (μ' : UnitaryRep A') (ρ : UnitaryRep D') :
    (R.ind (μ.outerTensor (R'.ind (μ'.outerTensor (ρ.comapCME s))))).IsEquivalent
      (S.ind (μ'.outerTensor (S'.ind (μ.outerTensor ρ)))) := by
  have h1 : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R.P, R.q ⟨g, h⟩ ∈ (R'.prodLeft A).P := fun g =>
    (hI g).trans ⟨fun ⟨h, h'⟩ => ⟨h, trivial, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'.2⟩⟩
  have h2 : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ S.P, S.q ⟨g, h⟩ ∈ (S'.prodLeft A').P := fun g =>
    (hI' g).trans ⟨fun ⟨h, h'⟩ => ⟨h, trivial, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'.2⟩⟩
  refine (R.ind_outerTensor_ind_isEquivalent_comp R' I h1 μ _).trans
    (UnitaryRep.IsEquivalent.trans ?_ (S.ind_outerTensor_ind_isEquivalent_comp S' I h2 μ' _).symm)
  obtain ⟨U, hU⟩ := μ.outerTensor_left_comm μ' s ρ
  refine ind_isEquivalent (R.comp (R'.prodLeft A) I h1) (S.comp (S'.prodLeft A') I h2) rfl
    (τ := μ.outerTensor (μ'.outerTensor (ρ.comapCME s))) (τ' := μ'.outerTensor (μ.outerTensor ρ)) U
    fun g h _ v => ?_
  obtain ⟨hR, hR'⟩ := (hI g).1 h
  obtain ⟨hS, hS'⟩ := (hI' g).1 h
  obtain ⟨e1, e2⟩ := hq g hR hR' hS hS'
  refine (hU (R.q ⟨g, hR⟩).1 (R'.q ⟨_, hR'⟩).1 (R'.q ⟨_, hR'⟩).2 v).trans ?_
  exact congrArg (fun m => (μ'.outerTensor (μ.outerTensor ρ)).ρ m (U v)) (Prod.ext e1 e2).symm

end ParQuot

end GSpinGGP
