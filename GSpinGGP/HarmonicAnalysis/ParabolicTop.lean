/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.HarmonicAnalysis.ParabolicQuotient
import GSpinGGP.HarmonicAnalysis.SmoothInd

/-!
# Induction from the whole group, and the topology of the quotient

* `isEquivalent_unitaryInd_of_top`, `ParQuot.isEquivalent_ind_of_P_eq_top`: for `P = G` the
  normalized induction of `σ` is `σ`.
* `IwasawaDecomp.prod`, `ParQuot.ofNormal`: products, and the projection to `P ⧸ N`.
* `ParQuot.exists_compactOpenSubgroup_subset`, `ParQuot.secondCountableTopology`: the quotient `M`
  of a closed subgroup of a totally disconnected locally compact group has small compact open
  subgroups, and it is second countable if `G` is.

Unified: no field occurs.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology

universe u

namespace GSpinGGP

section Top

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(haar : Measure G).IsMulRightInvariant]

/-- The map `G → P` for `P = G`. -/
def toTop {P : Subgroup G} (hP : P = ⊤) : G →* ↥P :=
  (MonoidHom.id G).codRestrict P fun g => hP ▸ Subgroup.mem_top g

/-- For `P = G`, `i_P^G(σ)` is `σ`. -/
theorem isEquivalent_unitaryInd_of_top {J : IwasawaDecomp G} (hP : J.P = ⊤)
    (σ : UnitaryRep ↥J.P) :
    (σ.comap (toTop hP) (continuous_id.subtype_mk _)).IsEquivalent (unitaryInd J σ) := by
  obtain ⟨S, hS, hSs⟩ := UnitaryInd.exists_isometry_of_delta_eq_one J σ
    (J.delta_eq_one_of_P_eq_top hP) (π := σ.comap (toTop hP) (continuous_id.subtype_mk _))
    LinearIsometry.id fun _ _ => rfl
  exact ⟨LinearIsometryEquiv.ofSurjective S (hSs hP Function.surjective_id), hS⟩

/-- For `P = G`, `R.ind τ` is `τ ∘ q`. -/
theorem ParQuot.isEquivalent_ind_of_P_eq_top {M : Type u} [Group M] [TopologicalSpace M]
    (R : ParQuot G M) (hP : R.P = ⊤) {π : UnitaryRep G} {τ : UnitaryRep M} (U : π.H ≃ₗᵢ[ℂ] τ.H)
    (hU : ∀ g (h : g ∈ R.P) v, U (π.ρ g v) = τ.ρ (R.q ⟨g, h⟩) (U v)) :
    π.IsEquivalent (R.ind τ) :=
  UnitaryRep.IsEquivalent.trans ⟨U, fun g v => hU g (hP ▸ Subgroup.mem_top g) v⟩
    (isEquivalent_unitaryInd_of_top hP _)

end Top

/-- The product of Iwasawa decompositions of two groups. -/
def IwasawaDecomp.prod {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] (I₁ : IwasawaDecomp G₁) (I₂ : IwasawaDecomp G₂) :
    IwasawaDecomp (G₁ × G₂) where
  P := I₁.P.prod I₂.P
  K := I₁.K.prod I₂.K
  isClosed_P := by
    rw [Subgroup.coe_prod]
    exact I₁.isClosed_P.prod I₂.isClosed_P
  isCompact_K := by
    rw [Subgroup.coe_prod]
    exact I₁.isCompact_K.prod I₂.isCompact_K
  mul_eq g := by
    obtain ⟨p, hp, k, hk, h⟩ := I₁.mul_eq g.1
    obtain ⟨p', hp', k', hk', h'⟩ := I₂.mul_eq g.2
    exact ⟨(p, p'), ⟨hp, hp'⟩, (k, k'), ⟨hk, hk'⟩, Prod.ext h h'⟩

namespace ParQuot

variable {G M : Type u} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]

/-- The projection of `P` to its quotient by a normal subgroup `N`. -/
def ofNormal (I : IwasawaDecomp G) (N : Subgroup ↥I.P) [N.Normal] [IsTopologicalGroup G] :
    ParQuot G (↥I.P ⧸ N) where
  toIwasawaDecomp := I
  q := QuotientGroup.mk' N
  isOpenQuotientMap_q := QuotientGroup.isOpenQuotientMap_mk

/-- A projection of `P` with a given closed normal kernel `N`, to a locally compact Hausdorff
group. -/
theorem exists_q_eq_one_iff [IsTopologicalGroup G] [LocallyCompactSpace G] (I : IwasawaDecomp G)
    {N : Subgroup ↥I.P} (hN : N.Normal) (hNc : IsClosed (N : Set ↥I.P)) :
    ∃ (M : Type u) (_ : Group M) (_ : TopologicalSpace M) (_ : IsTopologicalGroup M)
      (_ : LocallyCompactSpace M) (_ : T2Space M) (R : ParQuot G M) (h : R.P = I.P),
      ∀ p : ↥R.P, R.q p = 1 ↔ (⟨p, h ▸ p.2⟩ : ↥I.P) ∈ N := by
  have : LocallyCompactSpace ↥I.P := I.isClosed_P.locallyCompactSpace
  have : T3Space (↥I.P ⧸ N) := @QuotientGroup.instT3Space _ _ _ _ N hN hNc
  exact ⟨↥I.P ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ofNormal I N, rfl, fun p : ↥I.P => QuotientGroup.eq_one_iff (N := N) p⟩

/-- `M` is second countable if `G` is. -/
theorem secondCountableTopology [SecondCountableTopology G] (R : ParQuot G M) :
    SecondCountableTopology M :=
  R.isOpenQuotientMap_q.secondCountableTopology

/-- **Small compact open subgroups of `M`**, for `G` locally compact and totally disconnected. -/
theorem exists_compactOpenSubgroup_subset [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (R : ParQuot G M) :
    ∀ U ∈ 𝓝 (1 : M), ∃ K : Subgroup M,
      IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U := by
  intro U hU
  have : LocallyCompactSpace ↥R.P := R.isClosed_P.locallyCompactSpace
  have hq := R.isOpenQuotientMap_q
  obtain ⟨K, hKo, hKc, hKU⟩ := GSpinGGP.exists_compactOpenSubgroup_subset _
    (hq.continuous.continuousAt.preimage_mem_nhds (by rwa [map_one]))
  refine ⟨K.map R.q, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hq.isOpenMap _ hKo
  · rw [Subgroup.coe_map]
    exact hKc.image hq.continuous
  · rintro _ ⟨k, hk, rfl⟩
    exact hKU hk

end ParQuot

end GSpinGGP
