/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.HarmonicAnalysis.UnitaryIndStages
import GSpinGGP.HarmonicAnalysis.UnitaryIndTensor
import GSpinGGP.HarmonicAnalysis.UnitaryIndRegular

/-!
# Induction from the quotient of a cocompact subgroup

`ParQuot G M` is a closed subgroup `P` of `G` with a compact subgroup `K` such that `G = P K`, and
a continuous open surjective homomorphism `q : P → M`: for a parabolic subgroup, `M` is the
Levi quotient.
`R.ind τ` is the normalized induction of `τ ∘ q`.  The Levi quotient is allowed to be any group with
a map `q`, so that towers of inductions can be compared without identifying iterated quotients:

* `ParQuot.ind_isEquivalent`: `R.ind τ` depends only on `P` and on `τ ∘ q`;
* `ParQuot.ind_ind_isEquivalent`, `ParQuot.ind_comp_isEquivalent`: induction in stages, the second
  for the composite `ParQuot.comp`;
* `ParQuot.ind_comap_isEquivalent`: transport along an isomorphism of `G`;
* `ParQuot.ind_rho_eq_smul_of_mem_center`: a central element `a ∈ P` which acts on `τ` through `q`
  by a scalar acts on `R.ind τ` by the same scalar;
* `ParQuot.exists_isOuterTensor_ind`: `i(μ ⊠ τ) = μ ⊠ i(τ)`.

Unified: no field occurs.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology

namespace GSpinGGP

universe u

/-- A closed subgroup `P ⊆ G`, cocompact by an Iwasawa decomposition `G = P K`, with a
continuous open surjective homomorphism `q : P → M`. -/
structure ParQuot (G M : Type u) [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
    extends IwasawaDecomp G where
  /-- the projection to the Levi quotient -/
  q : ↥P →* M
  isOpenQuotientMap_q : IsOpenQuotientMap q

namespace ParQuot

variable {G G' M M' L A : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [(haar : Measure G).IsMulRightInvariant]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [LocallyCompactSpace G'] [T2Space G']
  [SecondCountableTopology G'] [MeasurableSpace G'] [BorelSpace G']
  [(haar : Measure G').IsMulRightInvariant]
  [Group M] [TopologicalSpace M] [Group M'] [TopologicalSpace M'] [Group L] [TopologicalSpace L]

/-- Normalized induction of `τ ∘ q` from `P` to `G`. -/
def ind (R : ParQuot G M) (τ : UnitaryRep M) : UnitaryRep G :=
  unitaryInd R.toIwasawaDecomp (τ.comap R.q R.isOpenQuotientMap_q.continuous)

/-- `R.ind τ` depends only on `P` and on the class of `τ ∘ q`. -/
theorem ind_isEquivalent (R : ParQuot G M) (R' : ParQuot G M') (hP : R.P = R'.P)
    {τ : UnitaryRep M} {τ' : UnitaryRep M'} (U : τ.H ≃ₗᵢ[ℂ] τ'.H)
    (hU : ∀ g (h : g ∈ R.P) (h' : g ∈ R'.P) v, U (τ.ρ (R.q ⟨g, h⟩) v) = τ'.ρ (R'.q ⟨g, h'⟩) (U v)) :
    (R.ind τ).IsEquivalent (R'.ind τ') :=
  (unitaryInd_isEquivalent_of_P_eq hP _).trans
    (unitaryInd_isEquivalent_of_isEquivalent _ ⟨U, fun p v => hU p (hP.ge p.2) p.2 v⟩)

/-- `R.ind` on equivalent representations. -/
theorem ind_congr (R : ParQuot G M) {τ τ' : UnitaryRep M} (h : τ.IsEquivalent τ') :
    (R.ind τ).IsEquivalent (R.ind τ') :=
  let ⟨U, hU⟩ := h
  R.ind_isEquivalent R rfl U fun _ _ _ v => hU _ v

/-- **Transport along `e : G ≃ G'`.** -/
theorem ind_comap_isEquivalent (R : ParQuot G M) (R' : ParQuot G' M') (e : G ≃ₜ* G')
    (hP : ∀ g, g ∈ R.P ↔ e g ∈ R'.P) {τ : UnitaryRep M} {τ' : UnitaryRep M'}
    (U : τ.H ≃ₗᵢ[ℂ] τ'.H)
    (hU : ∀ g (h : g ∈ R.P) (h' : e g ∈ R'.P) v,
      U (τ.ρ (R.q ⟨g, h⟩) v) = τ'.ρ (R'.q ⟨e g, h'⟩) (U v)) :
    (R.ind τ).IsEquivalent ((R'.ind τ').comap e.toMonoidHom e.continuous) := by
  have hP' : (R.toIwasawaDecomp.map e).P = R'.P := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hP x).1 hx
    · exact fun hg => ⟨e.symm g, (hP _).2 (by rwa [e.apply_symm_apply]), e.apply_symm_apply g⟩
  obtain ⟨V, hV⟩ := unitaryInd_isEquivalent_of_P_eq hP'.symm
    (τ'.comap R'.q R'.isOpenQuotientMap_q.continuous)
  have h1 : ((R'.ind τ').comap e.toMonoidHom e.continuous).IsEquivalent
      ((unitaryInd (R.toIwasawaDecomp.map e) _).comap e.toMonoidHom e.continuous) :=
    ⟨V, fun g v => hV (e g) v⟩
  refine UnitaryRep.IsEquivalent.trans ?_ h1.symm
  refine UnitaryRep.IsEquivalent.trans ?_ (unitaryInd_comapCME R.toIwasawaDecomp e _).symm
  exact unitaryInd_isEquivalent_of_isEquivalent _
    ⟨U, fun p v => hU p p.2 ((hP _).1 p.2) v⟩

/-- A central element `a ∈ P` which acts on `τ ∘ q` by a scalar acts on `R.ind τ` by the same
scalar. -/
theorem ind_rho_eq_smul_of_mem_center (R : ParQuot G M) {τ : UnitaryRep M} {a : G}
    (ha : a ∈ Subgroup.center G) (haP : a ∈ R.P) {z : ℂ} (h : τ.ρ (R.q ⟨a, haP⟩) = z • 1) :
    (R.ind τ).ρ a = z • 1 :=
  unitaryInd_rho_eq_smul_of_mem_center R.toIwasawaDecomp _ ha haP h

section Stages

variable [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [(haar : Measure M).IsMulRightInvariant]

/-- **Induction in stages**: if `T` is the composite of `R` and `S`, then
`i_T(τ) = i_R(i_S(τ))`. -/
theorem ind_ind_isEquivalent (R : ParQuot G M) (S : ParQuot M L) (T : ParQuot G L)
    (hP : ∀ g, g ∈ T.P ↔ ∃ h : g ∈ R.P, R.q ⟨g, h⟩ ∈ S.P)
    (hq : ∀ g (h : g ∈ R.P) (h' : R.q ⟨g, h⟩ ∈ S.P) (h'' : g ∈ T.P),
      T.q ⟨g, h''⟩ = S.q ⟨_, h'⟩) (τ : UnitaryRep L) :
    (T.ind τ).IsEquivalent (R.ind (S.ind τ)) := by
  have hPQ : T.P ≤ R.P := fun g hg => ((hP g).1 hg).1
  let U : Subgroup G := R.q.ker.map R.P.subtype
  have hker : ∀ q : ↥R.P, R.q q = 1 ↔ (q : G) ∈ U := fun q =>
    ⟨fun h => ⟨q, h, rfl⟩, fun ⟨x, hx, h⟩ => by rwa [← Subtype.ext h]⟩
  have hUc : IsClosed (U : Set G) := by
    rw [Subgroup.coe_map]
    exact R.isClosed_P.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_singleton.preimage R.isOpenQuotientMap_q.continuous)
  have hUP : U ≤ T.P := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : R.q x = 1 := hx
    exact (hP _).2 ⟨x.2, h1 ▸ one_mem S.P⟩
  have hM : S.P = (T.P.subgroupOf R.P).map R.q := by
    ext m
    constructor
    · intro hm
      obtain ⟨x, rfl⟩ := R.isOpenQuotientMap_q.surjective m
      exact ⟨x, (hP _).2 ⟨x.2, hm⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((hP _).1 hx).2
  have h := unitaryInd_stages_of_iwasawaDecomp T.toIwasawaDecomp R.isClosed_P hUc hPQ hUP
    R.isOpenQuotientMap_q hker R.toIwasawaDecomp rfl S.toIwasawaDecomp hM
    (τ.comap S.q S.isOpenQuotientMap_q.continuous)
  refine UnitaryRep.IsEquivalent.trans (unitaryInd_isEquivalent_of_isEquivalent _
    ⟨LinearIsometryEquiv.refl ℂ τ.H, fun p v => ?_⟩) h
  exact congrArg (fun x => τ.ρ x v) (hq p (hPQ p.2) ((hP _).1 p.2).2 p.2)

end Stages

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [(haar : Measure G).IsMulRightInvariant] in
/-- `R` with its projection followed by an isomorphism `M ≃ M'`. -/
def postEquiv (R : ParQuot G M) (s : M ≃ₜ* M') : ParQuot G M' where
  toIwasawaDecomp := R.toIwasawaDecomp
  q := s.toMulEquiv.toMonoidHom.comp R.q
  isOpenQuotientMap_q := s.toHomeomorph.isOpenQuotientMap.comp R.isOpenQuotientMap_q

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [(haar : Measure G).IsMulRightInvariant] in
/-- **The composite of `R` and `S`**, with the projection `S.q ∘ R.q`, for an Iwasawa decomposition
`I` of `G` whose subgroup is the preimage of `S.P` in `R.P`. -/
def comp (R : ParQuot G M) (S : ParQuot M L) (I : IwasawaDecomp G)
    (hI : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R.P, R.q ⟨g, h⟩ ∈ S.P) : ParQuot G L where
  toIwasawaDecomp := I
  q := S.q.comp ((R.q.comp (Subgroup.inclusion fun g hg => ((hI g).1 hg).1)).codRestrict S.P
    fun g => ((hI g).1 g.2).2)
  isOpenQuotientMap_q := by
    have h1 : IsOpenQuotientMap ((S.P : Set M).restrictPreimage R.q) :=
      R.isOpenQuotientMap_q.restrictPreimage _
    let e : ↥I.P ≃ₜ ↥(R.q ⁻¹' (S.P : Set M)) :=
      { toFun := fun g => ⟨⟨g, ((hI g).1 g.2).1⟩, ((hI g).1 g.2).2⟩
        invFun := fun g => ⟨g.1.1, (hI _).2 ⟨g.1.2, g.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (S.isOpenQuotientMap_q.comp h1).comp e.isOpenQuotientMap

/-- Induction in stages for the composite. -/
theorem ind_comp_isEquivalent [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [(haar : Measure M).IsMulRightInvariant] (R : ParQuot G M) (S : ParQuot M L)
    (I : IwasawaDecomp G) (hI : ∀ g, g ∈ I.P ↔ ∃ h : g ∈ R.P, R.q ⟨g, h⟩ ∈ S.P)
    (τ : UnitaryRep L) : ((R.comp S I hI).ind τ).IsEquivalent (R.ind (S.ind τ)) :=
  ind_ind_isEquivalent R S _ hI (fun _ _ _ _ => rfl) τ

section Tensor

variable [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [(haar : Measure A).IsMulRightInvariant] [(haar : Measure (A × G)).IsMulRightInvariant]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [(haar : Measure G).IsMulRightInvariant]
  [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [(haar : Measure A).IsMulRightInvariant]
  [(haar : Measure (A × G)).IsMulRightInvariant] in
variable (A) in
/-- `A × P ⊆ A × G` with the projection `id × q`. -/
def prodLeft (R : ParQuot G M) : ParQuot (A × G) (A × M) where
  P := (⊤ : Subgroup A).prod R.P
  K := (⊥ : Subgroup A).prod R.K
  isClosed_P := by
    rw [Subgroup.coe_prod]
    exact isClosed_univ.prod R.isClosed_P
  isCompact_K := by
    rw [Subgroup.coe_prod, Subgroup.coe_bot]
    exact isCompact_singleton.prod R.isCompact_K
  mul_eq g := by
    obtain ⟨p, hp, k, hk, h⟩ := R.mul_eq g.2
    exact ⟨(g.1, p), ⟨trivial, hp⟩, (1, k), ⟨rfl, hk⟩, Prod.ext (mul_one _).symm h⟩
  q := ((MonoidHom.id A).prodMap R.q).comp
    ((((MonoidHom.fst A G).comp (Subgroup.subtype _))).prod
      (((MonoidHom.snd A G).comp (Subgroup.subtype _)).codRestrict R.P fun x => x.2.2))
  isOpenQuotientMap_q := by
    have h1 : IsOpenQuotientMap (Prod.map (id : A → A) R.q) :=
      IsOpenQuotientMap.id.prodMap R.isOpenQuotientMap_q
    let e : ↥((⊤ : Subgroup A).prod R.P) ≃ₜ A × ↥R.P :=
      { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
        invFun := fun x => ⟨(x.1, x.2), trivial, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact h1.comp e.isOpenQuotientMap

/-- **`i(μ ⊠ τ) = μ ⊠ i(τ)`.** -/
theorem exists_isOuterTensor_ind (R : ParQuot G M) {μ : UnitaryRep A} {τ : UnitaryRep M}
    {σ : UnitaryRep (A × M)} {B : μ.H →ₗ[ℂ] τ.H →ₗ[ℂ] σ.H}
    (hB : IsOuterTensor (MonoidHom.id (A × M)) μ τ σ B) :
    ∃ B' : μ.H →ₗ[ℂ] (R.ind τ).H →ₗ[ℂ] ((R.prodLeft A).ind σ).H,
      IsOuterTensor (MonoidHom.id (A × G)) μ (R.ind τ) ((R.prodLeft A).ind σ) B' := by
  let j : A × ↥R.P →* ↥(R.prodLeft A).P :=
    { toFun := fun x => ⟨(x.1, x.2), trivial, x.2.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine exists_isOuterTensor_unitaryInd R.toIwasawaDecomp (R.prodLeft A).toIwasawaDecomp rfl
    (j := j) (fun _ _ => rfl) (B := B) ⟨hB.inner_map, hB.dense, fun a p w v => ?_⟩
  exact hB.map_rho a (R.q p) w v

end Tensor

end ParQuot

end GSpinGGP
