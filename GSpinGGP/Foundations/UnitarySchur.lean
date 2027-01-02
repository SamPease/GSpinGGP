/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.CentralCharacter
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Schur's lemma for irreducible unitary representations

For a strongly continuous unitary representation `π` whose only closed `π(G)`-stable subspaces
are `0` and `H`, every bounded operator commuting with `π(G)` is a scalar (Dixmier, *Les
C\*-algèbres et leurs représentations*, 13.1.4 (i) ⇒ (ii); the same for involutive algebras is
2.3.1).

This is Tau Ceti's Schur lemma for continuous representations on Hilbert spaces
(`ContRepresentation.IsTopologicallyIrreducible.exists_eq_smul_one`), restated for `UnitaryRep`.

## Main results

* `dixmier_commutant_scalar`: Schur's lemma for irreducible unitary representations.
* `schur_central`: the centre acts by scalars.
* `exists_monoidHom_circle_of_isIrreducible`: a group mapping to the centre acts through a unitary
  character.
* `exists_isometry_of_intertwines`: a nonzero bounded intertwiner from an irreducible representation
  gives an isometric one.
* `isEquivalent_of_intertwines_of_isIrreducible`: a nonzero bounded intertwiner between irreducible
  unitary representations induces a unitary equivalence.
* `exists_inner_eq_mul_of_intertwining`: the version for two intertwining operators.
* `isIrreducible_of_finrank_eq_one`: a one-dimensional unitary representation is irreducible.
* `adjoint_mem_fixedSpace_of_intertwines`: the adjoint of a bounded intertwiner preserves
  `K`-fixed vectors.
* `biInvariant_mem_fixedSpace`: a `K`-bi-invariant operator and its adjoint map into `π^K`.
-/

open Module
open scoped InnerProductSpace

namespace GSpinGGP

/-- **Schur's lemma for unitary representations** (Dixmier, *Les C\*-algèbres et leurs
représentations*, Gauthier-Villars 1964, 13.1.4, p. 250, (i) ⇒ (ii); the same for involutive
algebras is 2.3.1): for a continuous unitary representation `π` of a topological group `G` whose
only closed `π(G)`-stable subspaces are `0` and `H`, the commutant of `π(G)` in `L(H)` consists of
the scalars. Continuity of `π` is not used. -/
theorem dixmier_commutant_scalar {G : Type*} [Group G] [TopologicalSpace G] (π : UnitaryRep G)
    (hπ : π.IsIrreducible) (T : π.H →L[ℂ] π.H) (hT : ∀ g, T * π.ρ g = π.ρ g * T) :
    ∃ c : ℂ, T = c • (1 : π.H →L[ℂ] π.H) :=
  have : Nontrivial π.H := hπ.1
  ((ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant
    π.toContRepresentation).2 hπ).exists_eq_smul_one π.isUnitary fun g => (hT g).symm

/-- **Schur's lemma for two intertwining operators**: for `ρ` irreducible and two intertwining maps
`X`, `Y` from `ρ` to a unitary representation, `⟪Y v', X v⟫ = c ⟪v', v⟫` for a constant `c`. -/
theorem exists_inner_eq_mul_of_intertwining {D : Type*} [Group D] [TopologicalSpace D]
    {ρ : UnitaryRep D} (hρ : ρ.IsIrreducible) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {τ : ContRepresentation ℂ D H} (hτ : τ.IsUnitary)
    (X Y : ContIntertwiningMap ρ.toContRepresentation τ) :
    ∃ c : ℂ, ∀ v v', ⟪Y v', X v⟫_ℂ = c * ⟪v', v⟫_ℂ := by
  let Z := (Y.adjoint ρ.isUnitary hτ).comp X
  obtain ⟨c, hc⟩ := dixmier_commutant_scalar ρ hρ Z.toContinuousLinearMap Z.isIntertwining'
  refine ⟨c, fun v v' => ?_⟩
  rw [← inner_smul_right]
  exact (ContinuousLinearMap.adjoint_inner_right Y.toContinuousLinearMap v' (X v)).symm.trans
    (congrArg (inner ℂ v') (DFunLike.congr_fun hc v))

/-- **The centre acts by scalars** in an irreducible unitary representation (used for the central
character of tempered representations, Thesis §3.1.2): `π(z)` commutes with `π(G)` for `z` central,
so it is a scalar by `dixmier_commutant_scalar`. -/
theorem schur_central {G : Type*} [Group G] [TopologicalSpace G] (π : UnitaryRep G)
    (hπ : π.IsIrreducible) :
    ∃ χ : ↥(Subgroup.center G) → ℂ, HasCentralChar π (Subgroup.center G) χ := by
  choose χ hχ using fun z : ↥(Subgroup.center G) =>
    dixmier_commutant_scalar π hπ (π.ρ z) fun g => by
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 z.property g).symm]
  exact ⟨χ, hχ⟩

/-- **A group `A` that maps to the centre of `G` acts through a unitary character** in an irreducible
unitary representation of `G` (Tau Ceti's `hasUnitaryCentralCharacter`, with values in `Circle`). -/
theorem exists_monoidHom_circle_of_isIrreducible {G A : Type*} [Group G] [TopologicalSpace G]
    [Group A] {π : UnitaryRep G} (hπ : π.IsIrreducible) (j : A →* G)
    (hj : ∀ a, j a ∈ Subgroup.center G) :
    ∃ η : A →* Circle, ∀ a, π.ρ (j a) = (η a : ℂ) • 1 := by
  obtain ⟨ψ, hψ⟩ := ((ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant
    π.toContRepresentation).2 hπ).hasUnitaryCentralCharacter π.isUnitary le_rfl
  exact ⟨TauCeti.circleEquivUnitary.symm.toMulEquiv.toMonoidHom.comp (ψ.comp (j.codRestrict _ hj)),
    fun a => ContinuousLinearMap.ext (hψ ⟨j a, hj a⟩)⟩

/-- **A nonzero intertwining operator from an irreducible representation gives an isometric one**
(Tau Ceti's `exists_unitarilyEquivalent_subrepresentation`).  The target is a representation of a
group `C`, restricted along a homomorphism `ι : D → C`; continuity of `ι` is not used. -/
theorem exists_isometry_of_intertwines {C D : Type*} [Group C] [TopologicalSpace C] [Group D]
    [TopologicalSpace D] {ρ : UnitaryRep D} (hρ : ρ.IsIrreducible) {π : UnitaryRep C} (ι : D →* C)
    (A : ρ.H →L[ℂ] π.H) (hA0 : A ≠ 0) (hA : ∀ d v, A (ρ.ρ d v) = π.ρ (ι d) (A v)) :
    ∃ T : ρ.H →ₗᵢ[ℂ] π.H, ∀ d v, T (ρ.ρ d v) = π.ρ (ι d) (T v) := by
  have : Nontrivial ρ.H := hρ.1
  have hirr : ρ.toContRepresentation.IsTopologicallyIrreducible :=
    (ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant _).2 hρ
  let S : ContIntertwiningMap ρ.toContRepresentation (π.toContRepresentation.restrict ι) :=
    ⟨A, fun d => ContinuousLinearMap.ext fun v => hA d v⟩
  have hS0 : S ≠ 0 := fun h => hA0 (congrArg ContIntertwiningMap.toContinuousLinearMap h)
  obtain ⟨W, hW, -, heq⟩ := hirr.exists_unitarilyEquivalent_subrepresentation ρ.isUnitary
    (π.isUnitary.restrict ι) hS0
  obtain ⟨U, hU⟩ := ContRepresentation.unitarilyEquivalent_iff.1 heq
  exact ⟨W.subtypeₗᵢ.comp U.toLinearIsometry, fun d v => congrArg Subtype.val (hU d v)⟩

/-- **Schur equivalence for irreducible unitary representations**: if `π, π'` are irreducible
unitary representations admitting a nonzero bounded intertwiner `A : π → π'`, then `π ≃ π'`
unitarily (`exists_isometry_of_intertwines`). -/
theorem isEquivalent_of_intertwines_of_isIrreducible {G : Type*} [Group G] [TopologicalSpace G]
    {π π' : UnitaryRep G} (hπ : π.IsIrreducible) (hπ' : π'.IsIrreducible)
    (A : π.H →L[ℂ] π'.H) (hA0 : A ≠ 0) (hA : ∀ g v, A (π.ρ g v) = π'.ρ g (A v)) :
    π.IsEquivalent π' := by
  have : Nontrivial π.H := hπ.1
  obtain ⟨T, hT⟩ := exists_isometry_of_intertwines hπ (MonoidHom.id G) A hA0 hA
  have h : LinearMap.range T.toLinearMap = ⊤ := (hπ'.2 _
    T.isometry.isClosedEmbedding.isClosed_range (by
      rintro g _ ⟨v, rfl⟩; exact ⟨π.ρ g v, hT g v⟩)).resolve_left fun h0 => by
    obtain ⟨v, hv⟩ := exists_ne (0 : π.H)
    exact hv (T.injective (((Submodule.mem_bot ℂ).1 (h0 ▸ ⟨v, rfl⟩)).trans (map_zero T).symm))
  exact ⟨LinearIsometryEquiv.ofSurjective T (LinearMap.range_eq_top.1 h), hT⟩

/-- Any one-dimensional unitary representation is irreducible. -/
theorem isIrreducible_of_finrank_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    (π : UnitaryRep G) (h : finrank ℂ π.H = 1) : π.IsIrreducible :=
  have : IsSimpleModule ℂ π.H := isSimpleModule_iff_finrank_eq_one.2 h
  ⟨nontrivial_of_finrank_eq_succ h, fun W _ _ => eq_bot_or_eq_top W⟩

/-- The adjoint of a bounded intertwiner preserves `K`-fixed vectors. -/
theorem adjoint_mem_fixedSpace_of_intertwines {G : Type*} [Group G] [TopologicalSpace G]
    {π π' : UnitaryRep G} (A : π.H →L[ℂ] π'.H)
    (hA : ∀ g v, A (π.ρ g v) = π'.ρ g (A v)) (K : Subgroup G) {w : π'.H}
    (hw : w ∈ fixedSpace π' K) : ContinuousLinearMap.adjoint A w ∈ fixedSpace π K := by
  intro k hk
  refine ext_inner_right ℂ fun x => ?_
  refine (π.isUnitary.inner_map_left k _ x).trans ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪w, A (π.ρ k⁻¹ x)⟫_ℂ = _
  rw [hA k⁻¹ x]
  refine (π'.isUnitary.inner_map_left k w (A x)).symm.trans ?_
  change ⟪π'.ρ k w, A x⟫_ℂ = _
  rw [hw k hk, ContinuousLinearMap.adjoint_inner_left]

/-- A `K`-bi-invariant operator maps `π.H` into `π^K`, and so does its adjoint. -/
theorem biInvariant_mem_fixedSpace {G : Type*} [Group G] [TopologicalSpace G]
    {π : UnitaryRep G} {K : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    (∀ v, T v ∈ fixedSpace π K) ∧ (∀ v, ContinuousLinearMap.adjoint T v ∈ fixedSpace π K) := by
  refine ⟨fun v k hk => DFunLike.congr_fun (hT k hk).1 v, fun v k hk => ?_⟩
  refine ext_inner_right ℂ fun x => ?_
  rw [show ⟪π.ρ k (ContinuousLinearMap.adjoint T v), x⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint T v, π.ρ k⁻¹ x⟫_ℂ from π.isUnitary.inner_map_left k _ x,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (inner ℂ v) (DFunLike.congr_fun (hT k⁻¹ (K.inv_mem hk)).2 x)

/-- If `T` is bi-invariant under an open subgroup `K`, then `T π(x)` is bi-invariant under a
smaller open subgroup, which depends only on `K` and `x`. -/
theorem exists_biInvariant_comp_rho {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Subgroup G} (hK : IsOpen (K : Set G)) (x : G) :
    ∃ K₁ ≤ K, IsOpen (K₁ : Set G) ∧ ∀ (π : UnitaryRep G) (T : π.H →L[ℂ] π.H),
      (∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) →
        ∀ k ∈ K₁, π.ρ k ∘L (T ∘L π.ρ x) = T ∘L π.ρ x ∧ (T ∘L π.ρ x) ∘L π.ρ k = T ∘L π.ρ x := by
  refine ⟨K ⊓ K.comap (MulAut.conj x).toMonoidHom, inf_le_left, hK.inter (hK.preimage ?_),
    fun π T hT k hk => ⟨?_, ?_⟩⟩
  · change Continuous fun k => x * k * x⁻¹
    fun_prop
  · rw [← ContinuousLinearMap.comp_assoc, (hT k hk.1).1]
  · have h2 : T ∘L π.ρ (x * k * x⁻¹) = T := (hT _ hk.2).2
    have h1 : π.ρ x ∘L π.ρ k = π.ρ (x * k * x⁻¹) ∘L π.ρ x := by
      change π.ρ x * π.ρ k = π.ρ _ * π.ρ x
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [ContinuousLinearMap.comp_assoc, h1, ← ContinuousLinearMap.comp_assoc, h2]

end GSpinGGP
