/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RepresentationTwist
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Basic
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Square-integrable representations modulo a subgroup, and `G`-regular representations

For a locally compact group `M` and a normal subgroup `A` (in the applications `M = M(F)` is a Levi
subgroup of a reductive group `G(F)` over a local field and `A = A_M(F)` the split component of its
centre):

* `IsSquareIntegrableMod A ω`: the unitary representation `ω` of `M` is irreducible, has a central
  character on `A`, and its matrix coefficients are square-integrable on `M / A`.  This is the
  definition of Beuzart-Plessis, Astérisque 418, §2.2, p. 44: "We say that an irreducible unitary
  representation `π` is square-integrable if for all `e, e' ∈ π` the function
  `g ∈ G(F)/A_G(F) ↦ |(π(g)e, e')|` is square-integrable."  The central character exists for every
  irreducible unitary representation and central `A` (Schur's lemma); it is a clause here because
  `A` is only assumed normal.
* `IsGRegular M ω`, for a subgroup `M` of `G`: no `n ∈ N_G(M) ∖ M` satisfies `ω ∘ Ad(n) ≃ ω`
  (Waldspurger, *La formule de Plancherel pour les groupes p-adiques*, J. Inst. Math. Jussieu 2
  (2003), §III.7, p. 276).

Both definitions are for topological groups, with no field in sight, and serve the `p`-adic, real
and complex cases alike.

## Main results

* `isSquareIntegrableMod_iff`: the definition is Tau Ceti's
  `ContRepresentation.IsSquareIntegrableMod` for the Haar measure of `M / A`, plus irreducibility.
* `isSquareIntegrableMod_congr`, `isGRegular_congr`: invariance under unitary equivalence.
* `IsSquareIntegrableMod.twist`: invariance under twists by unitary characters.
* `isSquareIntegrableMod_of_compactSpace`: if `M / A` is compact, every irreducible `ω` with a
  central character on `A` is square-integrable modulo `A`.
* `isSquareIntegrableMod_iff_compactSpace_of_finiteDimensional`: a finite-dimensional irreducible
  `ω` with a central character on `A` is square-integrable modulo `A` iff `M / A` is compact.
* `isGRegular_of_normalizer_le`, `isGRegular_top`: if `N_G(M) = M` (for instance `M = G`), every
  `ω` is `G`-regular.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace GSpinGGP

universe u

section SquareIntegrable

variable {M : Type u} [Group M] [TopologicalSpace M]

/-- **`ω` is square-integrable modulo `A`** (Beuzart-Plessis, Astérisque 418, §2.2, p. 44;
Waldspurger 2003, §III.1, p. 263, on smooth vectors): `ω` is irreducible, `A` acts by a unitary
character, and `m A ↦ |⟨ω(m) v, w⟩|` (Tau Ceti's `normCoeffMod`) is square-integrable on `M / A` for
all `v`, `w`.  The measure is a left Haar measure of the group `M / A`, on its Borel `σ`-algebra.
The definition is meant for closed `A` (so that `M / A` is Hausdorff), as in all the applications.
Unified: no field is involved. -/
def IsSquareIntegrableMod [IsTopologicalGroup M] [LocallyCompactSpace M] (A : Subgroup M)
    [A.Normal] (ω : UnitaryRep M) : Prop :=
  letI : MeasurableSpace (M ⧸ A) := borel (M ⧸ A)
  haveI : BorelSpace (M ⧸ A) := ⟨rfl⟩
  ω.IsIrreducible ∧ ∃ h : ω.toContRepresentation.HasUnitaryCentralCharacter A,
    ∀ v w : ω.H, MemLp (h.normCoeffMod v w) 2 (Measure.haar : Measure (M ⧸ A))

variable [IsTopologicalGroup M] [LocallyCompactSpace M] {A : Subgroup M} [A.Normal]
  {ω ω' : UnitaryRep M}

/-- The definition on any Borel `σ`-algebra of `M / A`. -/
theorem isSquareIntegrableMod_iff_memLp [m : MeasurableSpace (M ⧸ A)] [hm : BorelSpace (M ⧸ A)] :
    IsSquareIntegrableMod A ω ↔ ω.IsIrreducible ∧
      ∃ h : ω.toContRepresentation.HasUnitaryCentralCharacter A,
        ∀ v w : ω.H, MemLp (h.normCoeffMod v w) 2 (Measure.haar : Measure (M ⧸ A)) := by
  obtain rfl : m = borel (M ⧸ A) := hm.measurable_eq
  exact Iff.rfl

/-- **Comparison with Tau Ceti's `ContRepresentation.IsSquareIntegrableMod`**, which is stated on
the quotient `σ`-algebra of `M / A`.  That is the Borel one for instance if `M` is Polish and `A` is
closed. -/
theorem isSquareIntegrableMod_iff [MeasurableSpace M] [BorelSpace (M ⧸ A)] :
    IsSquareIntegrableMod A ω ↔ ω.IsIrreducible ∧
      ω.toContRepresentation.IsSquareIntegrableMod A Measure.haar :=
  isSquareIntegrableMod_iff_memLp.trans <| and_congr_right fun _ =>
    ⟨fun ⟨h, hL⟩ => ⟨h, hL⟩, fun h => ⟨h.hasUnitaryCentralCharacter, h.memLp⟩⟩

/-- Square-integrability modulo `A` is invariant under unitary equivalence. -/
theorem IsSquareIntegrableMod.congr (h : ω.IsEquivalent ω') (hω : IsSquareIntegrableMod A ω) :
    IsSquareIntegrableMod A ω' := by
  obtain ⟨hirr, hχ, hL⟩ := hω
  obtain ⟨U, hU⟩ := h
  let T : ContIntertwiningMap ω.toContRepresentation ω'.toContRepresentation :=
    ⟨U.toContinuousLinearEquiv.toContinuousLinearMap, fun g => ContinuousLinearMap.ext (hU g)⟩
  have hχ' := hχ.of_surjective T U.surjective
  refine ⟨(UnitaryRep.isIrreducible_congr ⟨U, hU⟩).1 hirr, hχ', fun v w => ?_⟩
  obtain ⟨v, rfl⟩ := U.surjective v
  obtain ⟨w, rfl⟩ := U.surjective w
  rw [show hχ'.normCoeffMod (U v) (U w) = hχ.normCoeffMod v w from
    hχ.normCoeffMod_map_map T U.norm_map hχ' v w]
  exact hL v w

theorem isSquareIntegrableMod_congr (h : ω.IsEquivalent ω') :
    IsSquareIntegrableMod A ω ↔ IsSquareIntegrableMod A ω' :=
  ⟨.congr h, .congr h.symm⟩

/-- **Twisting by a unitary character preserves square-integrability modulo `A`**: the absolute
values of the matrix coefficients do not change. -/
theorem IsSquareIntegrableMod.twist (hω : IsSquareIntegrableMod A ω) (χ : M →ₜ* Circle) :
    IsSquareIntegrableMod A (ω.twist χ) := by
  obtain ⟨hirr, hc, hL⟩ := hω
  have hχ (m : M) : ‖((Circle.toUnits.comp (χ : M →* Circle)) m : ℂ)‖ = 1 := Circle.norm_coe (χ m)
  refine ⟨(ω.isIrreducible_twist_iff χ).2 hirr, hc.charTwist hχ, fun v w => ?_⟩
  exact (hc.normCoeffMod_charTwist hχ (hc.charTwist hχ) v w).symm ▸ hL v w

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [A.Normal] in
/-- For the `σ`-algebra on `M` pulled back from the Borel one of `M / A`, the quotient `σ`-algebra
of `M / A` is the Borel one.  This makes Tau Ceti's statements, which are for the quotient
`σ`-algebra, available without a hypothesis on `M` or `A`. -/
private theorem borelSpace_quotient_of_comap (A : Subgroup M) :
    letI : MeasurableSpace M :=
      MeasurableSpace.comap (QuotientGroup.mk : M → M ⧸ A) (borel (M ⧸ A))
    BorelSpace (M ⧸ A) := by
  let _ : MeasurableSpace M :=
    MeasurableSpace.comap (QuotientGroup.mk : M → M ⧸ A) (borel (M ⧸ A))
  refine ⟨?_⟩
  ext s
  change MeasurableSet[MeasurableSpace.comap QuotientGroup.mk (borel (M ⧸ A))]
    (QuotientGroup.mk ⁻¹' s) ↔ MeasurableSet[borel (M ⧸ A)] s
  constructor
  · rintro ⟨t, ht, hts⟩
    rwa [← QuotientGroup.mk_surjective.preimage_injective hts]
  · exact fun hs => ⟨s, hs, rfl⟩

/-- **If `M / A` is compact, irreducible representations with a unitary character on `A` are
square-integrable modulo `A`.** -/
theorem isSquareIntegrableMod_of_compactSpace [CompactSpace (M ⧸ A)] (hirr : ω.IsIrreducible)
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) : IsSquareIntegrableMod A ω := by
  let _ : MeasurableSpace M :=
    MeasurableSpace.comap (QuotientGroup.mk : M → M ⧸ A) (borel (M ⧸ A))
  have _ : BorelSpace (M ⧸ A) := borelSpace_quotient_of_comap A
  exact isSquareIntegrableMod_iff.2 ⟨hirr, ω.isUnitary.isSquareIntegrableMod ω.strongCont hχ⟩

/-- **A finite-dimensional irreducible representation with a unitary character on `A` is
square-integrable modulo `A` if and only if `M / A` is compact.** -/
theorem isSquareIntegrableMod_iff_compactSpace_of_finiteDimensional [FiniteDimensional ℂ ω.H]
    (hirr : ω.IsIrreducible) (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) :
    IsSquareIntegrableMod A ω ↔ CompactSpace (M ⧸ A) := by
  let _ : MeasurableSpace M :=
    MeasurableSpace.comap (QuotientGroup.mk : M → M ⧸ A) (borel (M ⧸ A))
  have _ : BorelSpace (M ⧸ A) := borelSpace_quotient_of_comap A
  have _ : Nontrivial ω.H := hirr.1
  rw [isSquareIntegrableMod_iff, and_iff_right hirr,
    ω.isUnitary.isSquareIntegrableMod_iff_isFiniteMeasure ω.strongCont hχ]
  exact ⟨fun h => by
      by_contra hc
      have : NoncompactSpace (M ⧸ A) := not_compactSpace_iff.1 hc
      exact h.measure_univ_lt_top.ne (measure_univ_of_isMulLeftInvariant _),
    fun _ => inferInstance⟩

end SquareIntegrable

section GRegular

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **`ω` is `G`-regular**, for a unitary representation `ω` of a subgroup `M` of `G`: for every
`n ∈ N_G(M)` outside `M`, the representation `m ↦ ω(n m n⁻¹)` is not equivalent to `ω`.

Waldspurger 2003, §III.7, p. 276: "Posons `W(G|M) = {s ∈ W^G ; s·M = M}/W^M`. Pour `s ∈ W(G|M)`, la
classe `sω` est bien définie. On dit que `ω` est `G`-régulière si `ω ≄ sω` pour tout
`s ∈ W(G|M) − {1}`."  Here `W(G|M) = N_G(M)/M`, and `sω` is the class of `m ↦ ω(n⁻¹ m n)` for `n`
representing `s`; since `n` runs over a set stable under inversion, `n` and `n⁻¹` may be exchanged.
Unified: no field is involved. -/
def IsGRegular (M : Subgroup G) (ω : UnitaryRep ↥M) : Prop :=
  ∀ n : ↥(Subgroup.normalizer (M : Set G)), (n : G) ∉ M →
    ¬ (ω.comap (M.normalizerConj n).toMonoidHom (M.normalizerConj n).continuous).IsEquivalent ω

variable {M : Subgroup G} {ω ω' : UnitaryRep ↥M}

/-- `G`-regularity is invariant under unitary equivalence. -/
theorem IsGRegular.congr (h : ω.IsEquivalent ω') (hω : IsGRegular M ω) : IsGRegular M ω' := by
  intro n hn h'
  obtain ⟨U, hU⟩ := h
  have hc : (ω.comap (M.normalizerConj n).toMonoidHom
      (M.normalizerConj n).continuous).IsEquivalent
      (ω'.comap (M.normalizerConj n).toMonoidHom (M.normalizerConj n).continuous) :=
    ⟨U, fun m v => hU _ v⟩
  exact hω n hn ((hc.trans h').trans (UnitaryRep.IsEquivalent.symm ⟨U, hU⟩))

theorem isGRegular_congr (h : ω.IsEquivalent ω') : IsGRegular M ω ↔ IsGRegular M ω' :=
  ⟨.congr h, .congr h.symm⟩

/-- If `N_G(M) ≤ M`, every representation of `M` is `G`-regular. -/
theorem isGRegular_of_normalizer_le (hM : Subgroup.normalizer (M : Set G) ≤ M)
    (ω : UnitaryRep ↥M) : IsGRegular M ω := fun n hn => (hn (hM n.property)).elim

/-- For `M = G` every representation is `G`-regular. -/
theorem isGRegular_top (ω : UnitaryRep ↥(⊤ : Subgroup G)) : IsGRegular ⊤ ω :=
  isGRegular_of_normalizer_le le_top ω

end GRegular

end GSpinGGP
