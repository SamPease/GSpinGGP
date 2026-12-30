/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.Representations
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

* `HasCentralChar.norm_inner_ρ_out`: `|⟨ω(m) v, w⟩|` depends only on `m A`, so the representatives
  `Quotient.out` in the definition do not matter.
* `isSquareIntegrableMod_congr`, `isGRegular_congr`: invariance under unitary equivalence.
* `isSquareIntegrableMod_of_compactSpace`: if `M / A` is compact, every irreducible `ω` with a
  central character on `A` is square-integrable modulo `A`.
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
Waldspurger 2003, §III.1, p. 263, on smooth vectors): `ω` is irreducible, `A` acts by a character,
and `m A ↦ |⟨ω(m) v, w⟩|` is square-integrable on `M / A` for all `v`, `w`.  The value at a coset is
read off at the representative `q.out`; any other gives the same
(`HasCentralChar.norm_inner_ρ_out`).  The measure is a left Haar measure of the group `M / A`.  Unified: no field is involved. -/
def IsSquareIntegrableMod [IsTopologicalGroup M] [LocallyCompactSpace M] (A : Subgroup M)
    [A.Normal] (ω : UnitaryRep M) : Prop :=
  letI : MeasurableSpace (M ⧸ A) := borel (M ⧸ A)
  haveI : BorelSpace (M ⧸ A) := ⟨rfl⟩
  ω.IsIrreducible ∧ (∃ χ : ↥A → ℂ, HasCentralChar ω A χ) ∧
    ∀ v w : ω.H, Integrable (fun q : M ⧸ A => ‖⟪ω.ρ q.out v, w⟫_ℂ‖ ^ 2)
      (Measure.haar : Measure (M ⧸ A))

variable {A : Subgroup M} {ω ω' : UnitaryRep M}

/-- **`|⟨ω(m) v, w⟩|` depends only on `m A`** when `A` acts by a (necessarily unitary)
character. -/
theorem HasCentralChar.norm_inner_ρ_out {χ : ↥A → ℂ} (hχ : HasCentralChar ω A χ) (m : M)
    (v w : ω.H) : ‖⟪ω.ρ (QuotientGroup.mk m : M ⧸ A).out v, w⟫_ℂ‖ = ‖⟪ω.ρ m v, w⟫_ℂ‖ := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul A m
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have : Nontrivial ω.H := ⟨v, 0, hv⟩
  have hn : ‖χ a‖ = 1 := hχ.norm_eq_one a
  have hmul : ω.ρ (m * a) v = ω.ρ m (ω.ρ (a : M) v) := by rw [map_mul]; rfl
  have hav : ω.ρ (a : M) v = χ a • v := by rw [hχ a]; rfl
  rw [ha, hmul, hav, map_smul, inner_smul_left, norm_mul, RCLike.norm_conj, hn, one_mul]

variable [IsTopologicalGroup M] [LocallyCompactSpace M] [A.Normal]

/-- Square-integrability modulo `A` is invariant under unitary equivalence. -/
theorem IsSquareIntegrableMod.congr (h : ω.IsEquivalent ω') (hω : IsSquareIntegrableMod A ω) :
    IsSquareIntegrableMod A ω' := by
  obtain ⟨hirr, ⟨χ, hχ⟩, hint⟩ := hω
  refine ⟨(UnitaryRep.isIrreducible_congr h).1 hirr, ⟨χ, hχ.of_equiv h⟩, fun v w => ?_⟩
  obtain ⟨U, hU⟩ := h
  obtain ⟨v, rfl⟩ := U.surjective v
  obtain ⟨w, rfl⟩ := U.surjective w
  simpa only [← hU, U.inner_map_map] using hint v w

theorem isSquareIntegrableMod_congr (h : ω.IsEquivalent ω') :
    IsSquareIntegrableMod A ω ↔ IsSquareIntegrableMod A ω' :=
  ⟨.congr h, .congr h.symm⟩

/-- **If `M / A` is compact, irreducible representations with a character on `A` are
square-integrable modulo `A`**: `m A ↦ |⟨ω(m) v, w⟩|²` is continuous on a compact group. -/
theorem isSquareIntegrableMod_of_compactSpace [CompactSpace (M ⧸ A)] (hirr : ω.IsIrreducible)
    {χ : ↥A → ℂ} (hχ : HasCentralChar ω A χ) : IsSquareIntegrableMod A ω := by
  refine ⟨hirr, ⟨χ, hχ⟩, fun v w => ?_⟩
  let _ : MeasurableSpace (M ⧸ A) := borel (M ⧸ A)
  have _ : BorelSpace (M ⧸ A) := ⟨rfl⟩
  have hc : Continuous fun q : M ⧸ A => ‖⟪ω.ρ q.out v, w⟫_ℂ‖ ^ 2 := by
    refine (QuotientGroup.isQuotientMap_mk A).continuous_iff.2 ?_
    have h : Continuous fun m : M => ⟪ω.ρ m v, w⟫_ℂ := (ω.strongCont v).inner continuous_const
    refine (h.norm.pow 2).congr fun m => ?_
    exact congrArg (· ^ 2) (hχ.norm_inner_ρ_out m v w).symm
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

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
    (ω : UnitaryRep ↥M) : IsGRegular M ω := fun n hn => (hn (hM n.2)).elim

/-- For `M = G` every representation is `G`-regular. -/
theorem isGRegular_top (ω : UnitaryRep ↥(⊤ : Subgroup G)) : IsGRegular ⊤ ω :=
  isGRegular_of_normalizer_le le_top ω

end GRegular

end GSpinGGP
