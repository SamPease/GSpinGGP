/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OrthDecomp
import GSpinGGP.GGP.WavePacketChi
import GSpinGGP.Literature.SquareIntegrableInduction

/-!
# Intertwining operators between representations induced from square-integrable ones

Let `i_P^G(σ)` and `i_{P'}^G(σ')` be unitarily induced from irreducible square-integrable
representations of Levi subgroups.  If there is a nonzero bounded intertwining operator between
them, they are equivalent (`GGPData.isEquivalent_parInd_of_intertwining`).  In particular
`π_ν → π_{ν'}` nonzero implies `π_ν ≃ π_{ν'}` for the family `π_ν = i_P^G(σ_{iν})`
(`GGPData.ParIndData.isEquivalent_parInd_unramTwist`), which is used in Thesis §9.4
(Beuzart-Plessis, Astérisque 418, §7.5).

The input from the literature is `waldspurger2003_prop_III_4_1_ii`, about two induced
representations whose spaces of smooth vectors contain the same irreducible representation.  The
passage from a bounded operator to such a representation is proved here:

* `UnitaryRep.exists_isIrreducible_injective_comp`: if `A : π → π'` is a nonzero bounded
  intertwining operator and `π` is admissible, some irreducible subrepresentation of `π` is mapped
  injectively by `A`;
* `ParIndData.exists_injective_smoothInd`: a bounded injective intertwining operator
  `τ → i_P^G(σ)` gives an injective `G`-map `τ^∞ → i_P^G(σ^∞)`.

**Three cases.**  The statements on `parInd` make sense, and are true, over `ℝ` and `ℂ` too
(for `G` linear connected with compact centre: A. W. Knapp, *Representation theory of semisimple
groups*, Thm 14.90, p. 613).  The proofs are non-archimedean, through compact open subgroups.
-/

noncomputable section

open Topology

namespace GSpinGGP

/-- **A nonzero intertwining operator is injective on some irreducible subrepresentation.**  Let
`π` be an admissible unitary representation of a group whose neighbourhoods of `1` contain compact
open subgroups, and `A : π → π'` a nonzero bounded intertwining operator.  There are an irreducible
`τ` and an isometric intertwining operator `T : τ → π` with `A ∘ T` injective.

Proof: `W₀ = (ker A)ᗮ` is closed, invariant and nonzero, so it contains a nonzero vector fixed by a
compact open `K`, and `W₀ ∩ π^K` is finite-dimensional; an irreducible subrepresentation of `W₀`
meets `ker A` in `0`. -/
theorem UnitaryRep.exists_isIrreducible_injective_comp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U)
    {π π' : UnitaryRep G} (hπ : IsAdmissible π) {A : π.H →L[ℂ] π'.H} (hA0 : A ≠ 0)
    (hA : ∀ g v, A (π.ρ g v) = π'.ρ g (A v)) :
    ∃ τ : UnitaryRep G, τ.IsIrreducible ∧ ∃ T : τ.H →ₗᵢ[ℂ] π.H,
      (∀ g v, T (τ.ρ g v) = π.ρ g (T v)) ∧ Function.Injective fun v => A (T v) := by
  have hkc : IsClosed (A.ker : Set π.H) := A.isClosed_ker
  have : CompleteSpace A.ker := hkc.completeSpace_coe
  have hki : ∀ g, ∀ v ∈ A.ker, π.ρ g v ∈ A.ker := fun g v (hv : A v = 0) => by
    change A (π.ρ g v) = 0
    rw [hA, hv, map_zero]
  set W₀ : Submodule ℂ π.H := A.kerᗮ
  have hW₀ : IsClosed (W₀ : Set π.H) := Submodule.isClosed_orthogonal _
  have hW₀i : ∀ g, ∀ v ∈ W₀, π.ρ g v ∈ W₀ := fun g _ hv =>
    π.isUnitary.apply_mem_orthogonal hki g hv
  have hne : W₀ ≠ ⊥ := fun h => hA0 <| ContinuousLinearMap.ext fun v => by
    have hv : v ∈ A.ker := (Submodule.orthogonal_eq_bot_iff.1 h) ▸ Submodule.mem_top
    exact hv
  -- a nonzero smooth vector in `W₀`, fixed by a compact open `K`
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : Nontrivial (π.subrep W₀ hW₀ hW₀i).H :=
    ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (smoothVectors_ne_bot_of_dense (dense_smoothVectors_of_compactOpen hG (π.subrep W₀ hW₀ hW₀i)))
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff _).1 hv
  obtain ⟨K, hKo, hKc, hKU⟩ := hG _ (hUo.mem_nhds U.one_mem)
  have := hπ K hKo hKc
  obtain ⟨W, hW, hWi, hle, hirr, -⟩ := π.exists_le_isIrreducible_subrep K W₀ hW₀ hW₀i
    (Submodule.finiteDimensional_of_le inf_le_right) fun h => hv0 <| Subtype.ext <|
      (Submodule.mem_bot ℂ).1 <| h ▸ ⟨v.2, fun k hk => congrArg Subtype.val (hU k (hKU hk))⟩
  refine ⟨π.subrep W hW hWi, hirr, W.subtypeₗᵢ, fun _ _ => rfl, ?_⟩
  refine (injective_iff_map_eq_zero (A.toLinearMap ∘ₗ W.subtype)).2 fun w hw => Subtype.ext ?_
  exact (Submodule.mem_bot ℂ).1 ((Submodule.inf_orthogonal_eq_bot A.ker).le ⟨hw, hle w.2⟩)

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace ParIndData

/-- A bounded injective intertwining operator `τ → i_P^G(σ)`, `σ` admissible, gives an injective
`G`-map `τ^∞ → i_P^G(σ^∞)` (`smoothIndEquivParInd`). -/
theorem exists_injective_smoothInd (D : d.ParIndData) (hσ : IsAdmissible D.σ)
    {τ : UnitaryRep ↥d.G} {A : τ.H →L[ℂ] (d.parInd D).H} (hAi : Function.Injective A)
    (hA : ∀ g v, A (τ.ρ g v) = (d.parInd D).ρ g (A v)) :
    ∃ f : (smoothRep τ).IntertwiningMap D.smoothInd, Function.Injective f := by
  let B : (smoothRep τ).IntertwiningMap (smoothRep (d.parInd D)) :=
    ⟨(A.toLinearMap ∘ₗ (smoothVectors τ).subtype).codRestrict _
      fun v => map_mem_smoothVectors hA v.2, fun g => LinearMap.ext fun v => Subtype.ext (hA g v)⟩
  refine ⟨(D.smoothIndEquivParInd hσ).symm.toIntertwiningMap.comp B,
    (D.smoothIndEquivParInd hσ).symm.injective.comp fun v w h => Subtype.ext (hAi ?_)⟩
  exact congrArg Subtype.val h

/-- `σ` is admissible if it is square-integrable as a representation of `M(F)`. -/
private theorem isAdmissible_σ {D : d.ParIndData} {L : d.ReducedLeviDatum}
    {hL : d.IsLevi D.FW D.FV L.M} (hsq : L.IsSquareIntegrable (D.leviRep hL)) :
    IsAdmissible D.σ :=
  (isAdmissible_iff_isAdmissible_smoothRep D.σ).2 <|
    cartier_admissible_leviQuot d D.FW D.FV D.σ ((UnitaryRep.isIrreducible_comapCME _ D.σ).1 hsq.1)

end ParIndData

/-- **Two representations induced from square-integrable ones are equivalent as soon as there is a
nonzero bounded intertwining operator between them** (Waldspurger 2003, Prop. III.4.1(ii), p. 269,
with Beuzart-Plessis, Astérisque 418, §2.6, p. 51; the axiom `waldspurger2003_prop_III_4_1_ii`). -/
theorem isEquivalent_parInd_of_intertwining {L L' : d.ReducedLeviDatum} {D D' : d.ParIndData}
    {hL : d.IsLevi D.FW D.FV L.M} {hL' : d.IsLevi D'.FW D'.FV L'.M}
    (hsq : L.IsSquareIntegrable (D.leviRep hL)) (hsq' : L'.IsSquareIntegrable (D'.leviRep hL'))
    {A : (d.parInd D).H →L[ℂ] (d.parInd D').H} (hA0 : A ≠ 0)
    (hA : ∀ g v, A ((d.parInd D).ρ g v) = (d.parInd D').ρ g (A v)) :
    (d.parInd D).IsEquivalent (d.parInd D') := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨τ, hτ, T, hT, hinj⟩ := UnitaryRep.exists_isIrreducible_injective_comp
    (exists_compactOpenSubgroup_subset (G₀ := ↥d.G))
    (ParIndData.isAdmissible_parInd_of_isSquareIntegrable hsq) hA0 hA
  have h := D.exists_injective_smoothInd (ParIndData.isAdmissible_σ hsq)
    (A := T.toContinuousLinearMap) T.injective hT
  have h' := D'.exists_injective_smoothInd (ParIndData.isAdmissible_σ hsq')
    (A := A ∘L T.toContinuousLinearMap) hinj fun g v => (congrArg A (hT g v)).trans (hA g (T v))
  exact h.elim fun f hf => h'.elim fun f' hf' =>
    waldspurger2003_prop_III_4_1_ii hτ hsq hsq' f hf f' hf'

namespace ParIndData

variable {D : d.ParIndData} {L : d.ReducedLeviDatum} {hL : d.IsLevi D.FW D.FV L.M}

/-- The unramified twists `σ_{iν}` of a square-integrable `σ` are square-integrable. -/
theorem isSquareIntegrable_leviRep_unramTwist (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (ν : L.aMDual) : L.IsSquareIntegrable ((D.unramTwist L hL ν).leviRep hL) :=
  (L.isSquareIntegrable_congr (D.isEquivalent_comap_unramTwist L hL ν)).2
    (IsSquareIntegrableMod.twist hsq (L.unitaryUnramChar ν))

/-- **A nonzero intertwining operator `π_ν → π_{ν'}` forces `π_ν ≃ π_{ν'}`**, for
`π_ν = i_P^G(σ_{iν})` and `σ` square-integrable. -/
theorem isEquivalent_parInd_unramTwist (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {ν ν' : L.aMDual} {A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ]
      (d.parInd (D.unramTwist L hL ν')).H} (hA0 : A ≠ 0)
    (hA : ∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) :
    (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL ν')) :=
  isEquivalent_parInd_of_intertwining (isSquareIntegrable_leviRep_unramTwist hsq ν)
    (isSquareIntegrable_leviRep_unramTwist hsq ν') hA0 hA

end ParIndData

end GGPData

end GSpinGGP
