/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.HarishChandraLevi
import GSpinGGP.Literature.GermUniqueLevi
import GSpinGGP.GGP.Germs
import GSpinGGP.GGP.LeviNondeg
import GSpinGGP.Sanity.AxiomRedTeam.SmoothRepresentations

/-!
# Red-team checks: Harish-Chandra's theorems on a Levi subgroup

Checks of `hc_character_exists_admissible_levi`, `hc_character_isQuasiCharacter_admissible_levi`
(`Literature/HarishChandraLevi.lean`) and `germ_unique_levi` (`Literature/GermUniqueLevi.lean`).

* **(C) `M = G`.** For a flag Levi datum with empty flags, `M(F) = G(F)` (`Mamb_eq_of_len_eq_zero`)
  and `𝔩 = 𝔤` (`lie_eq_of_len_eq_zero`). The instances of the three axioms at such a datum are
  proved from the corresponding axioms for `G` (`germ_unique`, `hc_character_exists_admissible`
  with `hcDisc_ne_zero_iff_mem_regularSet`, `hc_character_isQuasiCharacter_admissible`), without the
  new axioms (`germ_unique_levi_of_len_eq_zero`, `hc_character_exists_admissible_levi_of_len_eq_zero`,
  `hc_character_isQuasiCharacter_admissible_levi_of_len_eq_zero`): at `M = G` they say nothing new.
* **(V) hypotheses satisfiable.** For every datum, the trivial representation of `M(F)` is
  irreducible and admissible (`trivial_isIrreducible`, `trivial_isAdmissible`); at empty flags the
  nondegeneracy hypothesis holds at every semisimple point (`nondegenerate_of_len_eq_zero`, from
  `restrictForm_lieCentralizer_nondegenerate`).
* **θ = 0.** With `germ_unique_levi`, the germs of the zero function on `M(F)` vanish
  (`germ_levi_zero`); without uniqueness `germ` on `M(F)` would read an arbitrary expansion of `0`.
* **Existence content.** `germ_unique_levi` forces `ĵ(O, ·) ≠ 0` near `0` for every regular `O`
  (`levi_jHat_ne_zero`), i.e. that an orbit measure of `O` exists: the axiom asserts this, as
  `germ_unique` does for `G` (`germ_unique_forces_jHat_ne_zero`).

* **(V) `hnd` on every Levi.** The nondegeneracy hypothesis holds for every flag Levi datum
  (`hnd_holds`, from `FlagLeviDatum.restrictForm_lieCentralizer_nondegenerate`), so the two Levi
  axioms that carry it are not weakened to vacuity on proper Levi subgroups.

Not covered: the conclusions on proper Levi subgroups, nonzero nilpotent orbits.
-/

open MeasureTheory Topology GSpinGGP

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatumCheck

variable (L : d.FlagLeviDatum)

theorem wtW_eq_zero (hW : L.FW.len = 0) (j : L.ιW) : L.wtW j = 0 := by
  have h1 := L.hsW.wt_le j
  have h2 := L.hsW.neg_len_le j
  rw [hW] at h1 h2
  omega

theorem wtV_eq_zero (hV : L.FV.len = 0) (j : L.ιV) : L.wtV j = 0 := by
  have h1 := L.hsV.wt_le j
  have h2 := L.hsV.neg_len_le j
  rw [hV] at h1 h2
  omega

/-- **`M(F) = G(F)` for empty flags.** -/
theorem Mamb_eq_of_len_eq_zero (hW : L.FW.len = 0) (hV : L.FV.len = 0) : L.Mamb = d.G := by
  have hM : L.M = ⊤ := eq_top_iff.2 fun g _ =>
    ⟨mem_flagLevi_iff.2 fun j i hi => absurd (by rw [wtW_eq_zero L hW i, wtW_eq_zero L hW j]) hi,
      mem_flagLevi_iff.2 fun j i hi => absurd (by rw [wtV_eq_zero L hV i, wtV_eq_zero L hV j]) hi⟩
  rw [GGPData.FlagLeviDatum.Mamb, hM, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- With all weights `0`, the weight projections are `1` (weight `0`) and `0` (other weights). -/
theorem wtProj_of_forall_eq_zero {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) {wt : ι → ℤ} (h : ∀ j, wt j = 0) (w : ℤ) :
    wtProj b wt w = if w = 0 then LinearMap.id else 0 := by
  refine b.ext fun j => ?_
  have hj : wtProj b wt w (b j) = if wt j = w then b j else 0 := by simp [wtProj]
  rw [hj, h j]
  by_cases hw : w = 0
  · subst hw; simp
  · simp [hw, Ne.symm hw]

/-- **`𝔩 = 𝔤` for empty flags.** -/
theorem lie_eq_of_len_eq_zero (hW : L.FW.len = 0) (hV : L.FV.len = 0) : L.lie = d.lie := by
  ext X
  constructor
  · exact fun hX => L.lie_le hX
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun w => ?_⟩, ⟨h2, fun w => ?_⟩⟩
    · rw [wtProj_of_forall_eq_zero L.bW (wtW_eq_zero L hW)]
      split_ifs <;> simp
    · rw [wtProj_of_forall_eq_zero L.bV (wtV_eq_zero L hV)]
      split_ifs <;> simp

end FlagLeviDatumCheck

open FlagLeviDatumCheck

/-! ## (C) `M = G`: the new axioms follow from the old ones -/

/-- `germ_unique` transported to any `(G', 𝔤') = (G, 𝔤)`. -/
theorem germ_unique_of_eq {G' : Subgroup d.ambientˣ} {𝔤' : LieSubalgebra F d.ambient}
    (hG : G' = d.G) (h𝔤 : 𝔤' = d.lie) (ψ : NontrivialAddChar F) (θ : ↥G' → ℂ) (x : ↥G')
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (c c' : NilOrbit (grpCentralizer G' x) (lieCentralizer 𝔤' ((x : d.ambientˣ) : d.ambient)) → ℂ)
    (hc : HasGermExpansion G' 𝔤' d.bilin ψ θ x c)
    (hc' : HasGermExpansion G' 𝔤' d.bilin ψ θ x c') :
    ∀ O ∈ NilReg (grpCentralizer G' x) (lieCentralizer 𝔤' ((x : d.ambientˣ) : d.ambient)),
      c O = c' O := by
  subst hG h𝔤
  exact germ_unique d ψ θ x hx c c' hc hc'

/-- **(C)** The instance of `germ_unique_levi` at a datum with empty flags, proved from
`germ_unique` (without `germ_unique_levi`). -/
theorem germ_unique_levi_of_len_eq_zero (L : d.FlagLeviDatum) (hW : L.FW.len = 0)
    (hV : L.FV.len = 0) (ψ : NontrivialAddChar F) (θ : ↥L.Mamb → ℂ) (x : ↥L.Mamb)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (hnd : (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate)
    (c c' : NilOrbit (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))
      → ℂ)
    (hc : HasGermExpansion L.Mamb L.lie d.bilin ψ θ x c)
    (hc' : HasGermExpansion L.Mamb L.lie d.bilin ψ θ x c') :
    ∀ O ∈ NilReg (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)),
      c O = c' O :=
  germ_unique_of_eq (Mamb_eq_of_len_eq_zero L hW hV) (lie_eq_of_len_eq_zero L hW hV) ψ θ x hx c c'
    hc hc'

/-- `hc_character_exists_admissible` (with `hcDisc ≠ 0 ↔ regular`) transported to any `G' = G`. -/
theorem hc_character_exists_admissible_of_eq {G' : Subgroup d.ambientˣ}
    {𝔤' : LieSubalgebra F d.ambient} [LocallyCompactSpace ↥G'] (hG : G' = d.G) (h𝔤 : 𝔤' = d.lie)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ ↥G' V)
    (hirr : ρ.IsIrreducible) (hadm : ρ.IsAdmissible) :
    ∃ θ : ↥G' → ℂ, ρ.IsCharacterOf θ ∧ ContinuousOn θ (regularSet G' 𝔤') := by
  subst hG h𝔤
  obtain ⟨θ, hθ, hcont⟩ := hc_character_exists_admissible d ρ hirr hadm
  refine ⟨θ, hθ, ?_⟩
  have hset : {x : ↥d.G | hcDisc d x ≠ 0} = regularSet d.G d.lie :=
    Set.ext fun x => hcDisc_ne_zero_iff_mem_regularSet d x
  rwa [hset] at hcont

/-- **(C)** The instance of `hc_character_exists_admissible_levi` at a datum with empty flags,
proved from `hc_character_exists_admissible`.  The axiom for `G` is stated on `{hcDisc ≠ 0}`, so
the reduction goes through `hcDisc_ne_zero_iff_mem_regularSet` and hence uses
`jantzen_finrank_soCentMat_ge`. -/
theorem hc_character_exists_admissible_levi_of_len_eq_zero (L : d.FlagLeviDatum)
    (hW : L.FW.len = 0) (hV : L.FV.len = 0) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ ↥L.Mamb V) (hirr : ρ.IsIrreducible) (hadm : ρ.IsAdmissible) :
    ∃ θ : ↥L.Mamb → ℂ, ρ.IsCharacterOf θ ∧ ContinuousOn θ (regularSet L.Mamb L.lie) :=
  hc_character_exists_admissible_of_eq (Mamb_eq_of_len_eq_zero L hW hV)
    (lie_eq_of_len_eq_zero L hW hV) ρ hirr hadm

/-- `hc_character_isQuasiCharacter_admissible` transported to any `(G', 𝔤') = (G, 𝔤)`. -/
theorem hc_character_isQuasiCharacter_admissible_of_eq {G' : Subgroup d.ambientˣ}
    {𝔤' : LieSubalgebra F d.ambient} [LocallyCompactSpace ↥G'] (hG : G' = d.G) (h𝔤 : 𝔤' = d.lie)
    (ψ : NontrivialAddChar F) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ ↥G' V) (hirr : ρ.IsIrreducible) (hadm : ρ.IsAdmissible) :
    IsQuasiCharacter G' 𝔤' d.bilin ψ (ρ.characterOn (regularSet G' 𝔤')) := by
  subst hG h𝔤
  exact hc_character_isQuasiCharacter_admissible d ψ ρ hirr hadm

/-- **(C)** The instance of `hc_character_isQuasiCharacter_admissible_levi` at a datum with empty
flags, proved from `hc_character_isQuasiCharacter_admissible` (the hypothesis `hnd` is not used). -/
theorem hc_character_isQuasiCharacter_admissible_levi_of_len_eq_zero (L : d.FlagLeviDatum)
    (hW : L.FW.len = 0) (hV : L.FV.len = 0) (ψ : NontrivialAddChar F) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ ↥L.Mamb V) (hirr : ρ.IsIrreducible)
    (hadm : ρ.IsAdmissible)
    (hnd : ∀ x : ↥L.Mamb, IsSS F ((x : d.ambientˣ) : d.ambient) →
      (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate) :
    IsQuasiCharacter L.Mamb L.lie d.bilin ψ (ρ.characterOn (regularSet L.Mamb L.lie)) :=
  hc_character_isQuasiCharacter_admissible_of_eq (Mamb_eq_of_len_eq_zero L hW hV)
    (lie_eq_of_len_eq_zero L hW hV) ψ ρ hirr hadm

/-! ## (V) The hypotheses are satisfiable -/

/-- The nondegeneracy hypothesis, transported from `restrictForm_lieCentralizer_nondegenerate`. -/
theorem nondegenerate_of_eq {G' : Subgroup d.ambientˣ} {𝔤' : LieSubalgebra F d.ambient}
    (hG : G' = d.G) (h𝔤 : 𝔤' = d.lie) (x : ↥G') (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    (restrictForm (lieCentralizer 𝔤' ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate := by
  subst hG h𝔤
  exact restrictForm_lieCentralizer_nondegenerate d x hx

/-- **(V)** At empty flags the hypothesis `hnd` of the two Levi axioms holds at every semisimple
point. -/
theorem nondegenerate_of_len_eq_zero (L : d.FlagLeviDatum) (hW : L.FW.len = 0)
    (hV : L.FV.len = 0) (x : ↥L.Mamb) (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate :=
  nondegenerate_of_eq (Mamb_eq_of_len_eq_zero L hW hV) (lie_eq_of_len_eq_zero L hW hV) x hx

/-- **(V)** For every datum, the trivial representation of `M(F)` satisfies the hypotheses of the
two character axioms, so they are not vacuous; their conclusions for it, at empty flags, also follow
from the axioms for `G`. -/
example (L : d.FlagLeviDatum) (ψ : NontrivialAddChar F) (hW : L.FW.len = 0) (hV : L.FV.len = 0) :
    (∃ θ : ↥L.Mamb → ℂ, (Representation.trivial ℂ ↥L.Mamb ℂ).IsCharacterOf θ ∧
      ContinuousOn θ (regularSet L.Mamb L.lie)) ∧
    IsQuasiCharacter L.Mamb L.lie d.bilin ψ
      ((Representation.trivial ℂ ↥L.Mamb ℂ).characterOn (regularSet L.Mamb L.lie)) :=
  ⟨hc_character_exists_admissible_levi d L _ trivial_isIrreducible trivial_isAdmissible,
    hc_character_isQuasiCharacter_admissible_levi d L ψ _ trivial_isIrreducible
      trivial_isAdmissible (nondegenerate_of_len_eq_zero L hW hV)⟩

/-- **(V)** The hypothesis `hnd` of the Levi axioms holds for every flag Levi datum. -/
theorem hnd_holds (L : d.FlagLeviDatum) :
    ∀ x : ↥L.Mamb, IsSS F ((x : d.ambientˣ) : d.ambient) →
      (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate :=
  L.restrictForm_lieCentralizer_nondegenerate

/-! ## θ = 0 -/

/-- The zero function has the zero expansion at every point of `M(F)`. -/
theorem hasGermExpansion_levi_zero (L : d.FlagLeviDatum) (ψ : NontrivialAddChar F)
    (x : ↥L.Mamb) : HasGermExpansion L.Mamb L.lie d.bilin ψ 0 x 0 := by
  refine ⟨by simp, Set.univ, Filter.univ_mem, ?_⟩
  intro X _ _ _ y _
  simp

/-- **θ = 0**: with `germ_unique_levi`, the germs of `0` on `M(F)` are `0`. -/
theorem germ_levi_zero (L : d.FlagLeviDatum) (ψ : NontrivialAddChar F) (x : ↥L.Mamb)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (hnd : (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate)
    (O : NilOrbit (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))) :
    germ L.Mamb L.lie d.bilin ψ 0 x O = 0 := by
  by_cases hO : O ∈ NilReg (grpCentralizer L.Mamb x)
      (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))
  · exact germ_levi_eq_of_hasGermExpansion L ψ hx hnd (hasGermExpansion_levi_zero L ψ x) hO
  · simp [germ, hO]

/-! ## Existence content -/

/-- Under `germ_unique_levi`, for `O` regular, `ĵ(O, ·)` on `𝔪_x` is not eventually `0` near `0`
on the regular semisimple elements of `𝔪_x` (otherwise `0` and `δ_O` are two expansions of
`θ = 0`).  Since `ĵ(O, ·)` is `0` when no orbit measure of `O` exists, the axiom asserts that one
exists; this is part of Harish-Chandra's theory (as for `germ_unique_forces_jHat_ne_zero`). -/
theorem levi_jHat_ne_zero (L : d.FlagLeviDatum) (ψ : NontrivialAddChar F) (x : ↥L.Mamb)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (hnd : (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate)
    (O : NilOrbit (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)))
    (hO : O ∈ NilReg (grpCentralizer L.Mamb x)
      (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))) :
    ∀ ω ∈ 𝓝 (0 : d.ambient), ∃ X ∈ ω, X ∈ lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient) ∧
      IsRegularSS (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) X ∧
      jHat (grpCentralizer L.Mamb x) (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient))
        d.bilin ψ O X ≠ 0 := by
  classical
  intro ω hω
  by_contra hcon
  push Not at hcon
  have h0 : HasGermExpansion L.Mamb L.lie d.bilin ψ 0 x 0 :=
    ⟨by simp, ω, hω, fun X _ _ _ y _ => by simp⟩
  have h1 : HasGermExpansion L.Mamb L.lie d.bilin ψ 0 x (Pi.single O 1) := by
    refine ⟨(Set.finite_singleton O).subset fun O' hO' => ?_, ω, hω, fun X hXω hXc hXr y _ => ?_⟩
    · by_contra h; exact hO' (Pi.single_eq_of_ne h _)
    · rw [finsum_eq_single _ O (fun O' hO' => by rw [Pi.single_eq_of_ne hO', zero_mul]),
        Pi.single_eq_same, one_mul, hcon X hXω hXc hXr]
      rfl
  have := germ_unique_levi d L ψ 0 x hx hnd 0 (Pi.single O 1) h0 h1 O hO
  simp at this

end GSpinGGP.AxiomRedTeam
