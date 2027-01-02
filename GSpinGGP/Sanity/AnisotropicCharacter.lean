/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.TraceFormula.CompactModCentre
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
import TauCeti.Topology.Algebra.Nonarchimedean.Quotient
import TauCeti.Topology.Algebra.PontryaginDual.Profinite

/-!
# Characters of an anisotropic pair, and `𝓛 = 0`

For an anisotropic `V` of dimension 3 and a plane `W ⊂ V` the group `G(F)/A_G(F)` is compact, so
every unitary character of `G(F)` is tempered.

* `exists_anisotropic_datum`: such a datum exists over every `p`-adic field.
* `exists_character_ne_one`: `GSpin(W)` of a plane `W` has a nontrivial character which is trivial
  on the scalars.
* `exists_isTempered_Lpi_eq_zero`: the anisotropic datum has `d.m = 2`, `d.r = 0`, `H ≠ A_{G,H}`,
  a trivial character `σ₀` with `m(σ₀) ≠ 0` and `𝓛_{σ₀} ≠ 0`, and a character `σ₁` not trivial on
  `H(F)` with `m(σ₁) = 0` and `𝓛_{σ₁} = 0`.  The values of `m` and `𝓛` are computed directly from
  their definitions (`TraceFormula/CompactModCentre.lean`).
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Module GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

open GGPData

variable {F : Type} [NontriviallyNormedField F]

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

section Plane

variable [LocalField F] [IsUltrametricDist F] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {Q : QuadraticForm F V}

/-- A nontrivial character of `GSpin(W)` that is trivial on the scalars, for a plane `W`: the
quotient of `GSpin(W)` by the scalars is a nontrivial commutative totally disconnected group.
Non-archimedean; over `ℝ` and `ℂ` the quotient is also a nontrivial commutative Lie group. -/
theorem exists_character_ne_one (hQ : IsNondeg Q) (h2 : finrank F V = 2) :
    ∃ η : ↥(GSpin Q) →ₜ* Circle, (∀ t, η (scalarGSpin Q t) = 1) ∧ ∃ g, η g ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_forall_ne_scalarGSpin hQ h2
  let _ : CommGroup ↥(GSpin Q) := { (inferInstance : Group ↥(GSpin Q)) with
    mul_comm := fun a b => Subtype.ext (Units.ext (HypVAux.even_comm_of_finrank_two h2
      (mem_evenOdd_zero_of_mem_GSpin a) (mem_evenOdd_zero_of_mem_GSpin b))) }
  have := totallyDisconnectedSpace_subgroup F (CliffordAlgebra Q) (GSpin Q)
  have : IsClosed ((scalarGSpin Q).range : Set ↥(GSpin Q)) := isClosed_range_scalarGSpin Q
  obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one_of_nonarchimedean
    (x := (x : ↥(GSpin Q) ⧸ (scalarGSpin Q).range)) fun h =>
      let ⟨t, ht⟩ := (QuotientGroup.eq_one_iff x).1 h
      hx t ht.symm
  let χ' : ↥(GSpin Q) ⧸ (scalarGSpin Q).range →ₜ* Circle := χ
  exact ⟨⟨χ'.toMonoidHom.comp (QuotientGroup.mk' _),
    χ'.continuous.comp QuotientGroup.continuous_mk⟩, fun t =>
      (congrArg χ' ((QuotientGroup.eq_one_iff _).2 ⟨t, rfl⟩)).trans (map_one χ'), x, hχ⟩

end Plane

/-- **An anisotropic datum with `dim W = 2`, `dim V = 3`** exists over every `p`-adic field. -/
theorem exists_anisotropic_datum [PAdicField F] :
    ∃ d : GGPData F, d.m = 2 ∧ d.r = 0 ∧ d.QW.Anisotropic ∧ d.QV.Anisotropic := by
  let := normValuativeRel F
  have := NormValuativeRel.isNonarchimedeanLocalField F
  obtain ⟨Q, hQ, ha⟩ := QuadraticForm.exists_nondegenerate_and_anisotropic_fin_four (K := F)
  obtain ⟨b, hb⟩ := exists_isOrthoBasis Q hQ
  have h4 : finrank F (Fin 4 → F) = 4 := finrank_fin_fun F
  let i : Fin 3 → Fin (finrank F (Fin 4 → F)) := fun k => ⟨k, by omega⟩
  have hi : Function.Injective i := fun a b h => Fin.ext (Fin.mk.inj h)
  let L : (Fin 2 → F) →ₗ[F] (Fin 4 → F) := Fintype.linearCombination F fun k => b (i k.castSucc)
  have hL : ∀ w, L w = w 0 • b (i 0) + w 1 • b (i 1) := fun w => by
    rw [Fintype.linearCombination_apply, Fin.sum_univ_two]; rfl
  have ho : ∀ k, k ≠ 2 → Q.polarBilin (b (i k)) (b (i 2)) = 0 := fun k hk =>
    QuadraticMap.isOrtho_polarBilin.2 (hb.isOrtho _ _ (hi.ne hk))
  have hQV : ∀ w : Fin 2 → F, ∀ c : F, Q (L w + c • b (i 2)) = Q (L w) + c * c * Q (b (i 2)) :=
    fun w c => by
      have h : Q.IsOrtho (L w) (c • b (i 2)) := by
        rw [← QuadraticMap.isOrtho_polarBilin]
        change Q.polarBilin (L w) (c • b (i 2)) = 0
        rw [hL, map_smul, map_add,
          map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          ho 0 (by decide), ho 1 (by decide)]
        simp
      rw [h, Q.map_smul]; rfl
  have h0 : ∀ w : Fin 2 → F, ∀ c : F, Q (L w + c • b (i 2)) = 0 → w = 0 ∧ c = 0 := fun w c h => by
    have h1 := ha _ h
    have h2 := Fintype.linearIndependent_iff.1 (b.linearIndependent.comp i hi) ![w 0, w 1, c]
      (by rw [Fin.sum_univ_three, ← h1, hL]; rfl)
    exact ⟨funext fun k => by fin_cases k; exacts [h2 0, h2 1], h2 2⟩
  have hW : (Q.comp L).Anisotropic := fun w hw => (h0 w 0 (by simpa using hw)).1
  let d : GGPData F := ⟨2, Q.comp L, (isNondeg_iff _).2 fun x hx => hW x
    ((QuadraticMap.associated_eq_self_apply F (Q.comp L) x).symm.trans (hx x)), 0,
      Units.mk0 _ (hb.apply_ne_zero (i 2))⟩
  refine ⟨d, rfl, rfl, hW, fun v hv => ?_⟩
  have h1 : Q (L v.1) + Q (b (i 2)) * ∑ k : Fin (2 * 0 + 1), v.2 k * v.2 k.rev = 0 :=
    (congrArg (Q (L v.1) + ·) (LeviAux.splitOddForm_apply 0 (Q (b (i 2))) v.2).symm).trans hv
  have h2 := h0 v.1 (v.2 0) (by rw [hQV, ← h1]; simp; ring)
  exact Prod.ext h2.1 (funext fun k => (congrArg v.2 (Fin.ext (Nat.lt_one_iff.1 k.2))).trans h2.2)

/-- **Tempered `σ'` with `𝓛_{σ'} ≠ 0` and with `𝓛_{σ'} = 0`** on one datum: on the anisotropic datum
with `dim W = 2`, `dim V = 3`, `r = 0` (so `H ≠ A_{G,H}`), the trivial representation has `m ≠ 0`
and `𝓛 ≠ 0`, and a character that is not trivial on `H(F)` has `m = 0` and `𝓛 = 0`.  Both are
tempered and trivial on `A_{G,H}(F)`, and both `m` and `𝓛` are computed directly. -/
theorem exists_isTempered_Lpi_eq_zero [PAdicField F] (ψ : NontrivialAddChar F) :
    ∃ (d : GGPData F) (σ₀ σ₁ : UnitaryRep ↥d.G), d.m = 2 ∧ d.r = 0 ∧
      (∃ h ∈ d.H, h ∉ d.AGH) ∧ IsTempered σ₀ ∧ IsTempered σ₁ ∧
      IsTrivialOn σ₀ (d.AGH : Set ↥d.G) ∧ IsTrivialOn σ₁ (d.AGH : Set ↥d.G) ∧
      mult ψ d σ₀ ≠ 0 ∧ mult ψ d σ₁ = 0 ∧
      (∀ χ IW, d.IsTemperedChi χ σ₀ → d.LpiNeZero χ ψ IW σ₀) ∧
      ∀ χ IW, d.IsTemperedChi χ σ₁ → ¬ d.LpiNeZero χ ψ IW σ₁ := by
  obtain ⟨d, hm, hr, hW, hV⟩ := exists_anisotropic_datum (F := F)
  have := compactSpace_GmodAG hW hV
  have := compactSpace_HmodAGH hr hW
  obtain ⟨η, h1, g, hg⟩ := exists_character_ne_one d.nondeg ((finrank_fin_fun F).trans hm)
  let η' : ↥d.G →ₜ* Circle := ⟨η.toMonoidHom.comp d.fst, η.continuous.comp d.continuous_fst⟩
  let σ₀ : UnitaryRep ↥d.G := charRep (1 : ↥d.G →ₜ* Circle)
  let σ₁ : UnitaryRep ↥d.G := charRep η'
  have : IsEmpty (Fin d.r) := by rw [hr]; infer_instance
  have hξ : ∀ h : ↥d.H, d.xi ψ.toAddChar h = 1 := fun h => by
    rw [xi, show d.lam h = 0 from Finset.sum_of_isEmpty _, AddChar.map_zero_eq_one, Circle.coe_one]
  have hHne : ∃ h ∈ d.H, h ∉ d.AGH := ⟨d.diag g, d.diag_mem_H g, fun ⟨t, ht⟩ => by
    have hgt : g = scalarGSpin d.QW t := (congrArg d.fst ht).symm
    exact hg (hgt ▸ h1 t)⟩
  have hm₀ : mult ψ d σ₀ ≠ 0 := by
    rw [mult, ← localHasModel_iff_localMultiplicity_ne_zero, localHasModel_iff_ne_bot]
    have hsm : (1 : ℂ) ∈ localSmoothVectors F σ₀ := by
      rw [localSmoothVectors_of_isUltrametricDist]
      exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun _ _ => one_smul ℂ _⟩
    let ℓ : Module.Dual ℂ ↥(localSmoothVectors F σ₀) := (localSmoothVectors F σ₀).subtype
    have hℓmem : ℓ ∈ localEquivariantForms F σ₀ d.H (d.xi ψ.toAddChar) := by
      rw [mem_localEquivariantForms_of_isUltrametricDist]
      intro h v
      rw [hξ h, one_mul]
      exact one_smul ℂ (v.val : ℂ)
    intro hbot
    have hℓ0 : ℓ = 0 := (Submodule.eq_bot_iff _).1 hbot ℓ hℓmem
    exact one_ne_zero (LinearMap.congr_fun hℓ0 ⟨(1 : ℂ), hsm⟩)
  have hm₁ : mult ψ d σ₁ = 0 := by
    by_contra hne
    have hne' : localMultiplicity F σ₁ d.H (d.xi ψ.toAddChar) ≠ 0 := hne
    rw [← localHasModel_iff_localMultiplicity_ne_zero, localHasModel_iff_ne_bot] at hne'
    obtain ⟨ℓ, hℓ, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
    apply hℓ0
    ext v
    have hact : localSmoothAction F σ₁ (d.diag g) v = (η g : ℂ) • v :=
      Subtype.ext (by
        change ((η' (d.diag g) : Circle) : ℂ) • (v.val : ℂ) = (η g : ℂ) • (v.val : ℂ)
        rfl)
    have heq := (mem_localEquivariantForms_of_isUltrametricDist _ _ _).1 hℓ
      ⟨d.diag g, d.diag_mem_H g⟩ v
    rw [hact, map_smul, smul_eq_mul, hξ, one_mul] at heq
    have hmul : ((η g : ℂ) - 1) * ℓ v = 0 := by linear_combination heq
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 fun h => hg (Circle.ext h))
  refine ⟨d, σ₀, σ₁, hm, hr, hHne, isTempered_twist_trivialRep 1,
    isTempered_twist_trivialRep η', fun a _ => ?_, ?_, hm₀, hm₁, fun χ IW h => ?_, fun χ IW h =>
      not_LpiNeZero_twist_trivialRep hr h ψ IW (d.diag_mem_H g) hg⟩
  · exact ContinuousLinearMap.ext fun v => one_smul ℂ v
  · rintro _ ⟨t, rfl⟩
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : η' (d.diag (scalarGSpin d.QW t)) = 1 := h1 t
    exact (congrArg (fun z : Circle => (z : ℂ) • v) h2).trans (one_smul ℂ v)
  · have he : (1 : ℂ) ∈ localSmoothVectors F σ₀ := by
      rw [localSmoothVectors_of_isUltrametricDist]
      exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => one_smul ℂ _⟩
    exact ⟨_, he, _, he, Lpi_self_ne_zero_of_fixed hr h ψ IW he
      (one_ne_zero (α := ℂ)) fun _ _ => one_smul ℂ _⟩

end GSpinGGP.Sanity
