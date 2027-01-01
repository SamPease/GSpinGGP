/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParIndRegular
import GSpinGGP.TraceFormula.TemperedAsymptotics
import GSpinGGP.Sanity.ExplicitIntertwining
import GSpinGGP.Sanity.LpiSmooth

/-!
# Sanity checks for the growth of tempered forms

* `gl2_exists_norm_form_le`: `GGPData.exists_norm_form_le` applies to the representation induced
  from the trivial character of a proper parabolic subgroup, on the datum `gl2Data` (`r = 1`).
* `toyD_exists_norm_LpiForm_le`: on `toyD` it applies to the forms `𝓛_1(·, e')`, and not all of
  these are zero.
* `exists_subgroup_xi_eq_one`, `exists_subgroup_forall_conj_one_notMem`: `ξ` is trivial on
  `H ∩ K'` for `K'` small, so the conclusion of `GGPData.exists_xi_ne_one_of_mem_cone` fails at
  `x = 1` for such `K'`.  The hypothesis `x ∉ coneLE c` cannot be dropped there, and `c` depends on
  `K'`.
-/

open GSpinGGP.GGPData GSpinGGP.Sanity GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- A smooth vector is fixed by a compact open subgroup. -/
private theorem exists_compactOpen_mem_fixedSpace {d : GGPData F} {π : UnitaryRep ↥d.G}
    (e : ↥(localSmoothVectors F π)) : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      IsCompact (K' : Set ↥d.G) ∧ (e : π.H) ∈ fixedSpace π K' := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have he : (e : π.H) ∈ smoothVectors π := by
    rw [← localSmoothVectors_of_isUltrametricDist (F := F) π]
    exact e.2
  obtain ⟨U, hU, hUe⟩ := (mem_smoothVectors_iff _).1 he
  obtain ⟨K', ho, hc, hK⟩ := exists_compactOpenSubgroup_subset _ (hU.mem_nhds U.one_mem)
  exact ⟨K', ho, hc, fun k hk => hUe k (hK hk)⟩

open GL2Instances in
/-- Thesis Lemma 9.2.6(i) for `i_B^G(1)` on `gl2Data`. -/
theorem gl2_exists_norm_form_le (ψ : NontrivialAddChar F) {C₀ : Set ↥(gl2Data (F := F)).G}
    (hC₀ : IsCompact C₀) (hC₀' : (interior C₀).Nonempty) :
    let π := (gl2Data (F := F)).parInd
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one)
    ∃ m : ℕ, ∀ ℓ ∈ localEquivariantForms F π (gl2Data (F := F)).H
        ((gl2Data (F := F)).xi ψ.toAddChar),
      ∀ e : ↥(localSmoothVectors F π), ∃ C : ℝ, ∀ x : ↥(gl2Data (F := F)).G,
        ‖ℓ (localSmoothAction F π x e)‖ ≤
          C * (gl2Data (F := F)).xiHG C₀ ((gl2Data (F := F)).mkHG x) *
            (gl2Data (F := F)).logNormHG ((gl2Data (F := F)).mkHG x) ^ m := by
  intro π
  obtain ⟨hadm, htemp, -⟩ := gl2_parInd_hypotheses (F := F)
  obtain ⟨m, hm⟩ := exists_norm_form_le hC₀ hC₀' ψ
  have hπ := weaklyContainedIn_parInd _ htemp
  have hπa := (gl2Data (F := F)).isAdmissible_parInd _ hadm
  refine ⟨m, fun ℓ hℓ e => ?_⟩
  obtain ⟨K', hKo, hKc, hK⟩ := exists_compactOpen_mem_fixedSpace e
  obtain ⟨C, -, hC⟩ := hm π hπ hπa ℓ hℓ K' hKo hKc
  exact ⟨C * ‖(e : π.H)‖, hC e hK⟩

/-- On `toyD` the bound applies to the nonzero family of forms `𝓛_1(·, e')`. -/
theorem toyD_exists_norm_LpiForm_le (ψ : NontrivialAddChar F)
    (IW : (toyD (F := F)).IwasawaDatum) {C₀ : Set ↥(toyD (F := F)).G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) :
    let L := (toyD (F := F)).LpiForm ψ IW toyD_trivialRep_isTempCC.isTemperedChi
    L ≠ 0 ∧ ∃ m : ℕ, ∀ e' e, ∃ C : ℝ, ∀ x : ↥(toyD (F := F)).G,
      ‖(L e' : Module.Dual ℂ _) (localSmoothAction F (trivialRep ↥(toyD (F := F)).G) x e)‖ ≤
        C * (toyD (F := F)).xiHG C₀ ((toyD (F := F)).mkHG x) *
          (toyD (F := F)).logNormHG ((toyD (F := F)).mkHG x) ^ m := by
  intro L
  refine ⟨toyD_LpiForm_ne_zero ψ IW, ?_⟩
  obtain ⟨m, hm⟩ := exists_norm_form_le hC₀ hC₀' ψ
  have : FiniteDimensional ℂ (trivialRep ↥(toyD (F := F)).G).H :=
    inferInstanceAs (FiniteDimensional ℂ ℂ)
  refine ⟨m, fun e' e => ?_⟩
  obtain ⟨K', hKo, hKc, hK⟩ := exists_compactOpen_mem_fixedSpace e
  obtain ⟨C, -, hC⟩ := hm _ toyD_trivialRep_isTempCC.isTemperedChi.weaklyContainedIn
    (fun _ _ _ => inferInstance) _ (L e').2 K' hKo hKc
  exact ⟨C * ‖(e : (trivialRep ↥(toyD (F := F)).G).H)‖, hC e hK⟩

variable (d : GGPData F)

/-- `ξ` is trivial on `H ∩ K'` for a small compact open `K'`. -/
theorem exists_subgroup_xi_eq_one (ψ : NontrivialAddChar F) :
    ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ IsCompact (K' : Set ↥d.G) ∧
      ∀ h : ↥d.H, (h : ↥d.G) ∈ K' → d.xi ψ.toAddChar h = 1 := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have h1 : {h : ↥d.H | d.xi ψ.toAddChar h = 1} ∈ nhds (1 : ↥d.H) :=
    (isOpen_setOf_xi_eq_one ψ).mem_nhds (d.xi_one _)
  rw [nhds_subtype_eq_comap] at h1
  obtain ⟨U, hU, hUs⟩ := h1
  obtain ⟨K', ho, hc, hK⟩ := exists_compactOpenSubgroup_subset U hU
  exact ⟨K', ho, hc, fun h hh => hUs (hK hh)⟩

/-- For small `K'` no `h ∈ H` with `ξ(h) ≠ 1` satisfies `x⁻¹ h x ∈ K'` at `x = 1`. -/
theorem exists_subgroup_forall_conj_one_notMem (ψ : NontrivialAddChar F) :
    ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      ¬∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ (1 : ↥d.G)⁻¹ * (h : ↥d.G) * 1 ∈ K' := by
  obtain ⟨K', ho, -, hK⟩ := exists_subgroup_xi_eq_one d ψ
  exact ⟨K', ho, fun ⟨h, hh, hk⟩ => hh (hK h (by simpa using hk))⟩

end GSpinGGP.Sanity
