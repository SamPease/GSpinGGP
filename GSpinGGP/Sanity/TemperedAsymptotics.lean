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
* `exists_norm_xiIntegral_translate_le_regModAG`: `GGPData.exists_norm_xiIntegral_translate_le`
  applies to a coefficient `f` of `L²(G(F)/A_G(F))`, on every datum with `r ≥ 1`, and there `ξ ≠ 1`
  and `𝒫_{H,ξ}(f) ≠ 0`.
* `exists_subgroup_xi_eq_one`, `exists_subgroup_forall_conj_notMem`: `ξ` is trivial on `H ∩ K'` for
  `K'` small, and for every `x ∈ G(F)` the conclusion of `GGPData.exists_xi_ne_one_of_mem_cone`
  fails for some `K'`.  So no `c` serves all `K'` if the cone has points outside every `coneLE c`.
-/

open GSpinGGP.GGPData GSpinGGP.Sanity GSpinGGP.AxiomRedTeam

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- A smooth vector is fixed by an open subgroup. -/
private theorem exists_isOpen_mem_fixedSpace {d : GGPData F} {π : UnitaryRep ↥d.G}
    (e : ↥(localSmoothVectors F π)) :
    ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ (e : π.H) ∈ fixedSpace π K' := by
  have he : (e : π.H) ∈ smoothVectors π := by
    rw [← localSmoothVectors_of_isUltrametricDist (F := F) π]
    exact e.2
  exact (mem_smoothVectors_iff _).1 he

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
  obtain ⟨K', hKo, hK⟩ := exists_isOpen_mem_fixedSpace e
  obtain ⟨C, -, hC⟩ := hm π hπ hπa ℓ hℓ K' hKo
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
  obtain ⟨K', hKo, hK⟩ := exists_isOpen_mem_fixedSpace e
  obtain ⟨C, -, hC⟩ := hm _ toyD_trivialRep_isTempCC.isTemperedChi.weaklyContainedIn
    (fun _ _ _ => inferInstance) _ (L e').2 K' hKo
  exact ⟨C * ‖(e : (trivialRep ↥(toyD (F := F)).G).H)‖, hC e hK⟩

variable (d : GGPData F)

/-- `ξ` is trivial on `H ∩ K'` for a small compact open `K'`. -/
theorem exists_subgroup_xi_eq_one (ψ : NontrivialAddChar F) :
    ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ IsCompact (K' : Set ↥d.G) ∧
      ∀ h : ↥d.H, (h : ↥d.G) ∈ K' → d.xi ψ.toAddChar h = 1 := by
  have : T2Space ↥d.G := subgroup_t2Space F d.ambient d.G
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hU, hUs⟩ := (mem_nhds_subtype _ _ _).1 (d.eventually_xi_eq_one ψ)
  obtain ⟨K', ho, hc, hK⟩ := exists_compactOpenSubgroup_subset U hU
  exact ⟨K', ho, hc, fun h hh => hUs (hK hh)⟩

/-- Thesis Lemma 9.2.6(ii) for a coefficient `f` of `L²(G(F)/A_G(F))`, on every datum with `r ≥ 1`:
`ξ ≠ 1` and `𝒫_{H,ξ}(f) ≠ 0`. -/
theorem exists_norm_xiIntegral_translate_le_regModAG (hr : 0 < d.r)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) :
    (∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1) ∧
    ∃ f ∈ d.WeakSchwartzChi (CentralCharOn.one d) IW,
      d.xiIntegral (CentralCharOn.one d) ψ IW f ≠ 0 ∧ ∃ (m : ℕ) (C : ℝ), ∀ x y : ↥d.G,
        ‖d.xiIntegral (CentralCharOn.one d) ψ IW fun g => f (y⁻¹ * g * x)‖ ≤
          C * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ m) *
            (d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ m) := by
  obtain ⟨h, e, -, hh, -, hne, -⟩ := exists_Lpi_rho_eq_xi_mul d hr ψ IW
  have hf : d.matCoeff (regModAG d) e e ∈ d.WeakSchwartzChi (CentralCharOn.one d) IW :=
    by_contra fun h0 => hne (d.xiIntegral_of_notMem ψ h0)
  refine ⟨⟨h, hh⟩, _, hf, hne, ?_⟩
  obtain ⟨⟨K', ho, -, hK⟩, -, n, hn⟩ := mem_weakSchwartzChi_iff.1 hf
  obtain ⟨m, hm⟩ := exists_norm_xiIntegral_translate_le hC₀ hC₀' (CentralCharOn.one d) ψ IW n
  obtain ⟨C, -, hC⟩ := hm K' ho
  exact ⟨m, _, hC _ hf hK hn⟩

/-- For every `x ∈ G(F)` the conclusion of `exists_xi_ne_one_of_mem_cone` fails for some `K'`. -/
theorem exists_subgroup_forall_conj_notMem (ψ : NontrivialAddChar F) (x : ↥d.G) :
    ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      ¬∃ h : ↥d.H, d.xi ψ.toAddChar h ≠ 1 ∧ x⁻¹ * (h : ↥d.G) * x ∈ K' := by
  obtain ⟨K', ho, -, hK⟩ := exists_subgroup_xi_eq_one d ψ
  refine ⟨K'.comap (MulAut.conj x).toMonoidHom, ho.preimage
    (show Continuous fun g : ↥d.G => x * g * x⁻¹ by fun_prop), fun ⟨h, hh, hk⟩ => hh (hK h ?_)⟩
  have e : x * (x⁻¹ * (h : ↥d.G) * x) * x⁻¹ = h := by group
  exact e ▸ hk

end GSpinGGP.Sanity
