/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.Witnesses
import GSpinGGP.TraceFormula.CentralCharKer
import GSpinGGP.TraceFormula.ZeroOrbitAux
import GSpinGGP.Foundations.RepresentationTwist

/-!
# Shared computations for the axiom checks

Computed without any literature axiom:

* the trivial representation has character `1`: `tr 1(f) = ∫ f` (`traceOf_trivialRep`,
  `isCharacterOf_trivialRep`);
* on the toy datum `toyD` (`W = 0`, `V` a line, `G ≅ F^× × F^×` abelian): the trivial
  representation is tempered (`toyD_trivialRep_isTempered`), its normalized character
  `characterOn 1 G_reg` is the constant `1` (`toyD_characterOn_trivial`), every local expansion of
  any function `θ` at any `x` has coefficient `θ(x)` (`toyD_expansion_coeff`; the only nilpotent
  orbit of `𝔤_x` is `0` and `ĵ(0, ·) = 1`), so the germ of a quasi-character at `x` is its value
  `θ(x)` (`toyD_germ_of_isQC`).
-/

open MeasureTheory GSpinGGP GSpinGGP.Sanity

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section TrivialRep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [TotallyDisconnectedSpace G]

theorem fixedSpace_trivialRep (K : Subgroup G) : fixedSpace (trivialRep G) K = ⊤ :=
  eq_top_iff.2 fun v _ k _ => trivialRep_ρ_apply G k v

theorem opOf_trivialRep {f : G → ℂ} (hf : f ∈ testFunctions G) (v : (trivialRep G).H) :
    opOf (trivialRep G) f v = (∫ g, f g ∂(Measure.haar : Measure G)) • v := by
  rw [opOf_apply _ (opIntegrable_of_mem_testFunctions _ hf)]
  simp_rw [trivialRep_ρ_apply]
  exact integral_smul_const _ _

/-- `tr 1(f) = ∫_G f` for the trivial representation. -/
theorem traceOf_trivialRep {f : G → ℂ} (hf : f ∈ testFunctions G) :
    traceOf (trivialRep G) f = ∫ g, f g ∂(Measure.haar : Measure G) := by
  obtain ⟨K, hKo, hKc, hKb⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
  have : FiniteDimensional ℂ (trivialRep G).H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have hTD : TraceDatum (trivialRep G) f K :=
    ⟨hKo, hKc, hKb, inferInstance, fun v hv => opOf_mem_fixedSpace _ hf hKb hv⟩
  rw [traceOf_eq _ _ K hTD]
  have hres : (opOf (trivialRep G) f).toLinearMap.restrict hTD.2.2.2.2 =
      (∫ g, f g ∂(Measure.haar : Measure G)) • LinearMap.id := by
    ext v
    simp only [LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, Submodule.coe_smul]
    exact opOf_trivialRep hf _
  rw [hres, map_smul, LinearMap.trace_id, fixedSpace_trivialRep, finrank_top]
  have : Module.finrank ℂ (trivialRep G).H = 1 := Module.finrank_self ℂ
  simp [this]

/-- The one-dimensional unitary representation on `ℂ` given by a continuous unitary character `χ`
(the twist of `trivialRep G` by `χ`). -/
def charRep (χ : G →ₜ* Circle) : UnitaryRep G := (trivialRep G).twist χ

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem charRep_ρ_apply (χ : G →ₜ* Circle) (g : G) (v : (charRep χ).H) :
    (charRep χ).ρ g v = (χ g : ℂ) • v := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem charRep_isIrreducible (χ : G →ₜ* Circle) : (charRep χ).IsIrreducible :=
  (UnitaryRep.isIrreducible_twist_iff _ χ).2 (trivialRep_isIrreducible G)

/-- A continuous unitary character `χ` gives `charRep χ` with character `χ`. -/
theorem isCharacterOf_charRep (χ : G →ₜ* Circle) :
    IsCharacterOf (charRep χ) (fun g => (χ g : ℂ)) :=
  isCharacterOf_of_forall_smul _ χ (fun _ _ => rfl) (Module.finrank_self ℂ)

/-- The trivial representation has character `1`. -/
theorem isCharacterOf_trivialRep : IsCharacterOf (trivialRep G) (fun _ => (1 : ℂ)) := by
  simpa using isCharacterOf_of_forall_smul (trivialRep G) 1
    (fun g v => by simp [trivialRep_ρ_apply]) (Module.finrank_self ℂ)

omit [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- For any group `G`, subgroup `H`, and character `ξ`, `multiplicity (trivialRep G) H ξ ≤ 1`
because `(trivialRep G).H = ℂ` is 1-dimensional (standard axioms only). -/
theorem multiplicity_trivialRep_le_one (H : Subgroup G) (ξ : ↥H → ℂ) :
    GSpinGGP.multiplicity (trivialRep G) H ξ ≤ 1 := by
  have : FiniteDimensional ℂ (trivialRep G).H := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have h1 : Module.finrank ℂ (trivialRep G).H = 1 := Module.finrank_self ℂ
  have hS : Module.finrank ℂ ↥(smoothVectors (trivialRep G)) ≤ 1 :=
    (Submodule.finrank_le _).trans h1.le
  have hD : Module.finrank ℂ (Module.Dual ℂ ↥(smoothVectors (trivialRep G))) ≤ 1 := by
    rw [Subspace.dual_finrank_eq]; exact hS
  have hE : Module.rank ℂ ↥(equivariantForms (trivialRep G) H ξ) ≤ 1 := by
    refine (Submodule.rank_le _).trans ?_
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hD
  unfold GSpinGGP.multiplicity
  calc Cardinal.toENat (Module.rank ℂ _) ≤ Cardinal.toENat 1 := Cardinal.toENat.monotone' hE
    _ = 1 := by simp

end TrivialRep

/-- For any GGP datum `d` with `r = 0`, `multiplicity (trivialRep ↥d.G) d.H (d.xi ψ.toAddChar) = 1`
(standard axioms only). -/
theorem multiplicity_trivialRep_eq_one_of_r_eq_zero {F : Type} [NontriviallyNormedField F]
    [PAdicField F] {d : GGPData F} (hr : d.r = 0) (ψ : NontrivialAddChar F) :
    GSpinGGP.multiplicity (trivialRep ↥d.G) d.H (d.xi ψ.toAddChar) = 1 := by
  have hne := (hasModel_iff_multiplicity_ne_zero _ _ _).1
    (trivialRep_hasModel _ d.H _ (d.xi_eq_one_of_r_eq_zero hr ψ.toAddChar))
  exact (Order.le_one_iff.mp (multiplicity_trivialRep_le_one d.H (d.xi ψ.toAddChar))).resolve_left
    hne

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Toy

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

local instance : TotallyDisconnectedSpace ↥(𝕋).G := totallyDisconnectedSpace_subgroup F _ _
local instance : SigmaCompactSpace ↥(𝕋).G :=
  subgroup_sigmaCompactSpace_of_isClosed F _ _ (𝕋).isClosed_G

/-- The trivial representation of the toy `G` is tempered (`G` is abelian, hence amenable). -/
theorem toyD_trivialRep_isTempered : IsTempered (trivialRep ↥(𝕋).G) :=
  ⟨trivialRep_isIrreducible _,
    weaklyContainedIn_leftRegular_of_isClosed_comm F _ (𝕋).isClosed_G
      (fun g h => toyD_G_comm g h) _ (trivialRep_ρ_apply _)⟩

/-- The normalized character `θ_1 = characterOn 1 G_reg` of the toy `G` is the constant `1`. -/
theorem toyD_characterOn_trivial :
    characterOn (trivialRep ↥(𝕋).G) (regularSet (𝕋).G (𝕋).lie) = fun _ => 1 := by
  obtain ⟨hch, hcont⟩ := characterOn_spec (trivialRep ↥(𝕋).G) (regularSet (𝕋).G (𝕋).lie)
    ⟨fun _ => 1, isCharacterOf_trivialRep, continuousOn_const⟩
  rw [toy_regularSet_eq_univ, continuousOn_univ] at hcont
  rw [toy_regularSet_eq_univ] at hch ⊢
  exact (Continuous.ae_eq_iff_eq _ hcont continuous_const).1
    (hch.ae_eq isCharacterOf_trivialRep)

/-- On `toyD`, every local expansion of any function `θ` at any `x` has coefficient `θ(x)`:
evaluate the expansion at `X = 0`, where the only orbit is `0` and `ĵ(0, 0) = 1`. -/
theorem toyD_expansion_coeff (ψ : NontrivialAddChar F) (θ : ↥(𝕋).G → ℂ) (x : ↥(𝕋).G)
    (c : NilOrbit (grpCentralizer (𝕋).G (x : (𝕋).ambientˣ))
      (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient)) → ℂ)
    (hc : HasGermExpansion (𝕋).G (𝕋).lie (𝕋).bilin ψ θ x c) (O) : c O = θ x := by
  have hnd : (restrictForm (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient))
      (𝕋).bilin).Nondegenerate := by
    rw [toy_lieCentralizer_eq]
    exact restrictForm_lie_nondegenerate (𝕋)
  exact HasGermExpansion.coeff_eq (G := (𝕋).G) (𝔤 := (𝕋).lie)
    (fun X => toyD_isRegularSS _ inf_le_left X) hnd hc O

/-- On `toyD`, the germ of a quasi-character at `x` is its value at `x`. -/
theorem toyD_germ_of_isQC (ψ : NontrivialAddChar F) {θ : ↥(𝕋).G → ℂ}
    (hθ : IsQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ θ) (x : ↥(𝕋).G) (O) :
    germ (𝕋).G (𝕋).lie (𝕋).bilin ψ θ x O = θ x := by
  have hx : IsSS F ((x : (𝕋).ambientˣ) : (𝕋).ambient) :=
    (show x ∈ regularSet (𝕋).G (𝕋).lie by rw [toy_regularSet_eq_univ]; trivial).1
  have hnd : (restrictForm (lieCentralizer (𝕋).lie ((x : (𝕋).ambientˣ) : (𝕋).ambient))
      (𝕋).bilin).Nondegenerate := by
    rw [toy_lieCentralizer_eq]
    exact restrictForm_lie_nondegenerate (𝕋)
  exact IsQuasiCharacter.germ_eq (𝕋).conj_mem_lie_of_mem
    (fun X => toyD_isRegularSS _ inf_le_left X) hnd hx hθ O

end Toy

end GSpinGGP.AxiomRedTeam
