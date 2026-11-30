/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneThetaSlice
import GSpinGGP.TraceFormula.HypPlaneGermOne
import GSpinGGP.TraceFormula.HypPlaneMGeom
import GSpinGGP.TraceFormula.SOVThetaUnique
import GSpinGGP.TraceFormula.SOVRegularNil

/-!
# `m_geom(θ_f) = c_θ(0) c_{θ_φ}(0)` when `W` is a hyperbolic plane

The geometric identity of the descent near `1` for `W` a hyperbolic plane (Thesis §12.4), with
`θ = 1` on `so(W)`, `φ = f_ω ∘ σ` on `so(V)` and `θ_φ` any function with W1's defining identity
for the measure `μG = (x ↦ P(x))_* dx` of `SO(V)(F) ≅ G(F)/A_G(F)`:

* `germ_orbitChoice_one_eq_cFW`: the chosen regular orbit at `1` corresponds to the chosen orbit
  of `so(V)` (at most one regular orbit on each side, `dim V` odd), so
  `c_{θ, O_1}(1) = c_{τ}(0)` when `θ(a e^{σ X}) = χ(a)⁻¹ τ(X)` near `0`;
* `mGeom_thetaF_eq_of_hypW`: the identity, from `isThetaFW1_liftLie_thetaF_slice` (with
  uniqueness of `θ_φ` on `so(V)_reg`, `eqOn_regular_soV_of_integral_eq`), the germ transport
  `germ_one_eq_germLie_soV_of_hypW`, the collapse `m_geom(θ) = c_{θ, O_1}(1)`
  (`mGeom_eq_germ_one_of_hypW`) and `c_1(0) = 1`;
* `hgeom_of_hypW`: the same in the shape of the hypothesis of `exists_hypW_descent_of_mGeom`.
-/

open MeasureTheory Topology Filter
open scoped Pointwise

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (ψ : NontrivialAddChar F)
  (d : GGPData F)

/-- (G3) the chosen orbits correspond: `orbitChoice d 1 = E (orbitG 0)` whenever one of them is
regular (at most one regular orbit on each side, `orbitG_zero_eq`, dim V odd), so
`c_{θ, O_1}(1) = c_{τ}(0)` (both sides `0` when no regular orbit exists). -/
theorem germ_orbitChoice_one_eq_cFW (hW : IsHypPlane d.QW) (χ : CentralCharOn d)
    (θ : ↥d.G → ℂ) (τ : ↥d.luoOf.soV → ℂ)
    (hτ : IsLieQuasiCharacter d.luoOf.SOV d.luoOf.soV d.luoOf.bV ψ τ)
    (hθτ : ∃ U ∈ 𝓝 (0 : ↥d.luoOf.soV), ∀ X ∈ U, IsRegularSS d.luoOf.soV (X : d.luoOf.EndV) →
      ∀ (a : ↥d.AG) (g : ↥d.G), ((g : d.ambientˣ) : d.ambient) =
        expA F ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient) →
      θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * τ X) :
    (∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ (d.diag 1) c) ∧
    germ d.G d.lie d.bilin ψ θ (d.diag 1) (orbitChoice d 1) = d.luoOf.cFW ψ τ 0 := by
  classical
  obtain ⟨E, hreg, hG⟩ := germ_one_eq_germLie_soV_of_hypW (d := d) (ψ := ψ) hW χ
  obtain ⟨hex, hgerm⟩ := hG θ τ hτ hθτ
  refine ⟨hex, ?_⟩
  have hodd : Odd (Module.finrank F d.luoOf.V) := by
    rw [LuoDatum.finrank_V_of_isHypPlane (L := d.luoOf) hW]; exact odd_two_mul_add_one _
  have hsubV := d.luoOf.nilReg_soV_subsingleton hodd
    (X := (d.luoOf.extLie 0 : d.luoOf.EndV)) (map_zero _)
  have hsubG : (NilReg (grpCentralizer d.G ((d.diag 1 : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag 1 : ↥d.G) : d.ambientˣ) : d.ambient))).Subsingleton := by
    intro O₁ h₁ O₂ h₂
    have h₁' := (hreg (E.symm O₁)).1 (by rwa [E.apply_symm_apply])
    have h₂' := (hreg (E.symm O₂)).1 (by rwa [E.apply_symm_apply])
    exact E.symm.injective (hsubV h₁' h₂')
  by_cases hr : d.luoOf.orbitG 0 ∈ NilReg _ _
  · rw [GGPData.orbitChoice_one_eq_of_hypW d hW ((hreg _).2 hr) hsubG]
    exact hgerm _
  · have hnone : ∀ O ∈ NilReg (lieGrpCentralizer d.luoOf.SOV (d.luoOf.extLie 0))
        (lieCentralizer d.luoOf.soV (d.luoOf.extLie 0)), False := fun O hO =>
      hr ((d.luoOf.orbitG_zero_eq hodd hO).symm ▸ hO)
    have h1 : orbitChoice d 1 ∉ NilReg _ _ := fun h => by
      have := (hreg (E.symm (orbitChoice d 1))).1 (by rwa [E.apply_symm_apply])
      exact hnone _ this
    rw [germ_of_not_mem h1]
    unfold LuoDatum.cFW germLie
    rw [ite_eq_right hr]

/-! ## Conclusion (iii) assembled -/

/-- **Conclusion (iii) of `exists_hypW_descent`**, intersectable form. -/
theorem mGeom_thetaF_eq_of_hypW (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) →
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) →
      IsClosed ω → (0 : ↥d.lieZero) ∈ ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') →
      d.IsConjSmall ω₀ ω → ∀ (e : ↥ω ≃ₜ ↥Ω₀),
      (∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F ((X : ↥d.lieZero) : d.ambient)) →
      ∀ f ∈ ScuspTestFn d χ, ∀ (I : d.luoOf.W1Input ψ),
        I.μG = Measure.map (fun x : d.GmodAG => d.toSOV (Quotient.out x)) d.measGmodAG →
        ∀ τ : ↥d.luoOf.soV → ℂ, d.luoOf.IsThetaFW1 ψ I.μG
          (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) τ →
        mGeom ψ d (thetaF d f) = d.luoOf.cThetaW ψ (fun _ => 1) 0 * d.luoOf.cFW ψ τ 0 := by
  obtain ⟨ω₀, hω₀, hC⟩ := d.isThetaFW1_liftLie_thetaF_slice ψ hW χ
  refine ⟨ω₀, hω₀, fun ω Ω₀ h1 hU hc h0 hinv hinj hs e he f hf I hμG τ hτ => ?_⟩
  obtain ⟨hli, hco, hid⟩ := hC ω Ω₀ h1 hU hc h0 hinv hinj hs e he f hf I.μG hμG
  set σ : ↥d.luoOf.soV → ↥d.lieZero := fun X => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ with hσ
  have heq := LuoDatum.eqOn_regular_soV_of_integral_eq hW ψ hτ.2.1 hτ.2.2.1 hli hco
    (fun f' hf' => (hτ.2.2.2 f' hf').trans (hid f' hf').symm)
  have hθτ : ∃ U ∈ 𝓝 (0 : ↥d.luoOf.soV), ∀ X ∈ U, IsRegularSS d.luoOf.soV (X : d.luoOf.EndV) →
      ∀ (a : ↥d.AG) (g : ↥d.G), ((g : d.ambientˣ) : d.ambient) =
        expA F ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient) →
      thetaF d f ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * τ X := by
    obtain ⟨U, hUo, hUω⟩ := hU
    refine ⟨σ ⁻¹' ω, ?_, fun X hX hXr a g hg => ?_⟩
    · have hσ0 : σ 0 = 0 := by
        simp only [hσ]
        exact (d.toSO.symm_apply_eq).2 (Subtype.ext (by simp [map_zero]; rfl))
      refine IsOpen.mem_nhds ?_ (by simpa [Set.mem_preimage, hσ0] using h0)
      have : σ ⁻¹' ω = σ ⁻¹' U := by
        ext X; rw [hUω]
        exact ⟨fun h => h.2, fun h => ⟨d.fst_toSO_symm_pair_zero X, h⟩⟩
      rw [this]; exact hUo.preimage d.continuous_toSO_symm_pair_zero
    · rw [thetaF_mul_AG_of_isChiEquivariant χ hf.2.1, heq hXr]
      congr 1
      exact (d.liftLie_eq _ hX hg).symm
  have hAGH : ∀ c : Fˣ, ∀ y ∈ regularSet d.G d.lie,
      thetaF d f (d.diag (scalarGSpin d.QW c) * y) = thetaF d f y := fun c y _ => by
    have ha : d.diag (scalarGSpin d.QW c) ∈ d.AGH := ⟨c, rfl⟩
    have := thetaF_mul_AG_of_isChiEquivariant χ hf.2.1 ⟨_, d.AGH_le_AG ha⟩ y
    rw [χ.trivial_AGH _ ha] at this
    simpa using this
  obtain ⟨hex, hgerm⟩ := germ_orbitChoice_one_eq_cFW ψ d hW χ (thetaF d f) τ hτ.1 hθτ
  rw [GGPData.mGeom_eq_germ_one_of_hypW ψ d hW hAGH hex, hgerm,
    GGPData.cThetaW_one_zero_of_hypW ψ d hW, one_mul]


/-- **Conclusion (iii) in exactly the shape of `hgeom` of `exists_hypW_descent_of_mGeom`**, from
`mGeom_thetaF_eq_of_hypW`: `hgeom` has every hypothesis used here (and more). -/
theorem hgeom_of_hypW (hW : IsHypPlane d.QW) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) →
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) →
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) →
      IsClosed ω → (0 : ↥d.lieZero) ∈ ω →
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) →
      (∃ Γ : Set ↥d.lieZero, IsCompact Γ ∧ ∀ X ∈ ω, ∃ g : ↥d.G, ∃ Y ∈ Γ, X = d.adLie0 g Y) →
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) →
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') →
      d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
      ∀ I : d.luoOf.W1Input ψ, I.ξc = (fun _ => 1) →
        I.μG = Measure.map (fun x : d.GmodAG => d.toSOV (Quotient.out x)) d.measGmodAG →
      ∀ τ : ↥d.luoOf.soV → ℂ, d.luoOf.IsThetaFW1 ψ I.μG
          (fun Z => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie Z⟩)) τ →
        mGeom ψ d (thetaF d f) = d.luoOf.cThetaW ψ (fun _ => 1) 0 * d.luoOf.cFW ψ τ 0 := by
  obtain ⟨ω₀, hω₀, h⟩ := mGeom_thetaF_eq_of_hypW ψ d hW χ
  exact ⟨ω₀, hω₀, fun ω Ω₀ _ h1 hU hc h0 hinv _ ⟨e, he⟩ hinj hs f hf _ I _ hμ τ hτ =>
    h ω Ω₀ h1 hU hc h0 hinv hinj hs e he f hf I hμ τ hτ⟩

end GGPData

end GSpinGGP
