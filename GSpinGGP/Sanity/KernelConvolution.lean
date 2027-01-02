/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.KernelConvolution
import GSpinGGP.TraceFormula.LpiSmooth
import GSpinGGP.Sanity.ExplicitIntertwining

/-!
# Sanity checks for the kernel `K^A_{f,f'}` and the operator identities for `𝓛_π`

* `exists_kernelA_ne_zero`: for every datum and every `χ` there are `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` and
  `f' ∈ 𝒞(G(F))` with `K^A_{f,f'}(1, ·) = i c f`, `c > 0`, `f ≠ 0`. So the hypotheses of
  `kernelA_mem_HCSchwartzChi` hold for nonzero functions, the function it puts in
  `𝒞(A_G(F)\G(F), χ⁻¹)` is not zero, and `K^A` is linear, not conjugate-linear, in `f'`.
* `toyD_LpiOp_planeRep`: on `toyD`, for the trivial representation on `ℂ²`, `𝓛_π` of the rank-one
  operator `⟪w, ·⟫ v` is `⟪w, v⟫`.
* `toyD_LpiOp_comp_comp`: there `𝓛_π(S R T) = Tr(R (T L_π S)) = i` for explicit operators, while
  `Tr(R (S L_π T)) = 0`. So both sides are nonzero and the order of `S` and `T` matters.
* `toyD_LpiOp_comp_rho_inv_comp`: both sides of the identity for `R = π(g⁻¹)` are `i`.
* `toyD_LpiOp_adjoint`: there `𝓛_π(A) = i` and `𝓛_π(A*) = -i` for an explicit `A ≠ A*`.
-/

noncomputable section

open MeasureTheory GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open InnerProductSpace
open scoped InnerProductSpace

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- `K^A_{f,f'}(1, ·) = i c f ≠ 0` for `f` bi-invariant under `K` and `f' = i 1_K`. -/
theorem exists_kernelA_ne_zero {d : GGPData F} (χ : CentralCharOn d) (IW : d.IwasawaDatum) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ f' : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f' ∧
      d.kernelA f f' 1 ∈ d.HCSchwartzChi χ IW ∧ f ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ y, d.kernelA f f' 1 y = Complex.I * c * f y := by
  obtain ⟨f, hf, hne⟩ : ∃ f ∈ d.HCSchwartzChi χ IW, f ≠ 0 := by
    obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
    by_contra! h
    refine not_isXiExtension_zero ψ χ IW
      ⟨LocalIsWeakContinuous.zero F IW.xiHC d.logNormModAG _ d.isClosed_G, fun g hg => ?_⟩
    simp [h _ hg]
  obtain ⟨⟨K, hKo, hKc, hK⟩, -⟩ := (d.mem_HCSchwartzChi_iff χ).1 hf
  set f' : ↥d.G → ℂ := (K : Set ↥d.G).indicator fun _ => Complex.I
  have hf' : LocalIsSchwartz F IW.xiHC d.logNormG f' := by
    refine localIsSchwartz_iff.2 ⟨⟨K, hKo, hKc, fun k hk g => ?_⟩, fun n => ?_⟩
    · classical
      simp only [f', Set.indicator_apply, SetLike.mem_coe, K.mul_mem_cancel_left hk,
        K.mul_mem_cancel_right hk, and_self]
    · have hc : Continuous fun g => (IW.xiHC g)⁻¹ * d.logNormG g ^ n :=
        (IW.toIwasawaDecomp.continuous_xi.inv₀ fun g => (IW.toIwasawaDecomp.xi_pos g).ne').mul
          (d.continuous_logNormG.pow n)
      obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hc.continuousOn
      refine ⟨max M 0, Set.forall_mem_range.2 fun g => ?_⟩
      by_cases hg : g ∈ (K : Set ↥d.G)
      · simp only [f', Set.indicator_of_mem hg, Complex.norm_I, one_mul]
        exact ((le_abs_self _).trans (hM g hg)).trans (le_max_left _ _)
      · simp [f', Set.indicator_of_notMem hg]
  refine ⟨f, hf, f', hf', kernelA_mem_HCSchwartzChi hf hf' 1, hne,
    (Measure.haar : Measure ↥d.G).real K, ENNReal.toReal_pos
      (hKo.measure_pos _ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne, fun y => ?_⟩
  have h : (fun g => f (1⁻¹ * g * y) * f' g) =
      (K : Set ↥d.G).indicator fun _ => f y * Complex.I := funext fun g => by
    by_cases hg : g ∈ (K : Set ↥d.G)
    · simp only [f', Set.indicator_of_mem hg, inv_one, one_mul, (hK g hg y).1]
    · simp only [f', Set.indicator_of_notMem hg, mul_zero]
  rw [GGPData.kernelA, h, integral_indicator hKo.measurableSet, setIntegral_const,
    Complex.real_smul]
  ring

/-! ## The trivial representation on `ℂ²` -/

/-- The trivial representation on `ℂ²`. -/
def planeRep (G : Type) [Group G] [TopologicalSpace G] : UnitaryRep G where
  H := EuclideanSpace ℂ (Fin 2)
  toContRepresentation := .trivial ℂ G _
  isUnitary := ContRepresentation.isUnitary_trivial
  strongCont _ := continuous_const

section Toy

local notation "𝕋" => (toyD (F := F))
local notation "π₂" => planeRep (Subtype (· ∈ GGPData.G (toyD (F := F))))

/-- The operator `c Eᵢⱼ = ⟪eⱼ, ·⟫ c eᵢ` on `ℂ²`. -/
private def E (c : ℂ) (i j : Fin 2) : (π₂).H →L[ℂ] (π₂).H :=
  rankOne ℂ (EuclideanSpace.single i c) (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin 2))

private theorem E_comp_E (c c' : ℂ) (i j k l : Fin 2) :
    E (F := F) c i j ∘L E c' k l = E (if j = k then c * c' else 0) i l := by
  refine (rankOne_comp_rankOne (𝕜 := ℂ) (EuclideanSpace.single i c : EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace.single j (1 : ℂ)) (EuclideanSpace.single k c')
    (EuclideanSpace.single l (1 : ℂ) : EuclideanSpace ℂ (Fin 2))).trans ?_
  change _ = rankOne ℂ (EuclideanSpace.single i _ : EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace.single l (1 : ℂ) : EuclideanSpace ℂ (Fin 2))
  ext v m
  by_cases h : j = k <;> by_cases h' : m = i <;> simp [h, h']
  ring

private theorem matCoeff_planeRep (v w : (π₂).H) : (𝕋).matCoeff π₂ v w =
    (𝕋).matCoeff (trivialRep ↥(𝕋).G) (⟪w, v⟫_ℂ : ℂ) (1 : ℂ) := funext fun _ => by
  change ⟪w, v⟫_ℂ = ⟪(1 : ℂ), ⟪w, v⟫_ℂ⟫_ℂ
  simp

private theorem matCoeff_planeRep_mem (IW : (𝕋).IwasawaDatum) (v w : (π₂).H) :
    (𝕋).matCoeff π₂ v w ∈ (𝕋).WeakSchwartzChi (CentralCharOn.one (𝕋)) IW := by
  have hs (a : (trivialRep ↥(𝕋).G).H) : a ∈ localSmoothVectors F (trivialRep ↥(𝕋).G) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u a⟩
  rw [matCoeff_planeRep]
  exact (𝕋).matCoeff_mem_weakSchwartzChi IW toyD_trivialRep_isTempCC.isTemperedChi (hs _) (hs _)

private instance : FiniteDimensional ℂ (π₂).H :=
  inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2)))

/-- `𝓛_π(⟪w, ·⟫ v) = ⟪w, v⟫` for the trivial representation `π` on `ℂ²`. -/
theorem toyD_LpiOp_planeRep (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) (v w : (π₂).H) :
    (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ ((innerSL ℂ w).smulRight v) = ⟪w, v⟫_ℂ := by
  rw [(𝕋).LpiOp_smulRight, GGPData.Lpi, matCoeff_planeRep]
  exact (toyD_Lpi_trivialRep ψ IW _ 1).trans (by simp)

private theorem LpiOp_E (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) (c : ℂ) (i j : Fin 2) :
    (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ (E c i j) = if i = j then c else 0 := by
  refine (toyD_LpiOp_planeRep ψ IW _ _).trans ?_
  change ⟪EuclideanSpace.single j (1 : ℂ), EuclideanSpace.single i c⟫_ℂ = _
  simp

/-- **`𝓛_π(S R T) = Tr(R (T L_π S)) = i`, but `Tr(R (S L_π T)) = 0`**, for `S = E₀₁`, `R = E₁₁`,
`T = i E₁₀` on `ℂ²`. -/
theorem toyD_LpiOp_comp_comp (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    ∃ S R T : (π₂).H →L[ℂ] (π₂).H,
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ (S ∘L R ∘L T) = Complex.I ∧
      hilbertTrace (R ∘L (𝕋).LpiSandwichOn (CentralCharOn.one (𝕋)) ψ IW π₂
        (fixedSpace π₂ ⊤) T S) = Complex.I ∧
      hilbertTrace (R ∘L (𝕋).LpiSandwichOn (CentralCharOn.one (𝕋)) ψ IW π₂
        (fixedSpace π₂ ⊤) S T) = 0 := by
  have key (S R T : (π₂).H →L[ℂ] (π₂).H) :=
    (𝕋).LpiOp_comp_comp_eq_hilbertTrace (CentralCharOn.one (𝕋)) ψ IW (π := π₂) (K' := ⊤)
      (fun x _ y _ => matCoeff_planeRep_mem IW x y) (S := S) (T := T) (fun _ _ => rfl)
      (fun _ _ => rfl) R
  have h : (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ (E 1 0 1 ∘L E 1 1 1 ∘L (E Complex.I 1 0)) =
      Complex.I := by
    rw [E_comp_E, E_comp_E, LpiOp_E]; simp
  refine ⟨E 1 0 1, E 1 1 1, E Complex.I 1 0, h, (key ..).symm.trans h, (key ..).symm.trans ?_⟩
  rw [E_comp_E, E_comp_E, LpiOp_E]; simp

/-- **`𝓛_π(S π(g⁻¹) T) = Tr(π(g⁻¹) (T L_π S)) = i`** for `S = E₀₁`, `T = i E₁₀` on `ℂ²`. -/
theorem toyD_LpiOp_comp_rho_inv_comp (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum)
    (g : ↥(𝕋).G) : ∃ S T : (π₂).H →L[ℂ] (π₂).H,
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ (S ∘L (π₂).ρ g⁻¹ ∘L T) = Complex.I ∧
      hilbertTrace ((π₂).ρ g⁻¹ ∘L (𝕋).LpiSandwichOn (CentralCharOn.one (𝕋)) ψ IW π₂
        (fixedSpace π₂ ⊤) T S) = Complex.I := by
  have h : (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂
      (E 1 0 1 ∘L (π₂).ρ g⁻¹ ∘L (E Complex.I 1 0)) = Complex.I := by
    change (𝕋).LpiOp _ ψ IW π₂ (E 1 0 1 ∘L (E Complex.I 1 0)) = _
    rw [E_comp_E, LpiOp_E]; simp
  exact ⟨_, _, h, ((𝕋).LpiOp_comp_rho_inv_comp_eq_hilbertTrace (CentralCharOn.one (𝕋)) ψ IW
    (π := π₂) (K' := ⊤) (fun x _ y _ => matCoeff_planeRep_mem IW x y) (fun _ _ => rfl)
    (fun _ _ => rfl) g).symm.trans h⟩

/-- **`𝓛_π(A) = i` and `𝓛_π(A*) = -i`** for `A = i E₀₀` on `ℂ²`, which is not self-adjoint. -/
theorem toyD_LpiOp_adjoint (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    ∃ A : (π₂).H →L[ℂ] (π₂).H, ContinuousLinearMap.adjoint A ≠ A ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ A = Complex.I ∧
      (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ (ContinuousLinearMap.adjoint A) = -Complex.I := by
  have h1 : (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂ (E Complex.I 0 0) = Complex.I := by
    simp [LpiOp_E]
  have h2 : (𝕋).LpiOp (CentralCharOn.one (𝕋)) ψ IW π₂
      (ContinuousLinearMap.adjoint (E Complex.I 0 0)) = -Complex.I := by
    rw [LpiOp_adjoint, h1, Complex.conj_I]
  refine ⟨_, fun h => ?_, h1, h2⟩
  rw [h, h1, self_eq_neg] at h2
  exact Complex.I_ne_zero h2

end Toy

end GSpinGGP.Sanity
