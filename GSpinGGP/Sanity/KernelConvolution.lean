/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.KernelConvolution
import GSpinGGP.TraceFormula.LpiSmooth
import GSpinGGP.Sanity.ExplicitIntertwining
import GSpinGGP.Sanity.TxChiAudit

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

In these examples `g₁ = 1` or `π(g) = 1`, so they do not tell `g⁻¹` from `g`. The next two do, on
`toyD` with the unramified unitary character `ω = toyChar` of `G(F)` and a `g₀` with `ω(g₀) = i`:

* `toyD_LpiOp_rho_inv_toyChar`: for `π = ω` and `S = T = 1`, both sides of
  `𝓛_π(S π(g₀⁻¹) T) = Tr(π(g₀⁻¹) (T L_π S))` are `-i`, and `Tr(π(g₀) (T L_π S)) = i`.
* `toyD_kernelA_toyChar`: `K^A_{f,f'}(g₀, 1) = -c`, while `∫ f(g₀ g) f'(g) dg = c`, with `c > 0`.
-/

noncomputable section

open MeasureTheory GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open InnerProductSpace
open scoped InnerProductSpace

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- `i 1_K ∈ 𝒞(G(F))` for a compact open subgroup `K`. -/
private theorem localIsSchwartz_indicator {d : GGPData F} (IW : d.IwasawaDatum)
    {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G)) :
    LocalIsSchwartz F IW.xiHC d.logNormG ((K : Set ↥d.G).indicator fun _ => Complex.I) := by
  refine localIsSchwartz_iff.2 ⟨⟨K, hKo, hKc, fun k hk g => ?_⟩, fun n => ?_⟩
  · classical
    simp only [Set.indicator_apply, SetLike.mem_coe, K.mul_mem_cancel_left hk,
      K.mul_mem_cancel_right hk, and_self]
  · have hc : Continuous fun g => (IW.xiHC g)⁻¹ * d.logNormG g ^ n :=
      (IW.toIwasawaDecomp.continuous_xi.inv₀ fun g => (IW.toIwasawaDecomp.xi_pos g).ne').mul
        (d.continuous_logNormG.pow n)
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M 0, Set.forall_mem_range.2 fun g => ?_⟩
    by_cases hg : g ∈ (K : Set ↥d.G)
    · simp only [Set.indicator_of_mem hg, Complex.norm_I, one_mul]
      exact ((le_abs_self _).trans (hM g hg)).trans (le_max_left _ _)
    · simp [Set.indicator_of_notMem hg]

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
  have hf' : LocalIsSchwartz F IW.xiHC d.logNormG f' := localIsSchwartz_indicator IW hKo hKc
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

/-! ## A character that is not its own inverse -/

private theorem toyD_mem_AG (g : ↥(𝕋).G) : g ∈ (𝕋).AG :=
  toyD_AG_eq_top (F := F) ▸ Subgroup.mem_top g

/-- The identity `G(F) → A_G(F)`. -/
private def toAG : ↥(𝕋).G →ₜ* ↥(𝕋).AG where
  toFun g := ⟨g, toyD_mem_AG g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _

/-- The character `testChi` of `A_G(F)`, as a character of `G(F) = A_G(F)`. -/
def toyChar : ↥(𝕋).G →ₜ* Circle :=
  (⟨(testChi (𝕋)).toHom, (testChi (𝕋)).continuous⟩ : ↥(𝕋).AG →ₜ* Circle).comp toAG

private instance : FiniteDimensional ℂ (charRep (toyChar (F := F))).H :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

/-- The element `g₀` with `ω(g₀) = i`. -/
def toyElt : ↥(𝕋).G := (𝕋).scalarPair (testUnit F) 1

private theorem toyChar_toyElt : (toyChar (toyElt (F := F)) : ℂ) = Complex.I :=
  (congrArg Subtype.val (DFunLike.congr_fun (testChi_chiW (𝕋)) (testUnit F))).trans
    testEta_testUnit

/-- `ω⁻¹ ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` for `χ = testChi`: the quotient `A_G(F)\G(F)` is a point. -/
private theorem toyChar_inv_mem (IW : (𝕋).IwasawaDatum) :
    (fun g => (((toyChar g)⁻¹ : Circle) : ℂ)) ∈ (𝕋).HCSchwartzChi (testChi (𝕋)) IW := by
  have := totallyDisconnectedSpace_subgroup F (𝕋).ambient (𝕋).G
  obtain ⟨U, hU, hUχ⟩ := mem_nhds_subtype _ _ _ |>.1 (testChi (𝕋)).eventually_eq_one
  obtain ⟨K, ho, hc, hsub⟩ := exists_compactOpenSubgroup_subset _ hU
  obtain ⟨f, hf, hf1, -⟩ := exists_hcSchwartzChi_on_AG_mul (testChi (𝕋)) IW ho hc
    fun a ha => hUχ (hsub ha)
  convert hf using 1
  exact funext fun g => (hf1 ⟨g, toyD_mem_AG g⟩ g
    (by simp [K.one_mem])).symm

private theorem hilbertTrace_eq_of_eq_mul {T : ℂ →L[ℂ] ℂ} {c : ℂ} (h : ∀ v, T v = c * v) :
    hilbertTrace T = c := by
  rw [show T = c • .id ℂ ℂ from ContinuousLinearMap.ext h, hilbertTrace_smul, hilbertTrace_eq_trace]
  simp

/-- **`𝓛_π(π(g₀⁻¹)) = Tr(π(g₀⁻¹) L_π) = -i`, but `Tr(π(g₀) L_π) = i`**, for the one-dimensional
representation `π = ω`. -/
theorem toyD_LpiOp_rho_inv_toyChar (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum) :
    let π := charRep (toyChar (F := F))
    let L := (𝕋).LpiSandwichOn (testChi (𝕋)) ψ IW π
      (fixedSpace π (toyChar (F := F)).toMonoidHom.ker) (.id ℂ π.H) (.id ℂ π.H)
    (𝕋).LpiOp (testChi (𝕋)) ψ IW π (.id ℂ π.H ∘L π.ρ toyElt⁻¹ ∘L .id ℂ π.H) = -Complex.I ∧
      hilbertTrace (π.ρ toyElt⁻¹ ∘L L) = -Complex.I ∧
      hilbertTrace (π.ρ toyElt ∘L L) = Complex.I := by
  intro π L
  have hmem (x y : ℂ) : (𝕋).matCoeff π x y ∈ (𝕋).WeakSchwartzChi (testChi (𝕋)) IW := by
    convert Submodule.smul_mem _ (⟪y, x⟫_ℂ)
      (HCSchwartzChi_subset_weakSchwartzChi _ _ IW (toyChar_inv_mem IW)) using 1
    funext g
    change ⟪(toyChar g : ℂ) • y, x⟫_ℂ = ⟪y, x⟫_ℂ * (((toyChar g)⁻¹ : Circle) : ℂ)
    rw [inner_smul_left, Circle.coe_inv_eq_conj, mul_comm]
  have hK (k : ↥(𝕋).G) (hk : k ∈ (toyChar (F := F)).toMonoidHom.ker) : π.ρ k = .id ℂ π.H := by
    refine ContinuousLinearMap.ext fun v => ?_
    change (toyChar k : ℂ) • v = v
    rw [show toyChar k = 1 from hk, Circle.coe_one, one_smul]
  have h1 (g : ↥(𝕋).G) : (𝕋).LpiOp (testChi (𝕋)) ψ IW π (.id ℂ π.H ∘L π.ρ g⁻¹ ∘L .id ℂ π.H) =
      (((toyChar g)⁻¹ : Circle) : ℂ) := by
    have h : (fun h => hilbertTrace (π.ρ h⁻¹ ∘L (.id ℂ π.H ∘L π.ρ g⁻¹ ∘L .id ℂ π.H))) =
        (((toyChar g)⁻¹ : Circle) : ℂ) • fun h => (((toyChar h)⁻¹ : Circle) : ℂ) := funext fun h =>
      (hilbertTrace_eq_of_eq_mul (c := ((toyChar h⁻¹ : Circle) : ℂ) * (toyChar g⁻¹ : Circle))
        fun v => (mul_assoc _ _ v).symm).trans (by simp [mul_comm])
    rw [LpiOp, h, toyD_xiIntegral _ ψ IW (Submodule.smul_mem _ _
      (HCSchwartzChi_subset_weakSchwartzChi _ _ IW (toyChar_inv_mem IW)))]
    simp
  have h2 (g : ↥(𝕋).G) : hilbertTrace (π.ρ g⁻¹ ∘L L) = (((toyChar g)⁻¹ : Circle) : ℂ) :=
    ((𝕋).LpiOp_comp_rho_inv_comp_eq_hilbertTrace (testChi (𝕋)) ψ IW (fun x _ y _ => hmem x y)
      (fun k hk => by rw [hK k hk]; rfl) (fun k hk => by rw [hK k hk]; rfl) g).symm.trans (h1 g)
  have h3 : (((toyChar (toyElt (F := F)))⁻¹ : Circle) : ℂ) = -Complex.I := by
    rw [Circle.coe_inv_eq_conj, toyChar_toyElt, Complex.conj_I]
  refine ⟨(h1 _).trans h3, (h2 _).trans h3, ?_⟩
  rw [← inv_inv (toyElt (F := F)), h2, map_inv, inv_inv, toyChar_toyElt]

/-- **`K^A_{f,f'}(g₀, 1) = -c`, but `∫ f(g₀ g) f'(g) dg = c`**, `c > 0`, for `f = ω⁻¹` and
`f' = i 1_K`. -/
theorem toyD_kernelA_toyChar (IW : (𝕋).IwasawaDatum) :
    ∃ f ∈ (𝕋).HCSchwartzChi (testChi (𝕋)) IW, ∃ f' : ↥(𝕋).G → ℂ,
      LocalIsSchwartz F IW.xiHC (𝕋).logNormG f' ∧ ∃ c : ℝ, 0 < c ∧
        (𝕋).kernelA f f' toyElt 1 = -c ∧
        ∫ g, f (toyElt * g * 1) * f' g ∂(Measure.haar : Measure ↥(𝕋).G) = c := by
  obtain ⟨⟨K, hKo, hKc, hK⟩, -⟩ := ((𝕋).mem_HCSchwartzChi_iff _).1 (toyChar_inv_mem IW)
  have hK1 (k) (hk : k ∈ K) : (((toyChar k)⁻¹ : Circle) : ℂ) = 1 := by
    simpa using (hK k hk 1).1
  have key (x : ↥(𝕋).G) : ∫ g, (((toyChar (x * g * 1))⁻¹ : Circle) : ℂ) *
      (K : Set ↥(𝕋).G).indicator (fun _ => Complex.I) g ∂(Measure.haar : Measure ↥(𝕋).G) =
      (Measure.haar : Measure ↥(𝕋).G).real K * ((((toyChar x)⁻¹ : Circle) : ℂ) * Complex.I) := by
    rw [← Complex.real_smul, ← setIntegral_const, ← integral_indicator hKo.measurableSet]
    refine integral_congr_ae (.of_forall fun g => ?_)
    by_cases hg : g ∈ (K : Set ↥(𝕋).G)
    · simp only [Set.indicator_of_mem hg, mul_one, map_mul, mul_inv, Circle.coe_mul, hK1 g hg]
    · simp only [Set.indicator_of_notMem hg, mul_zero]
  refine ⟨_, toyChar_inv_mem IW, _, localIsSchwartz_indicator IW hKo hKc,
    (Measure.haar : Measure ↥(𝕋).G).real K, ENNReal.toReal_pos
      (hKo.measure_pos _ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne, (key _).trans ?_,
    (key _).trans ?_⟩
  · rw [map_inv, inv_inv, toyChar_toyElt, Complex.I_mul_I, mul_neg_one]
  · rw [Circle.coe_inv_eq_conj, toyChar_toyElt, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      mul_one]

end Toy

end GSpinGGP.Sanity
