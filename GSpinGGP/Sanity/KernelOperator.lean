/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.InducedCharacter
import GSpinGGP.Sanity.KernelConvolution
import GSpinGGP.TraceFormula.KernelOperator

/-!
# Checks of the operators of `f' ∈ 𝒞(G(F))` and of `K^A_{f,f'}(g₁, ·)`

* `toyD_hasWeakOpChi_kernelA_toyChar`: on `toyD`, for the character `π = ω = toyChar` of
  `G(F) = A_G(F)`, `f = ω⁻¹`, `f' = i 1_K` and `ω(g₀) = i`, the operator of `K^A_{f,f'}(g₀, ·)` is
  computed from the function `K^A_{f,f'}(g₀, ·)` and is `-r`, `r > 0`.  The operators `π(f) = M` and
  `π(\bar{f'}) = -i V` are computed too, and `π(\bar{f'})^* π(g₀) π(f) = -r`, in agreement with
  `HasWeakOpChi.kernelA`; but `π(\bar{f'})^* π(g₀⁻¹) π(f) = r` and
  `π(\bar{f'}) π(g₀) π(f) = r`.
* `exists_opOfSchwartz_eq`: `π(a f₀) = a c π(P_χ f₀)` with one `c > 0`, for the integrals over
  `G(F)` and `A_G(F)\G(F)`; so the section `π ↦ π(f')` is not `0` in general.

Not covered: an example in which `π(f)`, `π(g₁)` and `π(\bar{f'})` do not commute.
-/

noncomputable section

open MeasureTheory GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped ComplexConjugate InnerProductSpace

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`π(a f₀) = a c π(P_χ f₀)`** on the slices, for a scalar `a`, with one `c > 0`. -/
theorem exists_opOfSchwartz_eq {d : GGPData F} {χ : CentralCharOn d} {m : Measure d.GmodAG}
    {IW : d.IwasawaDatum} [m.IsHaarMeasure] (A : ChiPlancherel χ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f₀ : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f₀ → ∀ a : ℂ, ∀ i,
      ∀ ν ∈ (A.orbit i).L.chiSlice, opOfSchwartz ((A.orbit i).rep ν) (fun g => a * f₀ g) =
        (a * c) • opOfChi m ((A.orbit i).rep ν) (chiProj d χ f₀) := by
  obtain ⟨c, hc, h⟩ := exists_integral_chiProj_mul_eq d χ m
  refine ⟨c, hc, fun f₀ hf₀ a i ν hν => HasWeakOp.opOfSchwartz_eq fun v hv w hw => ?_⟩
  have hπ := ParIndData.isTemperedChi_unramTwist (A.orbit i).isSquareIntegrable
    (A.hasCentralChar i) hν
  have hi := integrable_mul_inner_of_localIsSchwartz hπ.weaklyContainedIn hf₀ hv hw
  obtain ⟨S, T, -, -, h1, h2⟩ := A.exists_eq_sum_opOfChi (chiProj_mem_HCSchwartzChi d χ IW hf₀)
  obtain ⟨R, hR⟩ : ∃ R, HasWeakOpChi m ((A.orbit i).rep ν) (chiProj d χ f₀) R := by
    by_cases hiS : i ∈ S
    exacts [⟨_, h1 i hiS ν hν⟩, ⟨_, h2 i hiS ν hν⟩]
  rw [← localSmoothVectors_of_isUltrametricDist (F := F)] at hv hw
  simp only [mul_assoc]
  refine ⟨hi.const_mul a, ?_⟩
  rw [integral_const_mul, (h _ hπ.hasCentralChar f₀ v w hi).2, (hR v hv w hw).2, hR.opOfChi_eq,
    ← mul_assoc]
  exact (inner_smul_right w (R v) (a * c)).symm

/-! ## One-dimensional representations -/

section Scalar

variable {G : Type} [Group G] [TopologicalSpace G] (ω : G →ₜ* Circle)

/-- The scalar `c` as an operator on the character `ω`. -/
def charScalar (c : ℂ) : (charRep ω).H →L[ℂ] (charRep ω).H :=
  (c • .id ℂ ℂ : ℂ →L[ℂ] ℂ)

private theorem inner_charScalar (c : ℂ) (v w : (charRep ω).H) :
    ⟪w, charScalar ω c v⟫_ℂ = c * ⟪w, v⟫_ℂ := inner_smul_right w v c

private theorem inner_charRep (g : G) (v w : (charRep ω).H) :
    ⟪w, (charRep ω).ρ g v⟫_ℂ = ω g * ⟪w, v⟫_ℂ := inner_smul_right w v _

private theorem charScalar_comp_rho_comp (a c : ℂ) (g : G) :
    charScalar ω a ∘L (charRep ω).ρ g ∘L charScalar ω c = charScalar ω (a * ω g * c) :=
  ContinuousLinearMap.ext fun v => by
    change a • (ω g : ℂ) • c • v = (a * ω g * c) • v
    rw [smul_smul, smul_smul, mul_assoc]

private theorem adjoint_smul_id (c : ℂ) :
    ContinuousLinearMap.adjoint (c • .id ℂ ℂ : ℂ →L[ℂ] ℂ) = conj c • .id ℂ ℂ := by
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id]

private theorem adjoint_charScalar (c : ℂ) :
    ContinuousLinearMap.adjoint (charScalar ω c) = charScalar ω (conj c) :=
  adjoint_smul_id c

end Scalar

section Generic

variable {d : GGPData F} (ω : ↥d.G →ₜ* Circle)

/-- The operator of `c ω⁻¹` on `ω` is the scalar `c vol(A_G(F)\G(F))`, if `A_G(F) = G(F)`. -/
private theorem hasWeakOpChi_inv_char (hd : d.AG = ⊤) (m : Measure d.GmodAG) [m.IsHaarMeasure]
    (c : ℂ) : HasWeakOpChi m (charRep ω) (fun g => c * (((ω g)⁻¹ : Circle) : ℂ))
      (charScalar ω (c * m.real Set.univ)) := by
  have : Subsingleton d.GmodAG := QuotientGroup.subsingleton_iff.2 hd
  have : CompactSpace d.GmodAG := Finite.compactSpace
  intro v _ w _
  have h (g : ↥d.G) : c * (((ω g)⁻¹ : Circle) : ℂ) * ⟪w, (charRep ω).ρ g v⟫_ℂ =
      c * ⟪w, v⟫_ℂ := by
    rw [inner_charRep ω g v w, mul_assoc, ← mul_assoc _ (ω g : ℂ), ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, one_mul]
  simp only [h]
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, inner_charScalar, Complex.real_smul]
  ring

variable {ω} {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G))

include hKo hKc in
/-- The operator of `c 1_K` on `ω` is the scalar `c vol(K)`, if `ω = 1` on `K`. -/
private theorem hasWeakOp_indicator (hK : ∀ k ∈ K, (ω k : ℂ) = 1) (c : ℂ) :
    HasWeakOp (charRep ω) ((K : Set ↥d.G).indicator fun _ => c)
      (charScalar ω (c * (Measure.haar : Measure ↥d.G).real K)) := fun v _ w _ => by
  have h : (fun g => (K : Set ↥d.G).indicator (fun _ => c) g * ⟪w, (charRep ω).ρ g v⟫_ℂ) =
      (K : Set ↥d.G).indicator fun _ => c * ⟪w, v⟫_ℂ := funext fun g => by
    rw [inner_charRep ω g v w]
    by_cases hg : g ∈ (K : Set ↥d.G)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, hK g hg, one_mul]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  rw [h, integral_indicator hKo.measurableSet, setIntegral_const, Complex.real_smul,
    inner_charScalar]
  exact ⟨(integrable_indicator_iff hKo.measurableSet).2
    (integrableOn_const hKc.measure_lt_top.ne), by ring⟩

include hKo in
/-- `K^A_{f,f'}(x, y) = i vol(K) ω(x) ω(y)⁻¹` for `f = ω⁻¹` and `f' = i 1_K`, if `ω = 1` on `K`. -/
private theorem kernelA_inv_char (hK : ∀ k ∈ K, (ω k : ℂ) = 1) (x y : ↥d.G) :
    d.kernelA (fun g => (((ω g)⁻¹ : Circle) : ℂ))
        ((K : Set ↥d.G).indicator fun _ => Complex.I) x y =
      Complex.I * (Measure.haar : Measure ↥d.G).real K * ω x * (((ω y)⁻¹ : Circle) : ℂ) := by
  have h : (fun g => (((ω (x⁻¹ * g * y))⁻¹ : Circle) : ℂ) *
      (K : Set ↥d.G).indicator (fun _ => Complex.I) g) =
      (K : Set ↥d.G).indicator fun _ => ω x * (((ω y)⁻¹ : Circle) : ℂ) * Complex.I :=
    funext fun g => by
      by_cases hg : g ∈ (K : Set ↥d.G)
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, map_mul, map_mul, mul_inv, mul_inv,
          map_inv, inv_inv, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv (ω g), hK g hg, inv_one,
          mul_one]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, mul_zero]
  rw [GGPData.kernelA, h, integral_indicator hKo.measurableSet, setIntegral_const,
    Complex.real_smul]
  ring

end Generic

section Toy

local notation "𝕋" => (toyD (F := F))
local notation "ω₀" => toyChar (F := F)

/-- `ω` is tempered with central character `testChi`. -/
theorem toyD_isTemperedChi_toyChar : (𝕋).IsTemperedChi (testChi (𝕋)) (charRep ω₀) where
  weaklyContainedIn := (InducedCharacterCheck.isTempered_charRep_of_isClosed_comm (F := F)
    (𝕋).G (𝕋).isClosed_G (fun a b => (Subgroup.mem_center_iff.1 ((𝕋).AG_le_center
      (toyD_AG_eq_top (F := F) ▸ Subgroup.mem_top b)) a)) ω₀).2
  hasCentralChar _ := rfl

/-- **The operator of `K^A_{f,f'}(g₀, ·)` on `ω` is `-r = π(\bar{f'})^* π(g₀) π(f)`**, `r > 0`, both
computed without `HasWeakOpChi.kernelA`; with `g₀⁻¹` for `g₀`, or without the adjoint, the product
of the operators is `r`. -/
theorem toyD_hasWeakOpChi_kernelA_toyChar (IW : (𝕋).IwasawaDatum) (m : Measure (𝕋).GmodAG)
    [m.IsHaarMeasure] : ∃ f ∈ (𝕋).HCSchwartzChi (testChi (𝕋)) IW, ∃ f' : ↥(𝕋).G → ℂ,
      LocalIsSchwartz F IW.xiHC (𝕋).logNormG f' ∧ ∃ S S' : (charRep ω₀).H →L[ℂ] (charRep ω₀).H,
        HasWeakOpChi m (charRep ω₀) f S ∧ HasWeakOp (charRep ω₀) (fun g => star (f' g)) S' ∧
        ∃ r : ℝ, 0 < r ∧
          HasWeakOpChi m (charRep ω₀) ((𝕋).kernelA f f' toyElt) (charScalar ω₀ (-r)) ∧
          ContinuousLinearMap.adjoint S' ∘L (charRep ω₀).ρ toyElt ∘L S = charScalar ω₀ (-r) ∧
          ContinuousLinearMap.adjoint S' ∘L (charRep ω₀).ρ toyElt⁻¹ ∘L S = charScalar ω₀ r ∧
          S' ∘L (charRep ω₀).ρ toyElt ∘L S = charScalar ω₀ r := by
  obtain ⟨⟨K, hKo, hKc, hK⟩, -⟩ := ((𝕋).mem_HCSchwartzChi_iff _).1 (toyChar_inv_mem IW)
  have hK1 (k) (hk : k ∈ K) : (ω₀ k : ℂ) = 1 := by
    simpa using (hK k hk 1).1
  have : CompactSpace (𝕋).GmodAG := by
    have : Subsingleton (𝕋).GmodAG := QuotientGroup.subsingleton_iff.2 toyD_AG_eq_top
    exact Finite.compactSpace
  have hV : 0 < (Measure.haar : Measure ↥(𝕋).G).real K :=
    ENNReal.toReal_pos (hKo.measure_pos _ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne
  have hM : 0 < m.real Set.univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_lt_top _ _).ne
  have hi0 : (ω₀ toyElt : ℂ) = Complex.I := toyChar_toyElt
  have hi1 : (ω₀ toyElt⁻¹ : ℂ) = -Complex.I := by
    rw [map_inv, Circle.coe_inv_eq_conj, hi0, Complex.conj_I]
  have hS := hasWeakOpChi_inv_char ω₀ toyD_AG_eq_top m 1
  simp only [one_mul] at hS
  have hS' := hasWeakOp_indicator hKo hKc hK1 (-Complex.I)
  have hbar : (fun g => star ((K : Set ↥(𝕋).G).indicator (fun _ => Complex.I) g)) =
      (K : Set ↥(𝕋).G).indicator fun _ => -Complex.I := funext fun g => by
    by_cases hg : g ∈ (K : Set ↥(𝕋).G)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, RCLike.star_def, Complex.conj_I]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, star_zero]
  refine ⟨_, toyChar_inv_mem IW, _, localIsSchwartz_indicator IW hKo hKc, _, _, hS, hbar ▸ hS',
    (Measure.haar : Measure ↥(𝕋).G).real K * m.real Set.univ, mul_pos hV hM, ?_, ?_, ?_, ?_⟩
  · rw [funext fun y => kernelA_inv_char hKo hK1 toyElt y, hi0]
    have e : (-((Measure.haar : Measure ↥(𝕋).G).real K * m.real Set.univ : ℝ) : ℂ) =
        Complex.I * (Measure.haar : Measure ↥(𝕋).G).real K * Complex.I * m.real Set.univ := by
      push_cast
      linear_combination -((Measure.haar : Measure ↥(𝕋).G).real K * m.real Set.univ : ℂ) *
        Complex.I_mul_I
    rw [e]
    exact hasWeakOpChi_inv_char ω₀ toyD_AG_eq_top m _
  · rw [adjoint_charScalar, charScalar_comp_rho_comp, hi0]
    refine congrArg (charScalar ω₀) ?_
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination ((Measure.haar : Measure ↥(𝕋).G).real K * m.real Set.univ : ℂ) *
      Complex.I_mul_I
  · rw [adjoint_charScalar, charScalar_comp_rho_comp, hi1]
    refine congrArg (charScalar ω₀) ?_
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination -((Measure.haar : Measure ↥(𝕋).G).real K * m.real Set.univ : ℂ) *
      Complex.I_mul_I
  · rw [charScalar_comp_rho_comp, hi0]
    refine congrArg (charScalar ω₀) ?_
    push_cast
    linear_combination -((Measure.haar : Measure ↥(𝕋).G).real K * m.real Set.univ : ℂ) *
      Complex.I_mul_I

end Toy

end GSpinGGP.Sanity
