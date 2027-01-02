/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.InducedCharacter
import GSpinGGP.Sanity.GL2SpecialK
import GSpinGGP.Sanity.GL2TorusLevi
import GSpinGGP.Sanity.InducedLpi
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
* `exists_hasWeakOpChi_kernelA_ne`, `gl2_exists_hasWeakOpChi_kernelA_ne`: the order of the
  operators, which the abelian `toyD` does not see.  For `π = L²(G(F)/A_G(F))` on the
  `GSpin₃ ≅ GL₂` datum there are `f`, `f'`, `g₁` with the operator of `K^A_{f,f'}(g₁, ·)`, computed
  from that function, equal to `π(\bar{f'})^* π(g₁) π(f)` but neither to
  `π(f) π(g₁) π(\bar{f'})^*` nor to `π(g₁) π(\bar{f'})^* π(f)`.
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

/-! ## Multiples of a character -/

section Scalar

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The scalar `c` as an operator on `π`. -/
def scalarOp (π : UnitaryRep G) (c : ℂ) : π.H →L[ℂ] π.H := c • .id ℂ π.H

private theorem inner_scalarOp (π : UnitaryRep G) (c : ℂ) (v w : π.H) :
    ⟪w, scalarOp π c v⟫_ℂ = c * ⟪w, v⟫_ℂ := inner_smul_right w v c

/-- `π` is a multiple of the character `ω`: `π(g) = ω(g)`. -/
def IsMultipleOf (π : UnitaryRep G) (ω : G →ₜ* Circle) : Prop :=
  ∀ g v, π.ρ g v = (ω g : ℂ) • v

private theorem inner_rho_of_scalar {π : UnitaryRep G} {ω : G →ₜ* Circle}
    (hπ : IsMultipleOf π ω) (g : G) (v w : π.H) :
    ⟪w, π.ρ g v⟫_ℂ = ω g * ⟪w, v⟫_ℂ := by
  rw [hπ g v]
  exact inner_smul_right w v _

variable (ω : G →ₜ* Circle)

/-- The scalar `c` as an operator on the character `ω`. -/
def charScalar (c : ℂ) : (charRep ω).H →L[ℂ] (charRep ω).H :=
  scalarOp (charRep ω) c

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

variable {d : GGPData F} {ω : ↥d.G →ₜ* Circle} {π : UnitaryRep ↥d.G}

/-- The operator of `c ω⁻¹` on a multiple of `ω` is the scalar `c vol(A_G(F)\G(F))`, if
`A_G(F) = G(F)`. -/
theorem hasWeakOpChi_inv_of_scalar (hπ : IsMultipleOf π ω) (hd : d.AG = ⊤)
    (m : Measure d.GmodAG) [m.IsHaarMeasure] (c : ℂ) :
    HasWeakOpChi m π (fun g => c * (((ω g)⁻¹ : Circle) : ℂ))
      (scalarOp π (c * m.real Set.univ)) := by
  have : Subsingleton d.GmodAG := QuotientGroup.subsingleton_iff.2 hd
  have : CompactSpace d.GmodAG := Finite.compactSpace
  intro v _ w _
  have h (g : ↥d.G) : c * (((ω g)⁻¹ : Circle) : ℂ) * ⟪w, π.ρ g v⟫_ℂ = c * ⟪w, v⟫_ℂ := by
    rw [inner_rho_of_scalar hπ, mul_assoc, ← mul_assoc _ (ω g : ℂ), ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, one_mul]
  simp only [h]
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, Complex.real_smul, inner_scalarOp]
  ring

private theorem hasWeakOpChi_inv_char (hd : d.AG = ⊤) (m : Measure d.GmodAG) [m.IsHaarMeasure]
    (c : ℂ) : HasWeakOpChi m (charRep ω) (fun g => c * (((ω g)⁻¹ : Circle) : ℂ))
      (charScalar ω (c * m.real Set.univ)) :=
  hasWeakOpChi_inv_of_scalar (π := charRep ω) (fun _ _ => rfl) hd m c

private theorem real_univ_pos (hd : d.AG = ⊤) (m : Measure d.GmodAG) [m.IsHaarMeasure] :
    0 < m.real Set.univ := by
  have : Subsingleton d.GmodAG := QuotientGroup.subsingleton_iff.2 hd
  have : CompactSpace d.GmodAG := Finite.compactSpace
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_lt_top _ _).ne

variable {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G))

/-- `conj (i 1_K) = -i 1_K`. -/
theorem star_indicator_I :
    (fun g => star ((K : Set ↥d.G).indicator (fun _ => Complex.I) g)) =
      (K : Set ↥d.G).indicator fun _ => -Complex.I := funext fun g => by
  by_cases hg : g ∈ (K : Set ↥d.G)
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, RCLike.star_def, Complex.conj_I]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, star_zero]

include hKo hKc in
/-- The operator of `c 1_K` on a multiple of `ω` is the scalar `c vol(K)`, if `ω = 1` on `K`. -/
theorem hasWeakOp_indicator_of_scalar (hπ : IsMultipleOf π ω)
    (hK : ∀ k ∈ K, (ω k : ℂ) = 1) (c : ℂ) : HasWeakOp π ((K : Set ↥d.G).indicator fun _ => c)
      (scalarOp π (c * (Measure.haar : Measure ↥d.G).real K)) := fun v _ w _ => by
  have h : (fun g => (K : Set ↥d.G).indicator (fun _ => c) g * ⟪w, π.ρ g v⟫_ℂ) =
      (K : Set ↥d.G).indicator fun _ => c * ⟪w, v⟫_ℂ := funext fun g => by
    rw [inner_rho_of_scalar hπ]
    by_cases hg : g ∈ (K : Set ↥d.G)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, hK g hg, one_mul]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  rw [h, integral_indicator hKo.measurableSet, setIntegral_const, Complex.real_smul,
    inner_scalarOp]
  exact ⟨(integrable_indicator_iff hKo.measurableSet).2
    (integrableOn_const hKc.measure_lt_top.ne), by ring⟩

include hKo hKc in
private theorem hasWeakOp_star_indicator_char (hK : ∀ k ∈ K, (ω k : ℂ) = 1) :
    HasWeakOp (charRep ω) (fun g => star ((K : Set ↥d.G).indicator (fun _ => Complex.I) g))
      (charScalar ω (-Complex.I * (Measure.haar : Measure ↥d.G).real K)) := by
  rw [star_indicator_I]
  exact hasWeakOp_indicator_of_scalar hKo hKc (π := charRep ω) (fun _ _ => rfl) hK _

include hKo in
/-- `K^A_{f,f'}(x, y) = i vol(K) ω(x) ω(y)⁻¹` for `f = ω⁻¹` and `f' = i 1_K`, if `ω = 1` on `K`. -/
theorem kernelA_inv_char (hK : ∀ k ∈ K, (ω k : ℂ) = 1) (x y : ↥d.G) :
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
  -- the volumes `V = vol(K)` and `M = vol(A_G(F)\G(F))`
  set V : ℝ := (Measure.haar : Measure ↥(𝕋).G).real K with hVdef
  set M : ℝ := m.real Set.univ
  have hV : 0 < V :=
    ENNReal.toReal_pos (hKo.measure_pos _ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne
  have hM : 0 < M := real_univ_pos toyD_AG_eq_top m
  have hi0 : (ω₀ toyElt : ℂ) = Complex.I := toyChar_toyElt
  have hi1 : (ω₀ toyElt⁻¹ : ℂ) = -Complex.I := by
    rw [map_inv, Circle.coe_inv_eq_conj, hi0, Complex.conj_I]
  -- the scalars that occur are `± i V i M = ∓ V M`
  have hneg : Complex.I * V * Complex.I * M = -(V * M : ℝ) := by
    push_cast
    linear_combination (V * M : ℂ) * Complex.I_mul_I
  have hconj : conj (-Complex.I * V : ℂ) = Complex.I * V := by simp
  -- the operators of `f = ω⁻¹` and `\bar{f'} = -i 1_K`
  have hS := hasWeakOpChi_inv_char (ω := ω₀) toyD_AG_eq_top m 1
  simp only [one_mul] at hS
  have hS' := hasWeakOp_star_indicator_char hKo hKc hK1
  refine ⟨_, toyChar_inv_mem IW, _, localIsSchwartz_indicator IW hKo hKc, _, _, hS, hS',
    V * M, mul_pos hV hM, ?_, ?_, ?_, ?_⟩
  · -- the operator of the function `K^A_{f,f'}(g₀, ·) = i V i ω⁻¹`
    rw [funext fun y => kernelA_inv_char hKo hK1 toyElt y, hi0, ← hneg]
    exact hasWeakOpChi_inv_char (ω := ω₀) toyD_AG_eq_top m _
  · rw [adjoint_charScalar, charScalar_comp_rho_comp, hi0, ← hVdef, hconj, hneg]
  · rw [adjoint_charScalar, charScalar_comp_rho_comp, hi1, ← hVdef, hconj, mul_neg, neg_mul, hneg,
      neg_neg]
  · rw [charScalar_comp_rho_comp, hi0, ← hVdef, neg_mul, neg_mul, neg_mul, hneg, neg_neg]

end Toy

/-! ## Operators that do not commute -/

section NonCommuting

variable {d : GGPData F} {χ : CentralCharOn d}

/-- `g ↦ 1_K(y⁻¹ g)` is in `𝒞(G(F))` for a compact open subgroup `K`. -/
private theorem localIsSchwartz_indicator_translate (IW : d.IwasawaDatum) {K : Subgroup ↥d.G}
    (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G)) (y : ↥d.G) :
    LocalIsSchwartz F IW.xiHC d.logNormG
      fun g => (K : Set ↥d.G).indicator (1 : ↥d.G → ℂ) (y⁻¹ * g) := by
  classical
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hU : {k : ↥d.G | k ∈ K ∧ y⁻¹ * k * y ∈ K} ∈ nhds (1 : ↥d.G) :=
    Filter.inter_mem (hKo.mem_nhds K.one_mem) ((hKo.preimage
      ((continuous_const_mul y⁻¹).mul_const y)).mem_nhds (by simp [K.one_mem]))
  obtain ⟨K', hK'o, hK'c, hK'⟩ := exists_compactOpenSubgroup_subset _ hU
  refine localIsSchwartz_iff.2 ⟨⟨K', hK'o, hK'c, fun k hk g => ⟨?_, ?_⟩⟩, fun n => ?_⟩
  · have e : y⁻¹ * (k * g) = y⁻¹ * k * y * (y⁻¹ * g) := by group
    simp only [Set.indicator_apply, SetLike.mem_coe, e, K.mul_mem_cancel_left (hK' hk).2]
    rfl
  · simp only [Set.indicator_apply, SetLike.mem_coe, ← mul_assoc,
      K.mul_mem_cancel_right (hK' hk).1]
    rfl
  · have hc : Continuous fun g => (IW.xiHC (y * g))⁻¹ * d.logNormG (y * g) ^ n :=
      ((IW.toIwasawaDecomp.continuous_xi.inv₀ fun g => (IW.toIwasawaDecomp.xi_pos g).ne').mul
        (d.continuous_logNormG.pow n)).comp (continuous_const_mul y)
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M 0, Set.forall_mem_range.2 fun g => ?_⟩
    by_cases hg : y⁻¹ * g ∈ (K : Set ↥d.G)
    · have h := hM _ hg
      simp only [mul_inv_cancel_left] at h
      simp only [Set.indicator_of_mem hg, Pi.one_apply, norm_one, one_mul]
      exact ((le_abs_self _).trans h).trans (le_max_left _ _)
    · simp [Set.indicator_of_notMem hg]

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {π : UnitaryRep G}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem rho_rho (g h : G) (u : π.H) : π.ρ g (π.ρ h u) = π.ρ (g * h) u := by
  rw [map_mul]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem rho_one_apply (u : π.H) : π.ρ 1 u = u := by
  rw [map_one]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem inner_smul_apply (c : ℂ) (S : π.H →L[ℂ] π.H) (v w : π.H) :
    ⟪w, (c • S) v⟫_ℂ = c * ⟪w, S v⟫_ℂ :=
  inner_smul_right _ _ _

omit [T2Space G] in
/-- The operator of `g ↦ f(y⁻¹ g)` is `π(y) π(f)`. -/
private theorem integral_translate_mul_inner {f : G → ℂ} (hint : OpIntegrable π f) (y : G)
    (v w : π.H) :
    Integrable (fun g => f (y⁻¹ * g) * ⟪w, π.ρ g v⟫_ℂ) (Measure.haar : Measure G) ∧
      ∫ g, f (y⁻¹ * g) * ⟪w, π.ρ g v⟫_ℂ ∂(Measure.haar : Measure G) =
        ⟪w, π.ρ y (opOf π f v)⟫_ℂ := by
  have h (g : G) : f (y⁻¹ * g) * ⟪w, π.ρ g v⟫_ℂ =
      (fun g => ⟪π.ρ y⁻¹ w, f g • π.ρ g v⟫_ℂ) (y⁻¹ * g) := by
    have h1 : ⟪π.ρ y⁻¹ w, π.ρ (y⁻¹ * g) v⟫_ℂ = ⟪w, π.ρ g v⟫_ℂ := by
      refine (π.isUnitary.inner_map_inv_mul y g (π.ρ y⁻¹ w) v).trans
        (congrArg (⟪·, π.ρ g v⟫_ℂ) ?_)
      refine (rho_rho y y⁻¹ w).trans ?_
      rw [mul_inv_cancel, map_one]
      rfl
    exact (congrArg (_ * ·) h1.symm).trans (inner_smul_right _ _ _).symm
  simp only [h]
  have h2 : Integrable (fun g => ⟪π.ρ y⁻¹ w, f g • π.ρ g v⟫_ℂ) (Measure.haar : Measure G) :=
    (hint v).const_inner _
  refine ⟨h2.comp_mul_left y⁻¹, ?_⟩
  refine (integral_mul_left_eq_self (fun g => ⟪π.ρ y⁻¹ w, f g • π.ρ g v⟫_ℂ) y⁻¹).trans
    ((integral_inner (hint v) _).trans ?_)
  rw [← opOf_apply π hint]
  exact (π.isUnitary.inner_map_right y w _).symm

variable {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))

omit [T2Space G] in
include hKo in
private theorem integral_indicator_eq :
    ∫ g, (K : Set G).indicator (1 : G → ℂ) g ∂(Measure.haar : Measure G) =
      ((Measure.haar : Measure G).real K : ℂ) := by
  rw [integral_indicator hKo.measurableSet]
  simp

include hKo hKc in
/-- `π(1_K) v = vol(K) v` if `K` fixes `v`. -/
private theorem opOf_indicator_apply {v : π.H} (hv : ∀ k ∈ K, π.ρ k v = v) :
    opOf π ((K : Set G).indicator 1) v = ((Measure.haar : Measure G).real K : ℂ) • v := by
  have h := apply_opOf_indicator (π := π) hKo hKc (.id ℂ π.H) (v := v) fun k hk => hv k hk
  rw [integral_indicator_eq hKo] at h
  exact h

include hKo hKc in
/-- `π(1_K)^* v = vol(K) v` if `K` fixes `v`. -/
private theorem adjoint_opOf_indicator_apply {v : π.H} (hv : ∀ k ∈ K, π.ρ k v = v) :
    ContinuousLinearMap.adjoint (opOf π ((K : Set G).indicator 1)) v =
      ((Measure.haar : Measure G).real K : ℂ) • v := by
  refine ext_inner_right ℂ fun w => ?_
  have h := apply_opOf_indicator (π := π) hKo hKc (innerSL ℂ v) (v := w) fun k hk =>
    (π.isUnitary.inner_map_right k v w).trans (congrArg (⟪·, w⟫_ℂ) (hv _ (K.inv_mem hk)))
  rw [integral_indicator_eq hKo] at h
  rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, Complex.conj_ofReal]
  exact h

include hKo hKc in
/-- `π(1_K)^* π(1_K) = vol(K) π(1_K)`. -/
private theorem adjoint_opOf_indicator_apply_opOf (u : π.H) :
    ContinuousLinearMap.adjoint (opOf π ((K : Set G).indicator 1))
        (opOf π ((K : Set G).indicator 1) u) =
      ((Measure.haar : Measure G).real K : ℂ) • opOf π ((K : Set G).indicator 1) u :=
  adjoint_opOf_indicator_apply hKo hKc fun _ hk =>
    rho_opOf_of_leftInvariant π (fun _ hk g => indicator_subgroup_mul_left hk g) hk u

include hKo hKc in
/-- **The order of the operators** `S = π(x) c π(1_K)` and `S' = π(g₁ x) π(1_K)`: if `K` fixes a
vector `v` moved by the commutator of `x` and `g₁`, and the translates of `v` that occur, then
`S'^* π(g₁) S = c vol(K) π(1_K)`, which is neither `S π(g₁) S'^*` nor `π(g₁) S'^* S`. -/
private theorem adjoint_comp_rho_comp_eq_and_ne {c : ℂ} (hc : c ≠ 0) {x g₁ : G} {v : π.H}
    (hne : π.ρ (x * g₁ * x⁻¹ * g₁⁻¹) v ≠ v)
    (hK : ∀ g ∈ ({1, x⁻¹, (g₁ * x)⁻¹, g₁ * (g₁ * x)⁻¹} : Set G), ∀ k ∈ K,
      π.ρ k (π.ρ g v) = π.ρ g v) :
    let P := opOf π ((K : Set G).indicator 1)
    let T := ((Measure.haar : Measure G).real K : ℂ) • c • P
    let S := π.ρ x ∘L (c • P) ∘L π.ρ 1⁻¹
    let S' := π.ρ (g₁ * x) ∘L P
    T = ContinuousLinearMap.adjoint S' ∘L π.ρ g₁ ∘L S ∧
      T ≠ S ∘L π.ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∧
      T ≠ π.ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∘L S := by
  intro P T S S'
  set V : ℂ := ((Measure.haar : Measure G).real K : ℂ)
  have hV : V ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos
    (hKo.measure_pos _ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne).ne'
  have hP (g) (hg : g ∈ ({1, x⁻¹, (g₁ * x)⁻¹, g₁ * (g₁ * x)⁻¹} : Set G)) :
      P (π.ρ g v) = V • π.ρ g v := opOf_indicator_apply hKo hKc (hK g hg)
  have hP' : ContinuousLinearMap.adjoint P (π.ρ (g₁ * x)⁻¹ v) = V • π.ρ (g₁ * x)⁻¹ v :=
    adjoint_opOf_indicator_apply hKo hKc (hK _ (by simp))
  have hadj (u : π.H) : ContinuousLinearMap.adjoint S' u =
      ContinuousLinearMap.adjoint P (π.ρ (g₁ * x)⁻¹ u) := ext_inner_right ℂ fun w => by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact π.isUnitary.inner_map_right (g₁ * x) u (P w)
  have hS (u : π.H) : S u = π.ρ x (c • P u) := by
    change π.ρ x (c • P (π.ρ 1⁻¹ u)) = _
    rw [inv_one, rho_one_apply]
  have hT (u : π.H) : T u = V • c • P u := rfl
  have h1 : P v = V • v := by simpa only [rho_one_apply] using hP 1 (by simp)
  have hr : V * c * V ≠ 0 := mul_ne_zero (mul_ne_zero hV hc) hV
  refine ⟨ContinuousLinearMap.ext fun u => ?_, fun h => hne ?_, fun h => hne ?_⟩
  · change T u = ContinuousLinearMap.adjoint S' (π.ρ g₁ (S u))
    rw [hS, hadj, rho_rho, rho_rho, show (g₁ * x)⁻¹ * g₁ * x = 1 by group, rho_one_apply, map_smul,
      adjoint_opOf_indicator_apply_opOf hKo hKc, hT]
    exact smul_comm _ _ _
  · -- at `v`
    have h2 : T v = S (π.ρ g₁ (ContinuousLinearMap.adjoint S' v)) := congrArg (fun A => A v) h
    have h3 : S (π.ρ g₁ (ContinuousLinearMap.adjoint S' v)) =
        (V * c * V) • π.ρ (x * g₁ * x⁻¹ * g₁⁻¹) v := by
      rw [hadj, hP', map_smul, rho_rho, hS, map_smul P, hP _ (by simp), smul_smul, smul_smul,
        map_smul, rho_rho, show x * (g₁ * (g₁ * x)⁻¹) = x * g₁ * x⁻¹ * g₁⁻¹ by group,
        mul_comm c V]
    rw [h3, hT, h1, smul_smul, smul_smul] at h2
    exact (smul_right_injective π.H hr h2).symm
  · -- at `π(x⁻¹) v`
    have h2 : T (π.ρ x⁻¹ v) = π.ρ g₁ (ContinuousLinearMap.adjoint S' (S (π.ρ x⁻¹ v))) :=
      congrArg (fun A => A (π.ρ x⁻¹ v)) h
    have h3 : π.ρ g₁ (ContinuousLinearMap.adjoint S' (S (π.ρ x⁻¹ v))) =
        (V * c * V) • π.ρ (g₁ * (g₁ * x)⁻¹) v := by
      rw [hS, hP _ (by simp), smul_smul, map_smul, rho_rho, mul_inv_cancel, rho_one_apply, hadj,
        map_smul, map_smul, hP', smul_smul, map_smul, rho_rho, mul_comm c V]
    rw [h3, hT, hP _ (by simp), smul_smul, smul_smul] at h2
    have h4 := congrArg (π.ρ x) (smul_right_injective π.H hr h2)
    rw [rho_rho, rho_rho, mul_inv_cancel, rho_one_apply,
      show x * (g₁ * (g₁ * x)⁻¹) = x * g₁ * x⁻¹ * g₁⁻¹ by group] at h4
    exact h4.symm

end Group

variable {π : UnitaryRep ↥d.G} {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G))
  (hKc : IsCompact (K : Set ↥d.G))

include hKo hKc in
/-- The operator of `g ↦ 1_K(y⁻¹ g)` is `π(y) π(1_K)`. -/
private theorem hasWeakOp_indicator_translate (y : ↥d.G) :
    HasWeakOp π (fun g => (K : Set ↥d.G).indicator (1 : ↥d.G → ℂ) (y⁻¹ * g))
      (π.ρ y ∘L opOf π ((K : Set ↥d.G).indicator 1)) := fun v _ w _ =>
  integral_translate_mul_inner (opIntegrable_of_mem_testFunctions π
    (indicator_mem_testFunctions_of_isOpen hKo hKc)) y v w

/-- `P_χ 1_K` is left invariant under `K`. -/
private theorem chiProj_indicator_mul {k : ↥d.G} (hk : k ∈ K) (g : ↥d.G) :
    chiProj d χ ((K : Set ↥d.G).indicator 1) (k * g) =
      chiProj d χ ((K : Set ↥d.G).indicator 1) g := by
  classical
  refine integral_congr_ae (.of_forall fun a => congrArg (_ * ·) ?_)
  have e : (a : ↥d.G) * (k * g) = k * (a * g) := by
    rw [← mul_assoc, ← mul_assoc, Subgroup.mem_center_iff.1 (d.AG_le_center a.property) k]
  simp only [Set.indicator_apply, SetLike.mem_coe, e, K.mul_mem_cancel_left hk]
  rfl

include hKo in
/-- `K^A_{f,f'}(g₁, ·) = vol(K) P_χ 1_K` for `f(g) = P_χ 1_K(x⁻¹ g)` and `f'(g) = 1_K(y⁻¹ g)`,
`y = g₁ x`. -/
private theorem kernelA_chiProj_indicator (x g₁ z : ↥d.G) :
    d.kernelA (fun g => chiProj d χ ((K : Set ↥d.G).indicator 1) (x⁻¹ * g * 1))
        (fun g => (K : Set ↥d.G).indicator 1 ((g₁ * x)⁻¹ * g)) g₁ z =
      (Measure.haar : Measure ↥d.G).real K * chiProj d χ ((K : Set ↥d.G).indicator 1) z := by
  have h (g : ↥d.G) : chiProj d χ ((K : Set ↥d.G).indicator 1) (x⁻¹ * (g₁⁻¹ * g * z) * 1) *
      (K : Set ↥d.G).indicator 1 ((g₁ * x)⁻¹ * g) = (K : Set ↥d.G).indicator
        (fun _ => chiProj d χ ((K : Set ↥d.G).indicator 1) z) ((g₁ * x)⁻¹ * g) := by
    have e : x⁻¹ * (g₁⁻¹ * g * z) * 1 = (g₁ * x)⁻¹ * g * z := by group
    rw [e]
    by_cases hg : (g₁ * x)⁻¹ * g ∈ (K : Set ↥d.G)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, chiProj_indicator_mul hg, Pi.one_apply,
        mul_one]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, mul_zero]
  simp only [GGPData.kernelA, h]
  rw [integral_mul_left_eq_self, integral_indicator hKo.measurableSet, setIntegral_const,
    Complex.real_smul]

include hKo hKc in
/-- The operator of `P_χ 1_K` is a positive multiple of `π(1_K)`. -/
private theorem exists_hasWeakOpChi_chiProj_indicator (hπ : d.IsTemperedChi χ π)
    (m : Measure d.GmodAG) [m.IsHaarMeasure] : ∃ c : ℝ, 0 < c ∧
      HasWeakOpChi m π (chiProj d χ ((K : Set ↥d.G).indicator 1))
        ((c : ℂ) • opOf π ((K : Set ↥d.G).indicator 1)) := by
  obtain ⟨c, hc, h⟩ := exists_integral_chiProj_mul_eq d χ m
  refine ⟨c⁻¹, inv_pos.2 hc, fun v hv w hw => ?_⟩
  rw [localSmoothVectors_of_isUltrametricDist] at hv hw
  have h1 := integral_translate_mul_inner (opIntegrable_of_mem_testFunctions π
    (indicator_mem_testFunctions_of_isOpen hKo hKc)) 1 v w
  rw [rho_one_apply] at h1
  simp only [inv_one, one_mul] at h1
  obtain ⟨h2, h3⟩ := h π hπ.hasCentralChar _ v w h1.1
  refine ⟨h2, ?_⟩
  rw [inner_smul_apply, ← h1.2, h3, Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hc.ne')]

private theorem hasWeakOpChi_const_mul {m : Measure d.GmodAG} {f : ↥d.G → ℂ} {S : π.H →L[ℂ] π.H}
    (h : HasWeakOpChi m π f S) (c : ℂ) : HasWeakOpChi m π (fun g => c * f g) (c • S) := by
  intro v hv w hw
  obtain ⟨h1, h2⟩ := h v hv w hw
  simp only [mul_assoc]
  exact ⟨h1.const_mul c, by rw [integral_const_mul, h2, inner_smul_apply]⟩

/-- **The order of the operators in `HasWeakOpChi.kernelA`**, for a tempered `π` and `x, g₁` whose
commutator moves a smooth vector: there are `f` and `f'` for which the operator of
`K^A_{f,f'}(g₁, ·)`, computed from that function, is `T = π(\bar{f'})^* π(g₁) π(f)`, and is neither
`π(f) π(g₁) π(\bar{f'})^*` nor `π(g₁) π(\bar{f'})^* π(f)`. -/
theorem exists_hasWeakOpChi_kernelA_ne (hπ : d.IsTemperedChi χ π) (IW : d.IwasawaDatum)
    (m : Measure d.GmodAG) [m.IsHaarMeasure] {x g₁ : ↥d.G} {v : π.H} (hv : v ∈ smoothVectors π)
    (hne : π.ρ (x * g₁ * x⁻¹ * g₁⁻¹) v ≠ v) :
    ∃ f ∈ d.HCSchwartzChi χ IW, ∃ f' : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f' ∧
      ∃ S S' T : π.H →L[ℂ] π.H, HasWeakOpChi m π f S ∧ HasWeakOp π (fun g => star (f' g)) S' ∧
        HasWeakOpChi m π (d.kernelA f f' g₁) T ∧
        T = ContinuousLinearMap.adjoint S' ∘L π.ρ g₁ ∘L S ∧
        T ≠ S ∘L π.ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∧
        T ≠ π.ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∘L S := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have := isMulRightInvariant_of_haar m
  -- a compact open subgroup `K` that fixes `v` and the translates of `v` that occur
  have hsm (g : ↥d.G) : π.ρ g v ∈ smoothVectors π := by
    rw [← localSmoothVectors_of_isUltrametricDist (F := F)] at hv ⊢
    exact rho_mem_localSmoothVectors π hv g
  have hst (g : ↥d.G) : {k : ↥d.G | π.ρ k (π.ρ g v) = π.ρ g v} ∈ nhds (1 : ↥d.G) := by
    obtain ⟨K', hK'o, hK'⟩ := (mem_smoothVectors_iff _).1 (hsm g)
    exact Filter.mem_of_superset (hK'o.mem_nhds K'.one_mem) hK'
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset _ (Filter.inter_mem
    (Filter.inter_mem (hst 1) (hst x⁻¹))
    (Filter.inter_mem (hst (g₁ * x)⁻¹) (hst (g₁ * (g₁ * x)⁻¹))))
  obtain ⟨c, hc, h₀⟩ := exists_hasWeakOpChi_chiProj_indicator hKo hKc hπ m
  have hf₀ := chiProj_mem_HCSchwartzChi d χ IW (f := (K : Set ↥d.G).indicator 1) (by
    simpa using localIsSchwartz_indicator_translate IW hKo hKc 1)
  have hstar : (fun g => star ((K : Set ↥d.G).indicator (1 : ↥d.G → ℂ) ((g₁ * x)⁻¹ * g))) =
      fun g => (K : Set ↥d.G).indicator (1 : ↥d.G → ℂ) ((g₁ * x)⁻¹ * g) := funext fun g => by
    by_cases hg : (g₁ * x)⁻¹ * g ∈ (K : Set ↥d.G)
    · rw [Set.indicator_of_mem hg]
      exact star_one ℂ
    · rw [Set.indicator_of_notMem hg, star_zero]
  refine ⟨_, translate_mem_HCSchwartzChi hf₀ x 1, _,
    localIsSchwartz_indicator_translate IW hKo hKc (g₁ * x), _, _, _,
    h₀.translate hπ.hasCentralChar hf₀.1 x 1,
    hstar ▸ hasWeakOp_indicator_translate (π := π) hKo hKc (g₁ * x),
    (funext fun z => kernelA_chiProj_indicator (χ := χ) hKo x g₁ z) ▸ hasWeakOpChi_const_mul h₀ _,
    adjoint_comp_rho_comp_eq_and_ne hKo hKc (Complex.ofReal_ne_zero.2 hc.ne') hne ?_⟩
  rintro _ (rfl | rfl | rfl | rfl) k hk
  exacts [(hK hk).1.1, (hK hk).1.2, (hK hk).2.1, (hK hk).2.2]

/-- An element of `G(F)` outside `A_G(F)` moves a smooth vector of `L²(G(F)/A_G(F))`. -/
private theorem exists_smoothVectors_regModAG_ne (d : GGPData F) {g : ↥d.G} (hg : g ∉ d.AG) :
    ∃ v ∈ smoothVectors (regModAG d), (regModAG d).ρ g v ≠ v := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  by_contra! h
  -- by density `g` fixes every vector, in particular `1_E`, `E` open and compact, `g ∉ E`
  have h1 (u : (regModAG d).H) : (regModAG d).ρ g u = u :=
    congrFun (Continuous.ext_on (dense_smoothVectors_of_compactOpen
      exists_compactOpenSubgroup_subset (regModAG d)) ((regModAG d).ρ g).continuous
      continuous_id h) u
  have hg1 : (g : d.GmodAG) ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).1 h)
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset
    ((QuotientGroup.mk : ↥d.G → d.GmodAG) ⁻¹' {(g : d.GmodAG)}ᶜ)
    ((isOpen_compl_singleton.preimage QuotientGroup.continuous_mk).mem_nhds fun h => hg1 h.symm)
  let E : Subgroup d.GmodAG := K.map (QuotientGroup.mk' d.AG)
  have hEo : IsOpen (E : Set d.GmodAG) := QuotientGroup.isOpenMap_coe _ hKo
  have hgE : (g : d.GmodAG) ∉ E := fun ⟨k, hk, hkg⟩ => hK hk hkg
  have hφ : MemLp ((E : Set d.GmodAG).indicator (1 : d.GmodAG → ℂ)) 2 Measure.haar :=
    memLp_indicator_const 2 hEo.measurableSet.nullMeasurableSet 1
      (.inr (hKc.image QuotientGroup.continuous_mk).measure_lt_top.ne)
  have : MeasurableMul d.GmodAG := ContinuousMul.measurableMul
  refine (hEo.measure_pos (Measure.haar : Measure d.GmodAG) ⟨1, E.one_mem⟩).ne' ?_
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 ((Measure.coeFn_leftRegular
    (Measure.haar : Measure d.GmodAG) (𝕜 := ℂ) (E := ℂ) 2 (g : d.GmodAG) (hφ.toLp _)).and
    (((measurePreserving_mul_left Measure.haar
      (g : d.GmodAG)⁻¹).quasiMeasurePreserving.ae_eq_comp hφ.coeFn_toLp).and hφ.coeFn_toLp)))
  rintro ⟨h2, h3, h4⟩
  have h5 : (g : d.GmodAG)⁻¹ * x ∉ (E : Set d.GmodAG) := fun h => hgE <| by
    simpa using E.mul_mem hx (E.inv_mem h)
  have h6 := h2.symm.trans ((congrArg (fun u : Lp ℂ 2 (Measure.haar : Measure d.GmodAG) =>
    (u : d.GmodAG → ℂ) x) (h1 (hφ.toLp _))).trans h4)
  rw [Set.indicator_of_mem hx] at h6
  exact one_ne_zero (h6.symm.trans (h3.trans (Set.indicator_of_notMem h5 _)))

private theorem exists_hasWeakOpChi_regModAG_ne (d : GGPData F) (IW : d.IwasawaDatum)
    {x g₁ : ↥d.G} (h : x * g₁ * x⁻¹ * g₁⁻¹ ∉ d.AG) :
    ∃ f ∈ d.HCSchwartzChi (CentralCharOn.one d) IW,
      ∃ f' : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f' ∧
      ∃ S S' T : (regModAG d).H →L[ℂ] (regModAG d).H,
        HasWeakOpChi d.measGmodAG (regModAG d) f S ∧
        HasWeakOp (regModAG d) (fun g => star (f' g)) S' ∧
        HasWeakOpChi d.measGmodAG (regModAG d) (d.kernelA f f' g₁) T ∧
        T = ContinuousLinearMap.adjoint S' ∘L (regModAG d).ρ g₁ ∘L S ∧
        T ≠ S ∘L (regModAG d).ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∧
        T ≠ (regModAG d).ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∘L S := by
  obtain ⟨v, hv, hne⟩ := exists_smoothVectors_regModAG_ne d h
  exact exists_hasWeakOpChi_kernelA_ne (isTemperedChi_regModAG d) IW _ hv hne

local notation "𝔾" => (gl2Data (F := F))

private theorem specP_eq_one_of_inr_mem_AG (hV : ¬ IsHypPlane d.QV) {y : GSpin d.QV}
    (h : d.inr y ∈ d.AG) : specP d.QV y = 1 :=
  congrArg Subtype.val (d.Pbar_snd_eq_one_of_mem_AG hV h)

/-- The commutator of the Weyl element and a torus element of `GSpin₃ ≅ GL₂` is not in `A_G(F)`. -/
private theorem gl2_commutator_notMem_AG {c : Fˣ} (hc : (c : F) * c ≠ 1) :
    (𝔾).inr gl2WeylV * (𝔾).inr (gl2Torus c) * ((𝔾).inr gl2WeylV)⁻¹ * ((𝔾).inr (gl2Torus c))⁻¹ ∉
      (𝔾).AG := fun h => by
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h
  have h2 := specP_eq_one_of_inr_mem_AG gl2_not_isHypPlane_V h
  rw [gl2WeylV_conj_torus, map_mul, map_inv, mul_inv_eq_one, map_mul, specP_scalarGSpin_eq_one,
    one_mul] at h2
  have h3 := congrArg (fun T => T (gl2Basis (F := F) 0)) h2
  have h4 := (gl2_torus_apply c⁻¹ 0).symm.trans (h3.trans (gl2_torus_apply c 0))
  have h5 := smul_left_injective F (gl2Basis_ne_zero (F := F) 0) h4
  simp only [Matrix.cons_val_zero, Units.val_inv_eq_inv_val] at h5
  exact hc ((congrArg (· * (c : F)) h5).symm.trans (inv_mul_cancel₀ c.ne_zero))

/-- **`HasWeakOpChi.kernelA` for operators that do not commute**: on the `GSpin₃ ≅ GL₂` datum and
`π = L²(G(F)/A_G(F))`, the order of `π(\bar{f'})^*`, `π(g₁)` and `π(f)` matters. -/
theorem gl2_exists_hasWeakOpChi_kernelA_ne (IW : (𝔾).IwasawaDatum) :
    ∃ g₁ : ↥(𝔾).G, ∃ f ∈ (𝔾).HCSchwartzChi (CentralCharOn.one (𝔾)) IW,
      ∃ f' : ↥(𝔾).G → ℂ, LocalIsSchwartz F IW.xiHC (𝔾).logNormG f' ∧
      ∃ S S' T : (regModAG (𝔾)).H →L[ℂ] (regModAG (𝔾)).H,
        HasWeakOpChi (𝔾).measGmodAG (regModAG (𝔾)) f S ∧
        HasWeakOp (regModAG (𝔾)) (fun g => star (f' g)) S' ∧
        HasWeakOpChi (𝔾).measGmodAG (regModAG (𝔾)) ((𝔾).kernelA f f' g₁) T ∧
        T = ContinuousLinearMap.adjoint S' ∘L (regModAG (𝔾)).ρ g₁ ∘L S ∧
        T ≠ S ∘L (regModAG (𝔾)).ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∧
        T ≠ (regModAG (𝔾)).ρ g₁ ∘L ContinuousLinearMap.adjoint S' ∘L S :=
  have hc : ((Units.mk0 2 two_ne_zero : Fˣ) : F) * (Units.mk0 2 two_ne_zero : Fˣ) ≠ 1 := by
    norm_num
  ⟨_, exists_hasWeakOpChi_regModAG_ne (𝔾) IW (gl2_commutator_notMem_AG hc)⟩

end NonCommuting

end GSpinGGP.Sanity
