/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieGeomSum
import GSpinGGP.TraceFormula.SOLieThetaF

/-!
# Finite additivity on `so(W) ⊕ so(V)`: `J^Lie`, `c_θ` and `m^Lie_{geom,s}`

Linearity statements used to pass from pure tensors `f_W ⊗ f_V` to the finite sums of pure
tensors given by `LuoDatum.exists_tensor_isThetaF_lie_SO`:

* `LuoDatum.w1ToGammaTorus`, `LuoDatum.exists_muTW_of_muT`: `T ↦ (T, T ⊕ 1)` from Waldspurger's
  `𝒯` (2010 §7.3) to Luo's `𝒯` (§7.1), and measures `ν(T) dY` on the `𝔱_W(F)` obtained from
  measures `ν(T) dX` on Luo's `𝔱(F)` through `Y ↦ (Y, Y ⊕ 0)`;
* `LuoDatum.kernelLie_finsetSum`, `LuoDatum.distribJLie_finsetSum`: `K^Lie(·, x)` and `J^Lie` are
  additive over finite sums of test functions (each with `m`-integrable kernel, for `J^Lie`);
* `LuoDatum.cTheta_add`, `LuoDatum.cTheta_finsetSum`: `c_θ(X)` is additive in the
  quasi-character `θ` at semisimple `X ∈ 𝔤(F)` (uniqueness of the germs,
  `germLie_unique_SO`);
* `LuoDatum.mGeomLieS_finsetSum`, `LuoDatum.eventually_mGeomLieS_finsetSum`:
  `m^Lie_{geom,s}(Σ θ_{W,i} ⊗ θ_{V,i}) = Σ m^Lie_{geom,s}(θ_{W,i} ⊗ θ_{V,i})` for `s ∈ [0, 1]`,
  in particular for small `s > 0`.
-/

noncomputable section

open Module MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## Torus measures -/

section Measures

/-- `T ↦ (T, T ⊕ 1)`, from Waldspurger's `𝒯` to Luo's `𝒯` (`isW1Elt_iff`). -/
def w1ToGammaTorus (T : L.W1Torus) : L.GammaTorus :=
  ⟨T.1.map L.diagU, by
    obtain ⟨Y, hY, hYT⟩ := T.2
    exact ⟨L.asW Y, ((L.isW1Elt_iff Y).mp hY).1, by rw [← hYT]; rfl⟩⟩

@[simp] theorem coe_w1ToGammaTorus (T : L.W1Torus) :
    (L.w1ToGammaTorus T).1 = T.1.map L.diagU := rfl

/-- **Measures `ν(T) dY` on Waldspurger's tori from measures `ν(T) dX` on Luo's**: for a family
`μT` of measures on the `𝔱(F)`, `T` in Luo's `𝒯`, compatible through `exp` with the probability
Haar measures, the images of `μT (T, T ⊕ 1)` under `(Y, Y ⊕ 0) ↦ Y` are compatible through `exp`
on the `𝔱_W(F)`, `T` in Waldspurger's `𝒯` (`isExpCompatTW_map_lieTorusDiagCLE_symm`). -/
theorem exists_muTW_of_muT (μT : ∀ T : L.GammaTorus, Measure ↥(L.lieTorus T.1))
    (hμT : ∀ T : L.GammaTorus, L.IsExpCompatT T.1 (μT T)) :
    ∃ μTW : ∀ T : L.W1Torus, Measure ↥(L.lieTorusW T.1),
      (∀ T, L.IsExpCompatTW T.1 (μTW T)) ∧
        ∀ T, μTW T = (μT (L.w1ToGammaTorus T)).map (L.lieTorusDiagCLE T.1).symm := by
  refine ⟨fun T => (μT (L.w1ToGammaTorus T)).map (L.lieTorusDiagCLE T.1).symm,
    fun T => ?_, fun _ => rfl⟩
  have := L.compactSpace_w1Torus T
  exact L.isExpCompatTW_map_lieTorusDiagCLE_symm T.1 (hμT (L.w1ToGammaTorus T))

end Measures

/-! ## Additivity of `J^Lie` -/

section JLie

variable (ψ : NontrivialAddChar F)

/-- `λ` is continuous on `End W × End V` (it is linear). -/
theorem continuous_lam : Continuous L.lam := by
  let ℓ : L.Amb →ₗ[F] F :=
    { toFun := L.lam
      map_add' := fun a b => by simp [lam, Finset.sum_add_distrib]; ring
      map_smul' := fun c a => by simp [lam, Finset.mul_sum] }
  exact IsModuleTopology.continuous_of_linearMap ℓ

/-- `ξ = ψ ∘ λ` is continuous. -/
theorem continuous_xi : Continuous (L.xi ψ) := by
  unfold xi
  exact continuous_subtypeVal.comp (ψ.continuous.comp L.continuous_lam)

/-- **The integrand of `K^Lie(f, x)` is integrable** for a test function `f` on `𝔤(F)`:
`X ↦ f(x⁻¹ X x) ξ(X)` is continuous on `𝔥(F)` and compactly supported, since `X ↦ x⁻¹ X x` is an
injective linear map `𝔥(F) → 𝔤(F)`, hence a closed embedding. -/
theorem integrable_extFn_conjInv_mul_xi (μ : Measure ↥L.lieH) [IsFiniteMeasureOnCompacts μ]
    (x : ↥L.Gbar) {f : ↥L.lie → ℂ} (hf : IsTestFn f) :
    Integrable (fun X : ↥L.lieH => L.extFn f (L.conjInv x X) * L.xi ψ X) μ := by
  have := t2Space_of_moduleTopology F L.Amb
  have := submodule_isTopologicalAddGroup L.lieH
  have := submodule_isModuleTopology L.lieH
  have := isTopologicalAddGroup_lieSubalgebra L.lie
  have := isModuleTopology_lieSubalgebra (F := F) L.lie
  have hmem : ∀ Z : ↥L.lieH, L.conjInv x (Z : L.Amb) ∈ L.lie := fun Z => by
    have h := L.conj_mem_lie_of_mem_Gbar (x⁻¹ : ↥L.Gbar) (x⁻¹).property Z Z.2.1
    unfold conjInv
    simpa [Subgroup.coe_inv] using h
  let φ : ↥L.lieH →ₗ[F] ↥L.lie :=
    { toFun := fun Z => ⟨L.conjInv x Z, hmem Z⟩
      map_add' := fun Z Z' => Subtype.ext (by simp [conjInv, mul_add, add_mul])
      map_smul' := fun c Z => Subtype.ext (by simp [conjInv]) }
  have hinj : LinearMap.ker φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun Z hZ => ?_
    have h : L.conjInv x (Z : L.Amb) = 0 := congrArg Subtype.val hZ
    unfold conjInv at h
    ext1
    simpa [Subgroup.coe_inv] using h
  have hφ : IsClosedEmbedding φ := LinearMap.isClosedEmbedding_of_injective hinj
  have hfun : (fun X : ↥L.lieH => L.extFn f (L.conjInv x X) * L.xi ψ X) =
      fun X => f (φ X) * L.xi ψ X := by
    funext X
    unfold extFn
    rw [dite_eq_left_of_eq_true (eq_true (hmem X))]
    rfl
  rw [hfun]
  exact ((hf.1.continuous.comp hφ.continuous).mul
      ((L.continuous_xi ψ).comp continuous_subtypeVal)).integrable_of_hasCompactSupport
    (hf.2.comp_isClosedEmbedding hφ).mul_right

/-- **`K^Lie(Σ f_i, x) = Σ K^Lie(f_i, x)`** for test functions `f_i` on `𝔤(F)`. -/
theorem kernelLie_finsetSum (μ : Measure ↥L.lieH) [IsFiniteMeasureOnCompacts μ] {ι : Type*}
    (t : Finset ι) {f : ι → ↥L.lie → ℂ} (hf : ∀ i ∈ t, IsTestFn (f i)) (x : ↥L.Gbar) :
    L.kernelLie ψ μ (∑ i ∈ t, f i) x = ∑ i ∈ t, L.kernelLie ψ μ (f i) x := by
  unfold kernelLie
  simp_rw [L.extFn_finsetSum, Finset.sum_mul]
  exact integral_finsetSum _ fun i hi => L.integrable_extFn_conjInv_mul_xi ψ μ x (hf i hi)

/-- **`J^Lie(Σ f_i) = Σ J^Lie(f_i)`** for test functions `f_i` on `𝔤(F)` whose kernels
`K^Lie(f_i, ·)` are integrable on `H̄(F)\Ḡ(F)` (e.g. strongly cuspidal `f_i`,
`integrable_kernelLie_of_isScusp`). -/
theorem distribJLie_finsetSum {μ : Measure ↥L.lieH} [μ.IsAddHaarMeasure]
    {m : Measure (CosetSpace L.Hbar.subtype)} {ι : Type*} (t : Finset ι)
    {f : ι → ↥L.lie → ℂ} (hf : ∀ i ∈ t, IsTestFn (f i))
    (hint : ∀ i ∈ t, Integrable
      (fun q => L.kernelLie ψ μ (f i) (CosetSpace.out L.Hbar.subtype q)) m) :
    L.distribJLie ψ μ m (∑ i ∈ t, f i) = ∑ i ∈ t, L.distribJLie ψ μ m (f i) := by
  unfold distribJLie
  simp_rw [L.kernelLie_finsetSum ψ μ t hf]
  exact integral_finsetSum _ hint

end JLie

/-! ## Additivity of `c_θ` -/

section CTheta

variable (ψ : NontrivialAddChar F)

/-- **`c_{θ₁+θ₂}(X) = c_{θ₁}(X) + c_{θ₂}(X)`** for quasi-characters `θ₁`, `θ₂` on `𝔤(F)` and
semisimple `X ∈ 𝔤(F)`: the sum of local expansions is a local expansion of the sum
(`hasGermExpansionLie_add`), and the regular coefficients of a local expansion are unique
(`germLie_unique_SO`). -/
theorem cTheta_add {θ₁ θ₂ : ↥L.lie → ℂ}
    (h₁ : IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ θ₁)
    (h₂ : IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ θ₂)
    {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X) :
    L.cTheta ψ (θ₁ + θ₂) X = L.cTheta ψ θ₁ X + L.cTheta ψ θ₂ X := by
  classical
  unfold cTheta
  by_cases hO : L.orbitChoice X ∈ NilReg (lieGrpCentralizer L.Gbar X) (lieCentralizer L.lie X)
  · have key : ∀ {θ : ↥L.lie → ℂ} {e},
        HasGermExpansionLie L.Gbar L.lie L.traceForm ψ θ X e →
          germLie L.Gbar L.lie L.traceForm ψ θ X (L.orbitChoice X) = e (L.orbitChoice X) := by
      intro θ e he
      have hex : ∃ c, HasGermExpansionLie L.Gbar L.lie L.traceForm ψ θ X c := ⟨e, he⟩
      simp only [germLie, hO, hex, ↓reduceIte, ↓reduceDIte]
      exact germLie_unique_SO L L.isNondeg_QV ψ θ X hX hss _ _ hex.choose_spec he _ hO
    obtain ⟨e₁, he₁⟩ := h₁.2 ⟨X, hX⟩ hss
    obtain ⟨e₂, he₂⟩ := h₂.2 ⟨X, hX⟩ hss
    rw [key he₁, key he₂, key (hasGermExpansionLie_add he₁ he₂)]
    rfl
  · simp [germLie, hO]

/-- `c_0(X) = 0` at semisimple `X ∈ 𝔤(F)` (`cTheta_add` for `0 + 0`). -/
theorem cTheta_zero {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X) : L.cTheta ψ 0 X = 0 := by
  have h := L.cTheta_add ψ (L.isLieQuasiCharacter_zero ψ) (L.isLieQuasiCharacter_zero ψ) hX hss
  rw [add_zero] at h
  linear_combination -h

/-- **`c_{Σ θ_i}(X) = Σ c_{θ_i}(X)`** for quasi-characters `θ_i` on `𝔤(F)` and semisimple
`X ∈ 𝔤(F)`. -/
theorem cTheta_finsetSum {ι : Type*} (t : Finset ι) {θ : ι → ↥L.lie → ℂ}
    (hθ : ∀ i ∈ t, IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (θ i))
    {X : L.Amb} (hX : X ∈ L.lie) (hss : IsSS F X) :
    L.cTheta ψ (∑ i ∈ t, θ i) X = ∑ i ∈ t, L.cTheta ψ (θ i) X := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using L.cTheta_zero ψ hX hss
  | insert a t ha ih =>
    have hθ' : ∀ i ∈ t, IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (θ i) :=
      fun i hi => hθ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      L.cTheta_add ψ (hθ a (Finset.mem_insert_self a t))
        (L.isLieQuasiCharacter_finsetSum ψ t hθ') hX hss, ih hθ']

end CTheta

/-! ## Additivity of `m^Lie_{geom,s}` -/

section MGeom

variable (ψ : NontrivialAddChar F)

/-- A point of `𝔱_♮(F)`, for `T` in Luo's `𝒯`, is a semisimple element of `𝔤(F)`:
`X = (Y, Y ⊕ 0)` with `Y` semisimple in `so(W)` (`isSS_of_mem_lieTorusW_torusH`). -/
theorem mem_lie_and_isSS_of_isNat (T : L.GammaTorus) {X : L.Amb} (hN : L.IsNat T.1 X) :
    X ∈ L.lie ∧ IsSS F X := by
  obtain ⟨_, X₀, hX₀, rfl⟩ := T
  set Y : L.EndW := L.ofW (L.fstA X)
  have hXY : X = L.pair (L.asW Y) (L.extLie (L.asW Y)) := Prod.ext rfl hN.1.1
  have hT : L.torusOf X₀ = (L.torusH (L.ofW X₀)).map L.diagU := rfl
  have hNW : L.IsNatW (L.torusH (L.ofW X₀)) Y := by
    rw [← L.isNat_diagLie_iff, ← hT, ← hXY]
    exact hN
  have hY0 : L.ofW X₀ ∈ L.soW := hX₀.1
  have hcomm0 := (L.commute_torusOf_iff (L.ofW X₀)).mp hX₀.2.2.1
  have hss : IsSS F Y := L.isSS_of_mem_lieTorusW_torusH hY0 hX₀.2.1 hcomm0 hNW.1
  rw [hXY]
  exact ⟨L.pair_mem_lie ⟨Y, hNW.1.1⟩ ⟨L.extLie Y, L.extLie_mem_soV hNW.1.1⟩,
    isSS_prod hss (L.isSS_extLie hss)⟩

/-- **Luo's integrand is additive in `θ`** on every torus of Luo's `𝒯` (`cTheta_finsetSum`). -/
theorem gammaIntegrand_finsetSum (T : L.GammaTorus) {ι : Type*} (t : Finset ι)
    {θ : ι → ↥L.lie → ℂ}
    (hθ : ∀ i ∈ t, IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ (θ i)) (s : ℝ) (X : L.Amb) :
    L.gammaIntegrand ψ (∑ i ∈ t, θ i) T.1 s X = ∑ i ∈ t, L.gammaIntegrand ψ (θ i) T.1 s X := by
  unfold gammaIntegrand
  by_cases hN : L.IsNat T.1 X
  · obtain ⟨hX, hss⟩ := L.mem_lie_and_isSS_of_isNat T hN
    simp only [hN, ↓reduceIte, L.cTheta_finsetSum ψ t hθ hX hss, Finset.mul_sum,
      Finset.sum_mul]
  · simp [hN]

/-- **Integrability of Luo's integrand** for `θ_W ⊗ θ_V` and `s ∈ [0, 1]`, on a torus of Luo's
`𝒯` of the form `(gTg⁻¹, gTg⁻¹ ⊕ 1)` with `T` in Waldspurger's `𝒯` and `g ∈ SO(W)`: the measure
is the image of `ν(T) dY` (`integral_gammaIntegrand_conj`), and on `𝔱_W(F)` the integrand is
`c_{θ_W} c_{θ_V} D^H Δ^r Δ^s` (`gammaIntegrand_diagLie`,
`integrable_geomIntegrand_mul_deltaW_rpow`). -/
theorem integrable_gammaIntegrand_of_eq_conj (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (T' : L.GammaTorus) (T : L.W1Torus) {g : L.EndWˣ} (hg : g ∈ L.SOW)
    (hT' : T'.1 = (T.1.map (MulAut.conj g).toMonoidHom).map L.diagU)
    {μ : Measure ↥(L.lieTorus T'.1)} (hμ : L.IsExpCompatT T'.1 μ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun X : ↥(L.lieTorus T'.1) =>
      L.gammaIntegrand ψ (L.pureTensorLie θW θV) T'.1 s X) μ := by
  obtain ⟨T'', hT''⟩ := T'
  change T'' = _ at hT'
  subst hT'
  obtain ⟨μW, hμW⟩ := L.exists_isExpCompatTW T
  have := L.compactSpace_w1Torus T
  have : CompactSpace ↥(T.1.map (MulAut.conj g).toMonoidHom) :=
    (L.torusConjEquiv T.1 g).toHomeomorph.compactSpace
  have hθ := L.isLieQuasiCharacter_pureTensorLie_of_not_isHypPlane ψ hW hV2 hθW.1 hθV.1
  have hμW₁ := L.isExpCompatTW_map_lieTorusConjCLE hg hμW
  have hμ' := L.isExpCompatT_map_lieTorusDiagCLE (T.1.map (MulAut.conj g).toMonoidHom) hμW₁
  have := submodule_isTopologicalAddGroup
    (L.lieTorus ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU))
  obtain ⟨_, _, _, _, _⟩ :=
    submodule_topology (L.lieTorus ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU))
  have hH := hμ.1
  have hH' := hμ'.1
  have he : μ = (μW.map (L.lieTorusConjCLE T.1 hg)).map
      (L.lieTorusDiagCLE (T.1.map (MulAut.conj g).toMonoidHom)) :=
    Measure.eq_of_isAddHaarMeasure_of_eq_near_zero _ hμ.2 hμ'.2
  have := hμW.1
  rw [he]
  rw [show (μW.map (L.lieTorusConjCLE T.1 hg)).map
        (L.lieTorusDiagCLE (T.1.map (MulAut.conj g).toMonoidHom)) =
      (μW.map (L.lieTorusConjCLE T.1 hg)).map (L.lieTorusDiagCLE
        (T.1.map (MulAut.conj g).toMonoidHom)).toHomeomorph.toMeasurableEquiv from rfl,
    integrable_map_equiv,
    show μW.map (L.lieTorusConjCLE T.1 hg) =
      μW.map (L.lieTorusConjCLE T.1 hg).toHomeomorph.toMeasurableEquiv from rfl,
    integrable_map_equiv]
  refine (L.integrable_geomIntegrand_mul_deltaW_rpow ψ hW hV2 hfW hθW hfV hμG hθV T μW
    hs).congr (Eventually.of_forall fun Y => ?_)
  exact ((L.gammaIntegrand_diagLie_conj ψ hθ T hg s Y).trans
    (L.gammaIntegrand_diagLie ψ hW hV2 hθW.1 hθV.1 T s Y)).symm

/-- **`m^Lie_{geom,s}(Σ θ_{W,i} ⊗ θ_{V,i}) = Σ m^Lie_{geom,s}(θ_{W,i} ⊗ θ_{V,i})`** for
`s ∈ [0, 1]`, `θ_{W,i} = θ_{f_{W,i}}` (`f_{W,i}` test functions), `θ_{V,i} = θ_{f_{V,i}}`
(`f_{V,i}` very cuspidal), neither `W` nor `V` a hyperbolic plane: `c_θ` is additive
(`gammaIntegrand_finsetSum`) and each torus integral converges
(`integrable_gammaIntegrand_of_eq_conj` on the classes coming from Waldspurger's `𝒯`; the
integrand is `0` on the others, `gammaIntegrand_eq_zero_of_not_cond4`). -/
theorem mGeomLieS_finsetSum (hW : ¬ IsHypPlane L.QW) (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {μG : Measure ↥L.SOV} (hμG : μG.IsHaarMeasure) {n : ℕ}
    {fW θW : Fin n → ↥L.soW → ℂ} (hfW : ∀ i, IsTestFn (fW i))
    (hθW : ∀ i, L.IsThetaFW1W ψ μH (fW i) (θW i))
    {fV θV : Fin n → ↥L.soV → ℂ} (hfV : ∀ i, L.IsVeryCuspidal (fV i))
    (hθV : ∀ i, L.IsThetaFW1 ψ μG (fV i) (θV i))
    (μT : ∀ T : L.GammaTorus, Measure ↥(L.lieTorus T.1))
    (hμT : ∀ T : L.GammaTorus, L.IsExpCompatT T.1 (μT T)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    L.mGeomLieS ψ μT (∑ i, L.pureTensorLie (θW i) (θV i)) s =
      ∑ i, L.mGeomLieS ψ μT (L.pureTensorLie (θW i) (θV i)) s := by
  obtain ⟨ι, -, hconj, -, hoff⟩ := L.exists_w1Class_embedding
  have := L.finite_gammaClass
  have : Fintype L.GammaClass := Fintype.ofFinite _
  have hqc : ∀ i, IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ
      (L.pureTensorLie (θW i) (θV i)) :=
    fun i => L.isLieQuasiCharacter_pureTensorLie_of_not_isHypPlane ψ hW hV2 (hθW i).1 (hθV i).1
  have hint : ∀ (c : L.GammaClass) (i : Fin n), Integrable (fun X : ↥(L.lieTorus (Quot.out c).1) =>
      L.gammaIntegrand ψ (L.pureTensorLie (θW i) (θV i)) (Quot.out c).1 s X)
        (μT (Quot.out c)) := by
    intro c i
    by_cases hc : c ∈ Set.range ι
    · obtain ⟨c', rfl⟩ := hc
      obtain ⟨g, hg, hT⟩ := hconj c'
      exact L.integrable_gammaIntegrand_of_eq_conj ψ hW hV2 (hfW i) (hθW i) (hfV i) hμG (hθV i)
        (Quot.out (ι c')) (Quot.out c') hg (hT.trans (L.map_conj_map_diagU _ g).symm) (hμT _) hs
    · have h0 : (fun X : ↥(L.lieTorus (Quot.out c).1) =>
          L.gammaIntegrand ψ (L.pureTensorLie (θW i) (θV i)) (Quot.out c).1 s X) = 0 :=
        funext fun X => L.gammaIntegrand_eq_zero_of_not_cond4 ψ _ (Quot.out c) (hoff c hc) s X
      rw [h0]
      exact integrable_zero _ _ _
  unfold mGeomLieS
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hint c i]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun X =>
    L.gammaIntegrand_finsetSum ψ (Quot.out c) Finset.univ (fun i _ => hqc i) s X)

/-- `mGeomLieS_finsetSum` for all small `s > 0`. -/
theorem eventually_mGeomLieS_finsetSum (hW : ¬ IsHypPlane L.QW) (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {μG : Measure ↥L.SOV} (hμG : μG.IsHaarMeasure) {n : ℕ}
    {fW θW : Fin n → ↥L.soW → ℂ} (hfW : ∀ i, IsTestFn (fW i))
    (hθW : ∀ i, L.IsThetaFW1W ψ μH (fW i) (θW i))
    {fV θV : Fin n → ↥L.soV → ℂ} (hfV : ∀ i, L.IsVeryCuspidal (fV i))
    (hθV : ∀ i, L.IsThetaFW1 ψ μG (fV i) (θV i))
    (μT : ∀ T : L.GammaTorus, Measure ↥(L.lieTorus T.1))
    (hμT : ∀ T : L.GammaTorus, L.IsExpCompatT T.1 (μT T)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), L.mGeomLieS ψ μT (∑ i, L.pureTensorLie (θW i) (θV i)) s =
      ∑ i, L.mGeomLieS ψ μT (L.pureTensorLie (θW i) (θV i)) s := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact L.mGeomLieS_finsetSum ψ hW hV2 hμG hfW hθW hfV hθV μT hμT ⟨hs.1.le, hs.2.le⟩

end MGeom

end LuoDatum

end GSpinGGP
