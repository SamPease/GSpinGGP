/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GermExp
import GSpinGGP.TraceFormula.GermHomogeneous

/-!
# Scaling of quasi-characters on a Lie algebra (BP §4.5–§4.6)

For `λ ∈ F^×` and a function `θ` on `𝔤(F)`, `θ_λ(X) = θ(λ⁻¹X)` (`lieDilate`) and
`M_λθ = |λ|^{−δ(G)/2} θ_λ` (`lieScale`), `δ(G) = dim G − rank G` (`lieDelta`): Thesis §4.3,
first display, and Prop 4.2.1 2.(iv); BP Astérisque 418, §4.6, p. 97, and
Prop 4.5.1 2.(iv), p. 96 (BP §1.2, p. 12: `δ(G) = dim(G) − dim(T)` for `T` a maximal torus).

* `hasGermExpansionLie_lieDilate` (general `(G, 𝔤, b)`): a local expansion of `θ` at `D` gives one
  of `θ_λ` at `λD`, the coefficient of `O` being `|λ|^{dim O/2}` times that of `λO`
  (BP (1.8.5), `jHat_smul_of_mem`), under the hypotheses of `jHat_smul` on `(Z_G(D), 𝔤_D)`.
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Definitions and elementary properties -/

section General

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]
variable {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}

/-- **`θ_λ(X) = θ(λ⁻¹X)`** for a function `θ` on `𝔤(F)` and `λ ∈ F` (Thesis §4.3, first display;
BP Astérisque 418, §4.6, p. 97).  Junk for `λ = 0` (`0⁻¹ = 0`, so `θ_0` is constant). -/
def lieDilate (c : F) (θ : ↥𝔤 → ℂ) : ↥𝔤 → ℂ := fun X => θ (c⁻¹ • X)

@[simp] theorem lieDilate_apply (c : F) (θ : ↥𝔤 → ℂ) (X : ↥𝔤) :
    lieDilate c θ X = θ (c⁻¹ • X) := rfl

theorem lieDilate_one (θ : ↥𝔤 → ℂ) : lieDilate 1 θ = θ := by
  funext X; simp

theorem lieDilate_lieDilate (c c' : F) (θ : ↥𝔤 → ℂ) :
    lieDilate c (lieDilate c' θ) = lieDilate (c * c') θ := by
  funext X
  simp only [lieDilate_apply, smul_smul, mul_inv, mul_comm c'⁻¹]

/-- **`δ(G) = dim G − rank G`** for the Lie algebra `𝔤` of `G` (BP Astérisque 418, §1.2, p. 12:
`δ(G) = dim(G) − dim(T)`, `T` a maximal torus; it is the dimension of a regular orbit). -/
def lieDelta (𝔤 : LieSubalgebra F A) : ℕ := Module.finrank F ↥𝔤 - lieRank 𝔤

/-- **The operator `M_λθ = |λ|^{−δ(G)/2} θ_λ`** on functions on `𝔤(F)` (Thesis §4.3, first
display, and Prop 4.2.1 2.(iv); BP Astérisque 418, §4.6, p. 97, and Prop 4.5.1 2.(iv),
p. 96).
Junk for `λ = 0`. -/
def lieScale (c : F) (θ : ↥𝔤 → ℂ) : ↥𝔤 → ℂ :=
  fun X => ((absF c ^ (-(lieDelta 𝔤 : ℝ) / 2) : ℝ) : ℂ) * lieDilate c θ X

@[simp] theorem lieScale_apply (c : F) (θ : ↥𝔤 → ℂ) (X : ↥𝔤) :
    lieScale c θ X = ((absF c ^ (-(lieDelta 𝔤 : ℝ) / 2) : ℝ) : ℂ) * θ (c⁻¹ • X) := rfl

theorem lieScale_one (θ : ↥𝔤 → ℂ) : lieScale 1 θ = θ := by
  funext X; simp [absF_one]

/-- Sanity check: for `|λ|_F = 1` (e.g. `λ` a unit of `𝒪_F`), `M_λθ = θ_λ`. -/
theorem lieScale_of_absF_eq_one {c : F} (hc : absF c = 1) (θ : ↥𝔤 → ℂ) :
    lieScale c θ = lieDilate c θ := by
  funext X
  simp [lieScale, hc]

theorem lieScale_zero_fun (c : F) : lieScale c (0 : ↥𝔤 → ℂ) = 0 := by
  funext X; simp

theorem lieScale_lieScale (c c' : F) (θ : ↥𝔤 → ℂ) :
    lieScale c (lieScale c' θ) = lieScale (c * c') θ := by
  funext X
  simp only [lieScale_apply, smul_smul, mul_inv, mul_comm c'⁻¹, absF_mul]
  rw [Real.mul_rpow (absF_nonneg c) (absF_nonneg c'), Complex.ofReal_mul]
  ring

/-- The dimension `dim O = dim 𝔤 − dim 𝔤_N` of a nilpotent orbit `O ∋ N` (BP (1.8.5)), computed
at a representative. -/
def nilOrbitDim (O : NilOrbit G 𝔤) : ℕ :=
  Module.finrank F ↥𝔤 - Module.finrank F ↥(lieCentralizer 𝔤 (Quotient.out O).1)

theorem out_mem_nilOrbitSet' (O : NilOrbit G 𝔤) :
    (⟨(Quotient.out O).val, (Quotient.out O).property.1⟩ : ↥𝔤) ∈ nilOrbitSet O :=
  ⟨(Quotient.out O).property.2, Quotient.out_eq O⟩

theorem nilOrbitDim_eq_of_mem (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    {O : NilOrbit G 𝔤} {X₀ : ↥𝔤} (hX₀ : X₀ ∈ nilOrbitSet O) :
    nilOrbitDim O = Module.finrank F ↥𝔤 - Module.finrank F ↥(lieCentralizer 𝔤 (X₀ : A)) := by
  unfold nilOrbitDim
  rw [finrank_lieCentralizer_eq_of_mem_nilOrbitSet hG (out_mem_nilOrbitSet' O) hX₀]

theorem nilOrbitDim_nilOrbitCongr {G' : Subgroup Aˣ} {𝔤' : LieSubalgebra F A} (hG : G = G')
    (h𝔤 : 𝔤 = 𝔤') (O : NilOrbit G 𝔤) : nilOrbitDim (nilOrbitCongr hG h𝔤 O) = nilOrbitDim O := by
  subst hG h𝔤; rfl

/-- `𝔤_{cD} = 𝔤_D` for `c ≠ 0`. -/
theorem lieCentralizer_smul {c : F} (hc : c ≠ 0) (D : A) :
    lieCentralizer 𝔤 (c • D) = lieCentralizer 𝔤 D := by
  ext Z
  rw [mem_lieCentralizer, mem_lieCentralizer, smul_mul_assoc, mul_smul_comm]
  exact and_congr_right fun _ => ⟨fun h => smul_right_injective A hc h, fun h => by rw [h]⟩

/-- `Z_G(cD) = Z_G(D)` for `c ≠ 0`. -/
theorem lieGrpCentralizer_smul (G : Subgroup Aˣ) {c : F} (hc : c ≠ 0) (D : A) :
    lieGrpCentralizer G (c • D) = lieGrpCentralizer G D := by
  ext u
  change u ∈ G ∧ (u : A) * (c • D) = (c • D) * u ↔ u ∈ G ∧ (u : A) * D = D * u
  rw [smul_mul_assoc, mul_smul_comm]
  exact and_congr_right fun _ => ⟨fun h => smul_right_injective A hc h, fun h => by rw [h]⟩

theorem algebraMap_mul_mem (c : F) : ∀ Y ∈ 𝔤, algebraMap F A c * Y ∈ 𝔤 := fun Y hY => by
  rw [← Algebra.smul_def]; exact 𝔤.smul_mem c hY

/-- `λ⁻¹(λO) = O`. -/
theorem nilScale_inv_nilScale' {c : F} (hc : c ≠ 0) (O : NilOrbit G 𝔤) :
    nilScale (algebraMap F A c⁻¹) (Algebra.commutes c⁻¹) (algebraMap_mul_mem c⁻¹)
      (nilScale (algebraMap F A c) (Algebra.commutes c) (algebraMap_mul_mem c) O) = O := by
  induction O using Quotient.inductionOn with | h Y => ?_
  rw [nilScale_mk, nilScale_mk]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change algebraMap F A c⁻¹ * (algebraMap F A c * Y.1) = Y.1
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

/-- `dim(λO) = dim O`. -/
theorem nilOrbitDim_nilScale (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {c : F}
    (hc : c ≠ 0) (O : NilOrbit G 𝔤) :
    nilOrbitDim (nilScale (algebraMap F A c) (Algebra.commutes c) (algebraMap_mul_mem c) O) =
      nilOrbitDim O := by
  set N := Quotient.out O
  have hmem : (⟨algebraMap F A c * N.1, algebraMap_mul_mem c _ N.2.1⟩ : ↥𝔤) ∈
      nilOrbitSet (nilScale (G := G) (algebraMap F A c) (Algebra.commutes c)
        (algebraMap_mul_mem c) O) := by
    refine ⟨isNilpotent_mul_of_central (Algebra.commutes c) N.2.2, ?_⟩
    conv_rhs => rw [← Quotient.out_eq O]
    rfl
  rw [nilOrbitDim_eq_of_mem hG hmem]
  unfold nilOrbitDim
  change _ - Module.finrank F ↥(lieCentralizer 𝔤 (algebraMap F A c * N.1)) = _
  rw [← Algebra.smul_def, lieCentralizer_smul hc]

theorem absFHalfPow_inv_inv {c : F} (n : ℕ) :
    ((absFHalfPow c⁻¹ n : ℝ))⁻¹ = (absFHalfPow c n : ℝ) := by
  rw [absFHalfPow_coe, absFHalfPow_coe, absF_inv, inv_pow, Real.sqrt_inv, inv_inv]

/-- **Local expansions under `θ ↦ θ_λ`** (BP Astérisque 418, (1.8.5) and Prop 4.5.1 2.(iv),
p. 34 and p. 96, per orbit).  Let `c ≠ 0`, `θ` have the local expansion `e` at `D`, and assume
the hypotheses of `jHat_smul` on `(Z_G(D), 𝔤_D)` (`b` nondegenerate on `𝔤_D`, the regular set of
`𝔤_D` open, orbit measures unique).  Then `θ_c` has a local expansion at `cD` whose coefficient
at `O` is `|c|^{dim O/2} e(cO)`, where `O` is read as an orbit of `𝔤_D` (`𝔤_{cD} = 𝔤_D`):
`θ_c(cD + Y) = θ(D + c⁻¹Y) = Σ e(O₁) ĵ(O₁, c⁻¹Y) = Σ e(O₁) |c|^{dim O₁/2} ĵ(c⁻¹O₁, Y)`. -/
theorem hasGermExpansionLie_lieDilate (ψ : NontrivialAddChar F) {b : LinearMap.BilinForm F A}
    {c : F} (hc : c ≠ 0) {θ : ↥𝔤 → ℂ} {D : A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hnd : (restrictForm (lieCentralizer 𝔤 D) b).Nondegenerate)
    (hopen : IsOpen {Z : ↥(lieCentralizer 𝔤 D) | IsRegularSS (lieCentralizer 𝔤 D) (Z : A)})
    (hu : ∀ O' μ ν, IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' μ →
      IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' ν → μ = ν)
    {e : NilOrbit (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) → ℂ}
    (he : HasGermExpansionLie G 𝔤 b ψ θ D e) :
    HasGermExpansionLie G 𝔤 b ψ (lieDilate c θ) (c • D) (fun O =>
      ((absFHalfPow c (nilOrbitDim O) : ℝ) : ℂ) *
        e (nilScale (algebraMap F A c) (Algebra.commutes c) (algebraMap_mul_mem c)
          (nilOrbitCongr (lieGrpCentralizer_smul G hc D) (lieCentralizer_smul hc D) O))) := by
  classical
  have := IsModuleTopology.toContinuousSMul F A
  set C := nilOrbitCongr (lieGrpCentralizer_smul G hc D) (lieCentralizer_smul (𝔤 := 𝔤) hc D)
  let u : Aˣ := Units.map (algebraMap F A).toMonoidHom (Units.mk0 c hc)
  let S : NilOrbit (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) ≃
      NilOrbit (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) :=
    nilScaleEquiv u (fun a => Algebra.commutes c a) (algebraMap_mul_mem c)
      (algebraMap_mul_mem c⁻¹)
  let Φ := C.trans S
  have hΦ : ∀ O, Φ O = nilScale (algebraMap F A c) (Algebra.commutes c)
      (algebraMap_mul_mem c) (C O) := fun _ => rfl
  have hGD := conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hG D
  obtain ⟨hfin, ω, hω, hexp⟩ := he
  refine ⟨(hfin.preimage Φ.injective.injOn).subset fun O hO => ?_, (fun Y : A => c⁻¹ • Y) ⁻¹' ω,
    ?_, fun Y hYω hY hYr Z hZ => ?_⟩
  · intro h0
    apply hO
    change _ * e (Φ O) = 0
    rw [h0, mul_zero]
  · refine (continuous_const_smul c⁻¹).continuousAt.preimage_mem_nhds ?_
    simpa using hω
  -- move to `D`
  rw [lieCentralizer_smul hc] at hY hYr
  have hY' : c⁻¹ • Y ∈ lieCentralizer 𝔤 D := (lieCentralizer 𝔤 D).smul_mem c⁻¹ hY
  have hYr' : IsRegularSS (lieCentralizer 𝔤 D) (c⁻¹ • Y) :=
    (isRegularSS_smul_iff (inv_ne_zero hc) Y).mpr hYr
  have hZ' : ((c⁻¹ • Z : ↥𝔤) : A) = D + c⁻¹ • Y := by
    rw [SetLike.val_smul, hZ, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [lieDilate_apply, hexp _ hYω hY' hYr' _ hZ', ← finsum_comp_equiv Φ]
  refine finsum_congr fun O => ?_
  rw [jHat_smul_of_mem ψ (inv_ne_zero hc) hGD hnd hopen hu (Φ O) (out_mem_nilOrbitSet' (Φ O)) Y
    hY hYr]
  change e (Φ O) * (((((absFHalfPow c⁻¹ (nilOrbitDim (Φ O)) : ℝ))⁻¹ : ℝ) : ℂ) *
      jHat _ _ b ψ (nilScale (algebraMap F A c⁻¹) (Algebra.commutes c⁻¹) (algebraMap_mul_mem c⁻¹)
        (Φ O)) Y) = _
  rw [hΦ, nilScale_inv_nilScale' hc, nilOrbitDim_nilScale hGD hc, absFHalfPow_inv_inv,
    nilOrbitDim_nilOrbitCongr, jHat_nilOrbitCongr]
  ring

/-- A local expansion of `θ` at `X` gives one of `a θ` with coefficients `a e`. -/
theorem hasGermExpansionLie_const_mul {ψ : NontrivialAddChar F} {b : LinearMap.BilinForm F A}
    {θ : ↥𝔤 → ℂ} {X : A} {e : NilOrbit (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) → ℂ}
    (he : HasGermExpansionLie G 𝔤 b ψ θ X e) (a : ℂ) :
    HasGermExpansionLie G 𝔤 b ψ (fun Z => a * θ Z) X (fun O => a * e O) := by
  obtain ⟨hfin, ω, hω, hexp⟩ := he
  refine ⟨hfin.subset fun O hO h0 => hO (by simp [h0]), ω, hω,
    fun Y hYω hY hYr Z hZ => ?_⟩
  change a * θ Z = ∑ᶠ O, a * e O * _
  rw [hexp Y hYω hY hYr Z hZ, mul_finsum]
  exact finsum_congr fun O => by ring

/-- `λO` is regular iff `O` is. -/
theorem nilScale_algebraMap_mem_nilReg_iff
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {c : F} (hc : c ≠ 0)
    (O : NilOrbit G 𝔤) :
    nilScale (algebraMap F A c) (Algebra.commutes c) (algebraMap_mul_mem c) O ∈ NilReg G 𝔤 ↔
      O ∈ NilReg G 𝔤 :=
  nilScale_mem_nilReg_iff (Units.map (algebraMap F A).toMonoidHom (Units.mk0 c hc))
    (fun a => Algebra.commutes c a) (algebraMap_mul_mem c) hG O

/-- **`M_λ` preserves quasi-characters on `𝔤(F)`** (BP Astérisque 418, §4.6, p. 97, where `M_λ`
is an operator on `QC(𝔤(F))`), for every `λ ∈ F^×`, under the hypotheses of `jHat_smul` on
`(Z_G(D), 𝔤_D)` at every semisimple `D ∈ 𝔤`: invariance, since `λ⁻¹` commutes with conjugation
and preserves regularity; expansions, by `hasGermExpansionLie_lieDilate` at `λ⁻¹X`. -/
theorem IsLieQuasiCharacter.lieScale {ψ : NontrivialAddChar F} {b : LinearMap.BilinForm F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hnd : ∀ D ∈ 𝔤, IsSS F D → (restrictForm (lieCentralizer 𝔤 D) b).Nondegenerate)
    (hopen : ∀ D ∈ 𝔤, IsSS F D →
      IsOpen {Z : ↥(lieCentralizer 𝔤 D) | IsRegularSS (lieCentralizer 𝔤 D) (Z : A)})
    (hu : ∀ D ∈ 𝔤, IsSS F D → ∀ O' μ ν,
      IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' μ →
      IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' ν → μ = ν)
    {θ : ↥𝔤 → ℂ} (hθ : IsLieQuasiCharacter G 𝔤 b ψ θ) {c : F} (hc : c ≠ 0) :
    IsLieQuasiCharacter G 𝔤 b ψ (GSpinGGP.lieScale c θ) := by
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hX => ?_⟩
  · simp only [lieScale_apply]
    congr 1
    refine hθ.1 g hg (c⁻¹ • Y) (c⁻¹ • Z) ⟨𝔤.smul_mem c⁻¹ hY.1,
      (isRegularSS_smul_iff (inv_ne_zero hc) _).mpr hY.2⟩ ?_
    rw [SetLike.val_smul, SetLike.val_smul, hZ, mul_smul_comm, smul_mul_assoc]
  · set D : ↥𝔤 := c⁻¹ • X
    have hD : IsSS F (D : A) := isSS_smul c⁻¹ hX
    obtain ⟨e, he⟩ := hθ.2 D hD
    have h := hasGermExpansionLie_lieDilate ψ hc hG (hnd D D.2 hD) (hopen D D.2 hD)
      (hu D D.2 hD) he
    have hcD : c • (D : A) = X := by
      rw [SetLike.val_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have key : ∀ X' : A, c • (D : A) = X' →
        ∃ e', HasGermExpansionLie G 𝔤 b ψ (lieDilate c θ) X' e' := by
      rintro _ rfl; exact ⟨_, h⟩
    obtain ⟨e', he'⟩ := key _ hcD
    exact ⟨_, hasGermExpansionLie_const_mul he' _⟩

end General

/-! ## 2. The Lie algebra `𝔤⁰` of a GGP datum -/

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- For semisimple `D ∈ 𝔤`, some semisimple `g ∈ G(F)` (`g = e^{tD}`, `t ≠ 0` small) has the same
commutant in the ambient algebra as `D` (the proof of `exists_lieCentralizer_eq`). -/
theorem exists_commute_iff {D : d.ambient} (hD : D ∈ d.lie) (hss : IsSS F D) :
    ∃ g : ↥d.G, IsSS F ((g : d.ambientˣ) : d.ambient) ∧
      ∀ W : d.ambient, Commute W ((g : d.ambientˣ) : d.ambient) ↔ Commute W D := by
  have := IsModuleTopology.toContinuousSMul F d.ambient
  obtain ⟨U₁, hU₁, hcomm⟩ := exists_nhds_commute_of_commute_expA F (A := d.ambient)
  obtain ⟨U₂, hU₂, hssU⟩ := exists_nhds_isSS_expA F (A := d.ambient)
  obtain ⟨U₃, hU₃, hexp⟩ := (eventually_expA_mem_G d).exists_mem
  have ht : Tendsto (fun t : F => t • D) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : F => t • D) := continuous_id.smul continuous_const
    have h := hc.tendsto 0
    simp only [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[≠] (0 : F), t • D ∈ U₁ ∩ U₂ ∩ U₃ :=
    ht (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃)
  obtain ⟨t, htU, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0' : t ≠ 0 := ht0
  obtain ⟨⟨htU₁, htU₂⟩, htU₃⟩ := htU
  obtain ⟨g, hg⟩ := hexp _ htU₃ (d.lie.smul_mem t hD)
  refine ⟨g, by rw [hg]; exact hssU _ htU₂ (isSS_smul t hss), fun W => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : Commute W (expA F (t • D)) := by rw [← hg]; exact h
    have h2 : W * (t • D) = (t • D) * W := (hcomm _ htU₁ W h1).eq
    rw [mul_smul_comm, smul_mul_assoc] at h2
    exact smul_right_injective _ ht0' h2
  · have h2 := commute_expA_of_commute (F := F) (h.smul_right t)
    rw [← hg] at h2
    exact h2

/-- **Uniqueness of orbit measures on `(Z_G(D), 𝔤⁰_D)`** for semisimple `D ∈ 𝔤⁰`: push forward to
`𝔤_D = 𝔷 ⊕ 𝔤⁰_D` (`isOrbitMeasure_map_of_central`), where orbit measures are unique
(`isOrbitMeasure_unique` at `g ∈ G(F)` with the same commutant, `exists_commute_iff`), and the
push-forward along the inclusion is injective. -/
theorem isOrbitMeasure_unique_lieZero {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D))
    (μ ν : Measure ↥(lieCentralizer d.lieZero D))
    (hμ : IsOrbitMeasure (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O μ)
    (hν : IsOrbitMeasure (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O ν) :
    μ = ν := by
  obtain ⟨g, hgss, hgD⟩ := d.exists_commute_iff (d.lieZero_le_lie hD) hss
  have hG : grpCentralizer d.G (g : d.ambientˣ) = lieGrpCentralizer d.G D :=
    grpCentralizer_eq_lieGrpCentralizer hgD
  have h𝔥 : lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) = lieCentralizer d.lie D :=
    lieCentralizer_eq_of_commute_iff hgD
  have hu : ∀ O' (μ' ν' : Measure ↥(lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient))),
      IsOrbitMeasure (grpCentralizer d.G (g : d.ambientˣ))
        (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) d.bilin ψ O' μ' →
      IsOrbitMeasure (grpCentralizer d.G (g : d.ambientˣ))
        (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) d.bilin ψ O' ν' → μ' = ν' :=
    fun O' μ' ν' => isOrbitMeasure_unique d ψ g hgss O' μ' ν'
  rw [hG, h𝔥] at hu
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup D
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero D
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a : d.ambient, Commute Z a :=
    fun Z hZ a => d.commute_of_mem_lieCenter hZ a
  have horth : ∀ Z ∈ d.lieCenter, ∀ Y ∈ lieCentralizer d.lieZero D, d.bilin Z Y = 0 :=
    fun Z hZ Y hY => by
      rw [GGPData.bilin_apply, d.commute_of_mem_lieCenter hZ Y, ← GGPData.bilin_apply]
      exact d.bilin_lieCentralizer_lieZero_lieCenter hY hZ
  have hG0 : ∀ g ∈ d.G, ∀ Y ∈ d.lieZero, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lieZero :=
    fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY
  have hG𝔪 := conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hG0 D
  have hle : lieCentralizer d.lieZero D ≤ lieCentralizer d.lie D := fun W hW => by
    have : W ∈ (lieCentralizer d.lie D).toSubmodule := by
      rw [hsum]; exact Submodule.mem_sup_right hW
    exact this
  have hnil : ∀ N ∈ lieCentralizer d.lie D, IsNilpotent N → N ∈ lieCentralizer d.lieZero D :=
    fun N hN hn => by
      obtain ⟨hNl, hND⟩ := mem_lieCentralizer.mp hN
      exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hND⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := lieGrpCentralizer d.G D) hle hnil
  have hμ' := isOrbitMeasure_map_of_central ψ hsum hdisj hcen horth hG𝔪 hle (hE O) hμ
  have hν' := isOrbitMeasure_map_of_central ψ hsum hdisj hcen horth hG𝔪 hle (hE O) hν
  have heq := hu _ _ _ hμ' hν'
  have hemb := measurableEmbedding_inclusion (F := F) hle
  rw [← hemb.comap_map μ, ← hemb.comap_map ν, heq]

/-- **`t² O = O`** for a nilpotent orbit `O` of `(Z_G(D), 𝔤⁰_D)`, `D ∈ 𝔤` semisimple
(`kottwitz_nilpotent_sq_smul` at `g ∈ G(F)` with the same commutant as `D`; BP Astérisque 418,
§1.8, p. 34: "`λO = O` for all `λ ∈ F^{×2}`"). -/
theorem nilScale_sq_eq_lieZero {D : d.ambient} (hD : D ∈ d.lie) (hss : IsSS F D) {t : F}
    (ht : t ≠ 0) (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)) :
    nilScale (algebraMap F d.ambient (t ^ 2)) (Algebra.commutes (t ^ 2))
      (algebraMap_mul_mem (t ^ 2)) O = O := by
  obtain ⟨g, hgss, hgD⟩ := d.exists_commute_iff hD hss
  induction O using Quotient.inductionOn with | h N => ?_
  rw [nilScale_mk]
  have hN : N.1 ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) := by
    obtain ⟨hN0, hND⟩ := mem_lieCentralizer.mp N.2.1
    refine mem_lieCentralizer.mpr ⟨d.lieZero_le_lie hN0, ?_⟩
    exact ((hgD N.1).mpr (Commute.symm hND : Commute N.1 D)).symm.eq
  obtain ⟨h, hhg, hhN⟩ := kottwitz_nilpotent_sq_smul d g hgss hN N.2.2 ht
  have hhD : ((h⁻¹ : ↥d.G) : d.ambientˣ) ∈ lieGrpCentralizer d.G D := by
    refine ⟨(h⁻¹).2, ?_⟩
    have e : g * h⁻¹ = h⁻¹ * g := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hhg, inv_mul_cancel_left]
    have hc : Commute (((h⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)
        ((g : d.ambientˣ) : d.ambient) := by
      have := congrArg (fun x : ↥d.G => ((x : d.ambientˣ) : d.ambient)) e
      simp only [Subgroup.coe_mul, Units.val_mul] at this
      exact this.symm
    exact ((hgD _).mp hc).eq
  refine Quotient.sound ⟨((h⁻¹ : ↥d.G) : d.ambientˣ), hhD, ?_⟩
  change ((h⁻¹ : ↥d.G) : d.ambientˣ).val * (algebraMap F d.ambient (t ^ 2) * N.1) *
    ((((h⁻¹ : ↥d.G) : d.ambientˣ))⁻¹ : d.ambientˣ).val = N.1
  rw [← Algebra.smul_def, ← hhN]
  simp [mul_assoc]

/-- **`θ` has support compact modulo conjugation** on `𝔤⁰(F)`: the regular `X` with `θ(X) ≠ 0`
are `G(F)`-conjugates of elements of a fixed compact set (Thesis §4.1, `QC_c(ω)`; BP Astérisque
418, §4.1, `QC_c(𝔤(F))`). -/
def HasCompactSupportModConjLie (θ : ↥d.lieZero → ℂ) : Prop :=
  ∃ C : Set ↥d.lieZero, IsCompact C ∧ ∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
    θ X ≠ 0 → ∃ g : ↥d.G, ∃ Y ∈ C, X = d.adLie0 g Y

/-- **`M_λ` preserves compact support modulo conjugation** (BP Astérisque 418, §4.6, p. 97,
`M_λ` on `QC_c(𝔤(F))`): the compact set `C` becomes `λC`. -/
theorem HasCompactSupportModConjLie.lieScale {θ : ↥d.lieZero → ℂ}
    (hθ : d.HasCompactSupportModConjLie θ) {c : F} (hc : c ≠ 0) :
    d.HasCompactSupportModConjLie (GSpinGGP.lieScale c θ) := by
  have := IsModuleTopology.toContinuousSMul F d.ambient
  obtain ⟨C, hC, hsupp⟩ := hθ
  have hcont : Continuous fun Y : ↥d.lieZero => c • Y :=
    Continuous.subtype_mk ((continuous_const_smul c).comp continuous_subtypeVal) _
  refine ⟨(fun Y => c • Y) '' C, hC.image hcont, fun X hX hX0 => ?_⟩
  have h0 : θ (c⁻¹ • X) ≠ 0 := fun h => hX0 (by simp [h])
  obtain ⟨g, Y, hY, hXY⟩ := hsupp (c⁻¹ • X) ((isRegularSS_smul_iff (inv_ne_zero hc) _).mpr hX) h0
  refine ⟨g, c • Y, ⟨Y, hY, rfl⟩, Subtype.ext ?_⟩
  have := congrArg (fun Z : ↥d.lieZero => c • (Z : d.ambient)) hXY
  simp only [SetLike.val_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, coe_adLie0] at this
  rw [this, coe_adLie0, SetLike.val_smul, mul_smul_comm, smul_mul_assoc]

/-- **`M_λ` preserves quasi-characters on `𝔤⁰(F)`**, `λ ∈ F^×` (`IsLieQuasiCharacter.lieScale`
with the hypotheses of `jHat_smul` on `(Z_G(D), 𝔤⁰_D)`). -/
theorem isLieQuasiCharacter_lieScale {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) {c : F} (hc : c ≠ 0) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ (GSpinGGP.lieScale c θ) :=
  hθ.lieScale (fun g hg _ hY => d.conj_mem_lie0 ⟨g, hg⟩ hY)
    (fun _ hD hss => d.restrictForm_lieCentralizer_lieZero_nondegenerate hD hss)
    (fun _ hD hss => d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero hD hss)
    (fun _ hD hss => d.isOrbitMeasure_unique_lieZero ψ hD hss) hc

/-- The germ `c_{θ,O}(D)` at a regular orbit is the coefficient of any local expansion
(`germLie0_unique`). -/
theorem germLie0_eq_of_hasGermExpansionLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {θ : ↥d.lieZero → ℂ} {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    {e : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) → ℂ}
    (he : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D e)
    {O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)}
    (hO : O ∈ NilReg _ _) : d.germLie0 ψ θ D O = e O := by
  classical
  have hex : ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D c := ⟨e, he⟩
  simp only [germLie0, germLie, hO, hex, ↓reduceIte, ↓reduceDIte]
  exact d.germLie0_unique ψ hW hV θ hD hss _ _ hex.choose_spec he O hO

theorem germLie0_of_not_mem_nilReg {θ : ↥d.lieZero → ℂ} {D : d.ambient}
    {O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)}
    (hO : O ∉ NilReg _ _) : d.germLie0 ψ θ D O = 0 := by
  simp [germLie0, germLie, hO]

/-- **Per-orbit homogeneity of the germs under `θ ↦ θ_λ`**, `λ ∈ F^×` (BP Astérisque 418,
Prop 4.5.1 2.(iv), p. 96, per orbit, with (1.8.5), p. 34): for `D ∈ 𝔤⁰` semisimple at which `θ`
has a local expansion, and `O` a nilpotent orbit of `𝔤⁰_{λD} = 𝔤⁰_D`,
`c_{θ_λ, O}(λD) = |λ|^{dim O/2} c_{θ, λO}(D)`.  For `λ` not a square, `λO` may differ from `O`. -/
theorem germLie0_lieDilate (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) {c : F} (hc : c ≠ 0)
    {θ : ↥d.lieZero → ℂ} {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (hex : ∃ e, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D e)
    (O : NilOrbit (lieGrpCentralizer d.G (c • D)) (lieCentralizer d.lieZero (c • D))) :
    d.germLie0 ψ (lieDilate c θ) (c • D) O = ((absFHalfPow c (nilOrbitDim O) : ℝ) : ℂ) *
      d.germLie0 ψ θ D (nilScale (algebraMap F d.ambient c) (Algebra.commutes c)
        (algebraMap_mul_mem c)
        (nilOrbitCongr (lieGrpCentralizer_smul d.G hc D) (lieCentralizer_smul hc D) O)) := by
  obtain ⟨e, he⟩ := hex
  have hG0 : ∀ g ∈ d.G, ∀ Y ∈ d.lieZero, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lieZero :=
    fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY
  have hGD := conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hG0 D
  have he' := hasGermExpansionLie_lieDilate ψ hc hG0
    (d.restrictForm_lieCentralizer_lieZero_nondegenerate hD hss)
    (d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero hD hss)
    (d.isOrbitMeasure_unique_lieZero ψ hD hss) he
  have hcD : c • D ∈ d.lieZero := d.lieZero.smul_mem c hD
  by_cases hO : O ∈ NilReg _ _
  · have hO' : nilScale (algebraMap F d.ambient c) (Algebra.commutes c) (algebraMap_mul_mem c)
        (nilOrbitCongr (lieGrpCentralizer_smul d.G hc D) (lieCentralizer_smul hc D) O) ∈
        NilReg _ _ := by
      rw [nilScale_algebraMap_mem_nilReg_iff hGD hc, nilOrbitCongr_mem_nilReg_iff]
      exact hO
    rw [d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hcD (isSS_smul c hss) he' hO,
      d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hD hss he hO']
  · have hO' : nilScale (algebraMap F d.ambient c) (Algebra.commutes c) (algebraMap_mul_mem c)
        (nilOrbitCongr (lieGrpCentralizer_smul d.G hc D) (lieCentralizer_smul hc D) O) ∉
        NilReg _ _ := by
      rw [nilScale_algebraMap_mem_nilReg_iff hGD hc, nilOrbitCongr_mem_nilReg_iff]
      exact hO
    rw [d.germLie0_of_not_mem_nilReg ψ hO, d.germLie0_of_not_mem_nilReg ψ hO', mul_zero]

/-- **Per-orbit homogeneity of the germs for `λ = t²`** (BP Astérisque 418, Prop 4.5.1 2.(iv),
p. 96, per orbit; for `λ ∈ F^{×2}`, `λO = O`, BP §1.8, p. 34):
`c_{θ_{t²}, O}(t² D) = |t|^{dim O} c_{θ, O}(D)`, the orbit `O` of `𝔤⁰_{t²D} = 𝔤⁰_D` being read
on both sides. -/
theorem germLie0_lieDilate_sq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) {t : F}
    (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ} {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (hex : ∃ e, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D e)
    (O : NilOrbit (lieGrpCentralizer d.G ((t ^ 2) • D))
      (lieCentralizer d.lieZero ((t ^ 2) • D))) :
    d.germLie0 ψ (lieDilate (t ^ 2) θ) ((t ^ 2) • D) O = ((absF t ^ nilOrbitDim O : ℝ) : ℂ) *
      d.germLie0 ψ θ D (nilOrbitCongr (lieGrpCentralizer_smul d.G (pow_ne_zero 2 ht) D)
        (lieCentralizer_smul (pow_ne_zero 2 ht) D) O) := by
  rw [d.germLie0_lieDilate ψ hW hV (pow_ne_zero 2 ht) hD hss hex,
    d.nilScale_sq_eq_lieZero (d.lieZero_le_lie hD) hss ht, absFHalfPow_pow_two]

/-- **Per-orbit homogeneity of the germs of `M_{t²}θ`**: `c_{M_{t²}θ, O}(t² D) =
|t|^{dim O − δ(G)} c_{θ, O}(D)` (BP Astérisque 418, Prop 4.5.1 2.(iv), p. 96, per orbit). -/
theorem germLie0_lieScale_sq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) {t : F}
    (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ} {D : d.ambient} (hD : D ∈ d.lieZero) (hss : IsSS F D)
    (hex : ∃ e, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ D e)
    (O : NilOrbit (lieGrpCentralizer d.G ((t ^ 2) • D))
      (lieCentralizer d.lieZero ((t ^ 2) • D))) :
    d.germLie0 ψ (GSpinGGP.lieScale (t ^ 2) θ) ((t ^ 2) • D) O =
      ((absF (t ^ 2) ^ (-(lieDelta d.lieZero : ℝ) / 2) : ℝ) : ℂ) *
        (((absF t ^ nilOrbitDim O : ℝ) : ℂ) *
          d.germLie0 ψ θ D (nilOrbitCongr (lieGrpCentralizer_smul d.G (pow_ne_zero 2 ht) D)
            (lieCentralizer_smul (pow_ne_zero 2 ht) D) O)) := by
  obtain ⟨e, he⟩ := hex
  have hG0 : ∀ g ∈ d.G, ∀ Y ∈ d.lieZero, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lieZero :=
    fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY
  have hc : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have he' := hasGermExpansionLie_lieDilate ψ hc hG0
    (d.restrictForm_lieCentralizer_lieZero_nondegenerate hD hss)
    (d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero hD hss)
    (d.isOrbitMeasure_unique_lieZero ψ hD hss) he
  have hscale := hasGermExpansionLie_const_mul he'
    ((absF (t ^ 2) ^ (-(lieDelta d.lieZero : ℝ) / 2) : ℝ) : ℂ)
  have hcD : (t ^ 2) • D ∈ d.lieZero := d.lieZero.smul_mem _ hD
  rw [← d.germLie0_lieDilate_sq ψ hW hV ht hD hss ⟨e, he⟩]
  by_cases hO : O ∈ NilReg _ _
  · rw [d.germLie0_eq_of_hasGermExpansionLie ψ hW hV (θ := GSpinGGP.lieScale (t ^ 2) θ) hcD
        (isSS_smul _ hss) hscale hO,
      d.germLie0_eq_of_hasGermExpansionLie ψ hW hV hcD (isSS_smul _ hss) he' hO]
  · rw [d.germLie0_of_not_mem_nilReg ψ hO, d.germLie0_of_not_mem_nilReg ψ hO, mul_zero]

end GGPData

end GSpinGGP
