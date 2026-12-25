/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.XiIntegral
import GSpinGGP.HarmonicAnalysis.TemperedCoefficient

/-!
# The explicit tempered intertwining `𝓛_π`

For a GGP datum over a `p`-adic field and a tempered representation `π` of `G(F)` with central
character `χ` on `A_G(F)`, this file defines the sesquilinear form
`𝓛_π(e, e') = ∫^*_{H(F)/A_{G,H}(F)} (e, π(h)e') ξ(h) dh` on `π^∞` and proves its formal properties
(Thesis §9.2; Beuzart-Plessis, Astérisque 418, §7.2, pp. 162–163). The integral is the
`ξ`-integral of `TraceFormula/XiIntegral.lean`.

## Definitions

* `GGPData.matCoeff`: the matrix coefficient `g ↦ (e, π(g)e')`.
* `GGPData.IsTemperedChi`: `π` is weakly contained in the regular representation and has central
  character `χ` on `A_G(F)`; irreducibility is not required.
* `GGPData.Lpi`: the form `𝓛_π`.
* `GGPData.LpiForm`: the conjugate-linear map `e' ↦ 𝓛_π(·, e')` from `π^∞` to `Hom_H(π^∞, ξ)`.

## Results

* `GGPData.matCoeff_mem_weakSchwartzChi`: coefficients of smooth vectors lie in
  `𝒞^w(A_G(F)\G(F), χ⁻¹)`, so that `𝓛_π` is well defined.
* `GGPData.exists_norm_Lpi_le`: continuity, uniformly in `π`.
* `GGPData.Lpi_rho_rho`, `GGPData.Lpi_conj_symm`: equivariance and hermitian symmetry.
* `GGPData.mult_ne_zero_of_Lpi_ne_zero`: `𝓛_π ≠ 0 ⇒ m(π) ≠ 0`.
* `GGPData.Lpi_mul_Lpi`: if `m(π) ≤ 1`, then `𝓛_π` has rank at most `1`.
* `GGPData.Lpi_map`, `GGPData.Lpi_eq_zero_of_inner_eq_zero`: subrepresentations and orthogonal
  sums.
* `GGPData.xiIntegral_trace_eq_sum_Lpi`: the form on operators, `T ↦ ∫^* Tr(π(h⁻¹)T) ξ(h) dh`.

The converse `m(π) ≠ 0 ⇒ 𝓛_π ≠ 0` (Thesis Thm 9.2.1) is not proved here.

## Conventions

The scalar product of the sources is linear in the first variable, Mathlib's in the second: `(x, y)`
is `⟪y, x⟫_ℂ`. So `𝓛_π(e, e')` is linear in `e` and conjugate-linear in `e'`, as in the sources.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace GSpinGGP

/-- Two smooth vectors are fixed by a common compact open subgroup. -/
private theorem exists_mem_fixedSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {π : UnitaryRep G} {e e' : π.H} (he : e ∈ smoothVectors π)
    (he' : e' ∈ smoothVectors π) : ∃ K' : Subgroup G, IsOpen (K' : Set G) ∧
      e ∈ fixedSpace π K' ∧ e' ∈ fixedSpace π K' := by
  obtain ⟨U, hU, h⟩ := (mem_smoothVectors_iff π).1 he
  obtain ⟨U', hU', h'⟩ := (mem_smoothVectors_iff π).1 he'
  exact ⟨U ⊓ U', hU.inter hU', fun k hk => h k hk.1, fun k hk => h' k hk.2⟩

/-- Two forms in a space `Hom_S(π^∞, ξ)` of dimension at most `1` are proportional. -/
private theorem apply_mul_apply_of_multiplicity_le_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {π : UnitaryRep G} {S : Subgroup G} {ξ : ↥S → ℂ}
    (hm : multiplicity π S ξ ≤ 1) {ℓ ℓ' : Module.Dual ℂ ↥(smoothVectors π)}
    (hℓ : ℓ ∈ equivariantForms π S ξ) (hℓ' : ℓ' ∈ equivariantForms π S ξ)
    (v w : ↥(smoothVectors π)) : ℓ v * ℓ' w = ℓ' v * ℓ w := by
  have : Module.Free ℂ ↥(equivariantForms π S ξ) := Module.Free.of_divisionRing ℂ _
  rw [multiplicity, ← Nat.cast_one, Cardinal.toENat_le_natCast, Nat.cast_one,
    rank_le_one_iff] at hm
  obtain ⟨ℓ₀, h⟩ := hm
  obtain ⟨r, hr⟩ := h ⟨ℓ, hℓ⟩
  obtain ⟨s, hs⟩ := h ⟨ℓ', hℓ'⟩
  have hr' : ℓ = r • (ℓ₀ : Module.Dual ℂ ↥(smoothVectors π)) := (congrArg Subtype.val hr).symm
  have hs' : ℓ' = s • (ℓ₀ : Module.Dual ℂ ↥(smoothVectors π)) := (congrArg Subtype.val hs).symm
  simp only [hr', hs', LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The trace of `T`, followed by the compression of `A` to `W`, in an orthonormal basis. -/
private theorem trace_compression_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Submodule ℂ E} [FiniteDimensional ℂ W] (A : E →L[ℂ] E) (T : ↥W →ₗ[ℂ] ↥W) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ ↥W) :
    LinearMap.trace ℂ ↥W ((W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL).toLinearMap ∘ₗ T) =
      ∑ i, ⟪(b i : E), A (T (b i))⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) {χ : CentralCharOn d} (IW : d.IwasawaDatum) (ψ : NontrivialAddChar F)

/-! ## 1. Matrix coefficients -/

/-- The matrix coefficient `g ↦ (e, π(g)e')`, for the scalar product linear in the first variable
(Thesis §9.2; BP §7.2, p. 162). It is `g ↦ Tr(π(g⁻¹) T_{e,e'})` with `T_{e,e'}(x) = (x, e')e`. -/
def matCoeff (π : UnitaryRep ↥d.G) (e e' : π.H) (g : ↥d.G) : ℂ := ⟪π.ρ g e', e⟫_ℂ

variable {π : UnitaryRep ↥d.G}

/-- `(π(x)e, π(g)π(y)e') = (e, π(x⁻¹gy)e')`. -/
theorem matCoeff_rho_rho (e e' : π.H) (x y g : ↥d.G) :
    d.matCoeff π (π.ρ x e) (π.ρ y e') g = d.matCoeff π e e' (x⁻¹ * g * y) := by
  have h : π.ρ g (π.ρ y e') = π.ρ x (π.ρ (x⁻¹ * g * y) e') := by
    change (π.ρ g * π.ρ y) e' = (π.ρ x * π.ρ (x⁻¹ * g * y)) e'
    rw [← map_mul, ← map_mul]
    congr 2
    group
  rw [matCoeff, matCoeff, h]
  exact π.isUnitary.inner_map_map x _ _

/-- `(e', π(g)e) = conj (e, π(g⁻¹)e')`. -/
theorem matCoeff_swap (e e' : π.H) (g : ↥d.G) :
    d.matCoeff π e' e g = conj (d.matCoeff π e e' g⁻¹) := by
  have h1 : π.ρ g (π.ρ g⁻¹ e') = e' := by
    change (π.ρ g * π.ρ g⁻¹) e' = e'
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [matCoeff, matCoeff, inner_conj_symm]
  conv_lhs => rw [← h1]
  exact π.isUnitary.inner_map_map g _ _

/-- `(e, π(g)e') = (π(g⁻¹)e, e')`. -/
theorem matCoeff_eq_inner_inv (e e' : π.H) (g : ↥d.G) :
    d.matCoeff π e e' g = ⟪e', π.ρ g⁻¹ e⟫_ℂ := by
  rw [matCoeff_swap, matCoeff, inner_conj_symm]

/-- Coefficients of `K'`-fixed vectors are bi-invariant under `K'`. -/
theorem isBiInvariant_matCoeff {K' : Subgroup ↥d.G} {e e' : π.H} (he : e ∈ fixedSpace π K')
    (he' : e' ∈ fixedSpace π K') : d.IsBiInvariant K' (d.matCoeff π e e') := by
  intro k hk k' hk' g
  have h := d.matCoeff_rho_rho e e' k⁻¹ k' g
  rwa [he _ (K'.inv_mem hk), he' k' hk', inv_inv, eq_comm] at h

/-- `π` is weakly contained in the regular representation of `G(F)` and `A_G(F)` acts on it by `χ`.
For `π` irreducible this is `π ∈ Temp(G, χ)` (`IsTempCC.isTemperedChi`). Irreducibility is not
required, since `𝓛_π` is also used for the induced representations `i_Q^G(σ)` (Thesis §9.2). -/
structure IsTemperedChi (χ : CentralCharOn d) (π : UnitaryRep ↥d.G) : Prop where
  weaklyContainedIn : WeaklyContainedIn π (leftRegular ↥d.G)
  hasCentralChar : HasCentralChar π d.AG fun a => (χ.toHom a : ℂ)

variable {d} in
/-- The elements of `Temp(G, χ)` satisfy `IsTemperedChi`. -/
theorem _root_.GSpinGGP.IsTempCC.isTemperedChi (hπ : IsTempCC d χ π) :
    d.IsTemperedChi χ π := ⟨hπ.1.2, hπ.2⟩

variable {d} in
/-- `IsTemperedChi` passes to subrepresentations (and to equivalent representations). -/
theorem IsTemperedChi.of_isometry {π' : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π)
    (T : π'.H →ₗᵢ[ℂ] π.H) (hT : ∀ g v, T (π'.ρ g v) = π.ρ g (T v)) : d.IsTemperedChi χ π' where
  weaklyContainedIn := hπ.weaklyContainedIn.of_isometry T hT
  hasCentralChar a := ContinuousLinearMap.ext fun v => T.injective <| by
    rw [hT, hπ.hasCentralChar a]
    exact (map_smul T _ v).symm

/-- **Coefficients of tempered representations have weak growth** (Thesis (3.1.2.3); BP (2.2.3),
p. 43): `|(e, π(g)e')| ≤ C ‖e‖ ‖e'‖ Ξ^G(g)` for `e, e' ∈ π^{K'}`, with `C` independent of `π`. -/
theorem exists_weakSeminorm_matCoeff_le {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : UnitaryRep ↥d.G, WeaklyContainedIn π (leftRegular ↥d.G) →
      ∀ e ∈ fixedSpace π K', ∀ e' ∈ fixedSpace π K', d.HasWeakGrowth IW 0 (d.matCoeff π e e') ∧
        d.weakSeminorm IW 0 (d.matCoeff π e e') ≤ C * ‖e‖ * ‖e'‖ := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨C, hC, h⟩ := IW.toIwasawaPair.exists_norm_coeff_le hK'o
  refine ⟨C, hC, fun π hπ e he e' he' => ?_⟩
  have h' : ∀ g, ‖d.matCoeff π e e' g‖ ≤ C * ‖e‖ * ‖e'‖ * (IW.xiHC g * d.logNormModAG g ^ 0) :=
    fun g => by
      rw [pow_zero, mul_one, mul_right_comm C]
      exact h π hπ e' he' e he g
  exact ⟨hasWeakGrowth_iff.2 ⟨_, h'⟩, weakSeminorm_le h'⟩

/-- **Coefficients of smooth vectors lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)`** (Thesis §9.2; BP (2.2.4),
p. 43, and §7.2, p. 162). -/
theorem matCoeff_mem_weakSchwartzChi (hπ : d.IsTemperedChi χ π) {e e' : π.H}
    (he : e ∈ smoothVectors π) (he' : e' ∈ smoothVectors π) :
    d.matCoeff π e e' ∈ d.WeakSchwartzChi χ IW := by
  obtain ⟨K', hK', h, h'⟩ := exists_mem_fixedSpace he he'
  obtain ⟨C, -, hC⟩ := d.exists_weakSeminorm_matCoeff_le IW hK'
  refine mem_weakSchwartzChi_of_isOpen hK' (d.isBiInvariant_matCoeff h h') (fun a g => ?_)
    (hC π hπ.weaklyContainedIn e h e' h').1
  have h3 : π.ρ (a * g) e' = (χ.toHom a : ℂ) • π.ρ g e' := by
    rw [map_mul, hπ.hasCentralChar a]
    rfl
  rw [matCoeff, h3, inner_smul_left, ← Circle.coe_inv_eq_conj]
  rfl

/-! ## 2. The form -/

/-- The `ξ`-integral of a finite sum. -/
private theorem xiIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ↥d.G → ℂ}
    (hf : ∀ i, f i ∈ d.WeakSchwartzChi χ IW) :
    (fun g => ∑ i ∈ s, f i g) ∈ d.WeakSchwartzChi χ IW ∧
      d.xiIntegral ψ (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, d.xiIntegral ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Submodule.zero_mem _, d.xiIntegral_zero ψ⟩
  | insert i s hi ih =>
    have h : (fun g => ∑ j ∈ insert i s, f j g) = f i + fun g => ∑ j ∈ s, f j g :=
      funext fun g => Finset.sum_insert hi
    rw [h, Finset.sum_insert hi, xiIntegral_add ψ (hf i) ih.1, ih.2]
    exact ⟨Submodule.add_mem _ (hf i) ih.1, rfl⟩

/-- **The form `𝓛_π`** (Thesis §9.2; BP §7.2, p. 162):
`𝓛_π(e, e') = ∫^*_{H(F)/A_{G,H}(F)} (e, π(h)e') ξ(h) dh`.

* `∫^*` is the `ξ`-integral `𝒫_{H,ξ}` (`xiIntegral`), the continuous extension of
  `f ↦ ∫_{H(F)/A_{G,H}(F)} f(h) ξ(h) dh` to `𝒞^w(A_G(F)\G(F), χ⁻¹)`, for the Haar measure of
  `H(F)/A_{G,H}(F)` and `ξ = ψ ∘ λ`. BP integrates over `H(F)`; for `GSpin` one divides by
  `A_{G,H}(F)`, on which `ξ` and `χ` are trivial.
* `(e, π(h)e')` is `matCoeff π e e'`, linear in `e`.
* The sources first define `𝓛_π(T) = ∫^* Tr(π(h⁻¹)T) ξ(h) dh` for `T ∈ End(π)^∞` and put
  `𝓛_π(e, e') = 𝓛_π(T_{e,e'})`, `T_{e,e'}(x) = (x, e')e`. In the `p`-adic case the `T_{e,e'}` span
  `End(π)^∞`; the form on operators is recovered in `xiIntegral_trace_eq_sum_Lpi`.

The value is meaningful for `e, e' ∈ π^∞` and `IsTemperedChi χ π`
(`matCoeff_mem_weakSchwartzChi`); `χ` does not enter the definition. -/
def Lpi (π : UnitaryRep ↥d.G) (e e' : π.H) : ℂ := d.xiIntegral ψ (d.matCoeff π e e')

/-- `𝓛_π(e, e')` depends only on the coefficient on `H(F)`. -/
private theorem Lpi_congr_H {π' : UnitaryRep ↥d.G} {e e' : π.H} {f f' : π'.H}
    (h : ∀ h : ↥d.H, d.matCoeff π e e' h = d.matCoeff π' f f' h) :
    d.Lpi ψ π e e' = d.Lpi ψ π' f f' := by
  simp only [Lpi, xiIntegral, xiTrunc, h]

/-- **Naturality**: an isometric intertwining map `T : π → π'` satisfies
`𝓛_{π'}(Te, Te') = 𝓛_π(e, e')`. This covers equivalences and direct summands. -/
theorem Lpi_map {π' : UnitaryRep ↥d.G} (T : π.H →ₗᵢ[ℂ] π'.H) (e e' : π.H)
    (hT : ∀ g v, T (π.ρ g v) = π'.ρ g (T v)) :
    d.Lpi ψ π' (T e) (T e') = d.Lpi ψ π e e' :=
  d.Lpi_congr_H ψ fun h => by rw [matCoeff, matCoeff, ← hT, T.inner_map_map]

/-- `𝓛_π(e, e') = 0` if `(e, π(h)e') = 0` for all `h ∈ H(F)`, e.g. for `e`, `e'` in orthogonal
subrepresentations. -/
theorem Lpi_eq_zero_of_inner_eq_zero {e e' : π.H} (h : ∀ h : ↥d.H, ⟪π.ρ h e', e⟫_ℂ = 0) :
    d.Lpi ψ π e e' = 0 := by
  rw [← d.xiIntegral_zero ψ]
  simp only [Lpi, xiIntegral, xiTrunc, matCoeff, h, Pi.zero_apply]

variable (χ) in
/-- **Continuity of `𝓛_π`** (Thesis §9.2; BP §7.2, p. 162): `|𝓛_π(e, e')| ≤ C ‖e‖ ‖e'‖` on `π^{K'}`,
with `C` independent of `π`. In the `p`-adic case `π^∞` has its finest locally convex topology, so
every sesquilinear form is continuous; the content is the uniformity in `π`. -/
theorem exists_norm_Lpi_le {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : UnitaryRep ↥d.G, d.IsTemperedChi χ π →
      ∀ e ∈ fixedSpace π K', ∀ e' ∈ fixedSpace π K', ‖d.Lpi ψ π e e'‖ ≤ C * ‖e‖ * ‖e'‖ := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  obtain ⟨C, hC, h⟩ := d.exists_weakSeminorm_matCoeff_le IW hK'o
  obtain ⟨B, hB, h'⟩ := d.exists_norm_xiIntegral_le χ IW ψ K' hK'o hK'c 0
  refine ⟨B * C, mul_nonneg hB hC, fun π hπ e he e' he' => ?_⟩
  obtain ⟨hg, hle⟩ := h π hπ.weaklyContainedIn e he e' he'
  refine (h' _ (d.matCoeff_mem_weakSchwartzChi IW hπ (fixedSpace_le_smoothVectors π hK'o he)
    (fixedSpace_le_smoothVectors π hK'o he')) (d.isBiInvariant_matCoeff he he') hg).trans ?_
  rw [mul_assoc B, mul_assoc B]
  exact mul_le_mul_of_nonneg_left hle hB

section Temp

variable (hπ : d.IsTemperedChi χ π)
include hπ

/-- **Equivariance** (Thesis §9.2; BP §7.2, p. 162):
`𝓛_π(π(h)e, π(h')e') = ξ(h) conj(ξ(h')) 𝓛_π(e, e')`. As `π(h) T_{e,e'} π(h') =
T_{π(h)e, π(h'⁻¹)e'}`, this is `𝓛_π(π(h) T π(h')) = ξ(h) ξ(h') 𝓛_π(T)`. -/
theorem Lpi_rho_rho {e e' : π.H} (he : e ∈ smoothVectors π) (he' : e' ∈ smoothVectors π)
    (h h' : ↥d.H) : d.Lpi ψ π (π.ρ h e) (π.ρ h' e') =
      d.xi ψ.toAddChar h * conj (d.xi ψ.toAddChar h') * d.Lpi ψ π e e' := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  have key := xiIntegral_translate ψ (d.matCoeff_mem_weakSchwartzChi IW hπ he he') h h'
  rw [Lpi, funext fun g => d.matCoeff_rho_rho e e' (h : ↥d.G) h' g, key, xi, xi,
    ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rfl

/-- **Hermitian symmetry**: `𝓛_π(e', e) = conj 𝓛_π(e, e')`, by `h ↦ h⁻¹`. -/
theorem Lpi_conj_symm {e e' : π.H} (he : e ∈ smoothVectors π) (he' : e' ∈ smoothVectors π) :
    d.Lpi ψ π e' e = conj (d.Lpi ψ π e e') := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  rw [Lpi, funext fun g => d.matCoeff_swap e e' g]
  exact xiIntegral_conj_inv ψ (d.matCoeff_mem_weakSchwartzChi IW hπ he he')

/-- `𝓛_π(e₁ + e₂, e') = 𝓛_π(e₁, e') + 𝓛_π(e₂, e')`. -/
theorem Lpi_add_left {e₁ e₂ e' : π.H} (h₁ : e₁ ∈ smoothVectors π) (h₂ : e₂ ∈ smoothVectors π)
    (he' : e' ∈ smoothVectors π) :
    d.Lpi ψ π (e₁ + e₂) e' = d.Lpi ψ π e₁ e' + d.Lpi ψ π e₂ e' := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  have h : d.matCoeff π (e₁ + e₂) e' = d.matCoeff π e₁ e' + d.matCoeff π e₂ e' :=
    funext fun _ => inner_add_right _ _ _
  rw [Lpi, h, xiIntegral_add ψ (d.matCoeff_mem_weakSchwartzChi IW hπ h₁ he')
    (d.matCoeff_mem_weakSchwartzChi IW hπ h₂ he')]
  rfl

/-- `𝓛_π(c e, e') = c 𝓛_π(e, e')`. -/
theorem Lpi_smul_left (c : ℂ) {e e' : π.H} (he : e ∈ smoothVectors π)
    (he' : e' ∈ smoothVectors π) : d.Lpi ψ π (c • e) e' = c * d.Lpi ψ π e e' := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  have h : d.matCoeff π (c • e) e' = c • d.matCoeff π e e' :=
    funext fun _ => inner_smul_right _ _ _
  rw [Lpi, h, xiIntegral_smul ψ c (d.matCoeff_mem_weakSchwartzChi IW hπ he he')]
  rfl

/-- `𝓛_π(e, e₁ + e₂) = 𝓛_π(e, e₁) + 𝓛_π(e, e₂)`. -/
theorem Lpi_add_right {e e₁ e₂ : π.H} (he : e ∈ smoothVectors π) (h₁ : e₁ ∈ smoothVectors π)
    (h₂ : e₂ ∈ smoothVectors π) :
    d.Lpi ψ π e (e₁ + e₂) = d.Lpi ψ π e e₁ + d.Lpi ψ π e e₂ := by
  have h : e₁ + e₂ ∈ smoothVectors π := (smoothVectors π).add_mem h₁ h₂
  rw [d.Lpi_conj_symm ψ hπ h he, d.Lpi_add_left ψ hπ h₁ h₂ he, map_add,
    ← d.Lpi_conj_symm ψ hπ h₁ he, ← d.Lpi_conj_symm ψ hπ h₂ he]

/-- `𝓛_π(e, c e') = conj c 𝓛_π(e, e')`. -/
theorem Lpi_smul_right (c : ℂ) {e e' : π.H} (he : e ∈ smoothVectors π)
    (he' : e' ∈ smoothVectors π) : d.Lpi ψ π e (c • e') = conj c * d.Lpi ψ π e e' := by
  have h : c • e' ∈ smoothVectors π := (smoothVectors π).smul_mem c he'
  rw [d.Lpi_conj_symm ψ hπ h he, d.Lpi_smul_left ψ hπ c he' he,
    map_mul, ← d.Lpi_conj_symm ψ hπ he' he]

omit hπ in
/-- The conjugate-linear map `e' ↦ 𝓛_π(·, e')` from `π^∞` to `Hom_H(π^∞, ξ)` (Thesis §9.2; BP §7.2,
p. 162). -/
def LpiForm (hπ : d.IsTemperedChi χ π) :
    ↥(smoothVectors π) →ₗ⋆[ℂ] ↥(equivariantForms π d.H (d.xi ψ.toAddChar)) where
  toFun e' := ⟨
    { toFun := fun e => d.Lpi ψ π e e'
      map_add' := fun a b => d.Lpi_add_left ψ hπ a.2 b.2 e'.2
      map_smul' := fun c a => d.Lpi_smul_left ψ hπ c a.2 e'.2 },
    fun h e => by
      have := d.Lpi_rho_rho ψ hπ e.2 e'.2 h 1
      rwa [xi_one, map_one, mul_one, OneMemClass.coe_one, map_one] at this⟩
  map_add' a b := Subtype.ext <| LinearMap.ext fun e => by
    change d.Lpi ψ π e (a + b : π.H) = d.Lpi ψ π e a + d.Lpi ψ π e b
    exact d.Lpi_add_right ψ hπ e.2 a.2 b.2
  map_smul' c a := Subtype.ext <| LinearMap.ext fun e => by
    change d.Lpi ψ π e (c • a : π.H) = conj c * d.Lpi ψ π e a
    exact d.Lpi_smul_right ψ hπ c e.2 a.2

omit hπ in
@[simp] theorem LpiForm_apply (hπ : d.IsTemperedChi χ π) (e e' : ↥(smoothVectors π)) :
    (d.LpiForm ψ hπ e' : Module.Dual ℂ ↥(smoothVectors π)) e = d.Lpi ψ π e e' := rfl

/-- **`𝓛_π ≠ 0 ⇒ m(π) ≠ 0`** (Thesis §9.2; BP §7.2, p. 162). -/
theorem mult_ne_zero_of_Lpi_ne_zero {e e' : π.H} (he : e ∈ smoothVectors π)
    (he' : e' ∈ smoothVectors π) (h : d.Lpi ψ π e e' ≠ 0) : mult ψ d π ≠ 0 := by
  rw [mult_eq_multiplicity, ← hasModel_iff_multiplicity_ne_zero]
  intro h0
  have := (Submodule.eq_bot_iff _).1 h0 _ (d.LpiForm ψ hπ ⟨e', he'⟩).2
  exact h (LinearMap.congr_fun this ⟨e, he⟩)

/-- **`𝓛_π` has rank at most `1` if `m(π) ≤ 1`**: `𝓛_π(a, b) 𝓛_π(c, e) = 𝓛_π(a, e) 𝓛_π(c, b)`.
This is
`𝓛_π(S) 𝓛_π(T) = 𝓛_π(S L_π T)` (Thesis Lemma 9.2.3(ii); BP Lemma 7.2.2(ii), p. 164) for operators
`S`, `T` of rank one, in the case `m(π) ≤ 1`. -/
theorem Lpi_mul_Lpi (hm : mult ψ d π ≤ 1) {a b c e : π.H} (ha : a ∈ smoothVectors π)
    (hb : b ∈ smoothVectors π) (hc : c ∈ smoothVectors π) (he : e ∈ smoothVectors π) :
    d.Lpi ψ π a b * d.Lpi ψ π c e = d.Lpi ψ π a e * d.Lpi ψ π c b := by
  rw [mult_eq_multiplicity] at hm
  exact apply_mul_apply_of_multiplicity_le_one hm (d.LpiForm ψ hπ ⟨b, hb⟩).2
    (d.LpiForm ψ hπ ⟨e, he⟩).2 ⟨a, ha⟩ ⟨c, hc⟩

/-- **The form on operators** (Thesis §9.2; BP §7.2, p. 162): `∫^* Tr(π(h⁻¹)T) ξ(h) dh =
∑ᵢ 𝓛_π(T bᵢ, bᵢ)`, for an operator `T` with values in a finite-dimensional `W ⊆ π^∞` and vanishing
on `W^⊥`, and an orthonormal basis `(bᵢ)` of `W`. For such `T`, given by its restriction to `W`,
`Tr(π(g⁻¹)T)` is the trace on `W` of `T` followed by the compression of `π(g⁻¹)`. If `π` is
admissible, every `T ∈ End(π)^∞` is of this form, with `W = π^{K'}`. -/
theorem xiIntegral_trace_eq_sum_Lpi {W : Submodule ℂ π.H} [FiniteDimensional ℂ W]
    (hW : W ≤ smoothVectors π) (T : ↥W →ₗ[ℂ] ↥W) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥W) :
    d.xiIntegral ψ (fun g => LinearMap.trace ℂ ↥W
      ((W.orthogonalProjectionOnto ∘L π.ρ g⁻¹ ∘L W.subtypeL).toLinearMap ∘ₗ T)) =
      ∑ i, d.Lpi ψ π (T (b i)) (b i) := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  have h : (fun g => LinearMap.trace ℂ ↥W
      ((W.orthogonalProjectionOnto ∘L π.ρ g⁻¹ ∘L W.subtypeL).toLinearMap ∘ₗ T)) =
      fun g => ∑ i, d.matCoeff π (T (b i)) (b i) g := funext fun g =>
    (trace_compression_comp _ T b).trans
      (Finset.sum_congr rfl fun i _ => (d.matCoeff_eq_inner_inv _ _ g).symm)
  rw [h]
  exact (d.xiIntegral_sum IW ψ _ fun i =>
    d.matCoeff_mem_weakSchwartzChi IW hπ (hW (T (b i)).2) (hW (b i).2)).2

end Temp

end GGPData

end GSpinGGP
