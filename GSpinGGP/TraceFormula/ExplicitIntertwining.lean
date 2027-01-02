/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.XiIntegral
import GSpinGGP.HarmonicAnalysis.TemperedCoefficient

/-!
# The explicit tempered intertwining `𝓛_π`

For a GGP datum over a local field `F` and a tempered representation `π` of `G(F)` with central
character `χ` on `A_G(F)`, this file defines the sesquilinear form
`𝓛_π(e, e') = ∫^*_{H(F)/A_{G,H}(F)} (e, π(h)e') ξ(h) dh` on `π^∞` and proves its formal properties
(Thesis §9.2; Beuzart-Plessis, Astérisque 418, §7.2, pp. 162–163). The integral is the `ξ`-integral
of `TraceFormula/XiIntegral.lean`, the continuous extension of `f ↦ ∫ f ξ` from `𝒞` to `𝒞^w`.

## Definitions

* `GGPData.matCoeff`: the matrix coefficient `g ↦ (e, π(g)e')`.
* `GGPData.IsTemperedChi`: `π` is weakly contained in the regular representation and has central
  character `χ` on `A_G(F)`; irreducibility is not required.
* `GGPData.Lpi`: the form `𝓛_π`.
* `GGPData.LpiForm`: the conjugate-linear map `e' ↦ 𝓛_π(·, e')` from `π^∞` to `Hom_H(π^∞, ξ)`.

## Results

* `GGPData.matCoeff_mem_weakSchwartzChi`: coefficients of smooth vectors lie in
  `𝒞^w(A_G(F)\G(F), χ⁻¹)`, so that `𝓛_π` is well defined.
* `GGPData.Lpi_congr_datum`: `𝓛_π` does not depend on the Iwasawa datum.
* `GGPData.exists_norm_Lpi_le`: continuity, uniformly in `π`.
* `GGPData.Lpi_rho_rho`, `GGPData.Lpi_conj_symm`: equivariance and hermitian symmetry.
* `GGPData.mult_ne_zero_of_Lpi_ne_zero`: `𝓛_π ≠ 0 ⇒ m(π) ≠ 0`.
* `GGPData.Lpi_mul_Lpi`: if `m(π) ≤ 1`, then `𝓛_π` has rank at most `1`.
* `GGPData.Lpi_map`, `GGPData.Lpi_eq_zero_of_inner_eq_zero`: subrepresentations and orthogonal
  sums.
* `GGPData.xiIntegral_trace_eq_sum_Lpi`: the form on operators, `T ↦ ∫^* Tr(π(h⁻¹)T) ξ(h) dh`.

The converse `m(π) ≠ 0 ⇒ 𝓛_π ≠ 0` (Thesis Thm. 9.2.1) is proved in
`TraceFormula/LpiNonvanishing.lean` (`LpiNeZero_of_mult_ne_zero`, `LpiNeZero_iff_mult_ne_zero`).

## The field

The definitions and the statements about `π^∞` (`localSmoothVectors F π`) and `Hom_H(π^∞, ξ)`
(`localEquivariantForms`) are written in the form valid over every local field. Matrix coefficients
and `IsTemperedChi` are over `[LocalField F]`; from `IsTempCC.isTemperedChi` on, the file has the
binder `[PAdicField F]` of `TraceFormula/XiIntegral.lean`. The non-archimedean inputs are:

* `matCoeff_mem_weakSchwartzChi`;
* the uniqueness of the extension defining the `ξ`-integral, an explicit hypothesis in the lemmas
  named `…_of_unique`;
* the approximation by functions of compact support modulo `A_G(F)`, through `xiIntegral_congr_H`
  (in `Lpi_eq_zero_of_inner_eq_zero`);
* the truncated integrals, through `xiIntegral_eq_limUnder` (in `Lpi_congr_datum`) and
  `exists_norm_xiIntegral_le` (in `exists_norm_Lpi_le`);
* the fact that every linear form on `π^∞` is continuous (in `LpiForm`).

## Conventions

The scalar product of the sources is linear in the first variable, Mathlib's in the second: `(x, y)`
is `⟪y, x⟫_ℂ`. So `𝓛_π(e, e')` is linear in `e` and conjugate-linear in `e'`, as in the sources.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace GSpinGGP

/-- The trace of `T`, followed by the compression of `A` to `W`, in an orthonormal basis. -/
private theorem trace_compression_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Submodule ℂ E} [FiniteDimensional ℂ W] (A : E →L[ℂ] E) (T : ↥W →ₗ[ℂ] ↥W) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ ↥W) :
    LinearMap.trace ℂ ↥W ((W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL).toLinearMap ∘ₗ T) =
      ∑ i, ⟪(b i : E), A (T (b i))⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

/-- Two forms in a space `Hom_S(π^∞, ξ)` of dimension at most `1` are proportional. -/
private theorem apply_mul_apply_of_localMultiplicity_le_one {F : Type*} [NontriviallyNormedField F]
    [LocalField F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
    [IsModuleTopology F A] {G : Subgroup Aˣ} [IsTopologicalGroup ↥G] {π : UnitaryRep ↥G}
    {S : Subgroup ↥G} {ξ : ↥S → ℂ} (hm : localMultiplicity F π S ξ ≤ 1)
    {ℓ ℓ' : Module.Dual ℂ ↥(localSmoothVectors F π)} (hℓ : ℓ ∈ localEquivariantForms F π S ξ)
    (hℓ' : ℓ' ∈ localEquivariantForms F π S ξ) (v w : ↥(localSmoothVectors F π)) :
    ℓ v * ℓ' w = ℓ' v * ℓ w := by
  have : Module.Free ℂ ↥(localEquivariantForms F π S ξ) := Module.Free.of_divisionRing ℂ _
  rw [localMultiplicity_eq_rank, ← Nat.cast_one, Cardinal.toENat_le_natCast, Nat.cast_one,
    rank_submodule_le_one_iff'] at hm
  obtain ⟨ℓ₀, h⟩ := hm
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (h hℓ)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (h hℓ')
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

namespace GGPData

/-! ## 1. Matrix coefficients -/

section Coefficients

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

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
    (he' : e' ∈ fixedSpace π K') : IsBiInvariant K' (d.matCoeff π e e') := by
  refine isBiInvariant_iff_mul_mul.2 fun k hk k' hk' g => ?_
  have h := d.matCoeff_rho_rho e e' k⁻¹ k' g
  rwa [he _ (K'.inv_mem hk), he' k' hk', inv_inv, eq_comm] at h

/-- `π` is weakly contained in the regular representation of `G(F)` and `A_G(F)` acts on it by `χ`.
For `π` irreducible this is `π ∈ Temp(G, χ)` (`IsTempCC.isTemperedChi`). Irreducibility is not
required, since `𝓛_π` is also used for the induced representations `i_Q^G(σ)` (Thesis §9.2). -/
structure IsTemperedChi (χ : CentralCharOn d) (π : UnitaryRep ↥d.G) : Prop where
  weaklyContainedIn : WeaklyContainedIn π (leftRegular ↥d.G)
  hasCentralChar : HasCentralChar π d.AG fun a => (χ.toHom a : ℂ)

variable {d} in
/-- If `A_G(F)` acts on `π` by `χ`, then `A_{G,H}(F)` acts trivially.  Unified: every local field.
-/
theorem IsTemperedChi.rho_eq_one {χ : CentralCharOn d} {π : UnitaryRep ↥d.G}
    (hπ : d.IsTemperedChi χ π) {a : ↥d.G} (ha : a ∈ d.AGH) : π.ρ a = 1 := by
  refine (hπ.hasCentralChar ⟨a, d.AGH_le_AG ha⟩).trans ?_
  change (χ.toHom ⟨a, d.AGH_le_AG ha⟩ : ℂ) • _ = _
  rw [χ.trivial_AGH a ha, Circle.coe_one, one_smul]

variable {d} in
/-- The coefficients of `π` are right invariant under `A_{G,H}(F)` if it acts trivially.
Unified: every local field. -/
theorem matCoeff_mul_of_mem_AGH (hA : ∀ a ∈ d.AGH, π.ρ a = 1) (v v' : π.H) (g a : ↥d.G)
    (ha : a ∈ d.AGH) : d.matCoeff π v v' (g * a) = d.matCoeff π v v' g := by
  rw [matCoeff, map_mul, hA a ha, mul_one, matCoeff]

variable {d} in
/-- `IsTemperedChi` passes to subrepresentations (and to equivalent representations). -/
theorem IsTemperedChi.of_isometry {χ : CentralCharOn d} {π' : UnitaryRep ↥d.G}
    (hπ : d.IsTemperedChi χ π) (T : π'.H →ₗᵢ[ℂ] π.H) (hT : ∀ g v, T (π'.ρ g v) = π.ρ g (T v)) :
    d.IsTemperedChi χ π' where
  weaklyContainedIn := hπ.weaklyContainedIn.of_isometry T hT
  hasCentralChar a := ContinuousLinearMap.ext fun v => T.injective <| by
    rw [hT, hπ.hasCentralChar a]
    exact (map_smul T _ v).symm

end Coefficients

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
  {π : UnitaryRep ↥d.G}

variable {d} in
/-- The elements of `Temp(G, χ)` satisfy `IsTemperedChi`. -/
theorem _root_.GSpinGGP.IsTempCC.isTemperedChi (hπ : IsTempCC d χ π) :
    d.IsTemperedChi χ π := ⟨hπ.1.2, hπ.2⟩

/-- **Coefficients of tempered representations have weak growth** (Thesis (3.1.2.3); BP (2.2.3),
p. 43): `|(e, π(g)e')| ≤ C ‖e‖ ‖e'‖ Ξ^G(g)` for `e, e' ∈ π^{K'}`, with `C` independent of `π`.
Non-archimedean; over `ℝ` the counterpart is BP (2.2.5)–(2.2.6), p. 43, with Sobolev norms. -/
theorem exists_weakSeminorm_matCoeff_le {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : UnitaryRep ↥d.G, WeaklyContainedIn π (leftRegular ↥d.G) →
      ∀ e ∈ fixedSpace π K', ∀ e' ∈ fixedSpace π K', d.HasWeakGrowth IW 0 (d.matCoeff π e e') ∧
        d.weakSeminorm IW 0 (d.matCoeff π e e') ≤ C * ‖e‖ * ‖e'‖ := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨C, hC, h⟩ := IW.toIwasawaDecomp.exists_norm_coeff_le hK'o
  refine ⟨C, hC, fun π hπ e he e' he' => ?_⟩
  have h' : ∀ g, ‖d.matCoeff π e e' g‖ ≤ C * ‖e‖ * ‖e'‖ * (IW.xiHC g * d.logNormModAG g ^ 0) :=
    fun g => by
      rw [pow_zero, mul_one, mul_right_comm C]
      exact h π hπ e' he' e he g
  exact ⟨hasWeakGrowth_iff.2 ⟨_, h'⟩, weakSeminorm_le h'⟩

/-- **Coefficients of smooth vectors lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)`** (Thesis §9.2; BP (2.2.4),
p. 43, and §7.2, p. 162). The statement is the one for every local field; the proof is for `F`
non-archimedean, where two smooth vectors are fixed by a common open subgroup. -/
theorem matCoeff_mem_weakSchwartzChi (hπ : d.IsTemperedChi χ π) {e e' : π.H}
    (he : e ∈ localSmoothVectors F π) (he' : e' ∈ localSmoothVectors F π) :
    d.matCoeff π e e' ∈ d.WeakSchwartzChi χ IW := by
  rw [localSmoothVectors_of_isUltrametricDist] at he he'
  obtain ⟨U, hU, h⟩ := (mem_smoothVectors_iff π).1 he
  obtain ⟨U', hU', h'⟩ := (mem_smoothVectors_iff π).1 he'
  have hf : e ∈ fixedSpace π (U ⊓ U') := fun k hk => h k hk.1
  have hf' : e' ∈ fixedSpace π (U ⊓ U') := fun k hk => h' k hk.2
  have ho : IsOpen ((U ⊓ U' : Subgroup ↥d.G) : Set ↥d.G) := hU.inter hU'
  obtain ⟨C, -, hC⟩ := d.exists_weakSeminorm_matCoeff_le IW ho
  refine mem_weakSchwartzChi_of_isOpen ho (d.isBiInvariant_matCoeff hf hf') (fun a g => ?_)
    (hC π hπ.weaklyContainedIn e hf e' hf').1
  have h3 : π.ρ (a * g) e' = (χ.toHom a : ℂ) • π.ρ g e' := by
    rw [map_mul, hπ.hasCentralChar a]
    rfl
  rw [matCoeff, h3, inner_smul_left, ← Circle.coe_inv_eq_conj]
  rfl

/-! ## 2. The form -/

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
(`matCoeff_mem_weakSchwartzChi`); it is `0` if the coefficient is not in `𝒞^w`. The character `χ`
and the Iwasawa datum `IW` (which gives `Ξ^G`) are arguments because `𝒞^w` is defined with them; for
tempered `π` the value does not depend on `IW` (`Lpi_congr_datum`). -/
def Lpi (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (π : UnitaryRep ↥d.G) (e e' : π.H) : ℂ := d.xiIntegral χ ψ IW (d.matCoeff π e e')

/-- `𝓛_π ≠ 0` on the smooth vectors of `π`. -/
def LpiNeZero (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (π : UnitaryRep ↥d.G) : Prop :=
  ∃ e ∈ localSmoothVectors F π, ∃ e' ∈ localSmoothVectors F π, d.Lpi χ ψ IW π e e' ≠ 0

/-- **Naturality**: an isometric intertwining map `T : π → π'` satisfies
`𝓛_{π'}(Te, Te') = 𝓛_π(e, e')`. This covers equivalences and direct summands. -/
theorem Lpi_map {π' : UnitaryRep ↥d.G} (T : π.H →ₗᵢ[ℂ] π'.H) (e e' : π.H)
    (hT : ∀ g v, T (π.ρ g v) = π'.ρ g (T v)) :
    d.Lpi χ ψ IW π' (T e) (T e') = d.Lpi χ ψ IW π e e' := by
  have h : d.matCoeff π' (T e) (T e') = d.matCoeff π e e' :=
    funext fun g => by rw [matCoeff, matCoeff, ← hT, T.inner_map_map]
  rw [Lpi, Lpi, h]

variable {d} in
/-- `𝓛_π ≠ 0` depends only on the equivalence class of `π`. -/
theorem exists_Lpi_ne_zero_iff_of_isEquivalent (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π π' : UnitaryRep ↥d.G} (h : π.IsEquivalent π') :
    (∃ e ∈ localSmoothVectors F π, ∃ e' ∈ localSmoothVectors F π, d.Lpi χ ψ IW π e e' ≠ 0) ↔
      ∃ e ∈ localSmoothVectors F π', ∃ e' ∈ localSmoothVectors F π',
        d.Lpi χ ψ IW π' e e' ≠ 0 := by
  have key : ∀ {π π' : UnitaryRep ↥d.G}, π.IsEquivalent π' →
      (∃ e ∈ localSmoothVectors F π, ∃ e' ∈ localSmoothVectors F π, d.Lpi χ ψ IW π e e' ≠ 0) →
      ∃ e ∈ localSmoothVectors F π', ∃ e' ∈ localSmoothVectors F π',
        d.Lpi χ ψ IW π' e e' ≠ 0 := by
    rintro π π' ⟨T, hT⟩ ⟨e, he, e', he', hne⟩
    simp only [localSmoothVectors_of_isUltrametricDist] at he he' ⊢
    exact ⟨T e, mem_smoothVectors_of_intertwines T hT he, T e',
      mem_smoothVectors_of_intertwines T hT he',
      (d.Lpi_map ψ IW T.toLinearIsometry e e' hT).trans_ne hne⟩
  exact ⟨key h, key h.symm⟩

/-- `𝓛_π(e, e') = 0` if `(e, π(h)e') = 0` for all `h ∈ H(F)`, e.g. for `e`, `e'` in orthogonal
subrepresentations. -/
theorem Lpi_eq_zero_of_inner_eq_zero {e e' : π.H} (h : ∀ h : ↥d.H, ⟪π.ρ h e', e⟫_ℂ = 0) :
    d.Lpi χ ψ IW π e e' = 0 := by
  by_cases hf : d.matCoeff π e e' ∈ d.WeakSchwartzChi χ IW
  · exact (xiIntegral_congr_H ψ hf (zero_mem _) h).trans (d.xiIntegral_zero χ ψ IW)
  · exact d.xiIntegral_of_notMem ψ hf

/-- `𝓛_π(c e, e') = c 𝓛_π(e, e')`. -/
theorem Lpi_smul_left (c : ℂ) (e e' : π.H) :
    d.Lpi χ ψ IW π (c • e) e' = c * d.Lpi χ ψ IW π e e' := by
  have h : d.matCoeff π (c • e) e' = c • d.matCoeff π e e' :=
    funext fun _ => inner_smul_right _ _ _
  rw [Lpi, h, xiIntegral_smul, Lpi]

/-- `𝓛_π(e, c e') = conj c 𝓛_π(e, e')`. -/
theorem Lpi_smul_right (c : ℂ) (e e' : π.H) :
    d.Lpi χ ψ IW π e (c • e') = conj c * d.Lpi χ ψ IW π e e' := by
  have h : d.matCoeff π e (c • e') = conj c • d.matCoeff π e e' :=
    funext fun g => by rw [matCoeff, map_smul, inner_smul_left]; rfl
  rw [Lpi, h, xiIntegral_smul, Lpi]

/-- Additivity of `𝓛_π` in the first slot from weak-Schwartz membership of the matrix
coefficients. -/
theorem Lpi_add_left_of_mem {e₁ e₂ e' : π.H}
    (h₁ : d.matCoeff π e₁ e' ∈ d.WeakSchwartzChi χ IW)
    (h₂ : d.matCoeff π e₂ e' ∈ d.WeakSchwartzChi χ IW) :
    d.Lpi χ ψ IW π (e₁ + e₂) e' = d.Lpi χ ψ IW π e₁ e' + d.Lpi χ ψ IW π e₂ e' := by
  have h : d.matCoeff π (e₁ + e₂) e' = d.matCoeff π e₁ e' + d.matCoeff π e₂ e' :=
    funext fun _ => inner_add_right _ _ _
  rw [Lpi, h, xiIntegral_add ψ h₁ h₂, Lpi, Lpi]

/-- Additivity of `𝓛_π` in the second slot from weak-Schwartz membership of the matrix
coefficients. -/
theorem Lpi_add_right_of_mem {e e₁ e₂ : π.H}
    (h₁ : d.matCoeff π e e₁ ∈ d.WeakSchwartzChi χ IW)
    (h₂ : d.matCoeff π e e₂ ∈ d.WeakSchwartzChi χ IW) :
    d.Lpi χ ψ IW π e (e₁ + e₂) = d.Lpi χ ψ IW π e e₁ + d.Lpi χ ψ IW π e e₂ := by
  have h : d.matCoeff π e (e₁ + e₂) = d.matCoeff π e e₁ + d.matCoeff π e e₂ :=
    funext fun g => by rw [matCoeff, map_add, inner_add_left]; rfl
  rw [Lpi, h, xiIntegral_add ψ h₁ h₂, Lpi, Lpi]

/-- Equivariance of `𝓛_π` from weak-Schwartz membership of the matrix coefficient. -/
theorem Lpi_rho_rho_of_mem {e e' : π.H}
    (hmem : d.matCoeff π e e' ∈ d.WeakSchwartzChi χ IW) (h h' : ↥d.H) :
    d.Lpi χ ψ IW π (π.ρ h e) (π.ρ h' e') =
      d.xi ψ.toAddChar h * conj (d.xi ψ.toAddChar h') * d.Lpi χ ψ IW π e e' := by
  have key := xiIntegral_translate_of_unique (ψ := ψ) (fun _ _ => IsXiExtension.unique) hmem h h'
  rw [Lpi, funext fun g => d.matCoeff_rho_rho e e' (h : ↥d.G) h' g, key, xi, xi,
    ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rfl

/-- Hermitian symmetry of `𝓛_π` from weak-Schwartz membership of the matrix coefficient. -/
theorem Lpi_conj_symm_of_mem {e e' : π.H}
    (hmem : d.matCoeff π e e' ∈ d.WeakSchwartzChi χ IW) :
    d.Lpi χ ψ IW π e' e = conj (d.Lpi χ ψ IW π e e') := by
  rw [Lpi, funext fun g => d.matCoeff_swap e e' g]
  exact xiIntegral_conj_inv_of_unique (fun _ _ => IsXiExtension.unique) hmem

/-- `e' ↦ 𝓛_π(·, e')` as a conjugate-linear map into `Hom_H(π^∞, ξ)`, assuming only that smooth
matrix coefficients of `π` lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
def LpiFormOfMem (d : GGPData F) {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G}
    (hmem : ∀ e ∈ localSmoothVectors F π, ∀ e' ∈ localSmoothVectors F π,
      d.matCoeff π e e' ∈ d.WeakSchwartzChi χ IW) :
    ↥(localSmoothVectors F π) →ₗ⋆[ℂ] ↥(localEquivariantForms F π d.H (d.xi ψ.toAddChar)) where
  toFun e' := ⟨
    { toFun := fun e => d.Lpi χ ψ IW π e e'
      map_add' := fun a b => d.Lpi_add_left_of_mem ψ IW
        (hmem a a.property e' e'.property) (hmem b b.property e' e'.property)
      map_smul' := fun c a => d.Lpi_smul_left ψ IW (π := π) c a e' },
    fun h e => by
      have := d.Lpi_rho_rho_of_mem ψ IW (hmem e e.property e' e'.property) h 1
      rwa [xi_one, map_one, mul_one, OneMemClass.coe_one, map_one] at this,
    localIsContinuousForm_of_isUltrametricDist π _⟩
  map_add' a b := Subtype.ext <| LinearMap.ext fun e =>
    d.Lpi_add_right_of_mem ψ IW
      (hmem e e.property a a.property) (hmem e e.property b b.property)
  map_smul' c a := Subtype.ext <| LinearMap.ext fun e =>
    d.Lpi_smul_right ψ IW (π := π) c e a

/-- Rank at most one of `𝓛_π` when `m(π) ≤ 1`, assuming only that smooth matrix coefficients of
`π` lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
theorem Lpi_mul_Lpi_of_mem
    (hmem : ∀ e ∈ localSmoothVectors F π, ∀ e' ∈ localSmoothVectors F π,
      d.matCoeff π e e' ∈ d.WeakSchwartzChi χ IW)
    (hm : mult ψ d π ≤ 1) {a b c e : π.H} (ha : a ∈ localSmoothVectors F π)
    (hb : b ∈ localSmoothVectors F π) (hc : c ∈ localSmoothVectors F π)
    (he : e ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b :=
  apply_mul_apply_of_localMultiplicity_le_one hm (d.LpiFormOfMem ψ IW hmem ⟨b, hb⟩).property
    (d.LpiFormOfMem ψ IW hmem ⟨e, he⟩).property ⟨a, ha⟩ ⟨c, hc⟩

variable (χ) in
/-- **Continuity of `𝓛_π`** (Thesis §9.2; BP §7.2, p. 162): `|𝓛_π(e, e')| ≤ C ‖e‖ ‖e'‖` on `π^{K'}`,
with `C` independent of `π`. In the `p`-adic case `π^∞` has its finest locally convex topology, so
every sesquilinear form is continuous; the content is the uniformity in `π`. Over `ℝ` the
counterpart is continuity for the Fréchet topology of `π^∞`. -/
theorem exists_norm_Lpi_le {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hK'c : IsCompact (K' : Set ↥d.G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : UnitaryRep ↥d.G, d.IsTemperedChi χ π → ∀ e ∈ fixedSpace π K',
      ∀ e' ∈ fixedSpace π K', ‖d.Lpi χ ψ IW π e e'‖ ≤ C * ‖e‖ * ‖e'‖ := by
  obtain ⟨C, hC, h⟩ := d.exists_weakSeminorm_matCoeff_le IW hK'o
  obtain ⟨B, hB, h'⟩ := d.exists_norm_xiIntegral_le χ ψ IW K' hK'o hK'c 0
  refine ⟨B * C, mul_nonneg hB hC, fun π hπ e he e' he' => ?_⟩
  have hs : fixedSpace π K' ≤ localSmoothVectors F π :=
    (fixedSpace_le_smoothVectors π hK'o).trans (localSmoothVectors_of_isUltrametricDist π).ge
  obtain ⟨hg, hle⟩ := h π hπ.weaklyContainedIn e he e' he'
  refine (h' _ (d.matCoeff_mem_weakSchwartzChi IW hπ (hs he) (hs he'))
    (d.isBiInvariant_matCoeff he he') hg).trans ?_
  rw [mul_assoc B, mul_assoc B]
  exact mul_le_mul_of_nonneg_left hle hB

section Temp

variable (hπ : d.IsTemperedChi χ π)
include hπ

/-- `𝓛_π` does not depend on the Iwasawa datum (the statement is the one for every local field;
the proof is for `F` non-archimedean, through the truncated integrals). For two data with the same
flags see also `xiIntegral_congr_datum`. -/
theorem Lpi_congr_datum (IW' : d.IwasawaDatum) {e e' : π.H} (he : e ∈ localSmoothVectors F π)
    (he' : e' ∈ localSmoothVectors F π) : d.Lpi χ ψ IW π e e' = d.Lpi χ ψ IW' π e e' :=
  (xiIntegral_eq_limUnder ψ (d.matCoeff_mem_weakSchwartzChi IW hπ he he')).trans
    (xiIntegral_eq_limUnder ψ (d.matCoeff_mem_weakSchwartzChi IW' hπ he he')).symm

/-- **Equivariance of `𝓛_π`**, given uniqueness of the extension defining the `ξ`-integral
(Thesis §9.2; BP §7.2, p. 162): `𝓛_π(π(h)e, π(h')e') = ξ(h) conj(ξ(h')) 𝓛_π(e, e')`. -/
theorem Lpi_rho_rho_of_unique
    (hU : ∀ ℓ₁ ℓ₂, d.IsXiExtension χ ψ IW ℓ₁ → d.IsXiExtension χ ψ IW ℓ₂ → ℓ₁ = ℓ₂)
    {e e' : π.H} (he : e ∈ localSmoothVectors F π) (he' : e' ∈ localSmoothVectors F π)
    (h h' : ↥d.H) : d.Lpi χ ψ IW π (π.ρ h e) (π.ρ h' e') =
      d.xi ψ.toAddChar h * conj (d.xi ψ.toAddChar h') * d.Lpi χ ψ IW π e e' := by
  have key := xiIntegral_translate_of_unique hU (d.matCoeff_mem_weakSchwartzChi IW hπ he he') h h'
  rw [Lpi, funext fun g => d.matCoeff_rho_rho e e' (h : ↥d.G) h' g, key, xi, xi,
    ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rfl

/-- **Equivariance of `𝓛_π`** for `F` non-archimedean (Thesis §9.2; BP §7.2, p. 162):
`𝓛_π(π(h)e, π(h')e') = ξ(h) conj(ξ(h')) 𝓛_π(e, e')`. As `π(h) T_{e,e'} π(h') =
T_{π(h)e, π(h'⁻¹)e'}`, this is `𝓛_π(π(h) T π(h')) = ξ(h) ξ(h') 𝓛_π(T)`. -/
theorem Lpi_rho_rho {e e' : π.H} (he : e ∈ localSmoothVectors F π)
    (he' : e' ∈ localSmoothVectors F π) (h h' : ↥d.H) :
    d.Lpi χ ψ IW π (π.ρ h e) (π.ρ h' e') =
      d.xi ψ.toAddChar h * conj (d.xi ψ.toAddChar h') * d.Lpi χ ψ IW π e e' :=
  d.Lpi_rho_rho_of_unique ψ IW hπ (fun _ _ => IsXiExtension.unique) he he' h h'

/-- **Hermitian symmetry of `𝓛_π`**, given uniqueness of the extension defining the `ξ`-integral:
`𝓛_π(e', e) = conj 𝓛_π(e, e')`, by `h ↦ h⁻¹`. -/
theorem Lpi_conj_symm_of_unique
    (hU : ∀ ℓ₁ ℓ₂, d.IsXiExtension χ ψ IW ℓ₁ → d.IsXiExtension χ ψ IW ℓ₂ → ℓ₁ = ℓ₂)
    {e e' : π.H} (he : e ∈ localSmoothVectors F π) (he' : e' ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π e' e = conj (d.Lpi χ ψ IW π e e') := by
  rw [Lpi, funext fun g => d.matCoeff_swap e e' g]
  exact xiIntegral_conj_inv_of_unique hU (d.matCoeff_mem_weakSchwartzChi IW hπ he he')

/-- **Hermitian symmetry of `𝓛_π`** for `F` non-archimedean: `𝓛_π(e', e) = conj 𝓛_π(e, e')`. -/
theorem Lpi_conj_symm {e e' : π.H} (he : e ∈ localSmoothVectors F π)
    (he' : e' ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π e' e = conj (d.Lpi χ ψ IW π e e') :=
  d.Lpi_conj_symm_of_unique ψ IW hπ (fun _ _ => IsXiExtension.unique) he he'

/-- `𝓛_π(e₁ + e₂, e') = 𝓛_π(e₁, e') + 𝓛_π(e₂, e')`. -/
theorem Lpi_add_left {e₁ e₂ e' : π.H} (h₁ : e₁ ∈ localSmoothVectors F π)
    (h₂ : e₂ ∈ localSmoothVectors F π) (he' : e' ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π (e₁ + e₂) e' = d.Lpi χ ψ IW π e₁ e' + d.Lpi χ ψ IW π e₂ e' :=
  d.Lpi_add_left_of_mem ψ IW (d.matCoeff_mem_weakSchwartzChi IW hπ h₁ he')
    (d.matCoeff_mem_weakSchwartzChi IW hπ h₂ he')

/-- `𝓛_π(e, e₁ + e₂) = 𝓛_π(e, e₁) + 𝓛_π(e, e₂)`. -/
theorem Lpi_add_right {e e₁ e₂ : π.H} (he : e ∈ localSmoothVectors F π)
    (h₁ : e₁ ∈ localSmoothVectors F π) (h₂ : e₂ ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π e (e₁ + e₂) = d.Lpi χ ψ IW π e e₁ + d.Lpi χ ψ IW π e e₂ :=
  d.Lpi_add_right_of_mem ψ IW (d.matCoeff_mem_weakSchwartzChi IW hπ he h₁)
    (d.matCoeff_mem_weakSchwartzChi IW hπ he h₂)

omit hπ in
/-- The conjugate-linear map `e' ↦ 𝓛_π(·, e')` from `π^∞` to the space `Hom_H(π^∞, ξ)` of
continuous `(H, ξ)`-equivariant forms (Thesis §9.2; BP §7.2, p. 162). The type is the one for every
local field. The construction uses three non-archimedean proofs: `matCoeff_mem_weakSchwartzChi` (for
additivity), `IsXiExtension.unique` (for equivariance) and
`localIsContinuousForm_of_isUltrametricDist` (for continuity). Over `ℝ` it needs the counterparts of
all three: the continuity of `T ↦ Tr(π(g⁻¹)T)` with values in `𝒞^w` (BP (2.2.5), p. 43), and the
uniqueness and the continuity of the `ξ`-integral. -/
def LpiForm (d : GGPData F) {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) :
    ↥(localSmoothVectors F π) →ₗ⋆[ℂ] ↥(localEquivariantForms F π d.H (d.xi ψ.toAddChar)) :=
  d.LpiFormOfMem ψ IW fun _ ha _ hb => d.matCoeff_mem_weakSchwartzChi IW hπ ha hb

omit hπ in
@[simp] theorem LpiForm_apply (hπ : d.IsTemperedChi χ π) (e e' : ↥(localSmoothVectors F π)) :
    (d.LpiForm ψ IW hπ e' : Module.Dual ℂ ↥(localSmoothVectors F π)) e = d.Lpi χ ψ IW π e e' := rfl

/-- **`𝓛_π ≠ 0 ⇒ m(π) ≠ 0`** (Thesis §9.2; BP §7.2, p. 162). -/
theorem mult_ne_zero_of_Lpi_ne_zero {e e' : π.H} (he : e ∈ localSmoothVectors F π)
    (he' : e' ∈ localSmoothVectors F π) (h : d.Lpi χ ψ IW π e e' ≠ 0) : mult ψ d π ≠ 0 := by
  rw [mult, ← localHasModel_iff_localMultiplicity_ne_zero, localHasModel_iff_ne_bot]
  intro h0
  have := (Submodule.eq_bot_iff _).1 h0 _ (d.LpiForm ψ IW hπ ⟨e', he'⟩).property
  exact h (LinearMap.congr_fun this ⟨e, he⟩)

/-- **`𝓛_π` has rank at most `1` if `m(π) ≤ 1`**: `𝓛_π(a, b) 𝓛_π(c, e) = 𝓛_π(a, e) 𝓛_π(c, b)`.
This is `𝓛_π(S) 𝓛_π(T) = 𝓛_π(S L_π T)` (Thesis Lemma 9.2.3(ii); BP Lemma 7.2.2(ii), p. 164) for
operators `S`, `T` of rank one, in the case `m(π) ≤ 1`: the forms `𝓛_π(·, b)` and `𝓛_π(·, e)` lie
in the same line. -/
theorem Lpi_mul_Lpi (hm : mult ψ d π ≤ 1) {a b c e : π.H} (ha : a ∈ localSmoothVectors F π)
    (hb : b ∈ localSmoothVectors F π) (hc : c ∈ localSmoothVectors F π)
    (he : e ∈ localSmoothVectors F π) :
    d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b := by
  exact apply_mul_apply_of_localMultiplicity_le_one hm (d.LpiForm ψ IW hπ ⟨b, hb⟩).property
    (d.LpiForm ψ IW hπ ⟨e, he⟩).property ⟨a, ha⟩ ⟨c, hc⟩

/-- **The form on operators** (Thesis §9.2; BP §7.2, p. 162): `∫^* Tr(π(h⁻¹)T) ξ(h) dh =
∑ᵢ 𝓛_π(T bᵢ, bᵢ)`, for an operator `T` with values in a finite-dimensional `W ⊆ π^∞` and vanishing
on `W^⊥`, and an orthonormal basis `(bᵢ)` of `W`. For such `T`, given by its restriction to `W`,
`Tr(π(g⁻¹)T)` is the trace on `W` of `T` followed by the compression of `π(g⁻¹)`. If `F` is
non-archimedean and `π` is admissible, every `T ∈ End(π)^∞` is of this form, with `W = π^{K'}`. Over
`ℝ` the counterpart is for all `T ∈ End(π)^∞`, in which these operators are only dense (BP §2.2,
p. 42). -/
theorem xiIntegral_trace_eq_sum_Lpi {W : Submodule ℂ π.H} [FiniteDimensional ℂ W]
    (hW : W ≤ localSmoothVectors F π) (T : ↥W →ₗ[ℂ] ↥W) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥W) :
    d.xiIntegral χ ψ IW (fun g => LinearMap.trace ℂ ↥W
      ((W.orthogonalProjectionOnto ∘L π.ρ g⁻¹ ∘L W.subtypeL).toLinearMap ∘ₗ T)) =
      ∑ i, d.Lpi χ ψ IW π (T (b i)) (b i) := by
  have h : (fun g => LinearMap.trace ℂ ↥W
      ((W.orthogonalProjectionOnto ∘L π.ρ g⁻¹ ∘L W.subtypeL).toLinearMap ∘ₗ T)) =
      ∑ i, d.matCoeff π (T (b i)) (b i) := funext fun g => by
    rw [trace_compression_comp _ T b, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (d.matCoeff_eq_inner_inv _ _ g).symm
  rw [h]
  exact xiIntegral_sum ψ _ fun i _ =>
    d.matCoeff_mem_weakSchwartzChi IW hπ (hW (T (b i)).property) (hW (b i).property)

end Temp

end GGPData

end GSpinGGP
