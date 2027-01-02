/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndSmoothCoeff
import GSpinGGP.TraceFormula.ExplicitIntertwining
import GSpinGGP.TraceFormula.LpiTrace
import GSpinGGP.Foundations.OrthDecomp
import GSpinGGP.Foundations.UnitarySchur

/-!
# Smooth dependence of `𝓛_{π_ν}` and of the operator sections on the twist

Let `P = M U` be a parabolic subgroup of `G = GSpin(W) × GSpin(V)`, `K` a compact subgroup with
`G(F) = P(F) K`, `σ` an admissible unitary representation of `P/U ≅ M(F)` weakly contained in the
left regular representation such that `π_0 = i_P^G(σ)` has central character `χ` on `A_G(F)`, and
`π_ν = i_P^G(σ_{iν})` for `ν ∈ L.chiSlice` (`GGP/TwistSlice.lean`), realized in the compact
picture (`ParIndData.twistEquiv`).

This file proves the non-archimedean case of Thesis Lemma 9.2.3(i)–(iii) and §9.4
(Beuzart-Plessis, Astérisque 418, Lemma 7.2.2(i)–(iii), pp. 163–165, and §7.5, pp. 182–183):

1. **Smoothness of `x ↦ 𝓛_{π_{ν₀+x}}(U_{ν₀+x} e, U_{ν₀+x} e')` on every component of `L.chiSlice`**
   (`ParIndData.contDiff_Lpi_twistEquiv_shift`): for every `ν₀ ∈ L.chiSlice`, `x ∈ (a_M^G)^*` keeps
   `ν₀ + x ∈ L.chiSlice`, so `π_{ν₀+x}` has central character `χ`, its compact-picture matrix
   coefficients lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)` (`matCoeff_twistEquiv_mem_weakSchwartzChi`,
   `matCoeff_unramTwist_mem_weakSchwartzChi`) and are bi-invariant under a fixed compact
   open subgroup `K''` independent of `ν₀, x`.  Differentiation under the truncated integral gives
   `ContDiff ℝ ∞`.
2. **Propagation of rank at most one by continuity** (`ParIndData.Lpi_mul_Lpi_of_dense_rank_le_one`,
   `ParIndData.Lpi_mul_Lpi_of_dense_mult_le_one`): if `𝓛_{π_{ν₀+x}}` has rank at most one (or
   `m(π_{ν₀+x}) ≤ 1`) on a dense subset of `(a_M^G)^*`, then it has rank at most one at every
   `ν₀ + x`.
3. **The form on operators and the sandwich `S L_π T`** (`IsSesqOn`, `sandwichOn`,
   `GGPData.LpiOp`, `GGPData.LpiSandwichOn`): `LpiOp π T = ∫^* Tr(π(h⁻¹) T) ξ(h) dh` extends `𝓛_π`
   to operators (`LpiOp_smulRight`, `LpiOp_eq_sum_Lpi`, `LpiOp_eq_zero_of_not_LpiNeZero`,
   `LpiOp_sum`, `LpiOp_eq_add_subrep`, `hilbertTrace_rho_inv_comp_eq_sum_matCoeff`,
   `hilbertTrace_rho_inv_comp_mem_weakSchwartzChi`, `exists_LpiOp_opOf_ne_zero`), `Lpi_adjoint`
   gives compatibility with arbitrary bounded intertwiners, `inner_LpiSandwichOn`,
   `LpiSandwichOn_indep`, `LpiSandwichOn_comp`, and `comp_LpiSandwichOn_of_intertwines` give the
   basis-free characterization, subspace independence, right composition, and intertwining
   naturality of `S L_π T`, and `LpiOp_LpiSandwichOn` gives `𝓛_π(S L_π T) = 𝓛_π(S) 𝓛_π(T)`
   whenever `𝓛_π` has rank at most one. `LpiOp_adjoint` is `𝓛_π(A*) = conj 𝓛_π(A)`, and
   `LpiOp_comp_rho_inv_comp_eq_hilbertTrace` is `𝓛_π(S π(g⁻¹) T) = Tr(π(g⁻¹) (T L_π S))`.
4. **Sections `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` and `T³_ν = T¹_ν L_{π_ν} T⁰_ν` over `L.chiSlice`**
   (`contDiff_LpiOp_smul_section_shift`, `isBiInvariantSectionOn_LpiOp_smul`,
   `LpiOp_twistConj_eq_of_isEquivalent`, `isIntertwiningInvariantOn_LpiOp_smul`,
   `contDiff_lpiSandwichSection_shift`,
   `isBiInvariantSectionOn_lpiSandwichSection`, `isIntertwiningInvariantOn_lpiSandwichSection`,
   `exists_lpiSandwichSection`): `T³` satisfies all three hypotheses of
   `ParIndData.exists_wavePacketChi` (`GGP/WavePacketChi.lean`) whenever `T⁰` and `T¹` do, and
   `T²` satisfies them conditionally on the disjointness hypothesis `heq` (Waldspurger 2003,
   Prop. III.4.1(ii), p. 269; Beuzart-Plessis, Astérisque 418, §2.6, p. 51, and §7.5,
   pp. 182–183).

**Three cases.**  The generic sandwich algebra (`IsSesqOn`, `sandwichOn`) holds over any complex
Hilbert space.  The remaining sections bind `[PAdicField F]`, inherited from
`TraceFormula/XiIntegral.lean`, `TraceFormula/ExplicitIntertwining.lean`, and
`TraceFormula/ParIndSmoothCoeff.lean`.

* `GGPData.LpiOp`, `GGPData.Lpi_adjoint`, `ParIndData.contDiff_Lpi_twistEquiv_shift`,
  `ParIndData.Lpi_mul_Lpi_of_dense_rank_le_one`, `GGPData.inner_LpiSandwichOn`: unified in
  statement (over `ℝ` and `ℂ`, `contDiff_Lpi_twistEquiv_shift` follows from Beuzart-Plessis
  Lemma 1.5.3(ii), Lemma 2.3.1(ii), and Prop. 7.1.1 via elliptic regularization, and
  `inner_LpiSandwichOn` is the basis-free definition of `S L_π T`).
* `GGPData.LpiSandwichOn`, `contDiff_LpiOp_smul_section_shift`, `exists_lpiSandwichSection`:
  non-archimedean finite-rank formulation via `K'`-bi-invariant operators; over `ℝ` and `ℂ`, the
  counterpart is Beuzart-Plessis Lemma 7.2.2(iii), p. 164, on `End(π)^∞ ≅ π^∞ ⊗̂_p \overline{π^∞}`
  with the strong topology.
-/

open MeasureTheory Topology Filter Module
open scoped InnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace GSpinGGP

/-! ## 1. Generic sesquilinear sandwich algebra on a finite-dimensional subspace -/

section SandwichAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- `Φ` is sesquilinear on `W`: linear in the first slot, conjugate-linear in the second. -/
structure IsSesqOn (Φ : H → H → ℂ) (W : Submodule ℂ H) : Prop where
  add_left : ∀ a₁ ∈ W, ∀ a₂ ∈ W, ∀ c ∈ W, Φ (a₁ + a₂) c = Φ a₁ c + Φ a₂ c
  add_right : ∀ a ∈ W, ∀ c₁ ∈ W, ∀ c₂ ∈ W, Φ a (c₁ + c₂) = Φ a c₁ + Φ a c₂
  smul_left : ∀ (c : ℂ) (x y : H), Φ (c • x) y = c * Φ x y
  smul_right : ∀ (c : ℂ) (x y : H), Φ x (c • y) = conj c * Φ x y

/-- `S L_Φ T = ∑ᵢ ∑ⱼ Φ(bⱼ, bᵢ) • (⟪bⱼ, T ·⟫ • S bᵢ)` in an orthonormal basis of `W`. -/
def sandwichOn (Φ : H → H → ℂ) (W : Submodule ℂ H) [FiniteDimensional ℂ W] (S T : H →L[ℂ] H) :
    H →L[ℂ] H :=
  let b := stdOrthonormalBasis ℂ ↥W
  ∑ i, ∑ j, Φ (b j : H) (b i : H) • ((innerSL ℂ (b j : H) ∘L T).smulRight (S (b i : H)))

theorem sandwichOn_apply (Φ : H → H → ℂ) (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (S T : H →L[ℂ] H) (v : H) :
    sandwichOn Φ W S T v = ∑ i, ∑ j,
      Φ (stdOrthonormalBasis ℂ ↥W j : H) (stdOrthonormalBasis ℂ ↥W i : H) •
        ⟪(stdOrthonormalBasis ℂ ↥W j : H), T v⟫_ℂ • S (stdOrthonormalBasis ℂ ↥W i : H) := by
  simp [sandwichOn]

theorem comp_sandwichOn (Φ : H → H → ℂ) (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (R S T : H →L[ℂ] H) : R ∘L sandwichOn Φ W S T = sandwichOn Φ W (R ∘L S) T := by
  ext v; simp [sandwichOn_apply, map_sum]

theorem sandwichOn_comp (Φ : H → H → ℂ) (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (R S T : H →L[ℂ] H) : sandwichOn Φ W S T ∘L R = sandwichOn Φ W S (T ∘L R) := by
  ext v; simp [sandwichOn_apply]

/-- `Φ(x, ·)` is represented on `W` by `∑ᵢ Φ(x, bᵢ) • bᵢ`, for any orthonormal basis of `W`. -/
theorem IsSesqOn.eq_inner {Φ : H → H → ℂ} {W : Submodule ℂ H} (h : IsSesqOn Φ W) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ ↥W) {x y : H} (hx : x ∈ W) (hy : y ∈ W) :
    Φ x y = ⟪y, ∑ i, Φ x (b i : H) • (b i : H)⟫_ℂ := by
  let f : ↥W →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun y => Φ x y
      map_add' := fun a c => h.add_right x hx a a.property c c.property
      map_smul' := fun c y => h.smul_right c x y }
  calc Φ x y = f (∑ i, b.repr ⟨y, hy⟩ i • b i) := by rw [b.sum_repr]; rfl
    _ = ∑ i, conj ⟪(b i : H), y⟫_ℂ * Φ x (b i : H) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smulₛₗ, b.repr_apply_apply]; rfl
    _ = _ := by simp only [inner_sum, inner_smul_right, inner_conj_symm, mul_comm]

/-- `Φ(x, y) = ∑ⱼ ⟪bⱼ, x⟫ Φ(bⱼ, y)` for `x, y ∈ W` and any orthonormal basis of `W`. -/
theorem IsSesqOn.apply_eq_sum_left {Φ : H → H → ℂ} {W : Submodule ℂ H} (h : IsSesqOn Φ W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ ↥W) {x y : H} (hx : x ∈ W) (hy : y ∈ W) :
    Φ x y = ∑ j, ⟪(b j : H), x⟫_ℂ * Φ (b j : H) y := by
  let f : ↥W →ₗ[ℂ] ℂ :=
    { toFun := fun x => Φ x y
      map_add' := fun a c => h.add_left a a.property c c.property _ hy
      map_smul' := fun c x => h.smul_left c x _ }
  calc Φ x y = f (∑ j, b.repr ⟨x, hx⟩ j • b j) := by rw [b.sum_repr]; rfl
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, b.repr_apply_apply]; rfl

/-- The value of `S L_Φ T` in the standard orthonormal basis of `W`: the double sum collapses. -/
theorem IsSesqOn.sandwichOn_apply_std {Φ : H → H → ℂ} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (h : IsSesqOn Φ W) {S T : H →L[ℂ] H} (hT : ∀ v, T v ∈ W) (v : H) :
    sandwichOn Φ W S T v = ∑ i, Φ (T v) (stdOrthonormalBasis ℂ ↥W i : H) •
      S (stdOrthonormalBasis ℂ ↥W i : H) := by
  rw [sandwichOn_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.apply_eq_sum_left (stdOrthonormalBasis ℂ ↥W) (hT v)
    (stdOrthonormalBasis ℂ ↥W i).property, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]

/-- **The trace of the sandwich**: `Tr(S L_Φ T) = ∑ᵢ Φ(T S bᵢ, bᵢ)` in the standard orthonormal
basis of `W`, when `T` maps into `W`. -/
theorem IsSesqOn.hilbertTrace_sandwichOn [CompleteSpace H] {Φ : H → H → ℂ} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (h : IsSesqOn Φ W) {S T : H →L[ℂ] H} (hT : ∀ v, T v ∈ W) :
    hilbertTrace (sandwichOn Φ W S T) = ∑ i, Φ (T (S (stdOrthonormalBasis ℂ ↥W i : H)))
      (stdOrthonormalBasis ℂ ↥W i : H) := by
  let b := stdOrthonormalBasis ℂ ↥W
  let f := fun i => ∑ j, Φ (b j : H) (b i : H) • (innerSL ℂ (b j : H) ∘L T)
  have hf (i) (v : H) : f i v = Φ (T v) (b i : H) := by
    rw [h.apply_eq_sum_left b (hT v) (b i).property]
    simp [f, mul_comm]
  refine ((hasSum_hilbertTrace_of_hasSum (f := f) (y := fun i => S (b i : H)) .of_finite
    fun v => ?_).unique (hasSum_fintype _)).trans (Finset.sum_congr rfl fun i _ => hf i _)
  simp only [hf, h.sandwichOn_apply_std hT v]
  exact hasSum_fintype _

/-- **Basis-free characterization** of `S L_Φ T`: `⟪w, (S L_Φ T) v⟫ = Φ(T v, S* w)`. -/
theorem IsSesqOn.inner_sandwichOn [CompleteSpace H] {Φ : H → H → ℂ} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (h : IsSesqOn Φ W) {S T : H →L[ℂ] H}
    (hS : ∀ v, ContinuousLinearMap.adjoint S v ∈ W) (hT : ∀ v, T v ∈ W) (v w : H) :
    ⟪w, sandwichOn Φ W S T v⟫_ℂ = Φ (T v) (ContinuousLinearMap.adjoint S w) := by
  let b := stdOrthonormalBasis ℂ ↥W
  rw [h.sandwichOn_apply_std hT v, h.eq_inner b (hT v) (hS w), inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]

/-- **Independence of the ambient subspace `W`** for `S L_Φ T`. -/
theorem IsSesqOn.sandwichOn_indep [CompleteSpace H] {Φ : H → H → ℂ} {W W' : Submodule ℂ H}
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ W']
    (h : IsSesqOn Φ W) (h' : IsSesqOn Φ W') {S T : H →L[ℂ] H}
    (hS : ∀ v, ContinuousLinearMap.adjoint S v ∈ W) (hT : ∀ v, T v ∈ W)
    (hS' : ∀ v, ContinuousLinearMap.adjoint S v ∈ W') (hT' : ∀ v, T v ∈ W') :
    sandwichOn Φ W S T = sandwichOn Φ W' S T :=
  ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
    rw [h.inner_sandwichOn hS hT, h'.inner_sandwichOn hS' hT']

/-- **Naturality.** If `A` carries `W` into `W₂`, `B` carries `W₂` into `W`, `B` is the adjoint of
`A` there, and `A` intertwines `(S, S₂)`, then `A (∑ᵢ Φ(x, bᵢ) • S bᵢ) = ∑ⱼ Φ₂(A x, b₂ j) • S₂ b₂ j`
in arbitrary orthonormal bases. -/
theorem IsSesqOn.map_sum_smul {Φ : H → H → ℂ} {Φ₂ : H₂ → H₂ → ℂ} {W : Submodule ℂ H}
    {W₂ : Submodule ℂ H₂} (h : IsSesqOn Φ W) (h₂ : IsSesqOn Φ₂ W₂)
    {ι ι₂ : Type*} [Fintype ι] [Fintype ι₂]
    (b : OrthonormalBasis ι ℂ ↥W) (b₂ : OrthonormalBasis ι₂ ℂ ↥W₂)
    (A : H →L[ℂ] H₂) (B : H₂ → H) (hA : ∀ w ∈ W, A w ∈ W₂) (hB : ∀ w ∈ W₂, B w ∈ W)
    (hAB : ∀ x ∈ W, ∀ y ∈ W₂, ⟪y, A x⟫_ℂ = ⟪B y, x⟫_ℂ)
    (hΦ : ∀ x ∈ W, ∀ y ∈ W₂, Φ₂ (A x) y = Φ x (B y))
    {S : H →L[ℂ] H} {S₂ : H₂ →L[ℂ] H₂} (hS : ∀ w, A (S w) = S₂ (A w)) {x : H} (hx : x ∈ W) :
    A (∑ i, Φ x (b i : H) • S (b i : H)) = ∑ j, Φ₂ (A x) (b₂ j : H₂) • S₂ (b₂ j : H₂) := by
  have hr : ∑ i, Φ x (b i : H) • (b i : H) ∈ W :=
    W.sum_mem fun i _ => W.smul_mem _ (b i).property
  have hr₂ : ∑ j, Φ₂ (A x) (b₂ j : H₂) • (b₂ j : H₂) ∈ W₂ :=
    W₂.sum_mem fun j _ => W₂.smul_mem _ (b₂ j).property
  have key : A (∑ i, Φ x (b i : H) • (b i : H)) =
      ∑ j, Φ₂ (A x) (b₂ j : H₂) • (b₂ j : H₂) := by
    refine congrArg Subtype.val (ext_inner_left ℂ (x := (⟨_, hA _ hr⟩ : ↥W₂))
      (y := ⟨_, hr₂⟩) fun y => ?_)
    change ⟪(y : H₂), A (∑ i, Φ x (b i : H) • (b i : H))⟫_ℂ =
      ⟪(y : H₂), ∑ j, Φ₂ (A x) (b₂ j : H₂) • (b₂ j : H₂)⟫_ℂ
    rw [hAB _ hr _ y.property, ← h.eq_inner b hx (hB _ y.property),
      ← h₂.eq_inner b₂ (hA _ hx) y.property, hΦ _ hx _ y.property]
  calc _ = S₂ (A (∑ i, Φ x (b i : H) • (b i : H))) := by simp only [map_sum, map_smul, hS]
    _ = _ := by rw [key]; simp only [map_sum, map_smul]

/-- Independence of the orthonormal basis: `map_sum_smul` for `A = id`. -/
theorem IsSesqOn.sandwichOn_apply_eq_sum {Φ : H → H → ℂ} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (h : IsSesqOn Φ W) {S T : H →L[ℂ] H} (hT : ∀ v, T v ∈ W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ ↥W) (v : H) :
    sandwichOn Φ W S T v = ∑ i, Φ (T v) (b i : H) • S (b i : H) :=
  (h.sandwichOn_apply_std hT v).trans <|
    h.map_sum_smul h (stdOrthonormalBasis ℂ ↥W) b (.id ℂ H) id (S := S) (S₂ := S)
      (fun _ => id) (fun _ => id) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (hT v)

/-- Intertwining naturality for `sandwichOn`. -/
theorem IsSesqOn.comp_sandwichOn_of_intertwines {Φ : H → H → ℂ} {Φ₂ : H₂ → H₂ → ℂ}
    {W : Submodule ℂ H} {W₂ : Submodule ℂ H₂} [FiniteDimensional ℂ W] [FiniteDimensional ℂ W₂]
    (h : IsSesqOn Φ W) (h₂ : IsSesqOn Φ₂ W₂)
    (A : H →L[ℂ] H₂) (B : H₂ → H) (hA : ∀ w ∈ W, A w ∈ W₂) (hB : ∀ w ∈ W₂, B w ∈ W)
    (hAB : ∀ x ∈ W, ∀ y ∈ W₂, ⟪y, A x⟫_ℂ = ⟪B y, x⟫_ℂ)
    (hΦ : ∀ x ∈ W, ∀ y ∈ W₂, Φ₂ (A x) y = Φ x (B y))
    {S T : H →L[ℂ] H} {S₂ T₂ : H₂ →L[ℂ] H₂} (hS : A ∘L S = S₂ ∘L A) (hT : A ∘L T = T₂ ∘L A)
    (hTW : ∀ v, T v ∈ W) (hT₂W : ∀ v, T₂ v ∈ W₂) :
    A ∘L sandwichOn Φ W S T = sandwichOn Φ₂ W₂ S₂ T₂ ∘L A := by
  ext v
  have hTv : T₂ (A v) = A (T v) := (DFunLike.congr_fun hT v).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.sandwichOn_apply_std hTW,
    h₂.sandwichOn_apply_std hT₂W, hTv]
  exact h.map_sum_smul h₂ _ _ A B hA hB hAB hΦ (DFunLike.congr_fun hS) (hTW v)

end SandwichAlgebra

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 2. Central character and membership in `𝒞^w` on `L.chiSlice` -/

namespace ParIndData

variable {d : GGPData F} (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- Matrix coefficients of `i_P^G(σ_{iν})` for `ν ∈ L.chiSlice` are `χ⁻¹`-equivariant. -/
private theorem isChiEquivariant_matCoeff_of_mem_chiSlice {χ : CentralCharOn d}
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice) (e e' : (d.parInd (D.unramTwist L hL ν)).H) :
    IsChiEquivariant d χ (d.matCoeff (d.parInd (D.unramTwist L hL ν)) e e') := by
  intro a g
  have hcc := ParIndData.hasCentralChar_of_mem_chiSlice (hL := hL) hχ hν a
  have h3 : (d.parInd (D.unramTwist L hL ν)).ρ ((a : ↥d.G) * g) e' =
      ((χ.toHom a : Circle) : ℂ) • (d.parInd (D.unramTwist L hL ν)).ρ g e' := by
    rw [map_mul, hcc]
    rfl
  rw [matCoeff, h3, inner_smul_left, ← Circle.coe_inv_eq_conj]
  rfl

/-- Matrix coefficients of `f, f' ∈ D.preFix K'` in the compact picture lie in
`𝒞^w(A_G(F)\G(F), χ⁻¹)` for all `ν ∈ L.chiSlice`. -/
private theorem matCoeff_twistEquiv_coe_mem_weakSchwartzChi {χ : CentralCharOn d}
    (IW : d.IwasawaDatum) (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {f f' : D.Pre} (hf : f ∈ D.preFix K') (hf' : f' ∈ D.preFix K')
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice) :
    d.matCoeff (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν (f : D.Hil)) (D.twistEquiv L hL ν (f' : D.Hil)) ∈
      d.WeakSchwartzChi χ IW := by
  obtain ⟨K'', hK''o, _, _, _, hfix⟩ := D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have hfK : (f : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f : D.Hil) = (f : D.Hil); rw [rho_coe, hf k hk]
  have hf'K : (f' : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f' : D.Hil) = (f' : D.Hil); rw [rho_coe, hf' k hk]
  obtain ⟨C, _, hbd⟩ :=
    D.exists_norm_iteratedFDeriv_matCoeff_aMGDual_shift_coe_le L hL IW hσ hK'o 0
  refine mem_weakSchwartzChi_of_isOpen hK''o
    (d.isBiInvariant_matCoeff (hfix ν _ hfK) (hfix ν _ hf'K))
    (D.isChiEquivariant_matCoeff_of_mem_chiSlice L hL hχ hν _ _) (n := 0) ?_
  refine hasWeakGrowth_iff.2 ⟨C * ‖f‖ * ‖f'‖, fun g => ?_⟩
  have h0 := hbd f hf f' hf' ν 0 g
  rw [norm_iteratedFDeriv_zero, ZeroMemClass.coe_zero, add_zero, pow_zero, mul_one] at h0
  exact h0.trans_eq (by ring)

/-- Matrix coefficients of `K'`-fixed vectors in the compact picture lie in
`𝒞^w(A_G(F)\G(F), χ⁻¹)` for all `ν ∈ L.chiSlice` when `σ` is admissible. -/
theorem matCoeff_twistEquiv_mem_weakSchwartzChi {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G)) (hK'c : IsCompact (K' : Set ↥d.G))
    {e e' : (d.parInd D).H} (he : e ∈ fixedSpace (d.parInd D) K')
    (he' : e' ∈ fixedSpace (d.parInd D) K') {ν : L.aMDual} (hν : ν ∈ L.chiSlice) :
    d.matCoeff (d.parInd (D.unramTwist L hL ν))
      (D.twistEquiv L hL ν e) (D.twistEquiv L hL ν e') ∈
      d.WeakSchwartzChi χ IW :=
  D.of_preFix_pair
    (fun (u v : D.Hil) =>
      d.matCoeff (d.parInd (D.unramTwist L hL ν))
        (D.twistEquiv L hL ν u) (D.twistEquiv L hL ν v) ∈ d.WeakSchwartzChi χ IW)
    hσ_adm hK'o hK'c
    (fun _ hf _ hf' => D.matCoeff_twistEquiv_coe_mem_weakSchwartzChi L hL IW hσ hχ hK'o hf hf' hν)
    he he'

/-- Pull back a `K'`-fixed vector of `π_ν` to `(i_P^G(σ))^{K'}` via `U_ν⁻¹` when `compactRho`
agrees with `ρ` on `K'`. -/
private lemma twistEquiv_symm_mem_fixedSpace {ν : L.aMDual} {K' : Subgroup ↥d.G}
    (hcomm : ∀ k ∈ K', D.compactRho L hL ν k = (d.parInd D).ρ k)
    {v : (d.parInd (D.unramTwist L hL ν)).H}
    (hv : ∀ k ∈ K', (d.parInd (D.unramTwist L hL ν)).ρ k v = v) :
    (D.twistEquiv L hL ν).symm v ∈ fixedSpace (d.parInd D) K' := fun k hk => by
  rw [← hcomm k hk, ParIndData.compactRho_apply,
    (D.twistEquiv L hL ν).apply_symm_apply, hv k hk]

/-- All smooth matrix coefficients of `π_ν = i_P^G(σ_{iν})` lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)` for
every `ν ∈ L.chiSlice`. -/
theorem matCoeff_unramTwist_mem_weakSchwartzChi {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice)
    {e e' : (d.parInd (D.unramTwist L hL ν)).H}
    (he : e ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)))
    (he' : e' ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν))) :
    d.matCoeff (d.parInd (D.unramTwist L hL ν)) e e' ∈ d.WeakSchwartzChi χ IW := by
  rw [localSmoothVectors_of_isUltrametricDist] at he he'
  obtain ⟨U₁, hU₁, h₁⟩ := (mem_smoothVectors_iff _).1 he
  obtain ⟨U₂, hU₂, h₂⟩ := (mem_smoothVectors_iff _).1 he'
  obtain ⟨K₁, hK₁o, _, hK₁⟩ := D.exists_compactRho_eq L hL
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K', hK'o, hK'c, hK'le⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (((hU₁.inter hU₂).inter hK₁o).mem_nhds ⟨⟨U₁.one_mem, U₂.one_mem⟩, K₁.one_mem⟩)
  have hcomm : ∀ k ∈ K', D.compactRho L hL ν k = (d.parInd D).ρ k :=
    fun k hk => hK₁ ν k (hK'le hk).2
  have heK := D.twistEquiv_symm_mem_fixedSpace L hL hcomm fun k hk => h₁ k (hK'le hk).1.1
  have he'K := D.twistEquiv_symm_mem_fixedSpace L hL hcomm fun k hk => h₂ k (hK'le hk).1.2
  have hmem := D.matCoeff_twistEquiv_mem_weakSchwartzChi L hL IW hσ_adm hσ hχ hK'o hK'c
    heK he'K hν
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hmem

/-! ## 3. Smoothness of `x ↦ 𝓛_{π_{ν₀+x}}(e, e')` and rank-≤-1 propagation -/

private lemma iteratedFDeriv_mul_const_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {c : ℂ} {x : E} {i : ℕ} (hf : ContDiff ℝ ∞ f) :
    iteratedFDeriv ℝ i (fun y => f y * c) x = c • iteratedFDeriv ℝ i f x := by
  have h1 : (fun y => f y * c) = fun y => c • f y := by
    funext y; rw [smul_eq_mul, mul_comm]
  rw [h1, iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp))]

/-- Continuity (hence strong measurability) of the `i`-th derivative of the truncated integrand
`q ↦ coeff x (out q) * ξ(out q)` on `H(F)/A_{G,H}(F)`. -/
private theorem aestronglyMeasurable_ftaylorSeries_matCoeff_xi {χ : CentralCharOn d}
    (ψ : NontrivialAddChar F)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K'' : Subgroup ↥d.G} (hK''o : IsOpen (K'' : Set ↥d.G))
    {f f' : D.Pre} {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice)
    (hbi : ∀ x : ↥L.aMGDual, IsBiInvariant K''
      (d.matCoeff (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) (f : D.Hil)) (D.twistEquiv L hL (ν₀ + x) (f' : D.Hil))))
    (S : Set d.HmodAGH) (x : ↥L.aMGDual) (i : ℕ) :
    AEStronglyMeasurable (fun q : d.HmodAGH => ftaylorSeries ℝ (fun y : ↥L.aMGDual =>
      d.matCoeff (d.parInd (D.unramTwist L hL (ν₀ + y)))
        (D.twistEquiv L hL (ν₀ + y) (f : D.Hil)) (D.twistEquiv L hL (ν₀ + y) (f' : D.Hil))
        (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q)) x i)
      ((Measure.haar : Measure d.HmodAGH).restrict S) := by
  -- Step 1: establish continuity and `A_{G,H}(F)`-invariance of the `i`-th derivative on `H(F)`.
  let coeff : ↥L.aMGDual → ↥d.G → ℂ := fun y g =>
    d.matCoeff (d.parInd (D.unramTwist L hL (ν₀ + y)))
      (D.twistEquiv L hL (ν₀ + y) (f : D.Hil)) (D.twistEquiv L hL (ν₀ + y) (f' : D.Hil)) g
  have hmem_slice : ∀ y : ↥L.aMGDual, ν₀ + y ∈ L.chiSlice := fun y =>
    L.chiSlice.add_mem hν₀ (L.aMGDual_le_chiSlice y.property)
  have hcd : ∀ g : ↥d.G, ContDiff ℝ ∞ fun y : ↥L.aMGDual => coeff y g := fun g =>
    (D.contDiff_matCoeff_twistEquiv_coe L hL f f' g).comp
      (contDiff_const.add L.aMGDual.subtypeL.contDiff)
  have hcont_H : Continuous fun h : ↥d.H =>
      iteratedFDeriv ℝ i (fun y : ↥L.aMGDual => coeff y (h : ↥d.H)) x :=
    (isLocallyConstant_of_mul_right_invariant (K := K''.subgroupOf d.H)
      (hK''o.preimage continuous_subtypeVal) fun h u hu => by
        congr 1; funext y; exact (hbi y u hu h).2).continuous
  have hinv_H : ∀ (h a : ↥d.H), a ∈ d.AGHinH →
      iteratedFDeriv ℝ i (fun y : ↥L.aMGDual => coeff y ((h * a : ↥d.H) : ↥d.G)) x =
        iteratedFDeriv ℝ i (fun y : ↥L.aMGDual => coeff y (h : ↥d.H)) x := fun h a ha => by
    congr 1; funext y
    have haAG : (a : ↥d.G) ∈ d.AG := d.AGH_le_AG (Subgroup.mem_subgroupOf.1 ha)
    have hcomm : (h : ↥d.G) * (a : ↥d.G) = (a : ↥d.G) * (h : ↥d.G) :=
      Subgroup.mem_center_iff.1 (d.AG_le_center haAG) h
    change coeff y ((h : ↥d.G) * (a : ↥d.G)) = coeff y (h : ↥d.G)
    rw [hcomm]
    dsimp only [coeff]
    rw [D.isChiEquivariant_matCoeff_of_mem_chiSlice L hL hχ (hmem_slice y) _ _
        ⟨a, haAG⟩ (h : ↥d.G),
      χ.trivial_AGH _ (Subgroup.mem_subgroupOf.1 ha), inv_one, Circle.coe_one, one_mul]
  -- Step 2: descend both the derivative and `ξ` to continuous functions on `H(F)/A_{G,H}(F)`.
  have hcont_Q : Continuous fun q : d.HmodAGH =>
      iteratedFDeriv ℝ i (fun y : ↥L.aMGDual => coeff y (Quotient.out q : ↥d.H)) x :=
    continuous_comp_out_of_invariant _ hcont_H hinv_H
  have hxi_Q : Continuous fun q : d.HmodAGH => d.xi ψ.toAddChar (Quotient.out q) :=
    continuous_comp_out_of_invariant _ (d.continuous_xi ψ) fun h a ha => by
      rw [d.xi_mul, d.xi_eq_one_of_mem_AGH' ψ.toAddChar a (Subgroup.mem_subgroupOf.1 ha), mul_one]
  -- Step 3: pull the constant factor `ξ(out q)` out of `ftaylorSeries` and conclude.
  have hsmul : (fun q : d.HmodAGH => ftaylorSeries ℝ (fun y : ↥L.aMGDual =>
      coeff y (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q)) x i) =
      fun q => d.xi ψ.toAddChar (Quotient.out q) •
        iteratedFDeriv ℝ i (fun y : ↥L.aMGDual => coeff y (Quotient.out q : ↥d.H)) x := by
    funext q
    exact iteratedFDeriv_mul_const_right (hcd (Quotient.out q : ↥d.H))
  rw [hsmul]
  exact (hxi_Q.smul hcont_Q).aestronglyMeasurable

/-- **Smoothness of `x ↦ 𝓛_{π_{ν₀+x}}(U_{ν₀+x} f, U_{ν₀+x} f')`** along `(a_M^G)^*` at any base
point `ν₀ ∈ L.chiSlice` for `f, f' ∈ D.preFix K'` (Thesis Lemma 9.2.3(i); Beuzart-Plessis,
Lemma 7.2.2(i), pp. 163–164). -/
private theorem contDiff_Lpi_twistEquiv_shift_coe {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {f f' : D.Pre} (hf : f ∈ D.preFix K') (hf' : f' ∈ D.preFix K')
    {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice) :
    ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) (f : D.Hil)) (D.twistEquiv L hL (ν₀ + x) (f' : D.Hil)) := by
  -- Step 1: obtain a single compact open `K''` and truncation radius `c₀` independent of `x`.
  have hmem_slice : ∀ x : ↥L.aMGDual, ν₀ + x ∈ L.chiSlice := fun x =>
    L.chiSlice.add_mem hν₀ (L.aMGDual_le_chiSlice x.property)
  obtain ⟨K'', hK''o, hK''c, _, _, hfix⟩ := D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have hfK : (f : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f : D.Hil) = (f : D.Hil); rw [rho_coe, hf k hk]
  have hf'K : (f' : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f' : D.Hil) = (f' : D.Hil); rw [rho_coe, hf' k hk]
  have hbi : ∀ x : ↥L.aMGDual, IsBiInvariant K''
      (d.matCoeff (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) (f : D.Hil)) (D.twistEquiv L hL (ν₀ + x) (f' : D.Hil))) :=
    fun x => d.isBiInvariant_matCoeff (hfix (ν₀ + x) _ hfK) (hfix (ν₀ + x) _ hf'K)
  obtain ⟨c₀, _, htrunc⟩ := d.exists_xiIntegral_eq_xiTrunc ψ K'' hK''o hK''c
  let S : Set d.HmodAGH := {q : d.HmodAGH | ‖d.lam (Quotient.out q)‖ ≤ c₀}
  -- Rewrite `Lpi` as a fixed set integral over `S`.
  let coeff : ↥L.aMGDual → ↥d.G → ℂ := fun x g =>
    d.matCoeff (d.parInd (D.unramTwist L hL (ν₀ + x)))
      (D.twistEquiv L hL (ν₀ + x) (f : D.Hil)) (D.twistEquiv L hL (ν₀ + x) (f' : D.Hil)) g
  let F_int : ↥L.aMGDual → d.HmodAGH → ℂ := fun x q =>
    coeff x (Quotient.out q : ↥d.H) * d.xi ψ.toAddChar (Quotient.out q)
  have heq : (fun x : ↥L.aMGDual => d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
      (D.twistEquiv L hL (ν₀ + x) (f : D.Hil)) (D.twistEquiv L hL (ν₀ + x) (f' : D.Hil))) =
      fun x => ∫ q, F_int x q ∂((Measure.haar : Measure d.HmodAGH).restrict S) := by
    funext x
    exact htrunc χ IW _
      (D.matCoeff_twistEquiv_coe_mem_weakSchwartzChi L hL IW hσ hχ hK'o hf hf' (hmem_slice x))
      (hbi x) c₀ le_rfl
  rw [heq]
  -- Step 2: collect uniform derivative bounds and integrable majorants on `S`.
  have hcd : ∀ g : ↥d.G, ContDiff ℝ ∞ fun x : ↥L.aMGDual => coeff x g := fun g =>
    (D.contDiff_matCoeff_twistEquiv_coe L hL f f' g).comp
      (contDiff_const.add L.aMGDual.subtypeL.contDiff)
  choose C hC0 hCbd using fun n : ℕ =>
    D.exists_norm_iteratedFDeriv_matCoeff_aMGDual_shift_coe_le L hL IW hσ hK'o n
  choose B hBint _ hBle using fun n : ℕ => exists_integrable_majorant (d := d) IW n c₀
  let bound : ℕ → d.HmodAGH → ℝ := fun n q => (C n * ‖f‖ * ‖f'‖) * B n q
  -- Step 3: differentiate under the integral sign (`hasFTaylorSeriesUpToOn_integral_of_le_bound`).
  have hts : HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω)
      (fun x : ↥L.aMGDual => ∫ q, F_int x q ∂((Measure.haar : Measure d.HmodAGH).restrict S))
      (fun x n => ∫ q, ftaylorSeries ℝ (fun y => F_int y q) x n
        ∂((Measure.haar : Measure d.HmodAGH).restrict S)) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound) isOpen_univ
      (fun x _ i _ =>
        D.aestronglyMeasurable_ftaylorSeries_matCoeff_xi L hL ψ hχ hK''o hν₀ hbi S x i)
      ?_ (fun i _ => ((hBint i).const_mul (C i * ‖f‖ * ‖f'‖)).integrableOn)
      (Eventually.of_forall fun q =>
        hasFTaylorSeriesUpToOn_univ_iff.2 ((hcd _).mul contDiff_const).ftaylorSeries)
    have hS : MeasurableSet S :=
      (isClosed_le d.continuous_lam_out.norm continuous_const).measurableSet
    refine ae_restrict_of_forall_mem hS fun q hq x _ i _ => ?_
    change ‖iteratedFDeriv ℝ i (fun y => coeff y (Quotient.out q : ↥d.H) *
      d.xi ψ.toAddChar (Quotient.out q)) x‖ ≤ bound i q
    rw [iteratedFDeriv_mul_const_right (hcd (Quotient.out q : ↥d.H)), norm_smul,
      xi, Circle.norm_coe, one_mul]
    calc ‖iteratedFDeriv ℝ i (fun y : ↥L.aMGDual => coeff y (Quotient.out q : ↥d.H)) x‖
        ≤ C i * ‖f‖ * ‖f'‖ * IW.xiHC (Quotient.out q : ↥d.H) *
            d.logNormModAG (Quotient.out q : ↥d.H) ^ i := hCbd i f hf f' hf' ν₀ x _
      _ = (C i * ‖f‖ * ‖f'‖) * (IW.xiHC (Quotient.out q : ↥d.H) *
            d.logNormModAG (Quotient.out q : ↥d.H) ^ i) := by ring
      _ ≤ (C i * ‖f‖ * ‖f'‖) * B i q :=
          mul_le_mul_of_nonneg_left (hBle i q hq)
            (mul_nonneg (mul_nonneg (hC0 i) (norm_nonneg f)) (norm_nonneg f'))
  exact contDiffOn_univ.1 hts.contDiffOn

/-- **Smoothness of `x ↦ 𝓛_{π_{ν₀+x}}(U_{ν₀+x} e, U_{ν₀+x} e')`** along `(a_M^G)^*` at any base
point `ν₀ ∈ L.chiSlice` for smooth vectors `e, e' ∈ (i_P^G(σ))^∞` (Thesis Lemma 9.2.3(i);
Beuzart-Plessis, Lemma 7.2.2(i), pp. 163–164). -/
theorem contDiff_Lpi_twistEquiv_shift {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {e e' : (d.parInd D).H} (he : e ∈ localSmoothVectors F (d.parInd D))
    (he' : e' ∈ localSmoothVectors F (d.parInd D))
    {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice) :
    ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) e) (D.twistEquiv L hL (ν₀ + x) e') := by
  rw [localSmoothVectors_of_isUltrametricDist] at he he'
  obtain ⟨U₁, hU₁, h₁⟩ := (mem_smoothVectors_iff _).1 he
  obtain ⟨U₂, hU₂, h₂⟩ := (mem_smoothVectors_iff _).1 he'
  have : TotallyDisconnectedSpace ↥d.G := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K', hK'o, hK'c, hK'le⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    ((hU₁.inter hU₂).mem_nhds ⟨U₁.one_mem, U₂.one_mem⟩)
  have heK : e ∈ fixedSpace (d.parInd D) K' := fun k hk => h₁ k (hK'le hk).1
  have he'K : e' ∈ fixedSpace (d.parInd D) K' := fun k hk => h₂ k (hK'le hk).2
  exact D.of_preFix_pair
    (fun (u v : D.Hil) => ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) u) (D.twistEquiv L hL (ν₀ + x) v))
    hσ_adm hK'o hK'c
    (fun f hf f' hf' => D.contDiff_Lpi_twistEquiv_shift_coe L hL ψ IW hσ hχ hK'o hf hf' hν₀)
    heK he'K

/-- **Rank at most one at every point of a connected slice from a dense subset** (Thesis
Lemma 9.2.3(ii); Beuzart-Plessis Lemma 7.2.2(ii), p. 164): if `𝓛_{π_{ν₀+x}}` satisfies the
rank-at-most-one identity on smooth vectors for `x` in a dense subset `U ⊆ (a_M^G)^*`, then it
satisfies the identity at every `ν₀ + x` (`x ∈ (a_M^G)^*`). -/
theorem Lpi_mul_Lpi_of_dense_rank_le_one {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice) {U : Set ↥L.aMGDual} (hU : Dense U)
    (hrank : ∀ x ∈ U,
      ∀ a ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x))),
      ∀ b ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x))),
      ∀ c ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x))),
      ∀ e ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x))),
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x))) a b *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x))) c e =
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x))) a e *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x))) c b)
    (x₀ : ↥L.aMGDual)
    {a b c e : (d.parInd (D.unramTwist L hL (ν₀ + x₀))).H}
    (ha : a ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀))))
    (hb : b ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀))))
    (hc : c ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀))))
    (he : e ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀)))) :
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) a b *
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) c e =
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) a e *
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) c b := by
  -- Step 1: intersect the open stabilizers of `a, b, c, e` with `K₁` (where `twistEquiv` commutes
  -- with the `K₁`-action) and pull `a, b, c, e` back to `π_0` via `U_{ν₀+x₀}⁻¹`.
  rw [localSmoothVectors_of_isUltrametricDist] at ha hb hc he
  obtain ⟨Ua, hUa, haU⟩ := (mem_smoothVectors_iff _).1 ha
  obtain ⟨Ub, hUb, hbU⟩ := (mem_smoothVectors_iff _).1 hb
  obtain ⟨Uc, hUc, hcU⟩ := (mem_smoothVectors_iff _).1 hc
  obtain ⟨Ue, hUe, heU⟩ := (mem_smoothVectors_iff _).1 he
  obtain ⟨K₁, hK₁o, _, hK₁⟩ := D.exists_compactRho_eq L hL
  let K'' : Subgroup ↥d.G := ((Ua ⊓ Ub) ⊓ (Uc ⊓ Ue)) ⊓ K₁
  have hK''o : IsOpen (K'' : Set ↥d.G) := ((hUa.inter hUb).inter (hUc.inter hUe)).inter hK₁o
  let U₀ := D.twistEquiv L hL (ν₀ + x₀)
  let a₀ := U₀.symm a; let b₀ := U₀.symm b; let c₀ := U₀.symm c; let e₀ := U₀.symm e
  have hcomm : ∀ k ∈ K'', D.compactRho L hL (ν₀ + x₀) k = (d.parInd D).ρ k :=
    fun k hk => hK₁ (ν₀ + x₀) k hk.2
  have ha₀ : a₀ ∈ fixedSpace (d.parInd D) K'' :=
    D.twistEquiv_symm_mem_fixedSpace L hL hcomm fun k hk => haU k hk.1.1.1
  have hb₀ : b₀ ∈ fixedSpace (d.parInd D) K'' :=
    D.twistEquiv_symm_mem_fixedSpace L hL hcomm fun k hk => hbU k hk.1.1.2
  have hc₀ : c₀ ∈ fixedSpace (d.parInd D) K'' :=
    D.twistEquiv_symm_mem_fixedSpace L hL hcomm fun k hk => hcU k hk.1.2.1
  have he₀ : e₀ ∈ fixedSpace (d.parInd D) K'' :=
    D.twistEquiv_symm_mem_fixedSpace L hL hcomm fun k hk => heU k hk.1.2.2
  -- Step 2: transported vectors `U_{ν₀+x} v₀` are smooth for every `x`, and each factor is
  -- continuous in `x` by `contDiff_Lpi_twistEquiv_shift`.
  have hsm0 : ∀ {v₀ : (d.parInd D).H}, v₀ ∈ fixedSpace (d.parInd D) K'' →
      v₀ ∈ localSmoothVectors F (d.parInd D) := fun hv₀ =>
    (localSmoothVectors_of_isUltrametricDist _).ge (fixedSpace_le_smoothVectors _ hK''o hv₀)
  have hsm_x : ∀ (x : ↥L.aMGDual) {v₀ : (d.parInd D).H}, v₀ ∈ fixedSpace (d.parInd D) K'' →
      D.twistEquiv L hL (ν₀ + x) v₀ ∈
        localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x))) := fun x {v₀} hv₀ => by
    refine (localSmoothVectors_of_isUltrametricDist _).ge (fixedSpace_le_smoothVectors _ hK''o
      fun k hk => ?_)
    rw [← D.twistEquiv_compactRho L hL (ν₀ + x) k v₀, hK₁ (ν₀ + x) k hk.2, hv₀ k hk]
  have hcont : ∀ {u₀ v₀ : (d.parInd D).H}, u₀ ∈ fixedSpace (d.parInd D) K'' →
      v₀ ∈ fixedSpace (d.parInd D) K'' →
      Continuous fun x : ↥L.aMGDual =>
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
          (D.twistEquiv L hL (ν₀ + x) u₀) (D.twistEquiv L hL (ν₀ + x) v₀) := fun hu₀ hv₀ =>
    (D.contDiff_Lpi_twistEquiv_shift L hL ψ IW hσ_adm hσ hχ (hsm0 hu₀) (hsm0 hv₀) hν₀).continuous
  -- Step 3: extend the rank-≤-1 identity from the dense set `U` to `x₀` by continuity.
  have heq : (fun x : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) a₀) (D.twistEquiv L hL (ν₀ + x) b₀) *
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) c₀) (D.twistEquiv L hL (ν₀ + x) e₀)) =
      fun x : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) a₀) (D.twistEquiv L hL (ν₀ + x) e₀) *
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) c₀) (D.twistEquiv L hL (ν₀ + x) b₀) :=
    ((hcont ha₀ hb₀).mul (hcont hc₀ he₀)).ext_on hU ((hcont ha₀ he₀).mul (hcont hc₀ hb₀))
      fun x hx => hrank x hx _ (hsm_x x ha₀) _ (hsm_x x hb₀) _ (hsm_x x hc₀) _ (hsm_x x he₀)
  have hval := congrFun heq x₀
  dsimp only [a₀, b₀, c₀, e₀, U₀] at hval
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hval

/-- Corollary of `Lpi_mul_Lpi_of_dense_rank_le_one`: if `m(π_{ν₀+x}) ≤ 1` on a dense subset
`U ⊆ (a_M^G)^*`, then `𝓛_{π_{ν₀+x}}` has rank at most one at every `ν₀ + x`.  Weak-Schwartz
membership of smooth matrix coefficients on the slice is supplied automatically by
`matCoeff_unramTwist_mem_weakSchwartzChi`. -/
theorem Lpi_mul_Lpi_of_dense_mult_le_one {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice) {U : Set ↥L.aMGDual} (hU : Dense U)
    (hm : ∀ x ∈ U, mult ψ d (d.parInd (D.unramTwist L hL (ν₀ + x))) ≤ 1)
    (x₀ : ↥L.aMGDual)
    {a b c e : (d.parInd (D.unramTwist L hL (ν₀ + x₀))).H}
    (ha : a ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀))))
    (hb : b ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀))))
    (hc : c ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀))))
    (he : e ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (ν₀ + x₀)))) :
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) a b *
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) c e =
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) a e *
    d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x₀))) c b :=
  D.Lpi_mul_Lpi_of_dense_rank_le_one L hL ψ IW hσ_adm hσ hχ hν₀ hU
    (fun x hx _ ha' _ hb' _ hc' _ he' =>
      d.Lpi_mul_Lpi_of_mem ψ IW
        (fun _ hu _ hv => D.matCoeff_unramTwist_mem_weakSchwartzChi L hL IW hσ_adm hσ hχ
          (L.chiSlice.add_mem hν₀ (L.aMGDual_le_chiSlice x.property)) hu hv)
        (hm x hx) ha' hb' hc' he')
    x₀ ha hb hc he

end ParIndData

/-! ## 4. The form `𝓛_π` on operators and the sandwich `S L_π T` -/

section Operators

variable (d : GGPData F) (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)

/-- Compatibility of `𝓛_π` with any bounded `G`-intertwiner `A : π → π'`:
`𝓛_{π'}(A v, w) = 𝓛_π(v, A* w)`. -/
theorem Lpi_adjoint {π π' : UnitaryRep ↥d.G} (A : π.H →L[ℂ] π'.H)
    (hA : ∀ g v, A (π.ρ g v) = π'.ρ g (A v)) (v : π.H) (w : π'.H) :
    d.Lpi χ ψ IW π' (A v) w = d.Lpi χ ψ IW π v (ContinuousLinearMap.adjoint A w) := by
  unfold Lpi
  congr 1
  funext g
  rw [d.matCoeff_eq_inner_inv, d.matCoeff_eq_inner_inv, ← hA g⁻¹ v,
    ContinuousLinearMap.adjoint_inner_left]

/-- **The form `𝓛_π` on operators** (Thesis §9.2; Beuzart-Plessis, Astérisque 418, §7.2, p. 162):
`𝓛_π(T) = ∫^*_{H(F)/A_{G,H}(F)} Tr(π(h⁻¹) T) ξ(h) dh`. -/
def LpiOp (π : UnitaryRep ↥d.G) (T : π.H →L[ℂ] π.H) : ℂ :=
  d.xiIntegral χ ψ IW (fun g => hilbertTrace (π.ρ g⁻¹ ∘L T))

/-- On a rank-one operator `T_{e, e'}(x) = ⟪e', x⟫ e`, `𝓛_π(T_{e, e'}) = 𝓛_π(e, e')`. -/
theorem LpiOp_smulRight (π : UnitaryRep ↥d.G) (e e' : π.H) :
    d.LpiOp χ ψ IW π ((innerSL ℂ e').smulRight e) = d.Lpi χ ψ IW π e e' := by
  unfold LpiOp Lpi
  congr 1
  funext g
  have hcomp : π.ρ g⁻¹ ∘L (innerSL ℂ e').smulRight e = (innerSL ℂ e').smulRight (π.ρ g⁻¹ e) := by
    ext v; simp
  rw [hcomp, hilbertTrace_innerSL_smulRight, d.matCoeff_eq_inner_inv]

/-- `𝓛_π(c T) = c 𝓛_π(T)`. -/
theorem LpiOp_smul (π : UnitaryRep ↥d.G) (c : ℂ) (T : π.H →L[ℂ] π.H) :
    d.LpiOp χ ψ IW π (c • T) = c * d.LpiOp χ ψ IW π T := by
  unfold LpiOp
  rw [← xiIntegral_smul]
  congr 1
  funext g
  rw [ContinuousLinearMap.comp_smul, hilbertTrace_smul]
  rfl

@[simp]
theorem LpiOp_zero (π : UnitaryRep ↥d.G) : d.LpiOp χ ψ IW π 0 = 0 := by
  simpa only [zero_smul, zero_mul] using d.LpiOp_smul χ ψ IW π 0 0

/-- **Hermitian symmetry on operators**: `𝓛_π(A*) = conj 𝓛_π(A)` for every bounded operator `A`
(Beuzart-Plessis, Astérisque 418, end of the proof of Lemma 7.2.2(v), p. 167, for `A = π(f)`; Thesis
Lemma 9.2.3(v)). No finiteness is needed: `Tr(π(g⁻¹) A*) = conj Tr(π(g) A)`, where both traces are
`0` when `A` is not nuclear, and both sides of the identity are `0` when `g ↦ Tr(π(g⁻¹) A)` is not
in `𝒞^w`. Over `ℝ` and `ℂ` the identity and this proof are the same. -/
theorem LpiOp_adjoint (π : UnitaryRep ↥d.G) (A : π.H →L[ℂ] π.H) :
    d.LpiOp χ ψ IW π (ContinuousLinearMap.adjoint A) = conj (d.LpiOp χ ψ IW π A) := by
  set φ : ↥d.G → ℂ := fun g => hilbertTrace (π.ρ g⁻¹ ∘L A) with hφ
  have h : (fun g => hilbertTrace (π.ρ g⁻¹ ∘L ContinuousLinearMap.adjoint A)) =
      fun g => star (φ g⁻¹) := funext fun g => by
    rw [hφ, ← hilbertTrace_comp_monoidHom,
      show π.ρ g⁻¹ = ContinuousLinearMap.adjoint (π.ρ g) from (π.isUnitary.adjoint_eq_inv g).symm,
      ← ContinuousLinearMap.adjoint_comp, hilbertTrace_adjoint]
    simp only [inv_inv]
    rfl
  rw [LpiOp, LpiOp, h]
  by_cases hmem : φ ∈ d.WeakSchwartzChi χ IW
  · exact d.xiIntegral_conj_inv ψ hmem
  · rw [d.xiIntegral_of_notMem ψ hmem, d.xiIntegral_of_notMem ψ fun h' => hmem ?_, map_zero]
    simpa only [inv_inv, star_star] using conj_inv_mem_weakSchwartzChi h'

/-- Naturality of `LpiOp` under unitary equivalences. -/
theorem LpiOp_conj {π π' : UnitaryRep ↥d.G} (U : π.H ≃ₗᵢ[ℂ] π'.H)
    (hU : ∀ g v, U (π.ρ g v) = π'.ρ g (U v)) (T : π.H →L[ℂ] π.H) :
    d.LpiOp χ ψ IW π' (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap) = d.LpiOp χ ψ IW π T := by
  unfold LpiOp
  congr 1
  funext g
  have heq : π'.ρ g⁻¹ ∘L (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L (π.ρ g⁻¹ ∘L T) ∘L
      U.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
    ext v
    change π'.ρ g⁻¹ (U (T (U.symm v))) = U (π.ρ g⁻¹ (T (U.symm v)))
    exact (hU g⁻¹ _).symm
  rw [heq, hilbertTrace_conj]

/-- `smulRight` of `ℝ`-smooth families of functionals and vectors is `ℝ`-smooth. -/
private theorem contDiff_smulRight_real {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → H →L[ℂ] ℂ} {g : E → H} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (f x).smulRight (g x) :=
  ((isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := H) (F := H)).contDiff.restrict_scalars ℝ).comp
    (hf.prodMk hg)

/-- A `K'`-bi-invariant operator vanishes on `(π^{K'})ᗮ`. -/
private theorem biInvariant_apply_eq_zero_of_mem_orthogonal {G : Type*} [Group G]
    [TopologicalSpace G] {π : UnitaryRep G} {K' : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) {v : π.H} (hv : v ∈ (fixedSpace π K')ᗮ) :
    T v = 0 :=
  ext_inner_left ℂ fun y => by
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal ((biInvariant_mem_fixedSpace hT).2 y) hv

/-- `π(g⁻¹) ∘ T` is nuclear whenever `T` is `K'`-bi-invariant and `π^{K'}` is finite-dimensional. -/
theorem mem_nuclearOperators_rho_inv_comp_biInvariant {G : Type*} [Group G] [TopologicalSpace G]
    {π : UnitaryRep G} {K' : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T)
    [FiniteDimensional ℂ (fixedSpace π K')] (g : G) :
    π.ρ g⁻¹ ∘L T ∈ TauCeti.nuclearOperators ℂ π.H π.H :=
  mem_nuclearOperators_of_orthogonal (V := fixedSpace π K') fun _ hv => by
    rw [ContinuousLinearMap.comp_apply, biInvariant_apply_eq_zero_of_mem_orthogonal hT hv, map_zero]

/-- Trace of `π(g⁻¹) ∘ T` for a `K'`-bi-invariant operator in an orthonormal basis of `π^{K'}`. -/
theorem hilbertTrace_rho_inv_comp_biInvariant {G : Type*} [Group G] [TopologicalSpace G]
    {π : UnitaryRep G} {K' : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T)
    [FiniteDimensional ℂ (fixedSpace π K')] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')) (g : G) :
    hilbertTrace (π.ρ g⁻¹ ∘L T) = ∑ i : ι, ⟪(b i : π.H), π.ρ g⁻¹ (T (b i))⟫_ℂ :=
  hilbertTrace_eq_sum_of_orthogonal (S := π.ρ g⁻¹ ∘L T) (fun _ hv => by
    rw [ContinuousLinearMap.comp_apply,
      biInvariant_apply_eq_zero_of_mem_orthogonal hT hv, map_zero]) b

/-- Function-level basis expansion of `g ↦ Tr(π(g⁻¹) ∘ T)` into matrix coefficients for a
`K'`-bi-invariant operator `T`.  Holds over every local field `F`. -/
theorem hilbertTrace_rho_inv_comp_eq_sum_matCoeff {F : Type} [NontriviallyNormedField F]
    [LocalField F] (d : GGPData F) {π : UnitaryRep ↥d.G} {K' : Subgroup ↥d.G}
    {T : π.H →L[ℂ] π.H} (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T)
    [FiniteDimensional ℂ (fixedSpace π K')] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K')) :
    (fun g => hilbertTrace (π.ρ g⁻¹ ∘L T)) = ∑ i : ι, d.matCoeff π (T (b i)) (b i) :=
  funext fun g => by
    rw [hilbertTrace_rho_inv_comp_biInvariant hT b g, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (d.matCoeff_eq_inner_inv _ _ g).symm

/-- For an open subgroup `K` with `π^K` finite-dimensional and a `K`-bi-invariant operator `T`,
`g ↦ Tr(π(g⁻¹) ∘ T)` lies in `𝒞^w(A_G(F)\G(F), χ⁻¹)` whenever smooth matrix coefficients of `π`
do. -/
theorem hilbertTrace_rho_inv_comp_mem_weakSchwartzChi {π : UnitaryRep ↥d.G}
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G)) [FiniteDimensional ℂ (fixedSpace π K)]
    {T : π.H →L[ℂ] π.H} (hT : ∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    (fun g => hilbertTrace (π.ρ g⁻¹ ∘L T)) ∈ d.WeakSchwartzChi χ IW := by
  have hs := fixedSpace_le_localSmoothVectors (F := F) π hKo
  let b := stdOrthonormalBasis ℂ ↥(fixedSpace π K)
  rw [d.hilbertTrace_rho_inv_comp_eq_sum_matCoeff hT b]
  exact Submodule.sum_mem _ fun i _ =>
    hmem _ (hs ((biInvariant_mem_fixedSpace hT).left _)) _ (hs (b i).property)

/-- **Basis formula for `LpiOp`**: for a `K'`-bi-invariant operator `T` whose basis matrix
coefficients lie in `𝒞^w`, `LpiOp π T = ∑ᵢ 𝓛_π(T bᵢ, bᵢ)`.  This is the bounded-operator form of
`xiIntegral_trace_eq_sum_Lpi` (`TraceFormula/ExplicitIntertwining.lean`), which states the same
identity for a finite-dimensional compression `↥W →ₗ[ℂ] ↥W`. -/
theorem LpiOp_eq_sum_Lpi {π : UnitaryRep ↥d.G} {K' : Subgroup ↥d.G}
    {T : π.H →L[ℂ] π.H} (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T)
    [FiniteDimensional ℂ (fixedSpace π K')] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ↥(fixedSpace π K'))
    (hmem : ∀ i, d.matCoeff π (T (b i)) (b i) ∈ d.WeakSchwartzChi χ IW) :
    d.LpiOp χ ψ IW π T = ∑ i : ι, d.Lpi χ ψ IW π (T (b i)) (b i) := by
  rw [LpiOp, d.hilbertTrace_rho_inv_comp_eq_sum_matCoeff hT b]
  exact xiIntegral_sum ψ Finset.univ fun i _ => hmem i

/-- If `𝓛_π = 0` on `π^∞`, then `𝓛_π(T) = 0` for `π` admissible with smooth matrix coefficients
in `𝒞^w` and `T` bi-invariant under an open subgroup `K'`. -/
theorem LpiOp_eq_zero_of_not_LpiNeZero {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (h0 : ¬ d.LpiNeZero χ ψ IW π) {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T : π.H →L[ℂ] π.H} (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    d.LpiOp χ ψ IW π T = 0 := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hK'o.mem_nhds K'.one_mem)
  have hTK : ∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T := fun k hk => hT k (hK hk)
  have : FiniteDimensional ℂ (fixedSpace π K) := hadm K hKo hKc
  have hs := fixedSpace_le_localSmoothVectors (F := F) π hKo
  let b := stdOrthonormalBasis ℂ ↥(fixedSpace π K)
  have h1 (i) : T (b i) ∈ localSmoothVectors F π := hs ((biInvariant_mem_fixedSpace hTK).left _)
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hTK b fun i => hmem _ (h1 i) _ (hs (b i).property)]
  exact Finset.sum_eq_zero fun i _ => by_contra fun h => h0 ⟨_, h1 i, _, hs (b i).property, h⟩

/-- Finite additivity of `LpiOp` on `K'`-bi-invariant operators for an admissible representation
whose smooth matrix coefficients lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)`. -/
theorem LpiOp_sum {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {ι : Type*} (s : Finset ι) (T : ι → π.H →L[ℂ] π.H)
    (hT : ∀ i ∈ s, ∀ k ∈ K', π.ρ k ∘L T i = T i ∧ T i ∘L π.ρ k = T i) :
    d.LpiOp χ ψ IW π (∑ i ∈ s, T i) = ∑ i ∈ s, d.LpiOp χ ψ IW π (T i) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hK'o.mem_nhds K'.one_mem)
  have hTK : ∀ i ∈ s, ∀ k ∈ K, π.ρ k ∘L T i = T i ∧ T i ∘L π.ρ k = T i :=
    fun i hi k hk => hT i hi k (hK hk)
  have : FiniteDimensional ℂ (fixedSpace π K) := hadm K hKo hKc
  have hfun : (fun g => hilbertTrace (π.ρ g⁻¹ ∘L ∑ i ∈ s, T i)) =
      ∑ i ∈ s, fun g => hilbertTrace (π.ρ g⁻¹ ∘L T i) := funext fun g => by
    have hcomp : π.ρ g⁻¹ ∘L ∑ i ∈ s, T i = ∑ i ∈ s, (π.ρ g⁻¹ ∘L T i) :=
      ContinuousLinearMap.ext fun v => by simp [map_sum]
    rw [hcomp, hilbertTrace_sum s fun i hi =>
      mem_nuclearOperators_rho_inv_comp_biInvariant (hTK i hi) g, Finset.sum_apply]
  rw [LpiOp, hfun]
  exact xiIntegral_sum ψ s fun i hi =>
    d.hilbertTrace_rho_inv_comp_mem_weakSchwartzChi χ IW hmem hKo (hTK i hi)

/-- **Additivity of `LpiOp` over an orthogonal invariant decomposition**: for an admissible `π`
whose smooth matrix coefficients lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)`, a closed `G`-invariant subspace
`W`, and an operator `T` bi-invariant under an open subgroup `K'`,
`𝓛_π(T) = 𝓛_{π|_W}(p_W T|_W) + 𝓛_{π|_{Wᗮ}}(p_{Wᗮ} T|_{Wᗮ})`.

**Three cases.**  `F` is `p`-adic here (using `K'`-bi-invariance).  Over `ℝ` and `ℂ`, the same
splitting holds on finite sums of `K`-isotypic subspaces. -/
theorem LpiOp_eq_add_subrep {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (W : Submodule ℂ π.H) [CompleteSpace W]
    (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T : π.H →L[ℂ] π.H} (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    d.LpiOp χ ψ IW π T =
      d.LpiOp χ ψ IW (π.subrep W (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed hWi)
        (W.orthogonalProjectionOnto ∘L T ∘L W.subtypeL) +
      d.LpiOp χ ψ IW (π.subrepOrth W hWi)
        (Wᗮ.orthogonalProjectionOnto ∘L T ∘L Wᗮ.subtypeL) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hK'o.mem_nhds K'.one_mem)
  have hTK : ∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T := fun k hk => hT k (hK hk)
  have : FiniteDimensional ℂ (fixedSpace π K) := hadm K hKo hKc
  have hWoi : ∀ g, ∀ v ∈ Wᗮ, π.ρ g v ∈ Wᗮ :=
    fun g _ hv => π.isUnitary.apply_mem_orthogonal hWi g hv
  have hws_sub (U : Submodule ℂ π.H) [CompleteSpace U] (hUi : ∀ g, ∀ v ∈ U, π.ρ g v ∈ U) :
      (fun g => hilbertTrace
        ((π.subrep U (completeSpace_coe_iff_isComplete.mp
          (inferInstance : CompleteSpace U)).isClosed hUi).ρ g⁻¹ ∘L
          (U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL))) ∈ d.WeakSchwartzChi χ IW := by
    set hU := (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace U)).isClosed
    set τ := π.subrep U hU hUi
    have : FiniteDimensional ℂ (fixedSpace τ K) := (π.isAdmissible_subrep hadm U hU hUi) K hKo hKc
    have hmem_sub : ∀ x ∈ localSmoothVectors F τ, ∀ y ∈ localSmoothVectors F τ,
        d.matCoeff τ x y ∈ d.WeakSchwartzChi χ IW := fun x hx y hy => by
      have hsm (z : τ.H) (hz : z ∈ localSmoothVectors F τ) :
          (z : U).val ∈ localSmoothVectors F π := by
        rw [localSmoothVectors_of_isUltrametricDist] at hz ⊢
        exact map_mem_smoothVectors (A := U.subtypeL) (fun _ _ => rfl) hz
      exact hmem _ (hsm x hx) _ (hsm y hy)
    exact d.hilbertTrace_rho_inv_comp_mem_weakSchwartzChi χ IW hmem_sub hKo
      (π.biInvariant_compress_subrep U hUi hTK)
  have hcomm (U : Submodule ℂ π.H) [CompleteSpace U] (hUi : ∀ g, ∀ v ∈ U, π.ρ g v ∈ U) (g : ↥d.G) :
      U.orthogonalProjectionOnto ∘L (π.ρ g⁻¹ ∘L T) ∘L U.subtypeL =
        (π.subrep U (completeSpace_coe_iff_isComplete.mp
          (inferInstance : CompleteSpace U)).isClosed hUi).ρ g⁻¹ ∘L
          (U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL) :=
    ContinuousLinearMap.ext fun w => Subtype.ext (π.isUnitary.starProjection_apply_comm hUi g⁻¹ _)
  have hfun : (fun g => hilbertTrace (π.ρ g⁻¹ ∘L T)) =
      (fun g => hilbertTrace
        ((π.subrep W (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed hWi).ρ g⁻¹ ∘L
          (W.orthogonalProjectionOnto ∘L T ∘L W.subtypeL))) +
      (fun g => hilbertTrace ((π.subrepOrth W hWi).ρ g⁻¹ ∘L
        (Wᗮ.orthogonalProjectionOnto ∘L T ∘L Wᗮ.subtypeL))) := funext fun g => by
    have h := hilbertTrace_eq_add_orthogonal W (mem_nuclearOperators_rho_inv_comp_biInvariant hTK g)
    rw [hcomm W hWi g, hcomm Wᗮ hWoi g] at h
    exact h
  rw [LpiOp, hfun]
  exact xiIntegral_add ψ (hws_sub W hWi) (hws_sub Wᗮ hWoi)

/-- **Existence of a test function `f` with `𝓛_π(π(f)) ≠ 0`** in terms of `LpiOp`, assuming only
weak-Schwartz membership of smooth matrix coefficients: combines
`exists_sum_Lpi_opOf_ne_zero_of_mem` (`TraceFormula/LpiTrace.lean`) with `LpiOp_eq_sum_Lpi`. -/
theorem exists_LpiOp_opOf_ne_zero {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (hrank : ∀ a ∈ localSmoothVectors F π, ∀ b ∈ localSmoothVectors F π,
      ∀ c ∈ localSmoothVectors F π, ∀ e ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    {p q : π.H} (hp : p ∈ localSmoothVectors F π) (hq : q ∈ localSmoothVectors F π)
    (h : d.Lpi χ ψ IW π p q ≠ 0) :
    ∃ f ∈ testFunctions ↥d.G, d.LpiOp χ ψ IW π (opOf π f) ≠ 0 := by
  obtain ⟨f, hf, K', hK'o, hK'c, hbi, hne⟩ :=
    d.exists_sum_Lpi_opOf_ne_zero_of_mem ψ IW hmem hrank hp hq h
  have : FiniteDimensional ℂ (fixedSpace π K') := hadm K' hK'o hK'c
  let b := stdOrthonormalBasis ℂ ↥(fixedSpace π K')
  have hop_bi : ∀ k ∈ K', π.ρ k ∘L opOf π f = opOf π f ∧ opOf π f ∘L π.ρ k = opOf π f :=
    fun k hk => ⟨ContinuousLinearMap.ext fun v =>
        rho_opOf_of_leftInvariant π (fun k hk g => (hbi k hk g).1) hk v,
      opOf_comp_rho_of_rightInvariant hK'c hf (fun k hk g => (hbi k hk g).2) hk⟩
  have hW_sm : fixedSpace π K' ≤ localSmoothVectors F π :=
    (fixedSpace_le_smoothVectors π hK'o).trans (localSmoothVectors_of_isUltrametricDist π).ge
  have hfix := (biInvariant_mem_fixedSpace hop_bi).1
  refine ⟨f, hf, ?_⟩
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hop_bi b fun i => hmem _ (hW_sm (hfix _)) _ (hW_sm (b i).property)]
  exact hne b

/-- `𝓛_π` is sesquilinear on any subspace `W` whose matrix coefficients lie in `𝒞^w`. -/
theorem isSesqOn_Lpi {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H}
    (hmem : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW) :
    IsSesqOn (d.Lpi χ ψ IW π) W where
  add_left a₁ h₁ a₂ h₂ c hc := d.Lpi_add_left_of_mem ψ IW (hmem a₁ h₁ c hc) (hmem a₂ h₂ c hc)
  add_right a ha c₁ h₁ c₂ h₂ := d.Lpi_add_right_of_mem ψ IW (hmem a ha c₁ h₁) (hmem a ha c₂ h₂)
  smul_left := d.Lpi_smul_left ψ IW
  smul_right := d.Lpi_smul_right ψ IW

/-- **The operator sandwich `S L_π T`** relative to a finite-dimensional subspace `W ⊆ π.H`
(Thesis Lemma 9.2.3(ii)–(iii); Beuzart-Plessis, Astérisque 418, §7.2, pp. 163–165, and §7.5,
p. 183): in an orthonormal basis `(bᵢ)` of `W`,
`S L_π T = ∑ᵢ ∑ⱼ 𝓛_π(bⱼ, bᵢ) • (⟪bⱼ, T ·⟫ • S bᵢ)`. -/
def LpiSandwichOn (π : UnitaryRep ↥d.G) (W : Submodule ℂ π.H) [FiniteDimensional ℂ W]
    (S T : π.H →L[ℂ] π.H) : π.H →L[ℂ] π.H :=
  sandwichOn (d.Lpi χ ψ IW π) W S T

/-- Action of `LpiSandwichOn` in an arbitrary orthonormal basis of `W`. -/
theorem LpiSandwichOn_apply_eq_sum {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H}
    [FiniteDimensional ℂ W] {S T : π.H →L[ℂ] π.H}
    (hT : ∀ v, T v ∈ W)
    (hmem : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    {ι : Type*} [Fintype ι] (b' : OrthonormalBasis ι ℂ ↥W) (v : π.H) :
    d.LpiSandwichOn χ ψ IW π W S T v =
      ∑ i : ι, d.Lpi χ ψ IW π (T v) (b' i : π.H) • S (b' i : π.H) :=
  (d.isSesqOn_Lpi χ ψ IW hmem).sandwichOn_apply_eq_sum hT b' v

/-- **Basis-free characterization of `LpiSandwichOn`**:
`⟪w, (S L_π T) v⟫ = 𝓛_π(T v, S* w)` whenever `S*, T` map into `W` and matrix coefficients on `W`
lie in `𝒞^w`. -/
theorem inner_LpiSandwichOn {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H} [FiniteDimensional ℂ W]
    (hmem : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    {S T : π.H →L[ℂ] π.H} (hS : ∀ v, ContinuousLinearMap.adjoint S v ∈ W) (hT : ∀ v, T v ∈ W)
    (v w : π.H) :
    ⟪w, d.LpiSandwichOn χ ψ IW π W S T v⟫_ℂ =
      d.Lpi χ ψ IW π (T v) (ContinuousLinearMap.adjoint S w) :=
  (d.isSesqOn_Lpi χ ψ IW hmem).inner_sandwichOn hS hT v w

/-- **Independence of the subspace `W`** for `LpiSandwichOn`. -/
theorem LpiSandwichOn_indep {π : UnitaryRep ↥d.G} {W W' : Submodule ℂ π.H}
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ W']
    (hmem : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (hmem' : ∀ x ∈ W', ∀ y ∈ W', d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    {S T : π.H →L[ℂ] π.H}
    (hS : ∀ v, ContinuousLinearMap.adjoint S v ∈ W) (hT : ∀ v, T v ∈ W)
    (hS' : ∀ v, ContinuousLinearMap.adjoint S v ∈ W') (hT' : ∀ v, T v ∈ W') :
    d.LpiSandwichOn χ ψ IW π W S T = d.LpiSandwichOn χ ψ IW π W' S T :=
  (d.isSesqOn_Lpi χ ψ IW hmem).sandwichOn_indep (d.isSesqOn_Lpi χ ψ IW hmem') hS hT hS' hT'

/-- Right composition for `LpiSandwichOn`: `S L_π (T ∘ R) = (S L_π T) ∘ R`. -/
theorem LpiSandwichOn_comp {π : UnitaryRep ↥d.G} (W : Submodule ℂ π.H) [FiniteDimensional ℂ W]
    (S T R : π.H →L[ℂ] π.H) :
    d.LpiSandwichOn χ ψ IW π W S (T ∘L R) = d.LpiSandwichOn χ ψ IW π W S T ∘L R :=
  (sandwichOn_comp _ W R S T).symm

/-- **`LpiSandwichOn` is `K'`-bi-invariant whenever `S` and `T` are.** -/
private theorem biInvariant_LpiSandwichOn {π : UnitaryRep ↥d.G} {W : Submodule ℂ π.H}
    [FiniteDimensional ℂ W] {K' : Subgroup ↥d.G} {S T : π.H →L[ℂ] π.H}
    (hS : ∀ k ∈ K', π.ρ k ∘L S = S ∧ S ∘L π.ρ k = S)
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    ∀ k ∈ K', π.ρ k ∘L d.LpiSandwichOn χ ψ IW π W S T = d.LpiSandwichOn χ ψ IW π W S T ∧
      d.LpiSandwichOn χ ψ IW π W S T ∘L π.ρ k = d.LpiSandwichOn χ ψ IW π W S T := fun k hk =>
  ⟨(comp_sandwichOn _ W _ S T).trans (by rw [(hS k hk).1]; rfl),
    (sandwichOn_comp _ W _ S T).trans (by rw [(hT k hk).2]; rfl)⟩

/-- **`𝓛_π(S R T) = Tr(R (T L_π S))`** for every bounded operator `R`, when `S` maps into the
`K'`-fixed vectors and `T` is right `K'`-invariant (Thesis (9.2.2); Beuzart-Plessis, Astérisque 418,
(7.2.1), p. 163, `𝓛_π(T) = Tr(T L_π)`, with cyclicity of the trace).

Three cases: `F` non-archimedean, where `T L_π S` is the finite-rank operator `LpiSandwichOn`; over
`ℝ` and `ℂ` the statement is the same for `S, T ∈ End(π)^∞`, with `T L_π S` formed from the
continuous extension of `T` to `\overline{π^{-∞}}`. -/
theorem LpiOp_comp_comp_eq_hilbertTrace {π : UnitaryRep ↥d.G} {K' : Subgroup ↥d.G}
    [FiniteDimensional ℂ (fixedSpace π K')]
    (hmem : ∀ x ∈ fixedSpace π K', ∀ y ∈ fixedSpace π K',
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    {S T : π.H →L[ℂ] π.H} (hS : ∀ k ∈ K', π.ρ k ∘L S = S) (hT : ∀ k ∈ K', T ∘L π.ρ k = T)
    (R : π.H →L[ℂ] π.H) :
    d.LpiOp χ ψ IW π (S ∘L R ∘L T) =
      hilbertTrace (R ∘L d.LpiSandwichOn χ ψ IW π (fixedSpace π K') T S) := by
  have hfix (v : π.H) : S v ∈ fixedSpace π K' := fun k hk => DFunLike.congr_fun (hS k hk) v
  rw [LpiSandwichOn, comp_sandwichOn,
    (d.isSesqOn_Lpi χ ψ IW hmem).hilbertTrace_sandwichOn hfix]
  refine d.LpiOp_eq_sum_Lpi χ ψ IW (fun k hk => ⟨?_, ?_⟩) _
    fun i => hmem _ (hfix _) _ (Subtype.property _)
  · rw [← ContinuousLinearMap.comp_assoc, hS k hk]
  · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hT k hk]

/-- **The sandwich as a coefficient of a wave packet**:
`𝓛_π(S π(g⁻¹) T) = Tr(π(g⁻¹) (T L_π S))`, the case `R = π(g⁻¹)` of
`LpiOp_comp_comp_eq_hilbertTrace` used in the proof of Thesis Lemma 9.2.3(v) (Beuzart-Plessis,
Astérisque 418, p. 166). -/
theorem LpiOp_comp_rho_inv_comp_eq_hilbertTrace {π : UnitaryRep ↥d.G} {K' : Subgroup ↥d.G}
    [FiniteDimensional ℂ (fixedSpace π K')]
    (hmem : ∀ x ∈ fixedSpace π K', ∀ y ∈ fixedSpace π K',
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    {S T : π.H →L[ℂ] π.H} (hS : ∀ k ∈ K', π.ρ k ∘L S = S) (hT : ∀ k ∈ K', T ∘L π.ρ k = T)
    (g : ↥d.G) :
    d.LpiOp χ ψ IW π (S ∘L π.ρ g⁻¹ ∘L T) =
      hilbertTrace (π.ρ g⁻¹ ∘L d.LpiSandwichOn χ ψ IW π (fixedSpace π K') T S) :=
  d.LpiOp_comp_comp_eq_hilbertTrace χ ψ IW hmem hS hT _

/-- **`LpiSandwichOn` respects equal submodules** (independent of the `FiniteDimensional` proof). -/
private theorem LpiSandwichOn_congr_submodule {π : UnitaryRep ↥d.G}
    {W₁ W₂ : Submodule ℂ π.H} [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (hW : W₁ = W₂) (S T : π.H →L[ℂ] π.H) :
    d.LpiSandwichOn χ ψ IW π W₁ S T = d.LpiSandwichOn χ ψ IW π W₂ S T := by
  subst hW
  rfl

/-- **Intertwining naturality of `LpiSandwichOn`**: if `A : π₁ → π₂` is any bounded
`G`-intertwiner mapping `W₁` into `W₂` with `A*` mapping `W₂` into `W₁`, and `A` intertwines
`(S₁, S₂)` and `(T₁, T₂)`, then `A ∘ (S₁ L_{π₁} T₁) = (S₂ L_{π₂} T₂) ∘ A`. -/
theorem comp_LpiSandwichOn_of_intertwines {π₁ π₂ : UnitaryRep ↥d.G}
    {W₁ : Submodule ℂ π₁.H} {W₂ : Submodule ℂ π₂.H}
    [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (A : π₁.H →L[ℂ] π₂.H) (hA : ∀ g v, A (π₁.ρ g v) = π₂.ρ g (A v))
    (hAW₁ : ∀ w ∈ W₁, A w ∈ W₂) (hAadj : ∀ w ∈ W₂, ContinuousLinearMap.adjoint A w ∈ W₁)
    {S₁ T₁ : π₁.H →L[ℂ] π₁.H} {S₂ T₂ : π₂.H →L[ℂ] π₂.H}
    (hS : A ∘L S₁ = S₂ ∘L A) (hT : A ∘L T₁ = T₂ ∘L A)
    (hT₁W : ∀ v, T₁ v ∈ W₁) (hT₂W : ∀ v, T₂ v ∈ W₂)
    (hmem₁ : ∀ x ∈ W₁, ∀ y ∈ W₁, d.matCoeff π₁ x y ∈ d.WeakSchwartzChi χ IW)
    (hmem₂ : ∀ x ∈ W₂, ∀ y ∈ W₂, d.matCoeff π₂ x y ∈ d.WeakSchwartzChi χ IW) :
    A ∘L d.LpiSandwichOn χ ψ IW π₁ W₁ S₁ T₁ =
      d.LpiSandwichOn χ ψ IW π₂ W₂ S₂ T₂ ∘L A :=
  (d.isSesqOn_Lpi χ ψ IW hmem₁).comp_sandwichOn_of_intertwines
    (d.isSesqOn_Lpi χ ψ IW hmem₂) A _ hAW₁ hAadj
    (fun x _ y _ => (ContinuousLinearMap.adjoint_inner_left A x y).symm)
    (fun x _ y _ => d.Lpi_adjoint χ ψ IW A hA x y) hS hT hT₁W hT₂W

/-- **Rank-one property on operators** (Thesis Lemma 9.2.3(ii); Beuzart-Plessis Lemma 7.2.2(ii),
p. 164): when `𝓛_π` has rank at most one on `localSmoothVectors F π` and matrix coefficients on
`π^{K'}` lie in `𝒞^w`, `𝓛_π(S L_π T) = 𝓛_π(S) 𝓛_π(T)` for `K'`-bi-invariant operators `S, T`. -/
theorem LpiOp_LpiSandwichOn {π : UnitaryRep ↥d.G}
    (hrank : ∀ a ∈ localSmoothVectors F π, ∀ b ∈ localSmoothVectors F π,
      ∀ c ∈ localSmoothVectors F π, ∀ e ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    (hmem : ∀ x ∈ fixedSpace π K', ∀ y ∈ fixedSpace π K',
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    [FiniteDimensional ℂ (fixedSpace π K')] {S T : π.H →L[ℂ] π.H}
    (hS : ∀ k ∈ K', π.ρ k ∘L S = S ∧ S ∘L π.ρ k = S)
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    d.LpiOp χ ψ IW π (d.LpiSandwichOn χ ψ IW π (fixedSpace π K') S T) =
      d.LpiOp χ ψ IW π S * d.LpiOp χ ψ IW π T := by
  let W := fixedSpace π K'
  let b := stdOrthonormalBasis ℂ ↥W
  have hsesq := d.isSesqOn_Lpi χ ψ IW hmem
  have hW_sm : W ≤ localSmoothVectors F π :=
    (fixedSpace_le_smoothVectors π hK'o).trans (localSmoothVectors_of_isUltrametricDist π).ge
  have hST_bi := d.biInvariant_LpiSandwichOn χ ψ IW (W := W) hS hT
  have hST_fix := (biInvariant_mem_fixedSpace hST_bi).1
  have hS_fix := (biInvariant_mem_fixedSpace hS).1
  have hT_fix := (biInvariant_mem_fixedSpace hT).1
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hST_bi b (fun i => hmem _ (hST_fix _) _ (b i).property),
    d.LpiOp_eq_sum_Lpi χ ψ IW hS b (fun i => hmem _ (hS_fix _) _ (b i).property),
    d.LpiOp_eq_sum_Lpi χ ψ IW hT b (fun i => hmem _ (hT_fix _) _ (b i).property)]
  calc ∑ j, d.Lpi χ ψ IW π (d.LpiSandwichOn χ ψ IW π W S T (b j : π.H)) (b j : π.H)
      = ∑ j, ∑ i, d.Lpi χ ψ IW π (T (b j : π.H)) (b i : π.H) *
          d.Lpi χ ψ IW π (S (b i : π.H)) (b j : π.H) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        let f : ↥W →ₗ[ℂ] ℂ :=
          { toFun := fun x => d.Lpi χ ψ IW π x (b j : π.H)
            map_add' := fun x y => hsesq.add_left x x.property y y.property _ (b j).property
            map_smul' := fun c x => hsesq.smul_left c x _ }
        have hsum : (∑ i, d.Lpi χ ψ IW π (T (b j : π.H)) (b i : π.H) • S (b i : π.H)) =
            ((∑ i, d.Lpi χ ψ IW π (T (b j : π.H)) (b i : π.H) •
              (⟨S (b i : π.H), hS_fix _⟩ : ↥W) : ↥W) : π.H) := by
          simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [d.LpiSandwichOn_apply_eq_sum χ ψ IW hT_fix hmem b (b j : π.H), hsum]
        change f _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul f _ _
    _ = ∑ j, ∑ i, d.Lpi χ ψ IW π (S (b i : π.H)) (b i : π.H) *
          d.Lpi χ ψ IW π (T (b j : π.H)) (b j : π.H) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, hrank _ (hW_sm (hS_fix _)) _ (hW_sm (b j).property)
          _ (hW_sm (hT_fix _)) _ (hW_sm (b i).property)]
    _ = (∑ i, d.Lpi χ ψ IW π (S (b i : π.H)) (b i : π.H)) *
          (∑ j, d.Lpi χ ψ IW π (T (b j : π.H)) (b j : π.H)) := by
        rw [Finset.sum_mul, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- `LpiOp_LpiSandwichOn` when `m(π) ≤ 1`, assuming only weak-Schwartz membership of smooth matrix
coefficients. -/
theorem LpiOp_LpiSandwichOn_of_mult_le_one {π : UnitaryRep ↥d.G}
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (hm : mult ψ d π ≤ 1) {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    [FiniteDimensional ℂ (fixedSpace π K')] {S T : π.H →L[ℂ] π.H}
    (hS : ∀ k ∈ K', π.ρ k ∘L S = S ∧ S ∘L π.ρ k = S)
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    d.LpiOp χ ψ IW π (d.LpiSandwichOn χ ψ IW π (fixedSpace π K') S T) =
      d.LpiOp χ ψ IW π S * d.LpiOp χ ψ IW π T :=
  have hW_sm : fixedSpace π K' ≤ localSmoothVectors F π :=
    (fixedSpace_le_smoothVectors π hK'o).trans (localSmoothVectors_of_isUltrametricDist π).ge
  d.LpiOp_LpiSandwichOn χ ψ IW
    (fun _ ha _ hb _ hc _ he => d.Lpi_mul_Lpi_of_mem ψ IW hmem hm ha hb hc he)
    hK'o (fun _ hx _ hy => hmem _ (hW_sm hx) _ (hW_sm hy)) hS hT

end Operators

/-! ## 5. Smoothness and invariance of `T²_ν = 𝓛_ν(T¹_ν) T⁰_ν` and `T³_ν = T¹_ν L_ν T⁰_ν` -/

namespace ParIndData

variable {d : GGPData F} (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- When `twistEquiv ν` commutes with `K''`, it carries `(π_0)^{K''}` onto `(π_ν)^{K''}`. -/
private theorem map_fixedSpace_twistEquiv {K'' : Subgroup ↥d.G} {ν : L.aMDual}
    (hcomm : ∀ u ∈ K'', ∀ v, D.twistEquiv L hL ν ((d.parInd D).ρ u v) =
      (d.parInd (D.unramTwist L hL ν)).ρ u (D.twistEquiv L hL ν v)) :
    (fixedSpace (d.parInd D) K'').map (D.twistEquiv L hL ν).toLinearMap =
      fixedSpace (d.parInd (D.unramTwist L hL ν)) K'' := by
  let U := D.twistEquiv L hL ν
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ k hk
    change (d.parInd (D.unramTwist L hL ν)).ρ k (U x) = U x
    rw [← hcomm k hk, hx k hk]
  · intro hy
    refine ⟨U.symm y, fun k hk => U.injective ?_, U.apply_symm_apply y⟩
    rw [hcomm k hk, U.apply_symm_apply, hy k hk]

/-- When `twistEquiv ν` commutes with `K''` and `twistConj ν T` is `K''`-bi-invariant, `T` is
`K''`-bi-invariant on `π_0` (hence maps into `(π_0)^{K''}`). -/
private theorem biInvariant_of_twistConj {K'' : Subgroup ↥d.G} {ν : L.aMDual}
    (hcomm : ∀ u ∈ K'', ∀ v, D.twistEquiv L hL ν ((d.parInd D).ρ u v) =
      (d.parInd (D.unramTwist L hL ν)).ρ u (D.twistEquiv L hL ν v))
    {T : (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT : ∀ k ∈ K'', (d.parInd (D.unramTwist L hL ν)).ρ k ∘L D.twistConj L hL ν T =
      D.twistConj L hL ν T ∧
      D.twistConj L hL ν T ∘L (d.parInd (D.unramTwist L hL ν)).ρ k = D.twistConj L hL ν T) :
    ∀ k ∈ K'', (d.parInd D).ρ k ∘L T = T ∧ T ∘L (d.parInd D).ρ k = T := by
  let U := D.twistEquiv L hL ν
  intro k hk
  obtain ⟨h1, h2⟩ := hT k hk
  constructor <;> refine ContinuousLinearMap.ext fun v => U.injective ?_
  · change U ((d.parInd D).ρ k (T v)) = U (T v)
    rw [hcomm k hk]
    simpa [twistConj_apply, U] using DFunLike.congr_fun h1 (U v)
  · change U (T ((d.parInd D).ρ k v)) = U (T v)
    simpa [twistConj_apply, U, ← hcomm k hk] using DFunLike.congr_fun h2 (U v)

/-- Basis expansion of `LpiOp π_ν (twistConj ν T)` for a `K''`-bi-invariant operator `T` when
`twistEquiv ν` commutes with `K''` and `ν ∈ L.chiSlice`. -/
private theorem LpiOp_twistConj_eq_sum {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K'' : Subgroup ↥d.G} (hK''o : IsOpen (K'' : Set ↥d.G)) (hK''c : IsCompact (K'' : Set ↥d.G))
    [FiniteDimensional ℂ (fixedSpace (d.parInd D) K'')]
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice)
    (hcomm : ∀ u ∈ K'', ∀ v, D.twistEquiv L hL ν ((d.parInd D).ρ u v) =
      (d.parInd (D.unramTwist L hL ν)).ρ u (D.twistEquiv L hL ν v))
    {T : (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT_biν : ∀ k ∈ K'', (d.parInd (D.unramTwist L hL ν)).ρ k ∘L D.twistConj L hL ν T =
      D.twistConj L hL ν T ∧
      D.twistConj L hL ν T ∘L (d.parInd (D.unramTwist L hL ν)).ρ k = D.twistConj L hL ν T) :
    let b := stdOrthonormalBasis ℂ ↥(fixedSpace (d.parInd D) K'')
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν T) =
      ∑ i, ∑ j, ⟪(b j : (d.parInd D).H), T (b i : (d.parInd D).H)⟫_ℂ *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistEquiv L hL ν (b j : (d.parInd D).H))
          (D.twistEquiv L hL ν (b i : (d.parInd D).H)) := by
  intro b
  set π := d.parInd (D.unramTwist L hL ν)
  set U := D.twistEquiv L hL ν
  let W := fixedSpace (d.parInd D) K''
  -- Step 1: transport the orthonormal basis `b` of `W = (π_0)^{K''}` to `bν` of `(π_ν)^{K''}`.
  have hT_bi0 := D.biInvariant_of_twistConj L hL hcomm hT_biν
  have hW_eq := D.map_fixedSpace_twistEquiv L hL hcomm
  let eW : ↥W ≃ₗᵢ[ℂ] ↥(fixedSpace π K'') :=
    (LinearIsometryEquiv.submoduleMap W U).trans (LinearIsometryEquiv.ofEq _ _ hW_eq)
  have : FiniteDimensional ℂ (fixedSpace π K'') := eW.toLinearEquiv.finiteDimensional
  let bν := b.map eW
  have hbν : ∀ i, (bν i : π.H) = U (b i : (d.parInd D).H) := fun _ => rfl
  -- Step 2: apply `LpiOp_eq_sum_Lpi` on `bν` and expand `T (b i)` in the basis `b`.
  have hmem_W : ∀ x ∈ W, ∀ y ∈ W, d.matCoeff π (U x) (U y) ∈ d.WeakSchwartzChi χ IW :=
    fun _ hx _ hy => D.matCoeff_twistEquiv_mem_weakSchwartzChi L hL IW hσ_adm hσ hχ hK''o hK''c
      hx hy hν
  have hT_mem : ∀ i, d.matCoeff π (D.twistConj L hL ν T (bν i)) (bν i) ∈
      d.WeakSchwartzChi χ IW := fun i => by
    rw [hbν, twistConj_apply, U.symm_apply_apply]
    exact hmem_W _ ((biInvariant_mem_fixedSpace hT_bi0).1 (b i : (d.parInd D).H)) _ (b i).property
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hT_biν bν hT_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbν, twistConj_apply, U.symm_apply_apply]
  have hTbi : T (b i : (d.parInd D).H) ∈ W :=
    (biInvariant_mem_fixedSpace hT_bi0).1 (b i : (d.parInd D).H)
  have hexp : T (b i : (d.parInd D).H) =
      ∑ j, ⟪(b j : (d.parInd D).H), T (b i : (d.parInd D).H)⟫_ℂ • (b j : (d.parInd D).H) :=
    (congrArg Subtype.val (b.sum_repr ⟨_, hTbi⟩)).symm.trans
      (by simp [OrthonormalBasis.repr_apply_apply])
  conv_lhs => rw [hexp, map_sum]
  have hmc : d.matCoeff π (∑ j, U (⟪(b j : (d.parInd D).H),
      T (b i : (d.parInd D).H)⟫_ℂ • (b j : (d.parInd D).H))) (U (b i : (d.parInd D).H)) =
      ∑ j, ⟪(b j : (d.parInd D).H), T (b i : (d.parInd D).H)⟫_ℂ •
        d.matCoeff π (U (b j : (d.parInd D).H)) (U (b i : (d.parInd D).H)) := by
    funext g
    simp only [matCoeff, map_smul, inner_sum, inner_smul_right, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [Lpi, hmc, xiIntegral_sum ψ Finset.univ (fun j _ =>
    Submodule.smul_mem _ _ (hmem_W _ (b j).property _ (b i).property))]
  exact Finset.sum_congr rfl fun j _ => by rw [xiIntegral_smul, Lpi]

/-- **Smoothness of `x ↦ 𝓛_{π_{ν₀+x}}(T₁(ν₀+x))`** along `(a_M^G)^*` at any base point
`ν₀ ∈ L.chiSlice` for a smooth `K'`-bi-invariant section `T₁` on `L.chiSlice` (Thesis Lemma 9.2.3(i)
and §9.4; Beuzart-Plessis §7.5, pp. 182–183). -/
theorem contDiff_LpiOp_section_shift {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice)
    (hT₁_cd : ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₁ (ν₀ + x))
    (hT₁_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T₁) :
    ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistConj L hL (ν₀ + x) (T₁ (ν₀ + x))) := by
  obtain ⟨K'', hK''o, hK''c, hK''le, hcomm, _⟩ :=
    D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have : FiniteDimensional ℂ (fixedSpace (d.parInd D) K'') :=
    (d.isAdmissible_parInd D hσ_adm) K'' hK''o hK''c
  let W := fixedSpace (d.parInd D) K''
  let b := stdOrthonormalBasis ℂ ↥W
  have hmem : ∀ x : ↥L.aMGDual, ν₀ + x ∈ L.chiSlice := fun x =>
    L.chiSlice.add_mem hν₀ (L.aMGDual_le_chiSlice x.property)
  have heq : (fun x : ↥L.aMGDual =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistConj L hL (ν₀ + x) (T₁ (ν₀ + x)))) =
      fun x : ↥L.aMGDual => ∑ i, ∑ j,
        ⟪(b j : (d.parInd D).H), T₁ (ν₀ + x) (b i : (d.parInd D).H)⟫_ℂ *
        d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
          (D.twistEquiv L hL (ν₀ + x) (b j : (d.parInd D).H))
          (D.twistEquiv L hL (ν₀ + x) (b i : (d.parInd D).H)) := funext fun x =>
    D.LpiOp_twistConj_eq_sum L hL ψ IW hσ_adm hσ hχ hK''o hK''c (hmem x)
      (fun u hu v => hcomm (ν₀ + x) u hu v) (fun k hk => hT₁_bi (ν₀ + x) (hmem x) k (hK''le hk))
  rw [heq]
  have hW_sm : W ≤ localSmoothVectors F (d.parInd D) :=
    (fixedSpace_le_smoothVectors (d.parInd D) hK''o).trans
      (localSmoothVectors_of_isUltrametricDist (d.parInd D)).ge
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.mul ?_ ?_
  · let eval : ((d.parInd D).H →L[ℂ] (d.parInd D).H) →L[ℝ] ℂ :=
      ((innerSL ℂ (b j : (d.parInd D).H)).comp
        (ContinuousLinearMap.apply ℂ (d.parInd D).H (b i : (d.parInd D).H))).restrictScalars ℝ
    exact eval.contDiff.comp hT₁_cd
  · exact D.contDiff_Lpi_twistEquiv_shift L hL ψ IW hσ_adm hσ hχ
      (hW_sm (b j).property) (hW_sm (b i).property) hν₀

/-- **Smoothness of `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν`** along `ν₀ + (a_M^G)^*` at any base point
`ν₀ ∈ L.chiSlice` (Thesis §9.4; Beuzart-Plessis §7.5, pp. 182–183). -/
theorem contDiff_LpiOp_smul_section_shift {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T₀ T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice)
    (hT₀_cd : ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₀ (ν₀ + x))
    (hT₁_cd : ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₁ (ν₀ + x))
    (hT₁_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T₁) :
    ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistConj L hL (ν₀ + x) (T₁ (ν₀ + x))) • T₀ (ν₀ + x) :=
  (D.contDiff_LpiOp_section_shift L hL ψ IW hσ_adm hσ hχ hK'o hν₀ hT₁_cd hT₁_bi).smul hT₀_cd

/-- **`T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` is `K'`-bi-invariant on `S` whenever `T⁰` is.** -/
theorem isBiInvariantSectionOn_LpiOp_smul {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {S : Set L.aMDual} {K' : Subgroup ↥d.G}
    {T₀ T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀_bi : D.IsBiInvariantSectionOn L hL S K' T₀) :
    D.IsBiInvariantSectionOn L hL S K' fun ν =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) • T₀ ν :=
  hT₀_bi.smul _

/-- For an intertwining-invariant section `T` on `S`, `ν ↦ 𝓛_{π_ν}(T_ν)` takes the same value at
unitarily equivalent `π_ν` and `π_{ν'}`. -/
theorem LpiOp_twistConj_eq_of_isEquivalent {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {S : Set L.aMDual}
    {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT_inv : D.IsIntertwiningInvariantOn L hL S T) {ν ν' : L.aMDual} (hν : ν ∈ S) (hν' : ν' ∈ S)
    (heq : (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL ν'))) :
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν')) (D.twistConj L hL ν' (T ν')) =
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T ν)) := by
  obtain ⟨U, hU⟩ := heq
  have hTU := hT_inv ν hν ν' hν' U.toContinuousLinearEquiv.toContinuousLinearMap hU
  have hT_conj : D.twistConj L hL ν' (T ν') =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L D.twistConj L hL ν (T ν) ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h1 := DFunLike.congr_fun hTU (U.symm w)
    change U (D.twistConj L hL ν (T ν) (U.symm w)) =
      D.twistConj L hL ν' (T ν') (U (U.symm w)) at h1
    rw [U.apply_symm_apply] at h1
    exact h1.symm
  rw [hT_conj]
  exact d.LpiOp_conj χ ψ IW U hU (D.twistConj L hL ν (T ν))

/-- **Intertwining invariance of `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` on `S`** (Thesis §9.4;
Beuzart-Plessis, Astérisque 418, §7.5, pp. 182–183): if `T⁰, T¹` are intertwining-invariant on `S`,
and every pair `π_ν, π_{ν'}` (`ν, ν' ∈ S`) admitting a nonzero bounded intertwiner is unitarily
equivalent (`heq`), then `T²` is intertwining-invariant on `S`.

In the literature, for `σ` square-integrable, `heq` follows from Waldspurger, *La formule de
Plancherel pour les groupes p-adiques*, J. Inst. Math. Jussieu 2 (2003), Prop. III.4.1(ii),
p. 269 (disjointness of representations induced from non-conjugate discrete series) together with
Beuzart-Plessis, Astérisque 418, §2.6, p. 51 (equivalence of induced representations for conjugate
discrete-series pairs; independence of the parabolic subgroup for `i_P^G(σ)` is on p. 45).  Here
`heq` is taken as an explicit hypothesis; when every `π_ν` (`ν ∈ S`) is irreducible, it is
discharged by `isEquivalent_of_intertwines_of_isIrreducible`. -/
theorem isIntertwiningInvariantOn_LpiOp_smul {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {S : Set L.aMDual}
    {T₀ T₁ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀_inv : D.IsIntertwiningInvariantOn L hL S T₀)
    (hT₁_inv : D.IsIntertwiningInvariantOn L hL S T₁)
    (heq : ∀ ν ∈ S, ∀ ν' ∈ S,
      (∃ A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν')).H,
        A ≠ 0 ∧ ∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
          (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) →
      (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL ν'))) :
    D.IsIntertwiningInvariantOn L hL S fun ν =>
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T₁ ν)) • T₀ ν :=
  hT₀_inv.smul _ fun ν hν ν' hν' hA =>
    D.LpiOp_twistConj_eq_of_isEquivalent L hL ψ IW hT₁_inv hν hν' (heq ν hν ν' hν' hA)

/-- **The compact-picture section `T³_ν = T¹_ν L_{π_ν} T⁰_ν`** relative to a finite-dimensional
fixed space `W = (i_P^G(σ))^{K''}`:
`T³_ν = ∑ᵢ ∑ⱼ 𝓛_{π_ν}(U_ν bⱼ, U_ν bᵢ) • ((⟪bⱼ, T⁰_ν ·⟫) • T¹_ν bᵢ)`. -/
def lpiSandwichSection (χ : CentralCharOn d) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (W : Submodule ℂ (d.parInd D).H) [FiniteDimensional ℂ W]
    (T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (ν : L.aMDual) : (d.parInd D).H →L[ℂ] (d.parInd D).H :=
  sandwichOn (fun x y => d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν))
    (D.twistEquiv L hL ν x) (D.twistEquiv L hL ν y)) W (T₁ ν) (T₀ ν)

/-- **Transporting `lpiSandwichSection` to `π_ν` via `twistConj` equals `LpiSandwichOn` on
`U_ν(W)`** whenever `T₀ ν` maps into `W` and matrix coefficients on `U_ν(W)` lie in `𝒞^w`. -/
theorem twistConj_lpiSandwichSection_eq_LpiSandwichOn {χ : CentralCharOn d}
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {W : Submodule ℂ (d.parInd D).H} [FiniteDimensional ℂ W]
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    {ν : L.aMDual} (hT₀W : ∀ v, T₀ ν v ∈ W)
    [FiniteDimensional ℂ (W.map (D.twistEquiv L hL ν).toLinearMap)]
    (hmem : ∀ x ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
      ∀ y ∈ W.map (D.twistEquiv L hL ν).toLinearMap,
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) x y ∈ d.WeakSchwartzChi χ IW) :
    D.twistConj L hL ν (D.lpiSandwichSection L hL χ ψ IW W T₁ T₀ ν) =
      d.LpiSandwichOn χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (W.map (D.twistEquiv L hL ν).toLinearMap)
        (D.twistConj L hL ν (T₁ ν)) (D.twistConj L hL ν (T₀ ν)) := by
  let U := D.twistEquiv L hL ν
  have h₂ := d.isSesqOn_Lpi χ ψ IW hmem
  have hU : ∀ w ∈ W, U w ∈ W.map U.toLinearMap := fun w hw => ⟨w, hw, rfl⟩
  have h : IsSesqOn (fun x y => d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL ν)) (U x) (U y)) W :=
    { add_left := fun a ha b hb c hc => by
        simpa only [map_add] using h₂.add_left _ (hU a ha) _ (hU b hb) _ (hU c hc)
      add_right := fun a ha b hb c hc => by
        simpa only [map_add] using h₂.add_right _ (hU a ha) _ (hU b hb) _ (hU c hc)
      smul_left := fun c x y => by simpa only [map_smul] using h₂.smul_left c (U x) (U y)
      smul_right := fun c x y => by simpa only [map_smul] using h₂.smul_right c (U x) (U y) }
  have hconj : ∀ (T : (d.parInd D).H →L[ℂ] (d.parInd D).H) v,
      D.twistConj L hL ν T (U v) = U (T v) := fun T v =>
    congrArg (fun x => U (T x)) (U.symm_apply_apply v)
  have key := h.comp_sandwichOn_of_intertwines h₂
    (S := T₁ ν) (T := T₀ ν) (S₂ := D.twistConj L hL ν (T₁ ν)) (T₂ := D.twistConj L hL ν (T₀ ν))
    (U.toContinuousLinearEquiv : (d.parInd D).H →L[ℂ] _) U.symm hU
    (by rintro _ ⟨w, hw, rfl⟩; exact (U.symm_apply_apply w).symm ▸ hw)
    (fun x _ y _ => by
      change ⟪y, U x⟫_ℂ = _
      rw [← U.inner_map_map (U.symm y) x, U.apply_symm_apply])
    (fun x _ y _ => by rw [U.apply_symm_apply]; rfl)
    (ContinuousLinearMap.ext fun v => (hconj _ v).symm)
    (ContinuousLinearMap.ext fun v => (hconj _ v).symm) hT₀W
    (fun v => hU _ (hT₀W (U.symm v)))
  ext v
  have hv := DFunLike.congr_fun key (U.symm v)
  change U _ = d.LpiSandwichOn χ ψ IW _ _ _ _ (U (U.symm v)) at hv
  rw [U.apply_symm_apply] at hv
  exact hv

/-- **Smoothness of `T³_ν = T¹_ν L_{π_ν} T⁰_ν`** along `ν₀ + (a_M^G)^*` at any base point
`ν₀ ∈ L.chiSlice` (Thesis Lemma 9.2.3(iii) and §9.4; Beuzart-Plessis Lemma 7.2.2(iii), p. 164,
and §7.5, p. 183). -/
theorem contDiff_lpiSandwichSection_shift {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {W : Submodule ℂ (d.parInd D).H} [FiniteDimensional ℂ W]
    (hW : W ≤ localSmoothVectors F (d.parInd D))
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    {ν₀ : L.aMDual} (hν₀ : ν₀ ∈ L.chiSlice)
    (hT₁_cd : ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₁ (ν₀ + x))
    (hT₀_cd : ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₀ (ν₀ + x)) :
    ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      D.lpiSandwichSection L hL χ ψ IW W T₁ T₀ (ν₀ + x) := by
  unfold lpiSandwichSection sandwichOn
  let b := stdOrthonormalBasis ℂ ↥W
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      d.Lpi χ ψ IW (d.parInd (D.unramTwist L hL (ν₀ + x)))
        (D.twistEquiv L hL (ν₀ + x) (b j : (d.parInd D).H))
        (D.twistEquiv L hL (ν₀ + x) (b i : (d.parInd D).H)) :=
    D.contDiff_Lpi_twistEquiv_shift L hL ψ IW hσ_adm hσ hχ
      (hW (b j).property) (hW (b i).property) hν₀
  let leftMap : ((d.parInd D).H →L[ℂ] (d.parInd D).H) →L[ℝ]
      ((d.parInd D).H →L[ℂ] ℂ) :=
    ((ContinuousLinearMap.compL ℂ (d.parInd D).H (d.parInd D).H ℂ)
      (innerSL ℂ (b j : (d.parInd D).H))).restrictScalars ℝ
  let rightMap : ((d.parInd D).H →L[ℂ] (d.parInd D).H) →L[ℝ] (d.parInd D).H :=
    (ContinuousLinearMap.apply ℂ (d.parInd D).H (b i : (d.parInd D).H)).restrictScalars ℝ
  have h2 : ContDiff ℝ ∞ fun x : ↥L.aMGDual =>
      (innerSL ℂ (b j : (d.parInd D).H) ∘L T₀ (ν₀ + x)).smulRight
        (T₁ (ν₀ + x) (b i : (d.parInd D).H)) :=
    contDiff_smulRight_real (leftMap.contDiff.comp hT₀_cd) (rightMap.contDiff.comp hT₁_cd)
  exact h1.smul h2

/-- **`T³_ν = T¹_ν L_{π_ν} T⁰_ν` is `K'`-bi-invariant on `S` whenever `T⁰` and `T¹` are.** -/
theorem isBiInvariantSectionOn_lpiSandwichSection {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (W : Submodule ℂ (d.parInd D).H) [FiniteDimensional ℂ W]
    {S : Set L.aMDual} {K' : Subgroup ↥d.G}
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₁_bi : D.IsBiInvariantSectionOn L hL S K' T₁)
    (hT₀_bi : D.IsBiInvariantSectionOn L hL S K' T₀) :
    D.IsBiInvariantSectionOn L hL S K' (D.lpiSandwichSection L hL χ ψ IW W T₁ T₀) := by
  rw [isBiInvariantSectionOn_iff] at hT₁_bi hT₀_bi ⊢
  intro ν hν k hk
  change D.compactRho L hL ν k ∘L sandwichOn _ W (T₁ ν) (T₀ ν) = sandwichOn _ W (T₁ ν) (T₀ ν) ∧
    sandwichOn _ W (T₁ ν) (T₀ ν) ∘L D.compactRho L hL ν k = sandwichOn _ W (T₁ ν) (T₀ ν)
  rw [comp_sandwichOn, sandwichOn_comp, (hT₁_bi ν hν k hk).1, (hT₀_bi ν hν k hk).2]
  exact ⟨rfl, rfl⟩

/-- Matrix coefficients of vectors in the image `U_μ((i_P^G(σ))^{K''})` lie in `WeakSchwartzChi`. -/
private lemma matCoeff_mem_weakSchwartzChi_of_mem_map_twistEquiv {χ : CentralCharOn d}
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K'' : Subgroup ↥d.G} (hK''o : IsOpen (K'' : Set ↥d.G)) (hK''c : IsCompact (K'' : Set ↥d.G))
    {μ : L.aMDual} (hμ : μ ∈ L.chiSlice)
    (x : (d.parInd (D.unramTwist L hL μ)).H)
    (hx : x ∈ (fixedSpace (d.parInd D) K'').map (D.twistEquiv L hL μ).toLinearMap)
    (y : (d.parInd (D.unramTwist L hL μ)).H)
    (hy : y ∈ (fixedSpace (d.parInd D) K'').map (D.twistEquiv L hL μ).toLinearMap) :
    d.matCoeff (d.parInd (D.unramTwist L hL μ)) x y ∈ d.WeakSchwartzChi χ IW := by
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨c, hc, rfl⟩
  exact D.matCoeff_twistEquiv_mem_weakSchwartzChi L hL IW hσ_adm hσ hχ hK''o hK''c ha hc hμ

/-- **Unconditional intertwining invariance of `T³_ν = T¹_ν L_{π_ν} T⁰_ν` on `L.chiSlice`**:
whenever `T⁰, T¹` are `K'`-bi-invariant and intertwining-invariant on `L.chiSlice`, and
`K'' ≤ K'` is a compact open subgroup commuting with `twistEquiv`, the sandwich section relative
to `W = (i_P^G(σ))^{K''}` is intertwining-invariant on `L.chiSlice` for every bounded intertwiner
(with no irreducibility or unitarity requirement). -/
theorem isIntertwiningInvariantOn_lpiSandwichSection {χ : CentralCharOn d}
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' K'' : Subgroup ↥d.G} (hK''o : IsOpen (K'' : Set ↥d.G)) (hK''c : IsCompact (K'' : Set ↥d.G))
    (hK''le : K'' ≤ K')
    (hcomm : ∀ (ν : L.aMDual), ∀ u ∈ K'', ∀ v,
      D.twistEquiv L hL ν ((d.parInd D).ρ u v) =
        (d.parInd (D.unramTwist L hL ν)).ρ u (D.twistEquiv L hL ν v))
    [FiniteDimensional ℂ (fixedSpace (d.parInd D) K'')]
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T₀)
    (hT₁_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T₁)
    (hT₀_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T₀) :
    D.IsIntertwiningInvariantOn L hL L.chiSlice
      (D.lpiSandwichSection L hL χ ψ IW (fixedSpace (d.parInd D) K'') T₁ T₀) := by
  let W := fixedSpace (d.parInd D) K''
  intro ν hν ν' hν' A hA
  -- Step 1: identify `U_μ(W) = (π_μ)^{K''}` and verify `T₀ μ` maps into `W`.
  let Wν := W.map (D.twistEquiv L hL ν).toLinearMap
  let Wν' := W.map (D.twistEquiv L hL ν').toLinearMap
  have : FiniteDimensional ℂ Wν := Module.Finite.map W (D.twistEquiv L hL ν).toLinearMap
  have : FiniteDimensional ℂ Wν' := Module.Finite.map W (D.twistEquiv L hL ν').toLinearMap
  have hW_eq : ∀ μ : L.aMDual,
      W.map (D.twistEquiv L hL μ).toLinearMap =
        fixedSpace (d.parInd (D.unramTwist L hL μ)) K'' := fun μ =>
    D.map_fixedSpace_twistEquiv L hL (hcomm μ)
  have hT₀W : ∀ (μ : L.aMDual), μ ∈ L.chiSlice → ∀ v, T₀ μ v ∈ W := fun μ hμ =>
    (biInvariant_mem_fixedSpace (D.biInvariant_of_twistConj L hL (hcomm μ)
      fun k hk => hT₀_bi μ hμ k (hK''le hk))).1
  have hmem := fun (μ : L.aMDual) (hμ : μ ∈ L.chiSlice) =>
    D.matCoeff_mem_weakSchwartzChi_of_mem_map_twistEquiv L hL IW hσ_adm hσ hχ hK''o hK''c hμ
  -- Step 2: rewrite both sides via `twistConj_lpiSandwichSection_eq_LpiSandwichOn` and apply
  -- intertwining naturality (`comp_LpiSandwichOn_of_intertwines`).
  rw [D.twistConj_lpiSandwichSection_eq_LpiSandwichOn L hL ψ IW (hT₀W ν hν) (hmem ν hν),
    D.twistConj_lpiSandwichSection_eq_LpiSandwichOn L hL ψ IW (hT₀W ν' hν') (hmem ν' hν')]
  have hAW : ∀ w ∈ Wν, A w ∈ Wν' := fun w hw => by
    dsimp only [Wν, Wν'] at hw ⊢
    rw [hW_eq ν] at hw; rw [hW_eq ν']
    exact fun k hk => by rw [← hA k w, hw k hk]
  have hAadj : ∀ w ∈ Wν', ContinuousLinearMap.adjoint A w ∈ Wν := fun w hw => by
    dsimp only [Wν, Wν'] at hw ⊢
    rw [hW_eq ν'] at hw; rw [hW_eq ν]
    exact adjoint_mem_fixedSpace_of_intertwines A hA K'' hw
  exact d.comp_LpiSandwichOn_of_intertwines χ ψ IW A hA hAW hAadj
    (hT₁_inv ν hν ν' hν' A hA) (hT₀_inv ν hν ν' hν' A hA)
    (fun v => ⟨T₀ ν ((D.twistEquiv L hL ν).symm v), hT₀W ν hν _, rfl⟩)
    (fun v => ⟨T₀ ν' ((D.twistEquiv L hL ν').symm v), hT₀W ν' hν' _, rfl⟩)
    (hmem ν hν) (hmem ν' hν')

/-- **Packaged existence of `T³_ν = T¹_ν L_{π_ν} T⁰_ν` over `L.chiSlice`** (compatible with
`ParIndData.exists_wavePacketChi`): given sections `T⁰, T¹` smooth along `(a_M^G)^*` on every
component of `L.chiSlice`, `K'`-bi-invariant on `L.chiSlice`, and intertwining-invariant on
`L.chiSlice`, there is a compact open subgroup `K'' ≤ K'` and a section `T³` which satisfies all
three hypotheses of `exists_wavePacketChi` on `L.chiSlice` and whose transport to `π_ν` equals
`LpiSandwichOn` on `(π_ν)^{K''}` for every `ν ∈ L.chiSlice`. -/
theorem exists_lpiSandwichSection {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hσ_adm : IsAdmissible D.σ)
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T₁ T₀ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₁_cd : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₁ (ν + x))
    (hT₀_cd : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₀ (ν + x))
    (hT₁_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T₁)
    (hT₀_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T₀)
    (hT₁_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T₁)
    (hT₀_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T₀) :
    ∃ (K'' : Subgroup ↥d.G) (_ : IsOpen (K'' : Set ↥d.G)) (_ : IsCompact (K'' : Set ↥d.G))
      (_ : K'' ≤ K') (T₃ : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H),
      (∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T₃ (ν + x)) ∧
      D.IsBiInvariantSectionOn L hL L.chiSlice K' T₃ ∧
      D.IsIntertwiningInvariantOn L hL L.chiSlice T₃ ∧
      ∀ ν ∈ L.chiSlice,
        ∃ (_ : FiniteDimensional ℂ (fixedSpace (d.parInd (D.unramTwist L hL ν)) K'')),
          D.twistConj L hL ν (T₃ ν) =
            d.LpiSandwichOn χ ψ IW (d.parInd (D.unramTwist L hL ν))
              (fixedSpace (d.parInd (D.unramTwist L hL ν)) K'')
              (D.twistConj L hL ν (T₁ ν)) (D.twistConj L hL ν (T₀ ν)) := by
  obtain ⟨K'', hK''o, hK''c, hK''le, hcomm, _⟩ :=
    D.exists_compactOpen_twistEquiv_mem_fixedSpace L hL hK'o
  have : FiniteDimensional ℂ (fixedSpace (d.parInd D) K'') :=
    (d.isAdmissible_parInd D hσ_adm) K'' hK''o hK''c
  let W := fixedSpace (d.parInd D) K''
  have hWsm : W ≤ localSmoothVectors F (d.parInd D) :=
    (fixedSpace_le_smoothVectors (d.parInd D) hK''o).trans
      (localSmoothVectors_of_isUltrametricDist (d.parInd D)).ge
  refine ⟨K'', hK''o, hK''c, hK''le, D.lpiSandwichSection L hL χ ψ IW W T₁ T₀,
    fun ν hν => D.contDiff_lpiSandwichSection_shift L hL ψ IW hσ_adm hσ hχ hWsm hν
      (hT₁_cd ν hν) (hT₀_cd ν hν),
    D.isBiInvariantSectionOn_lpiSandwichSection L hL ψ IW W hT₁_bi hT₀_bi,
    D.isIntertwiningInvariantOn_lpiSandwichSection L hL ψ IW hσ_adm hσ hχ hK''o hK''c hK''le
      hcomm hT₀_bi hT₁_inv hT₀_inv,
    fun ν hν => ?_⟩
  let U := D.twistEquiv L hL ν
  have hfd_map : FiniteDimensional ℂ (W.map U.toLinearMap) := Module.Finite.map W U.toLinearMap
  have hWν : W.map U.toLinearMap = fixedSpace (d.parInd (D.unramTwist L hL ν)) K'' :=
    D.map_fixedSpace_twistEquiv L hL (hcomm ν)
  have hfd_fix : FiniteDimensional ℂ (fixedSpace (d.parInd (D.unramTwist L hL ν)) K'') :=
    hWν ▸ hfd_map
  have hT₀W : ∀ v, T₀ ν v ∈ W :=
    (biInvariant_mem_fixedSpace (D.biInvariant_of_twistConj L hL (hcomm ν)
      fun k hk => hT₀_bi ν hν k (hK''le hk))).1
  have hmem :=
    D.matCoeff_mem_weakSchwartzChi_of_mem_map_twistEquiv L hL IW hσ_adm hσ hχ hK''o hK''c hν
  refine ⟨hfd_fix,
    (D.twistConj_lpiSandwichSection_eq_LpiSandwichOn L hL ψ IW hT₀W hmem).trans
      (d.LpiSandwichOn_congr_submodule χ ψ IW hWν _ _)⟩

end ParIndData

end GGPData

end GSpinGGP
