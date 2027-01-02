/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TemperedRankOne

/-!
# Single-slice unit sections and subrepresentation descent for `𝓛_π`

This file provides two building blocks for Thesis Corollary 9.5.1(ii) (Beuzart-Plessis,
*Astérisque* 418, Corollary 7.6.1(ii), pp. 183–184):

1. **Single-slice unit section** (`ParIndData.exists_unitLpiSection_on_chiSlice`,
   `ParIndData.exists_unitLpiSection`, `ParIndData.exists_multLpiSection_of_h921`): on a single
   square-integrable orbit `(L, D, hL, hsq)` with central character `χ`, given invariance of
   `𝓛_{π_ν} ≠ 0` along `(a_M^G)^*` on `L.chiSlice`, there is a smooth, uniformly bi-`K'`-invariant,
   intertwining-invariant section `T` on `L.aMDual` (in particular on `L.chiSlice`) such that
   `𝓛_{π_ν}(T_ν) = 1` when `𝓛_{π_ν} ≠ 0` and `0` otherwise.  Because `L.chiTorus` may have several
   connected components with different values of `𝓛_{π_ν} ≠ 0`, the locus
   `S_pos = {ν ∈ L.chiSlice | 𝓛_{π_ν} ≠ 0}` is treated as a clopen, intertwining-invariant union of
   components of `L.chiTorus`: finitely many test functions `f₁, …, fₖ ∈ C_c^∞(G(F))` cover the
   compact image of `S_pos` in `L.chiTorus`, and
   `T_ν = (∑_j |𝓛_{π_ν}(π_ν(f_j))|²)⁻¹ ∑_j conj(𝓛_{π_ν}(π_ν(f_j))) π_ν(f_j)` on `S_pos`
   (and `0` outside `S_pos`) is smooth, bi-`K'`-invariant, and intertwining-invariant, then extended
   to all of `L.aMDual` via `ParIndData.exists_extendSection`.  Given the nonvanishing implication
   `m(τ) ≠ 0 → 𝓛_τ ≠ 0` on `Temp(G, χ)` (Thesis Theorem 9.2.1),
   `ParIndData.mult_parInd_le_one_and_LpiNeZero_iff_of_h921` identifies the value on `L.chiSlice`
   with `m(π_ν) ∈ {0, 1}`.

2. **Closed subrepresentation descent** (`GGPData.LpiOp_eq_add_subrep`,
   `GGPData.LpiOp_subrep_eq_mult`): for an admissible representation `π'` with `H = W ⊕ Wᗮ` (`W`
   closed invariant) and a `K'`-bi-invariant operator `T'`,
   `𝓛_{π'}(T') = 𝓛_{π'|_W}(p_W T'|_W) + 𝓛_{π'|_{Wᗮ}}(p_{Wᗮ} T'|_{Wᗮ})`.  When `π'` is tempered
   with central character `χ`, `m(π') ≤ 1`, and `𝓛_{π'}(T') = m(π')`, every closed invariant
   subrepresentation `π ↪ π'` inherits `𝓛_π(T) = m(π)` for the restricted/compressed operator `T`
   (via `UnitaryRep.multiplicity_eq_add_subrep` and `GGPData.mult_ne_zero_of_Lpi_ne_zero`).

**Three cases.**  All statements are for `F` non-archimedean (`[PAdicField F]`), as
`ReducedLeviDatum`, `Lpi`, `LpiOp`, and `IsBiInvariantSection` are.  Over `ℝ` and `ℂ`, the
counterpart of Corollary 9.5.1(ii) is Beuzart-Plessis, *Astérisque* 418, Corollary 7.6.1(ii),
pp. 183–184: on any compact subset `𝒦 ⊆ 𝒳_temp(G, χ)` the single-slice sum-of-squares construction
over the compact torus `L.chiTorus` is replaced by a smooth partition of unity on `𝒦`,
`K'`-bi-invariance by finite sums of `K`-types (or the Schwartz seminorms of §2.6, p. 53), and
smooth vectors by Lie smooth vectors (`localSmoothVectors`).  The subrepresentation descent over
`ℝ` and `ℂ` has the same orthogonal-complement proof on `K`-isotypic components.
-/

noncomputable section

open Topology MeasureTheory Module
open scoped InnerProductSpace ContDiff ComplexConjugate

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. `LpiNeZero` invariance and `LpiOp` linearity / vanishing -/

/-- `LpiNeZero` is invariant under unitary equivalence. -/
theorem LpiNeZero_congr {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {π π' : UnitaryRep ↥d.G} (h : π.IsEquivalent π') :
    d.LpiNeZero χ ψ IW π ↔ d.LpiNeZero χ ψ IW π' := by
  have hdir : ∀ {ρ ρ' : UnitaryRep ↥d.G}, ρ.IsEquivalent ρ' →
      d.LpiNeZero χ ψ IW ρ → d.LpiNeZero χ ψ IW ρ' := by
    rintro ρ ρ' ⟨U, hU⟩ ⟨a, ha, b, hb, hab⟩
    have hsm {v : ρ.H} (hv : v ∈ localSmoothVectors F ρ) : U v ∈ localSmoothVectors F ρ' := by
      rw [localSmoothVectors_of_isUltrametricDist] at hv ⊢
      exact map_mem_smoothVectors (A := U.toContinuousLinearEquiv.toContinuousLinearMap) hU hv
    refine ⟨U a, hsm ha, U b, hsm hb, ?_⟩
    exact (d.Lpi_map (χ := χ) ψ IW U.toLinearIsometry a b hU).symm ▸ hab
  exact ⟨hdir h, hdir h.symm⟩

/-- If `𝓛_π = 0` on `π^∞`, then `𝓛_π(T) = 0` for every operator `T` bi-invariant under an open
subgroup `K'`. -/
theorem LpiOp_eq_zero_of_not_LpiNeZero {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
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
theorem LpiOp_sum {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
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
  have hTsum : ∀ k ∈ K, π.ρ k ∘L (∑ i ∈ s, T i) = ∑ i ∈ s, T i ∧
      (∑ i ∈ s, T i) ∘L π.ρ k = ∑ i ∈ s, T i := fun k hk => by
    constructor <;> refine ContinuousLinearMap.ext fun v => ?_
    · change π.ρ k ((ContinuousLinearMap.apply ℂ π.H v) (∑ i ∈ s, T i)) =
        (ContinuousLinearMap.apply ℂ π.H v) (∑ i ∈ s, T i)
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => DFunLike.congr_fun (hTK i hi k hk).left v
    · change (ContinuousLinearMap.apply ℂ π.H (π.ρ k v)) (∑ i ∈ s, T i) =
        (ContinuousLinearMap.apply ℂ π.H v) (∑ i ∈ s, T i)
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => DFunLike.congr_fun (hTK i hi k hk).right v
  have : FiniteDimensional ℂ (fixedSpace π K) := hadm K hKo hKc
  have hs := fixedSpace_le_localSmoothVectors (F := F) π hKo
  let b := stdOrthonormalBasis ℂ ↥(fixedSpace π K)
  have hbi_fix (i) (hi : i ∈ s) (j) : T i (b j : π.H) ∈ localSmoothVectors F π :=
    hs ((biInvariant_mem_fixedSpace (hTK i hi)).left _)
  have hsum_fix (j) : (∑ i ∈ s, T i) (b j : π.H) ∈ localSmoothVectors F π :=
    hs ((biInvariant_mem_fixedSpace hTsum).left _)
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hTsum b fun j => hmem _ (hsum_fix j) _ (hs (b j).property)]
  have hterm (j) : d.Lpi χ ψ IW π ((∑ i ∈ s, T i) (b j : π.H)) (b j : π.H) =
      ∑ i ∈ s, d.Lpi χ ψ IW π (T i (b j : π.H)) (b j : π.H) := by
    let f : ↥(localSmoothVectors F π) →ₗ[ℂ] ℂ :=
      { toFun := fun x => d.Lpi χ ψ IW π x (b j : π.H)
        map_add' := fun x y => d.Lpi_add_left_of_mem ψ IW
          (hmem x x.property _ (hs (b j).property)) (hmem y y.property _ (hs (b j).property))
        map_smul' := fun c x => d.Lpi_smul_left ψ IW c x (b j : π.H) }
    have hval' : (⟨(∑ i ∈ s, T i) (b j : π.H), hsum_fix j⟩ : ↥(localSmoothVectors F π)) =
        ∑ i ∈ s.attach, ⟨T i.val (b j : π.H), hbi_fix i.val i.property j⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change (ContinuousLinearMap.apply ℂ π.H (b j : π.H)) (∑ i ∈ s, T i) = _
      rw [map_sum]
      exact (Finset.sum_attach s fun i => T i (b j : π.H)).symm
    change f ⟨(∑ i ∈ s, T i) (b j : π.H), hsum_fix j⟩ = _
    rw [hval', map_sum]
    exact Finset.sum_attach s fun i => d.Lpi χ ψ IW π (T i (b j : π.H)) (b j : π.H)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (d.LpiOp_eq_sum_Lpi χ ψ IW (hTK i hi) b fun j =>
    hmem _ (hbi_fix i hi j) _ (hs (b j).property)).symm

/-! ## 2. Single-slice unit section -/

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- Twisting by an element of `L.dualLattice` yields a unitarily equivalent induced
representation. -/
private theorem isEquivalent_unramTwist_add_dualLattice {ν γ : L.aMDual}
    (hγ : γ ∈ L.dualLattice) :
    (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL (ν + γ))) := by
  let U : (d.parInd (D.unramTwist L hL ν)).H ≃ₗᵢ[ℂ]
      (d.parInd (D.unramTwist L hL (ν + γ))).H :=
    (D.twistEquiv L hL ν).symm.trans (D.twistEquiv L hL (ν + γ))
  refine ⟨U, fun g v => ?_⟩
  obtain ⟨w, rfl⟩ := (D.twistEquiv L hL ν).surjective v
  change D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm
      ((d.parInd (D.unramTwist L hL ν)).ρ g (D.twistEquiv L hL ν w))) =
    (d.parInd (D.unramTwist L hL (ν + γ))).ρ g
      (D.twistEquiv L hL (ν + γ) ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν w)))
  rw [LinearIsometryEquiv.symm_apply_apply, ← D.twistEquiv_compactRho L hL ν g w,
    LinearIsometryEquiv.symm_apply_apply, ← D.compactRho_add_of_mem hγ ν g,
    D.twistEquiv_compactRho L hL (ν + γ) g w]

/-- Linearity of `twistConj` on scalar multiples. -/
private theorem twistConj_smul (ν : L.aMDual) (c : ℂ)
    (S : (d.parInd D).H →L[ℂ] (d.parInd D).H) :
    D.twistConj L hL ν (c • S) = c • D.twistConj L hL ν S :=
  ContinuousLinearMap.ext fun v => by simp [twistConj_apply]

/-- Linearity of `twistConj` on finite sums. -/
private theorem twistConj_sum {ι : Type*} (s : Finset ι) (ν : L.aMDual)
    (S : ι → (d.parInd D).H →L[ℂ] (d.parInd D).H) :
    D.twistConj L hL ν (∑ i ∈ s, S i) = ∑ i ∈ s, D.twistConj L hL ν (S i) :=
  ContinuousLinearMap.ext fun v => by
    simp [twistConj_apply, map_sum]

/-- Complex scalar multiplication of `ℝ`-smooth maps is `ℝ`-smooth. -/
private theorem contDiff_complex_smul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {f : E → ℂ} {g : E → H} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => f x • g x :=
  have hbil : IsBoundedBilinearMap ℂ (fun p : ℂ × H => p.1 • p.2) := isBoundedBilinearMap_smul
  (hbil.contDiff.restrict_scalars ℝ).comp (hf.prodMk hg)

/-- `ν ↦ 𝓛_{π_ν}(π_ν(f))` is invariant under unitary equivalences between `π_ν` and `π_{ν'}`. -/
private theorem LpiOp_testSection_eq_of_isEquivalent {χ : CentralCharOn d}
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G)
    {ν ν' : L.aMDual}
    (heq : (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL ν'))) :
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν'))
        (D.twistConj L hL ν' (D.testSection L hL f ν')) =
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (D.twistConj L hL ν (D.testSection L hL f ν)) := by
  obtain ⟨U, hU⟩ := heq
  have hinv := D.isIntertwiningInvariant_testSection L hL hf ν ν'
    U.toContinuousLinearEquiv.toContinuousLinearMap hU
  have hconj : D.twistConj L hL ν' (D.testSection L hL f ν') =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        D.twistConj L hL ν (D.testSection L hL f ν) ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h1 := DFunLike.congr_fun hinv (U.symm w)
    change U (D.twistConj L hL ν (D.testSection L hL f ν) (U.symm w)) =
      D.twistConj L hL ν' (D.testSection L hL f ν') (U (U.symm w)) at h1
    rw [U.apply_symm_apply] at h1
    exact h1.symm
  rw [hconj]
  exact d.LpiOp_conj χ ψ IW U hU _

/-- Finite cover of the compact nonvanishing locus `{ν ∈ L.chiSlice | 𝓛_{π_ν} ≠ 0}` by test
functions `f_i ∈ C_c^∞(G(F))` with a common open subgroup `K'` under which every `f_i` is
bi-invariant. -/
private theorem exists_finite_testFunctions_cover_lpiNeZero
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))) :
    ∃ (n : ℕ) (f : Fin n → (↥d.G → ℂ)) (K' : Subgroup ↥d.G),
      IsOpen (K' : Set ↥d.G) ∧
      (∀ i, f i ∈ testFunctions ↥d.G) ∧
      (∀ i, D.IsBiInvariantSection L hL K' (D.testSection L hL (f i))) ∧
      ∀ ν ∈ L.chiSlice, d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) →
        ∃ i : Fin n, d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistConj L hL ν (D.testSection L hL (f i) ν)) ≠ 0 := by
  classical
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hσ_adm : IsAdmissible D.σ := ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq
  have hσ_wk : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)) :=
    D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq
  -- Step 1: The image `S_tor` of the nonvanishing locus in `L.chiTorus` is clopen, hence compact.
  let S_pos : Set L.aMDual := {ν | d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))}
  have hS_lat (ν : L.aMDual) {γ : L.aMDual} (hγ : γ ∈ L.dualLattice) :
      ν + γ ∈ S_pos ↔ ν ∈ S_pos :=
    (d.LpiNeZero_congr ψ IW (D.isEquivalent_unramTwist_add_dualLattice L hL hγ)).symm
  let χ_bool : L.aMDual → Bool := fun ν => decide (ν ∈ S_pos)
  have hχ_slice : ContinuousOn χ_bool L.chiSlice :=
    L.continuousOn_chiSlice fun ν hν =>
      (continuous_const (y := χ_bool ν)).congr fun x => by
        simp only [χ_bool, S_pos, Set.mem_ofPred_eq, htwist ν hν x]
  have hχ_tor : Continuous fun q : ↥L.chiTorus => χ_bool (q : L.iaMF).out :=
    L.continuous_chiTorus_out hχ_slice fun ν _ γ hγ => by
      simp only [χ_bool, hS_lat ν hγ]
  let S_tor : Set ↥L.chiTorus := {q | (q : L.iaMF).out ∈ S_pos}
  have hS_tor_compact : IsCompact S_tor := by
    have hclosed : IsClosed S_tor := by
      have heq : S_tor = (fun q : ↥L.chiTorus => χ_bool (q : L.iaMF).out) ⁻¹' {true} := by
        ext q; simp [S_tor, χ_bool]
      rw [heq]
      exact (isClosed_discrete {true}).preimage hχ_tor
    exact hclosed.isCompact
  -- Step 2: Continuity on `L.chiTorus` of `ν ↦ 𝓛_{π_ν}(π_ν(f))` for each test function `f`.
  let φ : (↥d.G → ℂ) → L.aMDual → ℂ := fun f ν =>
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistConj L hL ν (D.testSection L hL f ν))
  have hφ_tor_cont : ∀ {f : ↥d.G → ℂ}, f ∈ testFunctions ↥d.G →
      Continuous fun q : ↥L.chiTorus => φ f (q : L.iaMF).out := by
    intro f hf
    obtain ⟨Kf, hKfo, hKfc, hKfbi⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
    have hcont : ContinuousOn (φ f) L.chiSlice :=
      L.continuousOn_chiSlice fun ν hν =>
        (D.contDiff_LpiOp_section_shift L hL ψ IW hσ_adm hσ_wk hχ hKfo hν
          ((D.contDiff_testSection L hL hf).comp (contDiff_const.add L.aMGDual.subtypeL.contDiff))
          fun μ _ => D.isBiInvariantSection_testSection L hL hf hKfc hKfbi μ).continuous
    exact L.continuous_chiTorus_out hcont fun ν _ γ hγ =>
      D.LpiOp_testSection_eq_of_isEquivalent L hL ψ IW hf
        (D.isEquivalent_unramTwist_add_dualLattice L hL hγ)
  -- Step 3: Pointwise test function `f_q` at each `q ∈ S_tor`, then finite subcover by compactness.
  have hex : ∀ q ∈ S_tor, ∃ f ∈ testFunctions ↥d.G, φ f (q : L.iaMF).out ≠ 0 := by
    intro q hq
    have hq_slice : (q : L.iaMF).out ∈ L.chiSlice := L.mem_chiTorus_iff.mp q.property
    obtain ⟨p, hp, r, hr, hpr⟩ := hq
    have hadmq : IsAdmissible (d.parInd (D.unramTwist L hL (q : L.iaMF).out)) :=
      ParIndData.isAdmissible_parInd_of_isSquareIntegrable
        (ParIndData.isSquareIntegrable_leviRep_unramTwist hsq (q : L.iaMF).out)
    have hmemq : ∀ x ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (q : L.iaMF).out)),
        ∀ y ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL (q : L.iaMF).out)),
          d.matCoeff (d.parInd (D.unramTwist L hL (q : L.iaMF).out)) x y ∈
            d.WeakSchwartzChi χ IW := fun x hx y hy =>
      D.matCoeff_unramTwist_mem_weakSchwartzChi L hL IW hσ_adm hσ_wk hχ hq_slice hx hy
    obtain ⟨f, hf, hne⟩ := d.exists_LpiOp_opOf_ne_zero χ ψ IW hadmq hmemq
      (fun _ ha _ hb _ hc _ he =>
        D.Lpi_mul_Lpi_of_isSquareIntegrable L hL hsq ψ IW hχ hq_slice ha hb hc he) hp hr hpr
    exact ⟨f, hf, by simpa only [φ, D.twistConj_testSection] using hne⟩
  choose f_choice hf_test hf_ne using fun q : S_tor => hex q.val q.property
  have hcover : S_tor ⊆ ⋃ q : S_tor, {r : ↥L.chiTorus | φ (f_choice q) (r : L.iaMF).out ≠ 0} :=
    fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hf_ne ⟨q, hq⟩⟩
  have hopen : ∀ q : S_tor, IsOpen {r : ↥L.chiTorus | φ (f_choice q) (r : L.iaMF).out ≠ 0} :=
    fun q => isOpen_ne.preimage (hφ_tor_cont (hf_test q))
  obtain ⟨I, hI⟩ := hS_tor_compact.elim_finite_subcover _ hopen hcover
  -- Step 4: Index by `Fin I.card` and intersect the open bi-invariance subgroups.
  let e : Fin I.card ≃ ↥I := I.equivFin.symm
  let f : Fin I.card → (↥d.G → ℂ) := fun i => f_choice (e i).val
  have hf : ∀ i, f i ∈ testFunctions ↥d.G := fun i => hf_test (e i).val
  have hbi_all : ∀ i, ∃ Ki : Subgroup ↥d.G, IsOpen (Ki : Set ↥d.G) ∧
      IsCompact (Ki : Set ↥d.G) ∧ IsBiInvariant Ki (f i) :=
    fun i => exists_biInvariant exists_compactOpenSubgroup_subset (hf i)
  choose Ki hKio hKic hKibi using hbi_all
  let K' : Subgroup ↥d.G := ⨅ i : Fin I.card, Ki i
  have hK'o : IsOpen (K' : Set ↥d.G) := by
    have hset : (K' : Set ↥d.G) = ⋂ i : Fin I.card, (Ki i : Set ↥d.G) := by
      ext g; simp [K']
    rw [hset]
    exact isOpen_iInter_of_finite hKio
  refine ⟨I.card, f, K', hK'o, hf, fun i ν k hk =>
    D.isBiInvariantSection_testSection L hL (hf i) (hKic i) (hKibi i) ν k (iInf_le Ki i hk),
    fun ν hν hνpos => ?_⟩
  let r : ↥L.chiTorus := ⟨QuotientAddGroup.mk ν, L.mk_mem_chiTorus_iff.mpr hν⟩
  obtain ⟨γ, hγ⟩ := QuotientAddGroup.mk_out_eq_add L.dualLattice ν
  have hr : r ∈ S_tor := by
    change (QuotientAddGroup.mk ν : L.iaMF).out ∈ S_pos
    rwa [hγ, hS_lat ν γ.property]
  obtain ⟨q, hqI, hqne⟩ := Set.mem_iUnion₂.mp (hI hr)
  refine ⟨e.symm ⟨q, hqI⟩, ?_⟩
  have hqne' : φ (f_choice q) (r : L.iaMF).out ≠ 0 := hqne
  have hφeq : φ (f_choice q) (r : L.iaMF).out = φ (f_choice q) ν := by
    change φ (f_choice q) (QuotientAddGroup.mk ν : L.iaMF).out = _
    rw [hγ]
    exact D.LpiOp_testSection_eq_of_isEquivalent L hL ψ IW (hf_test q)
      (D.isEquivalent_unramTwist_add_dualLattice L hL γ.property)
  rw [hφeq] at hqne'
  simpa [f, Equiv.apply_symm_apply] using hqne'

open Classical in
/-- **Single-slice unit section** (building block for Thesis Corollary 9.5.1(ii); Beuzart-Plessis,
*Astérisque* 418, Corollary 7.6.1(ii), pp. 183–184): on one square-integrable orbit
`(L, D, hL, hsq)` with central character `χ`, given invariance `htwist` of `𝓛_{π_ν} ≠ 0` under
translations by `(a_M^G)^*` on `L.chiSlice`, there exists an open subgroup `K'` of `G(F)` and a
section `T` on `L.chiSlice` which is smooth along `(a_M^G)^*`, uniformly bi-`K'`-invariant, and
intertwining-invariant, such that for every `ν ∈ L.chiSlice`,
`𝓛_{π_ν}(T_ν) = 1` if `𝓛_{π_ν} ≠ 0` and `0` otherwise.

The locus `S_pos = {ν ∈ L.chiSlice | 𝓛_{π_ν} ≠ 0}` is a clopen, intertwining-invariant union of
connected components of `L.chiTorus` (not assumed to be empty or all of `L.chiTorus`).

**Three cases.**  `F` is `p`-adic here (using compactness of `L.chiTorus` and a finite sum of
squares `∑_j |𝓛_{π_ν}(π_ν(f_j))|²`).  Over `ℝ` and `ℂ`, `L.chiSlice = (a_M^G)^*` is not compact;
the counterpart is Beuzart-Plessis, Corollary 7.6.1(ii), pp. 183–184, on any compact subset of
`i(a_M^G)^*`, constructed with a smooth partition of unity and finite sums of `K`-types. -/
theorem exists_unitLpiSection_on_chiSlice
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))) :
    ∃ (K' : Subgroup ↥d.G) (_ : IsOpen (K' : Set ↥d.G))
      (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H),
      (∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T (ν + x)) ∧
      D.IsBiInvariantSectionOn L hL L.chiSlice K' T ∧
      D.IsIntertwiningInvariantOn L hL L.chiSlice T ∧
      ∀ ν ∈ L.chiSlice,
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T ν)) =
          if d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) then 1 else 0 := by
  have hσ_adm : IsAdmissible D.σ := ParIndData.isAdmissible_σ_of_isSquareIntegrable hsq
  have hσ_wk : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV)) :=
    D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq
  obtain ⟨n, f, K', hK'o, hf, hbi, hcover⟩ :=
    D.exists_finite_testFunctions_cover_lpiNeZero L hL hsq ψ IW hχ htwist
  let S_pos : Set L.aMDual := {ν | d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))}
  let φ : Fin n → L.aMDual → ℂ := fun i ν =>
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistConj L hL ν (D.testSection L hL (f i) ν))
  let g : L.aMDual → ℝ := fun ν => ∑ i : Fin n, Complex.normSq (φ i ν)
  have hg_pos : ∀ ν ∈ L.chiSlice, ν ∈ S_pos → 0 < g ν := fun ν hν hpos => by
    obtain ⟨i, hi⟩ := hcover ν hν hpos
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  let T_raw : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H := fun ν =>
    (((g ν)⁻¹ : ℝ) : ℂ) • ∑ i : Fin n, (conj (φ i ν)) • D.testSection L hL (f i) ν
  let T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H := S_pos.indicator T_raw
  refine ⟨K', hK'o, T, ?_, ?_, ?_, ?_⟩
  · -- Smoothness along `(a_M^G)^*` on every component of `L.chiSlice`.
    intro ν hν
    by_cases hpos : ν ∈ S_pos
    · have heq : (fun x : ↥L.aMGDual => T (ν + x)) = fun x : ↥L.aMGDual => T_raw (ν + x) :=
        funext fun x => Set.indicator_of_mem ((htwist ν hν x).mpr hpos) T_raw
      rw [heq]
      have hφ_cd (i : Fin n) : ContDiff ℝ ∞ fun x : ↥L.aMGDual => φ i (ν + x) :=
        D.contDiff_LpiOp_section_shift L hL ψ IW hσ_adm hσ_wk hχ hK'o hν
          ((D.contDiff_testSection L hL (hf i)).comp
            (contDiff_const.add L.aMGDual.subtypeL.contDiff))
          fun μ _ => hbi i μ
      have hg_cd : ContDiff ℝ ∞ fun x : ↥L.aMGDual => g (ν + x) := by
        refine ContDiff.sum fun i _ => ?_
        have hre : ContDiff ℝ ∞ fun x : ↥L.aMGDual => (φ i (ν + x)).re :=
          Complex.reCLM.contDiff.comp (hφ_cd i)
        have him : ContDiff ℝ ∞ fun x : ↥L.aMGDual => (φ i (ν + x)).im :=
          Complex.imCLM.contDiff.comp (hφ_cd i)
        have hnsq : (fun x : ↥L.aMGDual => Complex.normSq (φ i (ν + x))) =
            fun x : ↥L.aMGDual => (φ i (ν + x)).re * (φ i (ν + x)).re +
              (φ i (ν + x)).im * (φ i (ν + x)).im :=
          funext fun x => Complex.normSq_apply _
        rw [hnsq]
        exact (hre.mul hre).add (him.mul him)
      have hg_ne : ∀ x : ↥L.aMGDual, g (ν + x) ≠ 0 := fun x =>
        (hg_pos (ν + x) (L.chiSlice.add_mem hν (L.aMGDual_le_chiSlice x.property))
          ((htwist ν hν x).mpr hpos)).ne'
      have hinv_cd : ContDiff ℝ ∞ fun x : ↥L.aMGDual => (((g (ν + x))⁻¹ : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (hg_cd.inv hg_ne)
      refine contDiff_complex_smul hinv_cd (ContDiff.sum fun i _ => contDiff_complex_smul ?_ ?_)
      · exact Complex.conjCLE.contDiff.comp (hφ_cd i)
      · exact (D.contDiff_testSection L hL (hf i)).comp
          (contDiff_const.add L.aMGDual.subtypeL.contDiff)
    · have heq : (fun x : ↥L.aMGDual => T (ν + x)) = fun _ => 0 :=
        funext fun x => Set.indicator_of_notMem (mt (htwist ν hν x).mp hpos) T_raw
      rw [heq]
      exact contDiff_const
  · -- Uniform bi-`K'`-invariance on `L.chiSlice`.
    intro ν hν k hk
    dsimp only [T]
    by_cases hpos : ν ∈ S_pos
    · rw [Set.indicator_of_mem hpos]
      dsimp only [T_raw]
      rw [D.twistConj_smul, D.twistConj_sum]
      have hi_bi (i : Fin n) :
          (d.parInd (D.unramTwist L hL ν)).ρ k ∘L
              D.twistConj L hL ν (conj (φ i ν) • D.testSection L hL (f i) ν) =
            D.twistConj L hL ν (conj (φ i ν) • D.testSection L hL (f i) ν) ∧
          D.twistConj L hL ν (conj (φ i ν) • D.testSection L hL (f i) ν) ∘L
              (d.parInd (D.unramTwist L hL ν)).ρ k =
            D.twistConj L hL ν (conj (φ i ν) • D.testSection L hL (f i) ν) := by
        obtain ⟨h1, h2⟩ := hbi i ν k hk
        rw [D.twistConj_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h1, h2]
        exact ⟨rfl, rfl⟩
      constructor <;> refine ContinuousLinearMap.ext fun v => ?_
      · change (d.parInd (D.unramTwist L hL ν)).ρ k
            ((((g ν)⁻¹ : ℝ) : ℂ) •
              (ContinuousLinearMap.apply ℂ (d.parInd (D.unramTwist L hL ν)).H v)
                (∑ i : Fin n, _)) =
          (((g ν)⁻¹ : ℝ) : ℂ) •
            (ContinuousLinearMap.apply ℂ (d.parInd (D.unramTwist L hL ν)).H v) (∑ i : Fin n, _)
        rw [map_smul, map_sum, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hi_bi i).left v
      · change (((g ν)⁻¹ : ℝ) : ℂ) •
            (ContinuousLinearMap.apply ℂ (d.parInd (D.unramTwist L hL ν)).H
              ((d.parInd (D.unramTwist L hL ν)).ρ k v)) (∑ i : Fin n, _) =
          (((g ν)⁻¹ : ℝ) : ℂ) •
            (ContinuousLinearMap.apply ℂ (d.parInd (D.unramTwist L hL ν)).H v) (∑ i : Fin n, _)
        rw [map_sum, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hi_bi i).right v
    · rw [Set.indicator_of_notMem hpos, twistConj_zero, ContinuousLinearMap.comp_zero,
        ContinuousLinearMap.zero_comp]
      exact ⟨rfl, rfl⟩
  · -- Intertwining invariance on `L.chiSlice`.
    intro ν hν ν' hν' A hA
    rcases eq_or_ne A 0 with rfl | hA0
    · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    have heq := ParIndData.isEquivalent_parInd_unramTwist hsq hA0 hA
    have hiff : ν ∈ S_pos ↔ ν' ∈ S_pos := d.LpiNeZero_congr ψ IW heq
    dsimp only [T]
    by_cases hpos : ν ∈ S_pos
    · have hpos' : ν' ∈ S_pos := hiff.mp hpos
      rw [Set.indicator_of_mem hpos, Set.indicator_of_mem hpos']
      dsimp only [T_raw]
      have hφeq (i : Fin n) : φ i ν' = φ i ν :=
        D.LpiOp_testSection_eq_of_isEquivalent L hL ψ IW (hf i) heq
      have hgeq : g ν' = g ν := Finset.sum_congr rfl fun i _ => by rw [hφeq i]
      rw [hgeq, D.twistConj_smul, D.twistConj_smul, D.twistConj_sum, D.twistConj_sum]
      refine ContinuousLinearMap.ext fun v => ?_
      change A ((((g ν)⁻¹ : ℝ) : ℂ) •
          (ContinuousLinearMap.apply ℂ (d.parInd (D.unramTwist L hL ν)).H v) (∑ i : Fin n, _)) =
        (((g ν)⁻¹ : ℝ) : ℂ) •
          (ContinuousLinearMap.apply ℂ (d.parInd (D.unramTwist L hL ν')).H (A v)) (∑ i : Fin n, _)
      rw [map_smul, map_sum, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change A (D.twistConj L hL ν (conj (φ i ν) • D.testSection L hL (f i) ν) v) =
        D.twistConj L hL ν' (conj (φ i ν') • D.testSection L hL (f i) ν') (A v)
      rw [hφeq i, D.twistConj_smul, D.twistConj_smul]
      change A (conj (φ i ν) • _) = conj (φ i ν) • _
      rw [map_smul]
      congr 1
      exact DFunLike.congr_fun
        (D.isIntertwiningInvariant_testSection L hL (hf i) ν ν' A hA) v
    · rw [Set.indicator_of_notMem hpos, Set.indicator_of_notMem (mt hiff.mpr hpos),
        twistConj_zero, twistConj_zero, ContinuousLinearMap.comp_zero,
        ContinuousLinearMap.zero_comp]
  · -- Evaluation of `LpiOp` at every `ν ∈ L.chiSlice`.
    intro ν hν
    dsimp only [T]
    by_cases hpos : ν ∈ S_pos
    · have hpos' : d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) := hpos
      rw [ite_eq_left hpos', Set.indicator_of_mem hpos]
      dsimp only [T_raw]
      rw [D.twistConj_smul, D.twistConj_sum, d.LpiOp_smul]
      have hadmν : IsAdmissible (d.parInd (D.unramTwist L hL ν)) :=
        ParIndData.isAdmissible_parInd_of_isSquareIntegrable
          (ParIndData.isSquareIntegrable_leviRep_unramTwist hsq ν)
      have hmemν : ∀ x ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
          ∀ y ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
            d.matCoeff (d.parInd (D.unramTwist L hL ν)) x y ∈ d.WeakSchwartzChi χ IW :=
        fun x hx y hy => D.matCoeff_unramTwist_mem_weakSchwartzChi L hL IW hσ_adm hσ_wk hχ hν hx hy
      rw [d.LpiOp_sum ψ IW hadmν hmemν hK'o Finset.univ _ fun i _ k hk => by
        obtain ⟨h1, h2⟩ := hbi i ν k hk
        rw [D.twistConj_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h1, h2]
        exact ⟨rfl, rfl⟩]
      have hsum : (∑ i : Fin n, d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistConj L hL ν (conj (φ i ν) • D.testSection L hL (f i) ν))) = (g ν : ℂ) := by
        calc _ = ∑ i : Fin n, conj (φ i ν) * φ i ν :=
              Finset.sum_congr rfl fun i _ => by rw [D.twistConj_smul, d.LpiOp_smul]
          _ = ∑ i : Fin n, (Complex.normSq (φ i ν) : ℂ) :=
              Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (Complex.mul_conj _)
          _ = (g ν : ℂ) := by simp [g]
      rw [hsum, ← Complex.ofReal_mul, inv_mul_cancel₀ (hg_pos ν hν hpos).ne', Complex.ofReal_one]
    · have hneg' : ¬ d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) := hpos
      rw [ite_eq_right hneg', Set.indicator_of_notMem hpos, twistConj_zero, d.LpiOp_zero]

open Classical in
/-- **Extended unit section on `L.aMDual`**: upgrades `exists_unitLpiSection_on_chiSlice` via
`ParIndData.exists_extendSection` to a section on all of `L.aMDual` which is globally smooth,
bi-invariant under an open subgroup, and intertwining-invariant (matching the smooth-section
hypotheses of wave-packet and Plancherel theorems), with
`𝓛_{π_ν}(T_ν) = if LpiNeZero π_ν then 1 else 0` for every `ν ∈ L.chiSlice`.

**Three cases.**  `F` is `p`-adic here; see `exists_unitLpiSection_on_chiSlice` for the real and
complex counterpart. -/
theorem exists_unitLpiSection
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))) :
    ∃ T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H,
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T) ∧
      D.IsIntertwiningInvariant L hL T ∧
      ∀ ν ∈ L.chiSlice,
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T ν)) =
          if d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) then 1 else 0 := by
  obtain ⟨K', hK'o, T₀, hT₀_cd, hT₀_bi, hT₀_inv, hT₀_val⟩ :=
    D.exists_unitLpiSection_on_chiSlice L hL hsq ψ IW hχ htwist
  obtain ⟨T, hT_cd, hT_bi, hT_inv, hTeq⟩ :=
    ParIndData.exists_extendSection hχ hT₀_cd ⟨K', hK'o, hT₀_bi⟩ hT₀_inv
  exact ⟨T, hT_cd, hT_bi, hT_inv, fun ν hν => by rw [hTeq ν hν, hT₀_val ν hν]⟩

/-- **Single-slice section with `𝓛_{π_ν}(T_ν) = m(π_ν)`** (Thesis Corollary 9.5.1(ii) on one orbit;
Beuzart-Plessis, *Astérisque* 418, Corollary 7.6.1(ii), pp. 183–184), parameterized by the
nonvanishing implication `h921` of Thesis Theorem 9.2.1 on `Temp(G, χ)` and the twist invariance
`htwist` along `(a_M^G)^*` on `L.chiSlice`.  The section `T` is defined on all of `L.aMDual`, is
globally smooth, bi-invariant under an open subgroup, and intertwining-invariant, and satisfies
`mult ψ d π_ν ≤ 1` and `𝓛_{π_ν}(T_ν) = ((mult ψ d π_ν).toNat : ℂ)` for every `ν ∈ L.chiSlice`.

**Three cases.**  `F` is `p`-adic here; over `ℝ` and `ℂ`, the counterpart is Beuzart-Plessis,
Corollary 7.6.1(ii), pp. 183–184, on any compact subset of `i(a_M^G)^*`. -/
theorem exists_multLpiSection_of_h921
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (h921 : ∀ τ : UnitaryRep ↥d.G, IsTempCC d χ τ → mult ψ d τ ≠ 0 → d.LpiNeZero χ ψ IW τ)
    (htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))) :
    ∃ T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H,
      ContDiff ℝ ∞ T ∧
      (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T) ∧
      D.IsIntertwiningInvariant L hL T ∧
      ∀ ν ∈ L.chiSlice,
        mult ψ d (d.parInd (D.unramTwist L hL ν)) ≤ 1 ∧
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T ν)) =
          ((mult ψ d (d.parInd (D.unramTwist L hL ν))).toNat : ℂ) := by
  classical
  obtain ⟨T, hT_cd, hT_bi, hT_inv, hT_val⟩ :=
    D.exists_unitLpiSection L hL hsq ψ IW hχ htwist
  refine ⟨T, hT_cd, hT_bi, hT_inv, fun ν hν => ?_⟩
  set Dν := D.unramTwist L hL ν
  have hσν : IsTempered Dν.σ :=
    Dν.isTempered_σ_of_isSquareIntegrable L hL
      (ParIndData.isSquareIntegrable_leviRep_unramTwist hsq ν)
  have hχν : HasCentralChar (d.parInd Dν) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)) :=
    ParIndData.hasCentralChar_of_mem_chiSlice hχ hν
  obtain ⟨hle, hiff⟩ := Dν.mult_parInd_le_one_and_LpiNeZero_iff_of_h921 hσν ψ IW hχν h921
  refine ⟨hle, (hT_val ν hν).trans ?_⟩
  rcases Order.le_one_iff.mp hle with hm0 | hm1
  · rw [hm0, ENat.toNat_zero, Nat.cast_zero, ite_eq_right (mt hiff.mp (not_not.mpr hm0))]
  · rw [hm1, ENat.toNat_one, Nat.cast_one, ite_eq_left (hiff.mpr (hm1 ▸ one_ne_zero))]

end ParIndData

/-! ## 3. Additivity of `LpiOp` and closed subrepresentation descent -/

/-- The compression of a `K'`-bi-invariant operator to a closed `G`-invariant subspace `W` is
`K'`-bi-invariant for `π|_W`. -/
private theorem biInvariant_compress_subrep {G : Type*} [Group G] [TopologicalSpace G]
    (π : UnitaryRep G) (W : Submodule ℂ π.H) [CompleteSpace W] (hW : IsClosed (W : Set π.H))
    (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) {K' : Subgroup G} {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) :
    let Tw : (π.subrep W hW hWi).H →L[ℂ] (π.subrep W hW hWi).H :=
      W.orthogonalProjectionOnto ∘L T ∘L W.subtypeL
    ∀ k ∈ K', (π.subrep W hW hWi).ρ k ∘L Tw = Tw ∧ Tw ∘L (π.subrep W hW hWi).ρ k = Tw := by
  intro Tw k hk
  constructor <;> refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
  · change π.ρ k (W.starProjection (T (w : W).val)) = W.starProjection (T (w : W).val)
    exact (π.isUnitary.starProjection_apply_comm hWi k _).symm.trans
      (congrArg W.starProjection (DFunLike.congr_fun (hT k hk).left (w : W).val))
  · change W.starProjection (T (π.ρ k (w : W).val)) = W.starProjection (T (w : W).val)
    exact congrArg W.starProjection (DFunLike.congr_fun (hT k hk).right (w : W).val)

/-- An orthonormal basis of `π^K` obtained by joining orthonormal bases of `(π|_W)^K` and
`(π|_{Wᗮ})^K`. -/
private theorem exists_fixedSpaceOrthonormalBasisSum {G : Type*} [Group G] [TopologicalSpace G]
    (π : UnitaryRep G) (W : Submodule ℂ π.H) [CompleteSpace W] (hW : IsClosed (W : Set π.H))
    (hWi : ∀ g, ∀ v ∈ W, π.ρ g v ∈ W) (K : Subgroup G)
    [FiniteDimensional ℂ ↥(fixedSpace π K)]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ ↥(fixedSpace (π.subrep W hW hWi) K))
    (b₂ : OrthonormalBasis ι₂ ℂ ↥(fixedSpace (π.subrepOrth W hWi) K)) :
    ∃ b : OrthonormalBasis (ι₁ ⊕ ι₂) ℂ ↥(fixedSpace π K),
      (∀ i, ((b (Sum.inl i) : ↥(fixedSpace π K)) : π.H) = ((b₁ i).val : W).val) ∧
      (∀ j, ((b (Sum.inr j) : ↥(fixedSpace π K)) : π.H) = ((b₂ j).val : Wᗮ).val) := by
  let j₁ : ↥(fixedSpace (π.subrep W hW hWi) K) → ↥(fixedSpace π K) := fun x =>
    ⟨(x.val : W).val, fun k hk => congrArg Subtype.val (x.property k hk)⟩
  let j₂ : ↥(fixedSpace (π.subrepOrth W hWi) K) → ↥(fixedSpace π K) := fun x =>
    ⟨(x.val : Wᗮ).val, fun k hk => congrArg Subtype.val (x.property k hk)⟩
  let v : ι₁ ⊕ ι₂ → ↥(fixedSpace π K) := Sum.elim (fun i => j₁ (b₁ i)) (fun j => j₂ (b₂ j))
  have hon : Orthonormal ℂ v := by
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · rcases x with i | j
      · exact b₁.orthonormal.left i
      · exact b₂.orthonormal.left j
    · rcases x with i | i <;> rcases y with j | j
      · exact b₁.orthonormal.right fun h => hxy (congrArg Sum.inl h)
      · change ⟪((b₁ i).val : W).val, ((b₂ j).val : Wᗮ).val⟫_ℂ = 0
        exact Submodule.inner_right_of_mem_orthogonal ((b₁ i).val : W).property
          ((b₂ j).val : Wᗮ).property
      · change ⟪((b₂ i).val : Wᗮ).val, ((b₁ j).val : W).val⟫_ℂ = 0
        exact inner_eq_zero_symm.mp
          (Submodule.inner_right_of_mem_orthogonal ((b₁ j).val : W).property
            ((b₂ i).val : Wᗮ).property)
      · exact b₂.orthonormal.right fun h => hxy (congrArg Sum.inr h)
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hu_orth : ∀ x, ⟪v x, u⟫_ℂ = 0 := fun x =>
      hu _ (Submodule.subset_span ⟨x, rfl⟩)
    let u₁ : ↥(fixedSpace (π.subrep W hW hWi) K) :=
      ⟨W.orthogonalProjectionOnto (u : π.H), fun k hk => Subtype.ext <|
        (π.isUnitary.starProjection_apply_comm hWi k _).symm.trans
          (congrArg W.starProjection (u.property k hk))⟩
    let u₂ : ↥(fixedSpace (π.subrepOrth W hWi) K) :=
      ⟨Wᗮ.orthogonalProjectionOnto (u : π.H), fun k hk => Subtype.ext <|
        (π.isUnitary.starProjection_apply_comm
          (fun g _ hv => π.isUnitary.apply_mem_orthogonal hWi g hv) k _).symm.trans
          (congrArg Wᗮ.starProjection (u.property k hk))⟩
    have hu₁ : u₁ = 0 := by
      refine b₁.repr.injective (PiLp.ext fun i => ?_)
      rw [map_zero, PiLp.zero_apply, b₁.repr_apply_apply]
      have h1 : ⟪((b₁ i).val : W).val, (u : π.H)⟫_ℂ = 0 := hu_orth (Sum.inl i)
      change ⟪((b₁ i).val : W).val, W.starProjection (u : π.H)⟫_ℂ = 0
      rw [← h1, eq_comm, ← sub_eq_zero, ← inner_sub_right]
      exact inner_eq_zero_symm.mp
        (W.starProjection_inner_eq_zero (u : π.H) _ ((b₁ i).val : W).property)
    have hu₂ : u₂ = 0 := by
      refine b₂.repr.injective (PiLp.ext fun j => ?_)
      rw [map_zero, PiLp.zero_apply, b₂.repr_apply_apply]
      have h2 : ⟪((b₂ j).val : Wᗮ).val, (u : π.H)⟫_ℂ = 0 := hu_orth (Sum.inr j)
      change ⟪((b₂ j).val : Wᗮ).val, Wᗮ.starProjection (u : π.H)⟫_ℂ = 0
      rw [← h2, eq_comm, ← sub_eq_zero, ← inner_sub_right]
      exact inner_eq_zero_symm.mp
        (Wᗮ.starProjection_inner_eq_zero (u : π.H) _ ((b₂ j).val : Wᗮ).property)
    refine Subtype.ext ?_
    rw [← W.starProjection_add_starProjection_orthogonal (u : π.H)]
    have h1 : W.starProjection (u : π.H) = 0 := congrArg (fun x => (x.val : W).val) hu₁
    have h2 : Wᗮ.starProjection (u : π.H) = 0 := congrArg (fun x => (x.val : Wᗮ).val) hu₂
    rw [h1, h2, add_zero]
    rfl
  refine ⟨OrthonormalBasis.mkOfOrthogonalEqBot hon hsp, fun i => ?_, fun j => ?_⟩
  · exact congrArg Subtype.val
      (congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon hsp) (Sum.inl i))
  · exact congrArg Subtype.val
      (congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon hsp) (Sum.inr j))

/-- **Additivity of `LpiOp` over `H = W ⊕ Wᗮ`**: for an admissible unitary representation `π`
whose smooth matrix coefficients lie in `𝒞^w(A_G(F)\G(F), χ⁻¹)`, a closed `G`-invariant subspace
`W`, and an operator `T` bi-invariant under an open subgroup `K'`,
`𝓛_π(T) = 𝓛_{π|_W}(p_W T|_W) + 𝓛_{π|_{Wᗮ}}(p_{Wᗮ} T|_{Wᗮ})`.

**Three cases.**  `F` is `p`-adic here (using `K'`-bi-invariance).  Over `ℝ` and `ℂ`, the same
splitting holds on finite sums of `K`-isotypic subspaces. -/
theorem LpiOp_eq_add_subrep {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G} (hadm : IsAdmissible π)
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
  have hW : IsClosed (W : Set π.H) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hK'o.mem_nhds K'.one_mem)
  have hTK : ∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T := fun k hk => hT k (hK hk)
  have hWo : IsClosed (Wᗮ : Set π.H) := Submodule.isClosed_orthogonal W
  have hWoi : ∀ g, ∀ v ∈ Wᗮ, π.ρ g v ∈ Wᗮ :=
    fun g _ hv => π.isUnitary.apply_mem_orthogonal hWi g hv
  let τ₁ := π.subrep W hW hWi
  let τ₂ := π.subrepOrth W hWi
  let T₁ : τ₁.H →L[ℂ] τ₁.H := W.orthogonalProjectionOnto ∘L T ∘L W.subtypeL
  let T₂ : τ₂.H →L[ℂ] τ₂.H := Wᗮ.orthogonalProjectionOnto ∘L T ∘L Wᗮ.subtypeL
  have hT₁K := biInvariant_compress_subrep π W hW hWi hTK
  have hT₂K := biInvariant_compress_subrep π Wᗮ hWo hWoi hTK
  have : FiniteDimensional ℂ ↥(fixedSpace π K) := hadm K hKo hKc
  have : FiniteDimensional ℂ ↥(fixedSpace τ₁ K) :=
    (π.isAdmissible_subrep hadm W hW hWi) K hKo hKc
  have : FiniteDimensional ℂ ↥(fixedSpace τ₂ K) :=
    (π.isAdmissible_subrep hadm Wᗮ hWo hWoi) K hKo hKc
  let b₁ := stdOrthonormalBasis ℂ ↥(fixedSpace τ₁ K)
  let b₂ := stdOrthonormalBasis ℂ ↥(fixedSpace τ₂ K)
  obtain ⟨b, hb_inl, hb_inr⟩ := exists_fixedSpaceOrthonormalBasisSum π W hW hWi K b₁ b₂
  have hs := fixedSpace_le_localSmoothVectors (F := F) π hKo
  have hs₁ := fixedSpace_le_localSmoothVectors (F := F) τ₁ hKo
  have hs₂ := fixedSpace_le_localSmoothVectors (F := F) τ₂ hKo
  have hmem₁ : ∀ x ∈ localSmoothVectors F τ₁, ∀ y ∈ localSmoothVectors F τ₁,
      d.matCoeff τ₁ x y ∈ d.WeakSchwartzChi χ IW := fun x hx y hy => by
    have hsm : ∀ {z : τ₁.H}, z ∈ localSmoothVectors F τ₁ → (z : W).val ∈ localSmoothVectors F π :=
      fun {z} hz => by
        rw [localSmoothVectors_of_isUltrametricDist] at hz ⊢
        exact map_mem_smoothVectors (π := τ₁) (π' := π) (A := W.subtypeL) (fun _ _ => rfl) hz
    have hmc : d.matCoeff τ₁ x y = d.matCoeff π (x : W).val (y : W).val := funext fun g => rfl
    rw [hmc]
    exact hmem _ (hsm hx) _ (hsm hy)
  have hmem₂ : ∀ x ∈ localSmoothVectors F τ₂, ∀ y ∈ localSmoothVectors F τ₂,
      d.matCoeff τ₂ x y ∈ d.WeakSchwartzChi χ IW := fun x hx y hy => by
    have hsm : ∀ {z : τ₂.H}, z ∈ localSmoothVectors F τ₂ →
        (z : Wᗮ).val ∈ localSmoothVectors F π := fun {z} hz => by
      rw [localSmoothVectors_of_isUltrametricDist] at hz ⊢
      exact map_mem_smoothVectors (π := τ₂) (π' := π) (A := Wᗮ.subtypeL) (fun _ _ => rfl) hz
    have hmc : d.matCoeff τ₂ x y = d.matCoeff π (x : Wᗮ).val (y : Wᗮ).val := funext fun g => rfl
    rw [hmc]
    exact hmem _ (hsm hx) _ (hsm hy)
  have hL : d.LpiOp χ ψ IW π T = ∑ x, d.Lpi χ ψ IW π (T (b x : π.H)) (b x : π.H) :=
    d.LpiOp_eq_sum_Lpi χ ψ IW hTK b fun x =>
      hmem _ (hs ((biInvariant_mem_fixedSpace hTK).left _)) _ (hs (b x).property)
  have hL₁ : d.LpiOp χ ψ IW τ₁ T₁ = ∑ i, d.Lpi χ ψ IW τ₁ (T₁ (b₁ i).val) (b₁ i).val :=
    d.LpiOp_eq_sum_Lpi χ ψ IW hT₁K b₁ fun i =>
      hmem₁ _ (hs₁ ((biInvariant_mem_fixedSpace hT₁K).left _)) _ (hs₁ (b₁ i).property)
  have hL₂ : d.LpiOp χ ψ IW τ₂ T₂ = ∑ j, d.Lpi χ ψ IW τ₂ (T₂ (b₂ j).val) (b₂ j).val :=
    d.LpiOp_eq_sum_Lpi χ ψ IW hT₂K b₂ fun j =>
      hmem₂ _ (hs₂ ((biInvariant_mem_fixedSpace hT₂K).left _)) _ (hs₂ (b₂ j).property)
  change d.LpiOp χ ψ IW π T = d.LpiOp χ ψ IW τ₁ T₁ + d.LpiOp χ ψ IW τ₂ T₂
  rw [hL, hL₁, hL₂, Fintype.sum_sum_type]
  -- On each basis vector of `W^K` (resp. `(Wᗮ)^K`), the cross term vanishes by orthogonality.
  have hproj_mem {v : π.H} (hv : v ∈ fixedSpace π K) :
      W.starProjection v ∈ localSmoothVectors F π ∧
      Wᗮ.starProjection v ∈ localSmoothVectors F π := by
    refine ⟨hs fun k hk => ?_, hs fun k hk => ?_⟩
    · exact (π.isUnitary.starProjection_apply_comm hWi k v).symm.trans
        (congrArg W.starProjection (hv k hk))
    · exact (π.isUnitary.starProjection_apply_comm hWoi k v).symm.trans
        (congrArg Wᗮ.starProjection (hv k hk))
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_inl i]
    set u : π.H := ((b₁ i).val : W).val
    have hu_sm : u ∈ localSmoothVectors F π :=
      hs fun k hk => congrArg Subtype.val ((b₁ i).property k hk)
    have hTu_fix : T u ∈ fixedSpace π K := (biInvariant_mem_fixedSpace hTK).left u
    obtain ⟨h1_sm, h2_sm⟩ := hproj_mem hTu_fix
    have hsplit : T u = W.starProjection (T u) + Wᗮ.starProjection (T u) :=
      (W.starProjection_add_starProjection_orthogonal (T u)).symm
    rw [hsplit, d.Lpi_add_left_of_mem ψ IW (hmem _ h1_sm _ hu_sm) (hmem _ h2_sm _ hu_sm)]
    have hcross : d.Lpi χ ψ IW π (Wᗮ.starProjection (T u)) u = 0 :=
      d.Lpi_eq_zero_of_inner_eq_zero ψ IW fun h =>
        (Wᗮ.starProjection_apply_mem (T u)) _ (hWi h u ((b₁ i).val : W).property)
    rw [hcross, add_zero]
    exact d.Lpi_map (π := τ₁) (π' := π) ψ IW W.subtypeₗᵢ (T₁ (b₁ i).val) (b₁ i).val
      fun _ _ => rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb_inr j]
    set w : π.H := ((b₂ j).val : Wᗮ).val
    have hw_sm : w ∈ localSmoothVectors F π :=
      hs fun k hk => congrArg Subtype.val ((b₂ j).property k hk)
    have hTw_fix : T w ∈ fixedSpace π K := (biInvariant_mem_fixedSpace hTK).left w
    obtain ⟨h1_sm, h2_sm⟩ := hproj_mem hTw_fix
    have hsplit : T w = W.starProjection (T w) + Wᗮ.starProjection (T w) :=
      (W.starProjection_add_starProjection_orthogonal (T w)).symm
    rw [hsplit, d.Lpi_add_left_of_mem ψ IW (hmem _ h1_sm _ hw_sm) (hmem _ h2_sm _ hw_sm)]
    have hcross : d.Lpi χ ψ IW π (W.starProjection (T w)) w = 0 :=
      d.Lpi_eq_zero_of_inner_eq_zero ψ IW fun h =>
        inner_eq_zero_symm.mp
          ((hWoi h w ((b₂ j).val : Wᗮ).property) _ (W.starProjection_apply_mem (T w)))
    rw [hcross, zero_add]
    exact d.Lpi_map (π := τ₂) (π' := π) ψ IW Wᗮ.subtypeₗᵢ (T₂ (b₂ j).val) (b₂ j).val
      fun _ _ => rfl

/-- **Subrepresentation descent for `𝓛_π(T) = m(π)`** (the "moreover" clause of Thesis
Corollary 9.5.1(ii); Beuzart-Plessis, *Astérisque* 418, Corollary 7.6.1(ii), pp. 183–184):
if `π'` is admissible tempered with central character `χ`, `m(π') ≤ 1`, and
`𝓛_{π'}(T') = ((mult ψ d π').toNat : ℂ)` for an operator `T'` bi-invariant under an open subgroup
`K'`, then for any unitary representation `π` embedding isometrically and equivariantly into `π'`
via `S : π.H →ₗᵢ[ℂ] π'.H` and any operator `T` on `π` whose smooth matrix entries agree with
those of `T'` (`⟪w, T v⟫ = ⟪S w, T' (S v)⟫` for `v, w ∈ π^∞`, which holds in particular whenever
`S (T v) = T' (S v)` or whenever `T` and `T'` are defined weakly by the same function `f`), we have
`𝓛_π(T) = ((mult ψ d π).toNat : ℂ)` (and `mult ψ d π ≤ 1`).

**Three cases.**  `F` is `p`-adic here (using `K'`-bi-invariance and `LpiOp_eq_add_subrep`).  Over
`ℝ` and `ℂ`, the statement and orthogonal-complement proof are the same, using `K`-finite operators
and continuous equivariant forms on `π^∞`. -/
theorem LpiOp_subrep_eq_mult {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π π' : UnitaryRep ↥d.G} (hπ' : d.IsTemperedChi χ π')
    (hadm' : IsAdmissible π') (hm' : mult ψ d π' ≤ 1)
    (S : π.H →ₗᵢ[ℂ] π'.H) (hS : ∀ g v, S (π.ρ g v) = π'.ρ g (S v))
    {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T' : π'.H →L[ℂ] π'.H} (hT'_bi : ∀ k ∈ K', π'.ρ k ∘L T' = T' ∧ T' ∘L π'.ρ k = T')
    {T : π.H →L[ℂ] π.H}
    (hT : ∀ v ∈ localSmoothVectors F π, ∀ w ∈ localSmoothVectors F π,
      ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ)
    (hval : d.LpiOp χ ψ IW π' T' = ((mult ψ d π').toNat : ℂ)) :
    d.LpiOp χ ψ IW π T = ((mult ψ d π).toNat : ℂ) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  -- Step 1: Extend the inner-product identity from `π^∞` to all of `π.H` by density.
  have hdense : Dense (localSmoothVectors F π : Set π.H) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact dense_smoothVectors_of_compactOpen (fun _ hU => exists_compactOpenSubgroup_subset _ hU) π
  have hT_all (v w : π.H) : ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ := by
    have hforw (v : π.H) (hv : v ∈ localSmoothVectors F π) (w : π.H) :
        ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ := by
      have hc1 : Continuous fun x : π.H => ⟪x, T v⟫_ℂ := continuous_id.inner continuous_const
      have hc2 : Continuous fun x : π.H => ⟪S x, T' (S v)⟫_ℂ := S.continuous.inner continuous_const
      exact congrFun (hc1.ext_on hdense hc2 fun x hx => hT v hv x hx) w
    have hc1 : Continuous fun x : π.H => ⟪w, T x⟫_ℂ := continuous_const.inner T.continuous
    have hc2 : Continuous fun x : π.H => ⟪S w, T' (S x)⟫_ℂ :=
      continuous_const.inner (T'.continuous.comp S.continuous)
    exact congrFun (hc1.ext_on hdense hc2 fun x hx => hforw x hx w) v
  -- Step 2: Identify `π` with `π'|_W`, `W = range S`, and match `T` with `p_W T'|_W`.
  let W : Submodule ℂ π'.H := S.toLinearMap.range
  have hW : IsClosed (W : Set π'.H) := S.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace W := hW.completeSpace_coe
  have hWi : ∀ g, ∀ v ∈ W, π'.ρ g v ∈ W := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨π.ρ g v, hS g v⟩
  let eW : π.H ≃ₗᵢ[ℂ] (π'.subrep W hW hWi).H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := S.toLinearMap.rangeRestrict
        norm_map' := fun v => S.norm_map v }
      (fun ⟨_, ⟨v, hv⟩⟩ => ⟨v, Subtype.ext hv⟩)
  have heW : ∀ g v, eW (π.ρ g v) = (π'.subrep W hW hWi).ρ g (eW v) :=
    fun g v => Subtype.ext (hS g v)
  let T₁ : (π'.subrep W hW hWi).H →L[ℂ] (π'.subrep W hW hWi).H :=
    W.orthogonalProjectionOnto ∘L T' ∘L W.subtypeL
  let T₂ : (π'.subrepOrth W hWi).H →L[ℂ] (π'.subrepOrth W hWi).H :=
    Wᗮ.orthogonalProjectionOnto ∘L T' ∘L Wᗮ.subtypeL
  have hT₁_conj : T₁ = eW.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      eW.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨v, rfl⟩ := eW.surjective y
    refine ext_inner_left ℂ fun z => ?_
    obtain ⟨w, rfl⟩ := eW.surjective z
    have hproj : ⟪(eW w : W).val, W.starProjection (T' (S v))⟫_ℂ =
        ⟪(eW w : W).val, T' (S v)⟫_ℂ := by
      rw [eq_comm, ← sub_eq_zero, ← inner_sub_right]
      exact inner_eq_zero_symm.mp (W.starProjection_inner_eq_zero (T' (S v)) _ (eW w : W).property)
    change ⟪(eW w : W).val, W.starProjection (T' (S v))⟫_ℂ =
      ⟪eW w, eW (T (eW.symm (eW v)))⟫_ℂ
    rw [hproj, LinearIsometryEquiv.symm_apply_apply, eW.inner_map_map]
    exact (hT_all v w).symm
  have hLpi₁ : d.LpiOp χ ψ IW (π'.subrep W hW hWi) T₁ = d.LpiOp χ ψ IW π T := by
    rw [hT₁_conj]
    exact d.LpiOp_conj χ ψ IW eW heW T
  -- Step 3: Split both `LpiOp` and `mult` across `H = W ⊕ Wᗮ`.
  have hLpi_add : d.LpiOp χ ψ IW π' T' =
      d.LpiOp χ ψ IW π T + d.LpiOp χ ψ IW (π'.subrepOrth W hWi) T₂ := by
    rw [← hLpi₁]
    exact d.LpiOp_eq_add_subrep ψ IW hadm'
      (fun _ hx _ hy => d.matCoeff_mem_weakSchwartzChi IW hπ' hx hy) W hWi hK'o hT'_bi
  have hmult_add : mult ψ d π' = mult ψ d π + mult ψ d (π'.subrepOrth W hWi) := by
    simp only [mult_eq_multiplicity]
    rw [multiplicity_congr ⟨eW, heW⟩ d.H (d.xi ψ.toAddChar)]
    exact π'.multiplicity_eq_add_subrep W hW hWi d.H (d.xi ψ.toAddChar)
  -- Helper: admissible tempered `ρ` with `m(ρ) = 0` has `𝓛_ρ(R) = 0` for `K'`-bi-invariant `R`.
  have hzero_of_mult_zero : ∀ {ρ : UnitaryRep ↥d.G} (hρ : d.IsTemperedChi χ ρ)
      (hadm : IsAdmissible ρ) {R : ρ.H →L[ℂ] ρ.H},
      (∀ k ∈ K', ρ.ρ k ∘L R = R ∧ R ∘L ρ.ρ k = R) → mult ψ d ρ = 0 →
      d.LpiOp χ ψ IW ρ R = 0 := by
    intro ρ hρ hadm R hR hm0
    refine d.LpiOp_eq_zero_of_not_LpiNeZero ψ IW hadm
      (fun _ hx _ hy => d.matCoeff_mem_weakSchwartzChi IW hρ hx hy) ?_ hK'o hR
    rintro ⟨a, ha, b, hb, hab⟩
    exact d.mult_ne_zero_of_Lpi_ne_zero ψ IW hρ ha hb hab hm0
  -- Step 4: Case split on `m(π) = 0` vs `m(π) ≠ 0` using `m(π') ≤ 1`.
  have hπ_temp : d.IsTemperedChi χ π := hπ'.of_isometry S hS
  have hπ_adm : IsAdmissible π :=
    UnitaryRep.isAdmissible_of_injective hadm' S.toLinearMap S.injective hS
  have hT_bi : ∀ k ∈ K', π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T := by
    intro k hk
    constructor <;> refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    · calc ⟪w, π.ρ k (T v)⟫_ℂ = ⟪π.ρ k⁻¹ w, T v⟫_ℂ := π.isUnitary.inner_map_right k w (T v)
        _ = ⟪S (π.ρ k⁻¹ w), T' (S v)⟫_ℂ := hT_all v (π.ρ k⁻¹ w)
        _ = ⟪π'.ρ k⁻¹ (S w), T' (S v)⟫_ℂ := by rw [hS]
        _ = ⟪S w, π'.ρ k (T' (S v))⟫_ℂ := (π'.isUnitary.inner_map_right k (S w) (T' (S v))).symm
        _ = ⟪S w, T' (S v)⟫_ℂ :=
          congrArg (inner ℂ (S w)) (DFunLike.congr_fun (hT'_bi k hk).left (S v))
        _ = ⟪w, T v⟫_ℂ := (hT_all v w).symm
    · calc ⟪w, T (π.ρ k v)⟫_ℂ = ⟪S w, T' (S (π.ρ k v))⟫_ℂ := hT_all (π.ρ k v) w
        _ = ⟪S w, T' (π'.ρ k (S v))⟫_ℂ := by rw [hS]
        _ = ⟪S w, T' (S v)⟫_ℂ :=
          congrArg (inner ℂ (S w)) (DFunLike.congr_fun (hT'_bi k hk).right (S v))
        _ = ⟪w, T v⟫_ℂ := (hT_all v w).symm
  by_cases hmπ : mult ψ d π = 0
  · rw [hmπ, ENat.toNat_zero, Nat.cast_zero]
    exact hzero_of_mult_zero hπ_temp hπ_adm hT_bi hmπ
  · have hmπ_le : mult ψ d π ≤ 1 := (le_self_add.trans_eq hmult_add.symm).trans hm'
    have hmπ_eq : mult ψ d π = 1 := (Order.le_one_iff.mp hmπ_le).resolve_left hmπ
    have hm'_eq : mult ψ d π' = 1 :=
      le_antisymm hm' (hmπ_eq ▸ (le_self_add.trans_eq hmult_add.symm))
    have hm₂_eq : mult ψ d (π'.subrepOrth W hWi) = 0 := by
      rw [hm'_eq, hmπ_eq] at hmult_add
      by_contra hne
      have hge : 1 ≤ mult ψ d (π'.subrepOrth W hWi) :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
      have h2 : (2 : ℕ∞) ≤ 1 := by
        calc (2 : ℕ∞) = 1 + 1 := by norm_num
          _ ≤ 1 + mult ψ d (π'.subrepOrth W hWi) := add_le_add_right hge 1
          _ = 1 := hmult_add.symm
      exact absurd h2 (by decide)
    have hT₂_zero : d.LpiOp χ ψ IW (π'.subrepOrth W hWi) T₂ = 0 :=
      hzero_of_mult_zero (hπ'.of_isometry Wᗮ.subtypeₗᵢ fun _ _ => rfl)
        (π'.isAdmissible_subrep hadm' Wᗮ (Submodule.isClosed_orthogonal W)
          fun g _ hv => π'.isUnitary.apply_mem_orthogonal hWi g hv)
        (biInvariant_compress_subrep π' Wᗮ (Submodule.isClosed_orthogonal W)
          (fun g _ hv => π'.isUnitary.apply_mem_orthogonal hWi g hv) hT'_bi)
        hm₂_eq
    rw [hmπ_eq, ENat.toNat_one, Nat.cast_one]
    rw [hT₂_zero, add_zero] at hLpi_add
    rw [← hLpi_add, hval, hm'_eq, ENat.toNat_one, Nat.cast_one]

end GGPData

end GSpinGGP
