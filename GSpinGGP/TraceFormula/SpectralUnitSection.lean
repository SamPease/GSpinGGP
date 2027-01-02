/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LinkedTwists
import GSpinGGP.TraceFormula.TemperedRankOne

/-!
# Single-slice unit sections and subrepresentation descent for `𝓛_π`

This file provides two building blocks for Thesis Corollary 9.5.1(ii) (Beuzart-Plessis,
*Astérisque* 418, Corollary 7.6.1(ii), pp. 183–184):

1. **Single-slice unit section** (`ParIndData.exists_unitLpiSection_on_chiSlice`,
   `ParIndData.exists_unitLpiSection`, `ParIndData.exists_multLpiSection_of_h921`): on a single
   square-integrable orbit `(L, D, hL, hsq)` with central character `χ`, given invariance `htwist`
   of `𝓛_{π_ν} ≠ 0` along `(a_M^G)^*` on `L.chiSlice` (a consequence of Thesis Prop. 9.3.7;
   Beuzart-Plessis, Prop. 7.4.1), there is a smooth, uniformly bi-`K'`-invariant,
   intertwining-invariant section `T` on `L.aMDual` (in particular on `L.chiSlice`) such that
   `𝓛_{π_ν}(T_ν) = 1` when `𝓛_{π_ν} ≠ 0` and `0` otherwise.  Because `L.chiTorus` may have several
   connected components with different values of `𝓛_{π_ν} ≠ 0`, the locus
   `S_pos = {ν ∈ L.chiSlice | 𝓛_{π_ν} ≠ 0}` has clopen, intertwining-invariant image in
   `L.chiTorus`: finitely many test functions `f₁, …, fₖ ∈ C_c^∞(G(F))` cover the compact image of
   `S_pos` in `L.chiTorus`, and
   `T_ν = (∑_j |𝓛_{π_ν}(π_ν(f_j))|²)⁻¹ ∑_j conj(𝓛_{π_ν}(π_ν(f_j))) π_ν(f_j)` on `S_pos`
   (and `0` outside `S_pos`) is smooth, bi-`K'`-invariant, and intertwining-invariant, then extended
   to all of `L.aMDual` via `ParIndData.exists_extendSection`.  Given the nonvanishing implication
   `m(τ) ≠ 0 → 𝓛_τ ≠ 0` on `Temp(G, χ)` (Thesis Theorem 9.2.1),
   `ParIndData.mult_parInd_le_one_and_LpiNeZero_iff_of_h921` identifies the value on `L.chiSlice`
   with `m(π_ν) ∈ {0, 1}`.

2. **Closed subrepresentation descent** (`GGPData.LpiOp_subrep_eq_mult`): when `π'` is admissible
   and tempered with central character `χ`, `m(π') ≤ 1`, and `𝓛_{π'}(T') = m(π')` for a
   `K'`-bi-invariant operator `T'`, every closed invariant subrepresentation `π ↪ π'` inherits
   `m(π) ≤ 1` and `𝓛_π(T) = m(π)` for the restricted/compressed operator `T` (via
   `GGPData.LpiOp_eq_add_subrep`, `UnitaryRep.multiplicity_eq_add_subrep`, and
   `GGPData.mult_ne_zero_of_Lpi_ne_zero`).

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

/-! ## 1. Single-slice unit section -/

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-- Smoothness of the normalized sum-of-squares combination
`x ↦ (∑ i, |φ i x|²)⁻¹ • ∑ i, conj (φ i x) • T i x` over any real/complex normed spaces. -/
private theorem contDiff_unitSum {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {ι : Type*} [Fintype ι] {φ : ι → E → ℂ} {T : ι → E → H}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hT : ∀ i, ContDiff ℝ ∞ (T i))
    (hpos : ∀ x, 0 < ∑ i, Complex.normSq (φ i x)) :
    ContDiff ℝ ∞ fun x =>
      (((∑ i, Complex.normSq (φ i x))⁻¹ : ℝ) : ℂ) • ∑ i, conj (φ i x) • T i x := by
  have hg : ContDiff ℝ ∞ fun x => ∑ i, Complex.normSq (φ i x) :=
    ContDiff.sum fun i _ => by
      simpa only [Complex.normSq_eq_norm_sq] using (hφ i).norm_sq ℝ
  have hinv : ContDiff ℝ ∞ fun x => (((∑ i, Complex.normSq (φ i x))⁻¹ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hg.inv fun x => (hpos x).ne')
  have hsum : ContDiff ℝ ∞ fun x => ∑ i, conj (φ i x) • T i x :=
    ContDiff.sum fun i _ => (Complex.conjCLE.contDiff.comp (hφ i)).smul (hT i)
  exact hinv.smul hsum

/-- Finite cover of the compact image in `L.chiTorus` of `{ν ∈ L.chiSlice | 𝓛_{π_ν} ≠ 0}` by test
functions `f_i ∈ C_c^∞(G(F))` with a common open subgroup `K'` under which every `f_i` is
bi-invariant. -/
private theorem exists_finite_testFunctions_cover_lpiNeZero
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → (↥d.G → ℂ)) (K' : Subgroup ↥d.G),
      IsOpen (K' : Set ↥d.G) ∧
      (∀ i, f i ∈ testFunctions ↥d.G) ∧
      (∀ i, D.IsBiInvariantSection L hL K' (D.testSection L hL (f i))) ∧
      ∀ ν ∈ L.chiSlice, d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) →
        ∃ i : ι, d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistConj L hL ν (D.testSection L hL (f i) ν)) ≠ 0 := by
  classical
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  let P : L.aMDual → Prop := fun ν => d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))
  have hP_lat {ν γ : L.aMDual} (hγ : γ ∈ L.dualLattice) : P (ν + γ) ↔ P ν :=
    (exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW
      (ParIndData.isEquivalent_unramTwist_add_dualLattice (D := D) (L := L) (hL := hL) hγ ν)).symm
  -- The image `S_tor ⊆ L.chiTorus` of `{ν ∈ L.chiSlice | P ν}` is closed, hence compact.
  let indB : L.aMDual → Bool := fun ν => decide (P ν)
  have hindB_cont : ContinuousOn indB L.chiSlice :=
    L.continuousOn_chiSlice fun ν hν => by
      have hconst : (fun x : ↥L.aMGDual => indB (ν + x.val)) = fun _ => indB ν := funext fun x => by
        simp only [indB, decide_eq_decide]
        exact htwist ν hν x
      rw [hconst]
      exact continuous_const
  have hindB_tor : Continuous fun q : ↥L.chiTorus => indB (q : L.iaMF).out :=
    L.continuous_chiTorus_out hindB_cont fun ν _ γ hγ => by
      simp only [indB, decide_eq_decide]
      exact hP_lat hγ
  let S_tor : Set ↥L.chiTorus := {q : ↥L.chiTorus | P (q : L.iaMF).out}
  have hS_tor_compact : IsCompact S_tor := by
    have hcl : IsClosed S_tor := by
      have heq : S_tor = (fun q : ↥L.chiTorus => indB (q : L.iaMF).out) ⁻¹' {true} := by
        ext q; simp [S_tor, indB]
      rw [heq]
      exact isClosed_singleton.preimage hindB_tor
    exact hcl.isCompact
  -- For each `q ∈ S_tor`, choose a test function `f_q` with `𝓛_{π_{q.out}}(π(f_q)) ≠ 0`.
  let φ : (↥d.G → ℂ) → L.aMDual → ℂ := fun f ν =>
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistConj L hL ν (D.testSection L hL f ν))
  have hφ_lat {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) (ν : L.aMDual) {γ : L.aMDual}
      (hγ : γ ∈ L.dualLattice) : φ f (ν + γ) = φ f ν :=
    D.LpiOp_twistConj_eq_of_isEquivalent L hL ψ IW
      (isIntertwiningInvariantOn_univ.mpr (D.isIntertwiningInvariant_testSection L hL hf))
      trivial trivial
      (ParIndData.isEquivalent_unramTwist_add_dualLattice (D := D) (L := L) (hL := hL) hγ ν)
  have hφ_tor_cont {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) :
      Continuous fun q : ↥L.chiTorus => φ f (q : L.iaMF).out := by
    obtain ⟨Kf, hKfo, hKfc, hKfbi⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
    exact L.continuous_chiTorus_out
      (L.continuousOn_chiSlice fun ν hν =>
        (D.contDiff_LpiOp_section_shift L hL ψ IW
          (isAdmissible_σ_of_isSquareIntegrable hsq)
          (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq) hχ hKfo hν
          ((D.contDiff_testSection L hL hf).comp
            (contDiff_const.add L.aMGDual.subtypeL.contDiff))
          fun μ _ => D.isBiInvariantSection_testSection L hL hf hKfc hKfbi μ).continuous)
      fun ν _ γ hγ => hφ_lat hf ν hγ
  have hex : ∀ q : S_tor, ∃ f ∈ testFunctions ↥d.G, φ f (q.val : L.iaMF).out ≠ 0 := by
    rintro ⟨q, hq⟩
    have hν : (q : L.iaMF).out ∈ L.chiSlice := (L.mem_chiTorus_iff).mp q.property
    obtain ⟨p, hp, r, hr, hpr⟩ := hq
    obtain ⟨f, hf, hne⟩ := d.exists_LpiOp_opOf_ne_zero χ ψ IW
      (isAdmissible_parInd_unramTwist hsq (q : L.iaMF).out) (matCoeff_unramTwist_mem IW hsq hχ hν)
      (fun a ha b hb c hc e he =>
        D.Lpi_mul_Lpi_of_isSquareIntegrable L hL hsq ψ IW hχ hν ha hb hc he) hp hr hpr
    exact ⟨f, hf, by simpa only [φ, D.twistConj_testSection] using hne⟩
  choose fq hfq_mem hfq_ne using hex
  -- Cover the compact set `S_tor` by finitely many open nonvanishing sets.
  obtain ⟨I, hI⟩ := hS_tor_compact.elim_finite_subcover
    (fun q : S_tor => {r : ↥L.chiTorus | φ (fq q) (r : L.iaMF).out ≠ 0})
    (fun q => isOpen_ne.preimage (hφ_tor_cont (hfq_mem q)))
    (fun r hr => Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hfq_ne ⟨r, hr⟩⟩)
  -- Intersect the bi-invariance open subgroups of the finitely many `fq q` (`q ∈ I`).
  have hbi_each : ∀ i : ↥I, ∃ Ki : Subgroup ↥d.G,
      IsOpen (Ki : Set ↥d.G) ∧ IsCompact (Ki : Set ↥d.G) ∧ IsBiInvariant Ki (fq i.val) :=
    fun i => exists_biInvariant exists_compactOpenSubgroup_subset (hfq_mem i.val)
  choose Ki hKio hKic hKibi using hbi_each
  let K' : Subgroup ↥d.G := ⨅ i : ↥I, Ki i
  have hK'o : IsOpen (K' : Set ↥d.G) := by
    have hcoe : (K' : Set ↥d.G) = ⋂ i : ↥I, (Ki i : Set ↥d.G) := by ext g; simp [K']
    rw [hcoe]
    exact isOpen_iInter_of_finite hKio
  refine ⟨↥I, inferInstance, fun i => fq i.val, K', hK'o, fun i => hfq_mem i.val,
    fun i ν k hk => D.isBiInvariantSection_testSection L hL (hfq_mem i.val) (hKic i) (hKibi i)
      ν k (iInf_le Ki i hk), fun ν hν hPν => ?_⟩
  let r : ↥L.chiTorus := ⟨QuotientAddGroup.mk ν, L.mk_mem_chiTorus_iff.mpr hν⟩
  obtain ⟨γ, hγ⟩ := QuotientAddGroup.mk_out_eq_add L.dualLattice ν
  have hr : r ∈ S_tor := by
    change P (QuotientAddGroup.mk ν : L.iaMF).out
    rwa [hγ, hP_lat γ.property]
  obtain ⟨q, hqI, hqU⟩ := Set.mem_iUnion₂.mp (hI hr)
  refine ⟨⟨q, hqI⟩, ?_⟩
  have hqne : φ (fq q) (QuotientAddGroup.mk ν : L.iaMF).out ≠ 0 := hqU
  rwa [hγ, hφ_lat (hfq_mem q) ν γ.property] at hqne

open Classical in
/-- **Single-slice unit section on `L.chiSlice`**: on a square-integrable orbit `(L, D, hL, hsq)`
with central character `χ`, assuming `𝓛_{π_ν} ≠ 0` is invariant under `(a_M^G)^*` on `L.chiSlice`
(`htwist`), there is an open subgroup `K'` and a section `T` on `L.aMDual` which is smooth along
`(a_M^G)^*`, bi-`K'`-invariant on `L.chiSlice`, intertwining-invariant on `L.chiSlice`, and
satisfies `𝓛_{π_ν}(T_ν) = 1` when `𝓛_{π_ν} ≠ 0` and `0` otherwise.

`htwist` is a consequence of Thesis Prop. 9.3.7 (Beuzart-Plessis, *Astérisque* 418, Prop. 7.4.1);
it is also necessary, since `ν ↦ 𝓛_{π_ν}(T_ν)` is continuous with values in `{0, 1}` on the
connected sets `ν + (a_M^G)^*`.

Unlike the case of a single connected component, `L.chiTorus` may have several connected components
on which `𝓛_{π_ν} ≠ 0` takes different values; here `S_pos = {ν ∈ L.chiSlice | 𝓛_{π_ν} ≠ 0}` has
clopen image in `L.chiTorus` and `T` is set to `0` outside `S_pos`.

**Three cases.**  `F` is `p`-adic here; over `ℝ` and `ℂ`, the counterpart is Beuzart-Plessis,
Corollary 7.6.1(ii), pp. 183–184, on any compact subset of `i(a_M^G)^*`. -/
theorem exists_unitLpiSection_on_chiSlice
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))) :
    ∃ (K' : Subgroup ↥d.G) (_ : IsOpen (K' : Set ↥d.G))
      (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H),
      (∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T (ν + x.val)) ∧
      D.IsBiInvariantSectionOn L hL L.chiSlice K' T ∧
      D.IsIntertwiningInvariantOn L hL L.chiSlice T ∧
      ∀ ν ∈ L.chiSlice,
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν)) (D.twistConj L hL ν (T ν)) =
          if d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) then 1 else 0 := by
  obtain ⟨ι, _, f, K', hK'o, hf_mem, hf_bi, hcover⟩ :=
    D.exists_finite_testFunctions_cover_lpiNeZero L hL hsq ψ IW hχ htwist
  let S_pos : Set L.aMDual :=
    {ν : L.aMDual | d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))}
  let φ : ι → L.aMDual → ℂ := fun i ν =>
    d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
      (D.twistConj L hL ν (D.testSection L hL (f i) ν))
  let denom : L.aMDual → ℝ := fun ν => ∑ i : ι, Complex.normSq (φ i ν)
  have hdenom_pos : ∀ ν ∈ L.chiSlice, ν ∈ S_pos → 0 < denom ν := by
    intro ν hν hPν
    obtain ⟨i₀, hi₀⟩ := hcover ν hν hPν
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (φ i ν))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  let T_raw : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H := fun ν =>
    (((denom ν)⁻¹ : ℝ) : ℂ) • ∑ i : ι, conj (φ i ν) • D.testSection L hL (f i) ν
  let T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H := S_pos.indicator T_raw
  have hφ_eq (i : ι) {ν ν' : L.aMDual}
      (heq : (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL ν'))) :
      φ i ν' = φ i ν :=
    D.LpiOp_twistConj_eq_of_isEquivalent L hL ψ IW
      (isIntertwiningInvariantOn_univ.mpr (D.isIntertwiningInvariant_testSection L hL (hf_mem i)))
      trivial trivial heq
  have hraw_bi : D.IsBiInvariantSectionOn L hL L.chiSlice K' T_raw :=
    (IsBiInvariantSectionOn.sum Finset.univ fun i _ =>
      ((isBiInvariantSectionOn_univ.mpr (hf_bi i)).mono (Set.subset_univ _)).smul _).smul _
  have hraw_inv : D.IsIntertwiningInvariantOn L hL L.chiSlice T_raw := by
    have heq_of : ∀ ν ∈ L.chiSlice, ∀ ν' ∈ L.chiSlice,
        (∃ A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν')).H,
          A ≠ 0 ∧ ∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
            (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) →
        (d.parInd (D.unramTwist L hL ν)).IsEquivalent (d.parInd (D.unramTwist L hL ν')) := by
      rintro ν _ ν' _ ⟨A, hA0, hA⟩
      exact ParIndData.isEquivalent_parInd_unramTwist hsq hA0 hA
    refine (IsIntertwiningInvariantOn.sum Finset.univ fun i _ =>
      ((isIntertwiningInvariantOn_univ.mpr
        (D.isIntertwiningInvariant_testSection L hL (hf_mem i))).mono (Set.subset_univ _)).smul
        (fun ν => conj (φ i ν)) fun ν hν ν' hν' hA =>
          congrArg conj (hφ_eq i (heq_of ν hν ν' hν' hA))).smul
      (fun ν => (((denom ν)⁻¹ : ℝ) : ℂ)) fun ν hν ν' hν' hA => ?_
    have hd : denom ν' = denom ν := Finset.sum_congr rfl fun i _ =>
      congrArg Complex.normSq (hφ_eq i (heq_of ν hν ν' hν' hA))
    rw [hd]
  have hraw_cd : ∀ ν ∈ L.chiSlice, ν ∈ S_pos →
      ContDiff ℝ ∞ fun x : ↥L.aMGDual => T_raw (ν + x.val) := fun ν hν hPν =>
    contDiff_unitSum
      (fun i => D.contDiff_LpiOp_section_shift L hL ψ IW
        (isAdmissible_σ_of_isSquareIntegrable hsq)
        (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq) hχ hK'o hν
        ((D.contDiff_testSection L hL (hf_mem i)).comp
          (contDiff_const.add L.aMGDual.subtypeL.contDiff))
        fun μ _ => hf_bi i μ)
      (fun i => (D.contDiff_testSection L hL (hf_mem i)).comp
        (contDiff_const.add L.aMGDual.subtypeL.contDiff))
      (fun x => hdenom_pos (ν + x.val)
        (L.chiSlice.add_mem hν (L.aMGDual_le_chiSlice x.property))
        ((htwist ν hν x).mpr hPν))
  have hP_int : ∀ ν ∈ L.chiSlice, ∀ ν' ∈ L.chiSlice,
      (∃ A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν')).H,
        A ≠ 0 ∧ ∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
          (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) → (ν ∈ S_pos ↔ ν' ∈ S_pos) := by
    rintro ν _ ν' _ ⟨A, hA0, hA⟩
    exact exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW
      (ParIndData.isEquivalent_parInd_unramTwist hsq hA0 hA)
  obtain ⟨hT_cd, hT_bi, hT_inv⟩ := ParIndData.indicator_section_on
    (D := D) (L := L) (hL := hL) (T := T_raw) (S := L.chiSlice) (P := S_pos) (K' := K')
    (fun ν hν x => htwist ν hν x) hP_int hraw_cd
    (fun ν hν _ => hraw_bi ν hν) (fun ν hν _ ν' hν' _ => hraw_inv ν hν ν' hν')
  refine ⟨K', hK'o, T, hT_cd, hT_bi, hT_inv, fun ν hν => ?_⟩
  by_cases hPν : ν ∈ S_pos
  · rw [ite_eq_left (show d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) from hPν)]
    simp only [T, Set.indicator_of_mem hPν, T_raw, D.twistConj_smul L hL, D.twistConj_sum L hL,
      d.LpiOp_smul]
    have hbi_terms : ∀ i ∈ (Finset.univ : Finset ι), ∀ k ∈ K',
        (d.parInd (D.unramTwist L hL ν)).ρ k ∘L
            (conj (φ i ν) • D.twistConj L hL ν (D.testSection L hL (f i) ν)) =
          conj (φ i ν) • D.twistConj L hL ν (D.testSection L hL (f i) ν) ∧
        (conj (φ i ν) • D.twistConj L hL ν (D.testSection L hL (f i) ν)) ∘L
            (d.parInd (D.unramTwist L hL ν)).ρ k =
          conj (φ i ν) • D.twistConj L hL ν (D.testSection L hL (f i) ν) := fun i _ k hk => by
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        (hf_bi i ν k hk).left, (hf_bi i ν k hk).right]
      exact ⟨rfl, rfl⟩
    rw [d.LpiOp_sum χ ψ IW (isAdmissible_parInd_unramTwist hsq ν)
      (matCoeff_unramTwist_mem IW hsq hχ hν) hK'o Finset.univ _ hbi_terms]
    have hsum : ∑ i : ι, d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
        (conj (φ i ν) • D.twistConj L hL ν (D.testSection L hL (f i) ν)) =
        (denom ν : ℂ) := by
      trans ∑ i : ι, (Complex.normSq (φ i ν) : ℂ)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [d.LpiOp_smul]
        exact (mul_comm _ _).trans (Complex.mul_conj (φ i ν))
      · exact (Complex.ofReal_sum Finset.univ _).symm
    rw [hsum, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hdenom_pos ν hν hPν).ne')]
  · rw [ite_eq_right (show ¬ d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) from hPν)]
    simp only [T, Set.indicator_of_notMem hPν, D.twistConj_zero L hL, d.LpiOp_zero]

open Classical in
/-- **Globally smooth, bi-`K'`-invariant, intertwining-invariant unit section on `L.aMDual`**
(extended from `L.chiSlice` via `ParIndData.exists_extendSection`): its three regularity fields
match `OrbitDatum.IsSmoothSection`, and on `L.chiSlice` it satisfies
`𝓛_{π_ν}(T_ν) = if 𝓛_{π_ν} ≠ 0 then 1 else 0`.

`htwist` is a consequence of Thesis Prop. 9.3.7 (Beuzart-Plessis, *Astérisque* 418, Prop. 7.4.1);
it is also necessary, since `ν ↦ 𝓛_{π_ν}(T_ν)` is continuous with values in `{0, 1}` on the
connected sets `ν + (a_M^G)^*`.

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

`htwist` is a consequence of Thesis Prop. 9.3.7 (Beuzart-Plessis, *Astérisque* 418, Prop. 7.4.1);
it is also necessary, since `ν ↦ 𝓛_{π_ν}(T_ν)` is continuous with values in `{0, 1}` on the
connected sets `ν + (a_M^G)^*`.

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

/-! ## 2. Closed subrepresentation descent -/

/-- On a closed invariant subspace `U ⊆ π'.H` with `m(π'|_U) = 0`, the compressed operator
`p_U T'|_U` has `𝓛_{π'|_U}(p_U T'|_U) = 0`. -/
private theorem LpiOp_compress_subrep_eq_zero {χ : CentralCharOn d} (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π' : UnitaryRep ↥d.G} (hπ' : d.IsTemperedChi χ π')
    (hadm' : IsAdmissible π') {K' : Subgroup ↥d.G} (hK'o : IsOpen (K' : Set ↥d.G))
    {T' : π'.H →L[ℂ] π'.H} (hT'_bi : ∀ k ∈ K', π'.ρ k ∘L T' = T' ∧ T' ∘L π'.ρ k = T')
    (U : Submodule ℂ π'.H) [CompleteSpace U] (hUi : ∀ g, ∀ v ∈ U, π'.ρ g v ∈ U)
    (hmU : mult ψ d (π'.subrep U
      (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace U)).isClosed hUi) = 0) :
    d.LpiOp χ ψ IW (π'.subrep U
      (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace U)).isClosed hUi)
      (U.orthogonalProjectionOnto ∘L T' ∘L U.subtypeL) = 0 := by
  let hU := (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace U)).isClosed
  let τ := π'.subrep U hU hUi
  have htempU : d.IsTemperedChi χ τ := hπ'.of_isometry U.subtypeₗᵢ fun _ _ => rfl
  have hadmU : IsAdmissible τ := π'.isAdmissible_subrep hadm' U hU hUi
  have hmemU : ∀ x ∈ localSmoothVectors F τ, ∀ y ∈ localSmoothVectors F τ,
      d.matCoeff τ x y ∈ d.WeakSchwartzChi χ IW :=
    fun x hx y hy => d.matCoeff_mem_weakSchwartzChi IW htempU hx hy
  have h0U : ¬ d.LpiNeZero χ ψ IW τ := by
    rintro ⟨a, ha, b, hb, hab⟩
    exact d.mult_ne_zero_of_Lpi_ne_zero ψ IW htempU ha hb hab hmU
  have hbiU := π'.biInvariant_compress_subrep U hUi (K' := K') (T := T') hT'_bi
  exact d.LpiOp_eq_zero_of_not_LpiNeZero χ ψ IW hadmU hmemU h0U hK'o hbiU

/-- **Subrepresentation descent for `𝓛_π(T) = m(π)`** (the "moreover" clause of Thesis
Corollary 9.5.1(ii); Beuzart-Plessis, *Astérisque* 418, Corollary 7.6.1(ii), pp. 183–184):
if `π'` is admissible tempered with central character `χ`, `m(π') ≤ 1`, and
`𝓛_{π'}(T') = ((mult ψ d π').toNat : ℂ)` for an operator `T'` bi-invariant under an open subgroup
`K'`, then for any unitary representation `π` embedding isometrically and equivariantly into `π'`
via `S : π.H →ₗᵢ[ℂ] π'.H` and any operator `T` on `π` whose smooth matrix entries agree with
those of `T'` (`⟪w, T v⟫ = ⟪S w, T' (S v)⟫` for `v, w ∈ π^∞`, which holds in particular whenever
`S (T v) = T' (S v)` or whenever `T` and `T'` are defined weakly by the same function `f`), we have
`mult ψ d π ≤ 1` and `𝓛_π(T) = ((mult ψ d π).toNat : ℂ)`.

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
    mult ψ d π ≤ 1 ∧ d.LpiOp χ ψ IW π T = ((mult ψ d π).toNat : ℂ) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  -- Step 1: Extend the inner-product identity from `π^∞` to all of `π.H` by density.
  have hdense : Dense (localSmoothVectors F π : Set π.H) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact dense_smoothVectors_of_compactOpen (fun _ hU => exists_compactOpenSubgroup_subset _ hU) π
  have hT_all (v w : π.H) : ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ := by
    have hforw (v : π.H) (hv : v ∈ localSmoothVectors F π) (w : π.H) :
        ⟪w, T v⟫_ℂ = ⟪S w, T' (S v)⟫_ℂ :=
      congrFun ((continuous_id.inner continuous_const).ext_on hdense
        (S.continuous.inner continuous_const) fun x hx => hT v hv x hx) w
    exact congrFun ((continuous_const.inner T.continuous).ext_on hdense
      (continuous_const.inner (T'.continuous.comp S.continuous)) fun x hx => hforw x hx w) v
  -- Step 2: Identify `π` with `π'|_W`, `W = range S`, and match `T` with `p_W T'|_W`.
  let W : Submodule ℂ π'.H := S.toLinearMap.range
  have : CompleteSpace W := S.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  let hW : IsClosed (W : Set π'.H) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have hWi : ∀ g, ∀ v ∈ W, π'.ρ g v ∈ W := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨π.ρ g v, hS g v⟩
  let eW : π.H ≃ₗᵢ[ℂ] (π'.subrep W hW hWi).H := S.equivRange
  have heW : ∀ g v, eW (π.ρ g v) = (π'.subrep W hW hWi).ρ g (eW v) := fun g v =>
    Subtype.ext (hS g v)
  let T₁ : (π'.subrep W hW hWi).H →L[ℂ] (π'.subrep W hW hWi).H :=
    W.orthogonalProjectionOnto ∘L T' ∘L W.subtypeL
  have hT_conj : T₁ = eW.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      eW.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨v, rfl⟩ := eW.surjective y
    refine ext_inner_left ℂ fun z => ?_
    obtain ⟨w, rfl⟩ := eW.surjective z
    calc ⟪eW w, T₁ (eW v)⟫_ℂ
        = ⟪(eW w : ↥W), W.orthogonalProjectionOnto (T' (S v))⟫_ℂ := rfl
      _ = ⟪S w, T' (S v)⟫_ℂ :=
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (eW w : ↥W) (T' (S v))
      _ = ⟪w, T v⟫_ℂ := (hT_all v w).symm
      _ = ⟪eW w, eW (T v)⟫_ℂ := (eW.inner_map_map w (T v)).symm
      _ = ⟪eW w, eW (T (eW.symm (eW v)))⟫_ℂ := by rw [eW.symm_apply_apply]
  have hLpi₁ : d.LpiOp χ ψ IW π T = d.LpiOp χ ψ IW (π'.subrep W hW hWi) T₁ := by
    rw [hT_conj]
    exact (d.LpiOp_conj χ ψ IW eW heW T).symm
  -- Step 3: Split `𝓛_{π'}(T')` and `m(π')` over `W ⊕ Wᗮ`, and kill any summand with `m = 0`.
  have hLpi_add : d.LpiOp χ ψ IW π' T' =
      d.LpiOp χ ψ IW (π'.subrep W hW hWi) T₁ +
      d.LpiOp χ ψ IW (π'.subrepOrth W hWi) (Wᗮ.orthogonalProjectionOnto ∘L T' ∘L Wᗮ.subtypeL) :=
    d.LpiOp_eq_add_subrep χ ψ IW hadm'
      (fun x hx y hy => d.matCoeff_mem_weakSchwartzChi IW hπ' hx hy) W hWi hK'o hT'_bi
  have hmult_eq : mult ψ d π = mult ψ d (π'.subrep W hW hWi) := by
    simp only [mult_eq_multiplicity]
    exact multiplicity_congr ⟨eW, heW⟩ d.H (d.xi ψ.toAddChar)
  have hmult_add : mult ψ d π' = mult ψ d π + mult ψ d (π'.subrepOrth W hWi) := by
    rw [hmult_eq]
    simp only [mult_eq_multiplicity]
    exact π'.multiplicity_eq_add_subrep W hW hWi d.H (d.xi ψ.toAddChar)
  have hm_le : mult ψ d π ≤ 1 := (le_self_add.trans_eq hmult_add.symm).trans hm'
  refine ⟨hm_le, ?_⟩
  rcases Order.le_one_iff.mp hm_le with hm0 | hm1
  · rw [hm0, ENat.toNat_zero, Nat.cast_zero, hLpi₁]
    exact d.LpiOp_compress_subrep_eq_zero ψ IW hπ' hadm' hK'o hT'_bi W hWi (hmult_eq.symm.trans hm0)
  · have hm'_eq : mult ψ d π' = 1 := le_antisymm hm' (hm1 ▸ hmult_add ▸ le_self_add)
    have hm₂_eq : mult ψ d (π'.subrepOrth W hWi) = 0 := by
      cases hx : mult ψ d (π'.subrepOrth W hWi) with
      | top => simp [hm1, hx, hm'_eq] at hmult_add
      | coe n =>
        rw [hm1, hx, hm'_eq] at hmult_add
        have hn : ((1 : ℕ) : ℕ∞) = ((1 + n : ℕ) : ℕ∞) := by simpa using hmult_add
        have : 1 = 1 + n := ENat.natCast_inj.mp hn
        simp [show n = 0 by omega]
    have hWoi : ∀ g, ∀ v ∈ Wᗮ, π'.ρ g v ∈ Wᗮ :=
      fun g _ hv => π'.isUnitary.apply_mem_orthogonal hWi g hv
    rw [hm1, ENat.toNat_one, Nat.cast_one, hLpi₁]
    have h2 : d.LpiOp χ ψ IW (π'.subrepOrth W hWi)
        (Wᗮ.orthogonalProjectionOnto ∘L T' ∘L Wᗮ.subtypeL) = 0 :=
      d.LpiOp_compress_subrep_eq_zero ψ IW hπ' hadm' hK'o hT'_bi Wᗮ hWoi hm₂_eq
    rw [h2, add_zero] at hLpi_add
    rw [← hLpi_add, hval, hm'_eq, ENat.toNat_one, Nat.cast_one]

end GGPData

end GSpinGGP
