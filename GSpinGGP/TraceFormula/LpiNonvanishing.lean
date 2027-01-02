/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.AlignedLeviDatum
import GSpinGGP.GGP.LinkedTwists
import GSpinGGP.GGP.TemperedInduction
import GSpinGGP.TraceFormula.InducedLpi
import GSpinGGP.TraceFormula.MirabolicComparison
import GSpinGGP.TraceFormula.WavePacketForm

/-!
# Nonvanishing of `𝓛_π` for distinguished tempered representations (Thesis Theorem 9.2.1)

Let `π ∈ Temp(G, χ)` have `m(π) ≠ 0`, and embed `π` in `i_P^G(σ)` with `σ` square-integrable.

* `LpiNeZero_of_mult_ne_zero_of_twist_invariance`: then `𝓛_π ≠ 0`, if the condition
  `𝓛_{π_ν} ≠ 0` on `π_ν = i_P^G(σ_{iν})` is invariant under `ν ↦ ν + x`, `x ∈ (a_M^G)^*`.
* `LpiNeZero_of_mult_ne_zero`, `LpiNeZero_iff_mult_ne_zero`: **Thesis Theorem 9.2.1**
  (Beuzart-Plessis, Astérisque 418, Theorem 7.2.1, p. 163), `𝓛_π ≠ 0 ↔ m(π) ≠ 0` for
  `π ∈ Temp(G, χ)`, discharging the twist-invariance hypothesis via Thesis Prop. 9.3.7
  (`htwist_of_isTempIndData`, `ParIndData.isTempIndData_unramTwist`).
* `ParIndData.mult_parInd_le_one_and_LpiNeZero_iff`: two steps of the proof of Thesis Cor. 9.5.1(i),
  `m(i_Q^G(σ)) ≤ 1` and `𝓛_{i_Q^G(σ)} ≠ 0 ↔ m(i_Q^G(σ)) ≠ 0`, for `σ` irreducible tempered
  (Beuzart-Plessis, Astérisque 418, proof of Cor. 7.6.1(i), pp. 183–184).
* `mult_parInd_eq_mult_leviFactor_padic`: the `p`-adic case of Thesis Cor. 9.5.1(i)
  (`m(i_Q^G(σ)) = m(σ̃)`), proved from the results above and Thesis Prop. 9.3.7.
* `mult_parInd_eq_mult_leviFactor_archimedean`: the archimedean case (`F = ℝ, ℂ`, SORRY).
* `mult_parInd_eq_mult_leviFactor`: the three-case statement of Thesis Cor. 9.5.1(i) over every
  local field of characteristic zero (`[LocalField F]`), proved by cases on `IsUltrametricDist F`.

The proof is that of Thesis §9.4 (Beuzart-Plessis §7.5, pp. 181–183), adapted to the full slice
`L.chiTorus`, which in general has several connected components where the printed proof integrates
over a single connected component `𝒪`.  The formula `form_apply_eq_integral_LpiOp` expresses
`ℓ(T_π e)` for a section `T` by the numbers `𝓛_{π_ν}(T_ν π_ν(x⁻¹))`.

1. If `𝓛` vanished on `i_P^G(σ)`, the section `π_ν(1_{K'})`, cut off outside the twists linked to
   `0` (`ParIndData.linkedTwists`), where `𝓛_{π_ν}` vanishes as well, would give `ℓ(e) = 0`.  The
   cut-off is needed since `𝓛_{π_ν} ≠ 0` is possible on other components of `L.chiTorus`.
2. Otherwise take `T¹` with `𝓛_{i_P^G(σ)}(T¹_0) ≠ 0` and `T⁰_ν = π_ν(1_{K'})` on the full slice; no
   cut-off is needed, as `𝓛_{π_ν}` has rank at most one on every component.  The sections
   `T²_ν = 𝓛_{π_ν}(T¹_ν) T⁰_ν` and `T³_ν = T¹_ν L_{π_ν} T⁰_ν` have the same numbers
   `𝓛_{π_ν}(T_ν π_ν(x⁻¹))`, so `ℓ(T³_π e) = ℓ(T²_π e) ≠ 0`, and `T³_0 e ≠ 0` gives `e'` with
   `𝓛_π(e, e') ≠ 0`.

**Three cases.**  All proofs here are for `F` `p`-adic.  Over `ℝ` the statement of Theorem 9.2.1
is the same, with continuous forms on the Fréchet space `π^∞`; the sections are then Schwartz
sections over `i(a_M^G)^*` (Beuzart-Plessis §7.5).  The final section states Thesis Cor. 9.5.1(i)
(`mult_parInd_eq_mult_leviFactor`) for every local field of characteristic zero (`p`-adic, `ℝ` or
`ℂ`), reducing it by `IsUltrametricDist F` to `mult_parInd_eq_mult_leviFactor_padic` (proved) and
`mult_parInd_eq_mult_leviFactor_archimedean` (`F = ℝ, ℂ`, SORRY).
-/

open MeasureTheory Topology Filter Module

open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable {d : GGPData F} {χ : CentralCharOn d}

/-! ## 1. `𝓛_π` on operators -/

section Operators

variable {π : UnitaryRep ↥d.G} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)

/-- If `𝓛_π = 0` on `π^∞`, then `𝓛_π(T) = 0` for `T` bi-invariant under an open subgroup. -/
private theorem LpiOp_eq_zero_of_not_LpiNeZero (hadm : IsAdmissible π)
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (h0 : ¬ d.LpiNeZero χ ψ IW π) {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G))
    (hKc : IsCompact (K : Set ↥d.G)) {T : π.H →L[ℂ] π.H}
    (hT : ∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) : d.LpiOp χ ψ IW π T = 0 := by
  have := hadm K hKo hKc
  have hs := fixedSpace_le_localSmoothVectors (F := F) π hKo
  let b := stdOrthonormalBasis ℂ ↥(fixedSpace π K)
  have h1 (i) : T (b i) ∈ localSmoothVectors F π := hs ((biInvariant_mem_fixedSpace hT).1 _)
  rw [d.LpiOp_eq_sum_Lpi χ ψ IW hT b fun i => hmem _ (h1 i) _ (hs (b i).2)]
  exact Finset.sum_eq_zero fun i _ => by_contra fun h => h0 ⟨_, h1 i, _, hs (b i).2, h⟩

/-- `𝓛_π((S L_π T) π(x)) = 𝓛_π(S) 𝓛_π(T π(x))` for `𝓛_π` of rank at most one and `S`, `T`
bi-invariant under a compact open subgroup. -/
private theorem LpiOp_LpiSandwichOn_comp_rho (hadm : IsAdmissible π)
    (hmem : ∀ x ∈ localSmoothVectors F π, ∀ y ∈ localSmoothVectors F π,
      d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW)
    (hrank : ∀ a ∈ localSmoothVectors F π, ∀ b ∈ localSmoothVectors F π,
      ∀ c ∈ localSmoothVectors F π, ∀ e ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π a b * d.Lpi χ ψ IW π c e = d.Lpi χ ψ IW π a e * d.Lpi χ ψ IW π c b)
    {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G))
    [FiniteDimensional ℂ (fixedSpace π K)] {S T : π.H →L[ℂ] π.H}
    (hS : ∀ k ∈ K, π.ρ k ∘L S = S ∧ S ∘L π.ρ k = S)
    (hT : ∀ k ∈ K, π.ρ k ∘L T = T ∧ T ∘L π.ρ k = T) (x : ↥d.G) :
    d.LpiOp χ ψ IW π (d.LpiSandwichOn χ ψ IW π (fixedSpace π K) S T ∘L π.ρ x) =
      d.LpiOp χ ψ IW π S * d.LpiOp χ ψ IW π (T ∘L π.ρ x) := by
  obtain ⟨K₁, hK₁, hK₁o, hK₁T⟩ := exists_biInvariant_comp_rho hKo x
  have : FiniteDimensional ℂ (fixedSpace π K₁) :=
    hadm K₁ hK₁o (hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hK₁o) hK₁)
  have hmemK {K₂ : Subgroup ↥d.G} (h : IsOpen (K₂ : Set ↥d.G)) : ∀ x ∈ fixedSpace π K₂,
      ∀ y ∈ fixedSpace π K₂, d.matCoeff π x y ∈ d.WeakSchwartzChi χ IW := fun x hx y hy =>
    hmem x (fixedSpace_le_localSmoothVectors π h hx) y (fixedSpace_le_localSmoothVectors π h hy)
  have hS₁ : ∀ k ∈ K₁, π.ρ k ∘L S = S ∧ S ∘L π.ρ k = S := fun k hk => hS k (hK₁ hk)
  have hT₁ := hK₁T π T hT
  rw [← LpiSandwichOn_comp, d.LpiSandwichOn_indep χ ψ IW (T := T ∘L π.ρ x) (hmemK hKo) (hmemK hK₁o)
    (biInvariant_mem_fixedSpace hS).2 (fun v => (biInvariant_mem_fixedSpace hT).1 _)
    (biInvariant_mem_fixedSpace hS₁).2 (biInvariant_mem_fixedSpace hT₁).1,
    d.LpiOp_LpiSandwichOn χ ψ IW hrank hK₁o (hmemK hK₁o) hS₁ hT₁]

end Operators

/-! ## 2. Sections -/

namespace ParIndData

variable {D : d.ParIndData} {L : d.ReducedLeviDatum} {hL : d.IsLevi D.FW D.FV L.M}
  {T T' : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}

variable (D L hL T) in
/-- The hypotheses of `exists_wavePacketChi` on a section `T`. -/
private structure IsWavePacketSection : Prop where
  contDiff : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T (ν + x)
  biInvariant : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
    D.IsBiInvariantSectionOn L hL L.chiSlice K' T
  invariant : D.IsIntertwiningInvariantOn L hL L.chiSlice T

/-- The section `ν ↦ π_ν(f)`, `f ∈ C_c^∞(G(F))`. -/
private theorem isWavePacketSection_testSection {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) :
    IsWavePacketSection D L hL (D.testSection L hL f) where
  contDiff ν _ := (D.contDiff_testSection L hL hf).comp
    (contDiff_const.add L.aMGDual.subtypeL.contDiff)
  biInvariant := by
    have := totallyDisconnectedSpace_subgroup F d.ambient d.G
    obtain ⟨K', hK'o, hK'c, hK'⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
    exact ⟨K', hK'o, (isBiInvariantSectionOn_univ.2
      (D.isBiInvariantSection_testSection L hL hf hK'c hK')).mono (Set.subset_univ _)⟩
  invariant := (isIntertwiningInvariantOn_univ.2
    (D.isIntertwiningInvariant_testSection L hL hf)).mono (Set.subset_univ _)

/-- **Cut-off of a section** outside the twists linked to `0`. -/
private theorem IsWavePacketSection.indicator_linkedTwists (hT : IsWavePacketSection D L hL T) :
    IsWavePacketSection D L hL ((D.linkedTwists L hL 0).indicator T) := by
  obtain ⟨K', hK'o, hK'⟩ := hT.biInvariant
  obtain ⟨h1, h2, h3⟩ := ParIndData.indicator_linkedTwists 0 hT.contDiff hK' hT.invariant
  exact ⟨h1, ⟨K', hK'o, h2⟩, h3⟩

/-- A condition on the twists in the slice that is invariant under `(a_M^G)^*` and depends only on
the equivalence class of `π_ν` is constant on the twists linked to `0`. -/
private theorem iff_of_mem_linkedTwists (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {P : L.aMDual → Prop} (hP : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual, P (ν + x) ↔ P ν)
    (hP' : ∀ ν ν', (d.parInd (D.unramTwist L hL ν)).IsEquivalent
      (d.parInd (D.unramTwist L hL ν')) → (P ν ↔ P ν'))
    {ν : L.aMDual} (hν : ν ∈ D.linkedTwists L hL 0) : P 0 ↔ P ν := by
  have hsub := linkedTwists_subset_chiSlice (hL := hL) hχ L.chiSlice.zero_mem
  suffices key : ∀ {ν ν'}, Relation.EqvGen (D.IsLinked L hL) ν ν' →
      ν ∈ D.linkedTwists L hL 0 → (P ν ↔ P ν') from key hν self_mem_linkedTwists
  intro ν ν' h
  induction h with
  | rel ν ν' h =>
    intro hν
    rcases h with h | ⟨A, hA0, hA⟩
    · have h1 := hP ν (hsub hν) ⟨ν' - ν, h⟩
      rw [add_sub_cancel] at h1
      exact h1.symm
    · exact hP' ν ν' (isEquivalent_parInd_unramTwist hsq hA0 hA)
  | refl _ => exact fun _ => Iff.rfl
  | symm _ _ h ih => exact fun hν => (ih (.trans _ _ _ hν (.symm _ _ h))).symm
  | trans _ _ _ h _ ih ih' => exact fun hν => (ih hν).trans (ih' (.trans _ _ _ hν h))

section Embedding

variable {π : UnitaryRep ↥d.G} {S : π.H →ₗᵢ[ℂ] (d.parInd D).H}

/-- The value at `ν = 0` of a section preserves every subrepresentation of `i_P^G(σ)`, and maps
smooth vectors to smooth vectors. -/
private theorem IsWavePacketSection.exists_apply_eq (hT : IsWavePacketSection D L hL T)
    (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v)) (e : π.H) :
    ∃ u : ↥(localSmoothVectors F π), S (u : π.H) = T 0 (S e) := by
  let S' := S.toContinuousLinearMap
  have hadj (v : π.H) : ContinuousLinearMap.adjoint S' (S v) = v :=
    ext_inner_right ℂ fun w =>
      (ContinuousLinearMap.adjoint_inner_left S' w (S v)).trans (S.inner_map_map v w)
  let A : ContIntertwiningMap π.toContRepresentation (d.parInd D).toContRepresentation :=
    ⟨S', fun g => ContinuousLinearMap.ext (hS g)⟩
  have hadj' (g : ↥d.G) (w : (d.parInd D).H) : ContinuousLinearMap.adjoint S'
      ((d.parInd D).ρ g w) = π.ρ g (ContinuousLinearMap.adjoint S' w) :=
    DFunLike.congr_fun ((A.adjoint π.isUnitary (d.parInd D).isUnitary).isIntertwining' g) w
  -- `T₀` commutes with the projection `S S*`
  have h0 := L.chiSlice.zero_mem
  have hc := isIntertwiningInvariantOn_iff.1 hT.invariant 0 h0 0 h0
    (S' ∘L ContinuousLinearMap.adjoint S') fun g => by
      rw [compactRho_zero]
      refine ContinuousLinearMap.ext fun w => ?_
      exact (congrArg S (hadj' g w)).trans (hS g _)
  have hu : S (ContinuousLinearMap.adjoint S' (T 0 (S e))) = T 0 (S e) :=
    (DFunLike.congr_fun hc (S e)).trans (congrArg (fun v => T 0 (S v)) (hadj e))
  obtain ⟨K', hK'o, hK'⟩ := hT.biInvariant
  refine ⟨⟨_, fixedSpace_le_localSmoothVectors π hK'o (K := K') fun k hk => S.injective ?_⟩, hu⟩
  rw [hS, hu, ← D.compactRho_zero L hL k]
  exact DFunLike.congr_fun ((isBiInvariantSectionOn_iff.1 hK') 0 h0 k hk).1 (S e)

/-- **`ℓ(T_π e)` depends only on the numbers `𝓛_{π_ν}(T_ν π_ν(x))`** (Thesis (9.4.6)). -/
private theorem IsWavePacketSection.form_eq (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v))
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar))
    (hT : IsWavePacketSection D L hL T) (hT' : IsWavePacketSection D L hL T')
    (h : ∀ ν ∈ L.chiSlice, ∀ x : ↥d.G,
      d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistConj L hL ν (T ν) ∘L (d.parInd (D.unramTwist L hL ν)).ρ x) =
        d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL ν))
          (D.twistConj L hL ν (T' ν) ∘L (d.parInd (D.unramTwist L hL ν)).ρ x))
    {e u u' : ↥(localSmoothVectors F π)} (hu : S (u : π.H) = T 0 (S (e : π.H)))
    (hu' : S (u' : π.H) = T' 0 (S (e : π.H))) : ℓ u = ℓ u' := by
  obtain ⟨μ, hμ, -, hμL, hwp⟩ := exists_wavePacketChi hsq χ hχ d.measGmodAG
  have key {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
      (hT : IsWavePacketSection D L hL T) {u : ↥(localSmoothVectors F π)}
      (hu : S (u : π.H) = T 0 (S (e : π.H))) :=
    have h1 := hwp T hT.contDiff hT.biInvariant hT.invariant
    form_apply_eq_integral_LpiOp ψ IW hsq hχ S hS hℓ hμ.continuous hμL
      hT.biInvariant.choose_spec.1 (fun ν hν => (hT.contDiff ν hν).continuous)
      hT.biInvariant.choose_spec.2 hT.invariant (h1.1 IW)
      (fun ν hν v hv w hw => (h1.2 ν hν v hv w hw).2) e u hu
  rw [key hT hu, key hT' hu']
  refine integral_congr_ae (.of_forall fun x => congrArg _ (integral_congr_ae
    (.of_forall fun q => congrArg _ ?_)))
  exact h _ (L.mem_chiTorus_iff.1 q.2) _

end Embedding

/-! ## 3. The two steps of the proof -/

section Steps

variable {π : UnitaryRep ↥d.G} {S : π.H →ₗᵢ[ℂ] (d.parInd D).H}

/-- Matrix coefficients of smooth vectors of `π_ν`, `ν` in the slice, lie in `𝒞^w`. -/
private theorem matCoeff_mem (IW : d.IwasawaDatum) (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice) :
    ∀ x ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
      ∀ y ∈ localSmoothVectors F (d.parInd (D.unramTwist L hL ν)),
        d.matCoeff (d.parInd (D.unramTwist L hL ν)) x y ∈ d.WeakSchwartzChi χ IW :=
  fun _ hx _ hy => D.matCoeff_unramTwist_mem_weakSchwartzChi L hL IW
    (isAdmissible_σ_of_isSquareIntegrable hsq)
    (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq) hχ hν hx hy

private theorem isAdmissible_parInd_unramTwist (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (ν : L.aMDual) : IsAdmissible (d.parInd (D.unramTwist L hL ν)) :=
  isAdmissible_parInd_of_isSquareIntegrable (isSquareIntegrable_leviRep_unramTwist hsq ν)

/-- The section `ν ↦ π_ν(1_K)` multiplies `S e`, `e ∈ π^K`, by `vol(K)` at `ν = 0`. -/
private theorem testSection_indicator_apply {K : Subgroup ↥d.G} (hKo : IsOpen (K : Set ↥d.G))
    (hKc : IsCompact (K : Set ↥d.G)) (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v)) {e : π.H}
    (he : e ∈ fixedSpace π K) :
    D.testSection L hL ((K : Set ↥d.G).indicator 1) 0 (S e) =
      (∫ g, (K : Set ↥d.G).indicator (1 : ↥d.G → ℂ) g ∂(Measure.haar : Measure ↥d.G)) • S e := by
  have h1 : D.twistEquiv L hL 0 (S e) ∈ fixedSpace (d.parInd (D.unramTwist L hL 0)) K :=
    fun k hk => by rw [← D.twistEquiv_compactRho, compactRho_zero, ← hS, he k hk]
  refine (congrArg (D.twistEquiv L hL 0).symm
    (apply_opOf_indicator hKo hKc (ContinuousLinearMap.id ℂ _) h1)).trans ?_
  rw [map_smul, ContinuousLinearMap.id_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **Step 1**: if `π ⊂ i_P^G(σ)` has a nonzero form in `Hom_H(π^∞, ξ)` and the condition
`𝓛_{π_ν} ≠ 0` is invariant under `(a_M^G)^*`, then `𝓛 ≠ 0` on `i_P^G(σ)`. -/
private theorem LpiNeZero_unramTwist_zero (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (htwist : ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
      d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)))
    (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v))
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar)) {K : Subgroup ↥d.G}
    (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G))
    {e : ↥(localSmoothVectors F π)} (he : (e : π.H) ∈ fixedSpace π K) (hℓe : ℓ e ≠ 0) :
    d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL 0)) := by
  by_contra hno
  -- the section `π_ν(1_K)`, cut off outside the twists linked to `0`, and the zero section
  have hT := (isWavePacketSection_testSection (D := D) (L := L) (hL := hL)
    (indicator_mem_testFunctions_of_isOpen hKo hKc)).indicator_linkedTwists
  have h0 : IsWavePacketSection D L hL (fun _ => 0) :=
    { contDiff := fun _ _ => contDiff_const
      biInvariant := ⟨⊤, isOpen_univ, fun ν _ k _ => by
        rw [twistConj_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
        exact ⟨rfl, rfl⟩⟩
      invariant := fun ν _ ν' _ A _ => by
        rw [twistConj_zero, twistConj_zero, ContinuousLinearMap.comp_zero,
          ContinuousLinearMap.zero_comp] }
  set c : ℂ := ∫ g, (K : Set ↥d.G).indicator (1 : ↥d.G → ℂ) g ∂(Measure.haar : Measure ↥d.G)
  have hc : c ≠ 0 := integral_indicator_one_ne_zero hKo hKc ⟨1, K.one_mem⟩
  have he₀ := testSection_indicator_apply (L := L) (hL := hL) hKo hKc hS he
  have h1 : ℓ (c • e) = ℓ 0 := hT.form_eq ψ IW hsq hχ hS hℓ h0 (e := e) (fun ν hν x => ?_)
    (by
      rw [Set.indicator_of_mem self_mem_linkedTwists, he₀]
      exact map_smul S c (e : π.H))
    (map_zero S)
  · rw [map_smul, map_zero, smul_eq_mul] at h1
    exact mul_ne_zero hc hℓe h1
  -- both sections have `𝓛_{π_ν}(T_ν π_ν(x)) = 0`
  by_cases hν0 : ν ∈ D.linkedTwists L hL 0
  · have h : ¬ d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν)) := fun h => hno
      ((iff_of_mem_linkedTwists hsq hχ htwist
        (fun _ _ => exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW) hν0).2 h)
    rw [Set.indicator_of_mem hν0]
    obtain ⟨K₁, hK₁, hK₁o, hK₁T⟩ := exists_biInvariant_comp_rho hKo x
    have hbi := D.isBiInvariantSection_testSection L hL
      (indicator_mem_testFunctions_of_isOpen hKo hKc) hKc
      (fun k hk g => ⟨indicator_subgroup_mul_left hk g, indicator_subgroup_mul_right hk g⟩) ν
    rw [LpiOp_eq_zero_of_not_LpiNeZero ψ IW (isAdmissible_parInd_unramTwist hsq ν)
      (matCoeff_mem IW hsq hχ hν) h hK₁o
      (hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hK₁o) hK₁) (hK₁T _ _ hbi),
      twistConj_zero, ContinuousLinearMap.zero_comp, LpiOp_zero]
  · rw [Set.indicator_of_notMem hν0]

/-- If `T³_0 (S e) ≠ 0` for `T³ = T¹ L_π T⁰` and `T⁰_0 (S e) = c S e`, then `𝓛_π(e, e') ≠ 0` for
some `e'`: expand `T³_0 (S e)` in an orthonormal basis of the vectors of level `K`. -/
private theorem LpiNeZero_of_sandwich_ne_zero (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v)) {K : Subgroup ↥d.G}
    (hKo : IsOpen (K : Set ↥d.G)) {T₀ T₁ T₃ : (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT₀ : ∀ k ∈ K, (d.parInd (D.unramTwist L hL 0)).ρ k ∘L D.twistConj L hL 0 T₀ =
        D.twistConj L hL 0 T₀ ∧
      D.twistConj L hL 0 T₀ ∘L (d.parInd (D.unramTwist L hL 0)).ρ k = D.twistConj L hL 0 T₀)
    {c : ℂ} {e : ↥(localSmoothVectors F π)} (he : T₀ (S (e : π.H)) = c • S (e : π.H))
    (hT₃ : ∃ _ : FiniteDimensional ℂ (fixedSpace (d.parInd (D.unramTwist L hL 0)) K),
      D.twistConj L hL 0 T₃ = d.LpiSandwichOn χ ψ IW (d.parInd (D.unramTwist L hL 0))
        (fixedSpace (d.parInd (D.unramTwist L hL 0)) K) (D.twistConj L hL 0 T₁)
        (D.twistConj L hL 0 T₀)) (hne : T₃ (S (e : π.H)) ≠ 0) : d.LpiNeZero χ ψ IW π := by
  obtain ⟨hfin, hEq⟩ := hT₃
  let π₀ := d.parInd (D.unramTwist L hL 0)
  let A := D.twistEquiv L hL 0
  let B : π.H →L[ℂ] π₀.H := A.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    S.toContinuousLinearMap
  have hB (g : ↥d.G) (v : π.H) : B (π.ρ g v) = π₀.ρ g (B v) := by
    change A (S (π.ρ g v)) = π₀.ρ g (A (S v))
    rw [hS, ← D.compactRho_zero L hL g]
    exact D.twistEquiv_compactRho L hL 0 g (S v)
  have hs := fixedSpace_le_localSmoothVectors (F := F) π₀ hKo
  let b := stdOrthonormalBasis ℂ ↥(fixedSpace π₀ K)
  have hconj (T : (d.parInd D).H →L[ℂ] (d.parInd D).H) :
      D.twistConj L hL 0 T (B e) = A (T (S (e : π.H))) := by
    rw [twistConj_apply]
    exact congrArg (fun v => A (T v)) (A.symm_apply_apply (S (e : π.H)))
  have h1 := d.LpiSandwichOn_apply_eq_sum χ ψ IW (S := D.twistConj L hL 0 T₁)
    (biInvariant_mem_fixedSpace hT₀).1 (fun x hx y hy =>
      matCoeff_mem IW hsq hχ L.chiSlice.zero_mem x (hs hx) y (hs hy)) b (B e)
  rw [← hEq, hconj, hconj, he] at h1
  have h2 : A (T₃ (S (e : π.H))) ≠ 0 := fun h => hne (A.injective (h.trans (map_zero A).symm))
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ h2)
  have h3 : d.Lpi χ ψ IW π₀ (c • B e) (b i) ≠ 0 := fun h => hi (by
    rw [map_smul]
    exact (congrArg (· • _) h).trans (zero_smul ℂ _))
  rw [Lpi_smul_left, d.Lpi_adjoint χ ψ IW B hB] at h3
  refine ⟨e, e.2, _, ?_, right_ne_zero_of_mul h3⟩
  have hbi := hs (b i).2
  rw [localSmoothVectors_of_isUltrametricDist] at hbi ⊢
  exact adjoint_mem_smoothVectors hB hbi

/-- **Step 2**: if `𝓛 ≠ 0` on `i_P^G(σ)` and `ℓ(e) ≠ 0`, `e ∈ π^∞`, `π ⊂ i_P^G(σ)`, then
`𝓛_π(e, ·) ≠ 0`. -/
private theorem LpiNeZero_of_LpiNeZero_unramTwist_zero (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)))
    (h0 : d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL 0)))
    (hS : ∀ g v, S (π.ρ g v) = (d.parInd D).ρ g (S v))
    {ℓ : Module.Dual ℂ ↥(localSmoothVectors F π)}
    (hℓ : ℓ ∈ localEquivariantForms F π d.H (d.xi ψ.toAddChar)) {K : Subgroup ↥d.G}
    (hKo : IsOpen (K : Set ↥d.G)) (hKc : IsCompact (K : Set ↥d.G))
    {e : ↥(localSmoothVectors F π)} (he : (e : π.H) ∈ fixedSpace π K) (hℓe : ℓ e ≠ 0) :
    d.LpiNeZero χ ψ IW π := by
  have hz : (0 : L.aMDual) ∈ L.chiSlice := L.chiSlice.zero_mem
  have hrank {ν : L.aMDual} (hν : ν ∈ L.chiSlice) := fun a ha b hb c hc e he =>
    D.Lpi_mul_Lpi_of_isSquareIntegrable L hL hsq ψ IW hχ hν (a := a) (b := b) (c := c) (e := e)
      ha hb hc he
  -- the sections `T⁰`, `T¹` and a common level `K'`
  have hT₀ := isWavePacketSection_testSection (D := D) (L := L) (hL := hL)
    (indicator_mem_testFunctions_of_isOpen hKo hKc)
  obtain ⟨p, hp, q, hq, hpq⟩ := h0
  obtain ⟨f, hf, hfne⟩ := d.exists_LpiOp_opOf_ne_zero χ ψ IW
    (isAdmissible_parInd_unramTwist hsq 0) (matCoeff_mem IW hsq hχ hz) (hrank hz) hp hq hpq
  have hT₁ := isWavePacketSection_testSection (D := D) (L := L) (hL := hL) hf
  obtain ⟨K₀, hK₀o, hK₀⟩ := hT₀.biInvariant
  obtain ⟨K₁, hK₁o, hK₁⟩ := hT₁.biInvariant
  have hK'o : IsOpen ((K₀ ⊓ K₁ : Subgroup ↥d.G) : Set ↥d.G) := hK₀o.inter hK₁o
  have hbi₀ : D.IsBiInvariantSectionOn L hL L.chiSlice (K₀ ⊓ K₁) _ :=
    fun ν hν k hk => hK₀ ν hν k hk.1
  have hbi₁ : D.IsBiInvariantSectionOn L hL L.chiSlice (K₀ ⊓ K₁) _ :=
    fun ν hν k hk => hK₁ ν hν k hk.2
  -- the sections `T²`, `T³`
  obtain ⟨h21, h22, h23⟩ := D.hypotheses_LpiOp_smul_section L hL hsq ψ IW hχ hK'o hT₀.contDiff
    hT₁.contDiff hbi₀ hbi₁ hT₀.invariant hT₁.invariant
  have hT₂ : IsWavePacketSection D L hL _ := ⟨h21, ⟨_, hK'o, h22⟩, h23⟩
  obtain ⟨K₂, hK₂o, hK₂c, hK₂, T₃, h31, h32, h33, hT₃eq⟩ := D.exists_lpiSandwichSection L hL ψ IW
    (isAdmissible_σ_of_isSquareIntegrable hsq)
    (D.weaklyContainedIn_σ_of_isSquareIntegrable L hL hsq) hχ hK'o hT₁.contDiff
    hT₀.contDiff hbi₁ hbi₀ hT₁.invariant hT₀.invariant
  have hT₃ : IsWavePacketSection D L hL T₃ := ⟨h31, ⟨_, hK'o, h32⟩, h33⟩
  -- their values at `S e`
  obtain ⟨u₃, hu₃⟩ := hT₃.exists_apply_eq hS (e : π.H)
  have he₀ := testSection_indicator_apply (L := L) (hL := hL) hKo hKc hS he
  set c : ℂ := ∫ g, (K : Set ↥d.G).indicator (1 : ↥d.G → ℂ) g ∂(Measure.haar : Measure ↥d.G)
  have hc : c ≠ 0 := integral_indicator_one_ne_zero hKo hKc ⟨1, K.one_mem⟩
  rw [← D.twistConj_testSection L hL] at hfne
  set a := d.LpiOp χ ψ IW (d.parInd (D.unramTwist L hL 0))
    (D.twistConj L hL 0 (D.testSection L hL f 0))
  have h3 : ℓ u₃ = ℓ (a • c • e) := hT₃.form_eq ψ IW hsq hχ hS hℓ hT₂ (e := e)
    (fun ν hν x => ?_) hu₃ (by
      refine ((map_smul S a (c • (e : π.H))).trans (congrArg (a • ·) ?_))
      exact (map_smul S c (e : π.H)).trans he₀.symm)
  · -- an orthonormal basis of the vectors of level `K₂`
    have hu₃0 : u₃ ≠ 0 := by
      rintro rfl
      rw [map_zero, map_smul, map_smul] at h3
      exact mul_ne_zero hfne (mul_ne_zero hc hℓe) h3.symm
    exact LpiNeZero_of_sandwich_ne_zero ψ IW hsq hχ hS hK₂o
      (fun k hk => hbi₀ 0 hz k (hK₂ hk)) he₀ (hT₃eq 0 hz)
      (fun h => hu₃0 (Subtype.ext (S.injective (by rw [hu₃, h]; exact (map_zero S).symm))))
  -- the identity `𝓛_{π_ν}(T³_ν π_ν(x)) = 𝓛_{π_ν}(T²_ν π_ν(x))`
  obtain ⟨hfin, hEq⟩ := hT₃eq ν hν
  rw [hEq, LpiOp_LpiSandwichOn_comp_rho ψ IW (isAdmissible_parInd_unramTwist hsq ν)
    (matCoeff_mem IW hsq hχ hν) (hrank hν) hK₂o hK₂c (fun k hk => hbi₁ ν hν k (hK₂ hk))
    (fun k hk => hbi₀ ν hν k (hK₂ hk)) x, ← LpiOp_smul]
  congr 1
  refine ContinuousLinearMap.ext fun v => ?_
  exact (map_smul (D.twistEquiv L hL ν) _ _).symm

end Steps

end ParIndData

/-! ## 4. The theorem -/

/-- **`m(π) ≠ 0 ⇒ 𝓛_π ≠ 0`** for `π ∈ Temp(G, χ)` (Thesis Theorem 9.2.1; Beuzart-Plessis, Astérisque
418, Theorem 7.2.1, p. 163), given that the condition `𝓛_{i_P^G(σ_{iν})} ≠ 0` is invariant under
`ν ↦ ν + x`, `x ∈ (a_M^G)^*`, for `σ` square-integrable and `P` given by the flags of a reduced Levi
datum.  The invariance `htwist` follows from Thesis Prop. 9.3.7, by which the condition depends only
on the restriction of `σ_{iν}` to the factor `G̃(F)` of `M(F)`
(`ReducedLeviDatum.charQuot_eq_one_of_isLeviEmbedding`).  The converse implication is
`mult_ne_zero_of_Lpi_ne_zero`.

Three cases: `F` `p`-adic; over `ℝ` the statement is the same, with continuous forms on the Fréchet
space `π^∞`. -/
theorem LpiNeZero_of_mult_ne_zero_of_twist_invariance (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) {π : UnitaryRep ↥d.G} (hπ : IsTempCC d χ π) (hm : mult ψ d π ≠ 0)
    (htwist : ∀ (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M),
      D.FW = L.FW → D.FV = L.FV → L.IsSquareIntegrable (D.leviRep hL) →
      HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ)) →
      ∀ ν ∈ L.chiSlice, ∀ x : ↥L.aMGDual,
        d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL (ν + x))) ↔
          d.LpiNeZero χ ψ IW (d.parInd (D.unramTwist L hL ν))) :
    d.LpiNeZero χ ψ IW π := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  -- a form `ℓ` and a vector `e` with `ℓ(e) ≠ 0`, fixed by a compact open subgroup `K`
  have hbot : localEquivariantForms F π d.H (d.xi ψ.toAddChar) ≠ ⊥ :=
    (localHasModel_iff_ne_bot π _ _).1 ((localHasModel_iff_localMultiplicity_ne_zero π _ _).2 hm)
  obtain ⟨ℓ, hℓ, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨e, he⟩ : ∃ e, ℓ e ≠ 0 := by
    by_contra! h
    exact hℓ0 (LinearMap.ext h)
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff π).1
    ((localSmoothVectors_of_isUltrametricDist (F := F) π).le e.2)
  obtain ⟨K, hKo, hKc, hKU⟩ := exists_compactOpenSubgroup_subset _ (hUo.mem_nhds U.one_mem)
  have heK : (e : π.H) ∈ fixedSpace π K := fun k hk => hU k (hKU hk)
  have : Nontrivial π.H := ⟨(e : π.H), 0, fun h => he (by
    rw [show e = 0 from Subtype.ext h, map_zero])⟩
  -- embed `π` in `i_P^G(σ)`, with `P` given by the flags of `L`
  obtain ⟨L₀, D₀, hL₀, hsq₀, S₀, hS₀⟩ := exists_isometry_parInd_of_isTempered hπ.1
  obtain ⟨L, D, hL, hFW, hFV, -, hsq, E, hE⟩ := exists_aligned_reducedLeviDatum L₀ D₀ hL₀ hsq₀
  let S : π.H →ₗᵢ[ℂ] (d.parInd D).H := E.toLinearIsometry.comp S₀
  have hS (g : ↥d.G) (v : π.H) : S (π.ρ g v) = (d.parInd D).ρ g (S v) :=
    (congrArg E (hS₀ g v)).trans (hE g (S₀ v))
  have hχ := ParIndData.hasCentralChar_parInd_of_isometry
    (D.isTempered_σ_of_isSquareIntegrable L hL hsq).1 hπ.2 S hS
  exact ParIndData.LpiNeZero_of_LpiNeZero_unramTwist_zero ψ IW hsq hχ
    (ParIndData.LpiNeZero_unramTwist_zero ψ IW hsq hχ (htwist L D hL hFW hFV hsq hχ) hS hℓ hKo hKc
      heK he) hS hℓ hKo hKc heK he

/-- **`m(π) ≠ 0 ⇒ 𝓛_π ≠ 0`** for `π ∈ Temp(G, χ)` (Thesis Theorem 9.2.1; Beuzart-Plessis,
Astérisque 418, Theorem 7.2.1, p. 163).

Three cases: `F` `p`-adic; over `ℝ` the statement is the same, with continuous forms on the Fréchet
space `π^∞`. -/
theorem LpiNeZero_of_mult_ne_zero (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} (hπ : IsTempCC d χ π) (hm : mult ψ d π ≠ 0) :
    d.LpiNeZero χ ψ IW π :=
  LpiNeZero_of_mult_ne_zero_of_twist_invariance ψ IW hπ hm
    (htwist_of_isTempIndData ψ IW fun _ _ hL hFW hFV hsq hχ hprop _ hν =>
      ParIndData.isTempIndData_unramTwist hL hsq hχ (hFW ▸ hFV ▸ hprop) hν)

/-- **Thesis Theorem 9.2.1** (Beuzart-Plessis, Astérisque 418, Theorem 7.2.1, p. 163):
for `π ∈ Temp(G, χ)`, `𝓛_π ≠ 0 ↔ m(π) ≠ 0`.

Three cases: `F` `p`-adic; over `ℝ` the statement is the same, with continuous forms on the Fréchet
space `π^∞`. -/
theorem LpiNeZero_iff_mult_ne_zero (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    {π : UnitaryRep ↥d.G} (hπ : IsTempCC d χ π) :
    d.LpiNeZero χ ψ IW π ↔ mult ψ d π ≠ 0 :=
  ⟨fun ⟨_, ha, _, hb, hab⟩ => d.mult_ne_zero_of_Lpi_ne_zero ψ IW hπ.isTemperedChi ha hb hab,
    LpiNeZero_of_mult_ne_zero ψ IW hπ⟩

/-- **`m(i_Q^G(σ)) ≤ 1`, and `𝓛_{i_Q^G(σ)} ≠ 0 ↔ m(i_Q^G(σ)) ≠ 0`, for `σ` irreducible tempered**
(two steps of the proof of Thesis Cor. 9.5.1(i); Beuzart-Plessis, Astérisque 418, proof of
Cor. 7.6.1(i), pp. 183–184).

Three cases: `F` `p`-adic; over `ℝ` the statement is the same, with continuous forms on the Fréchet
space `π^∞`. -/
theorem ParIndData.mult_parInd_le_one_and_LpiNeZero_iff (D : d.ParIndData) (hσ : IsTempered D.σ)
    {χ : CentralCharOn d} (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum)
    (hχ : HasCentralChar (d.parInd D) d.AG (fun a => ((χ.toHom a : Circle) : ℂ))) :
    mult ψ d (d.parInd D) ≤ 1 ∧
      (d.LpiNeZero χ ψ IW (d.parInd D) ↔ mult ψ d (d.parInd D) ≠ 0) :=
  D.mult_parInd_le_one_and_LpiNeZero_iff_of_h921 hσ ψ IW hχ
    fun _ hτ hm => LpiNeZero_of_mult_ne_zero ψ IW hτ hm

end GGPData

/-- **Thesis Cor. 9.5.1(i), `p`-adic case** (Beuzart-Plessis, Astérisque 418, Cor. 7.6.1(i),
pp. 183–184): `m(i_Q^G(σ)) = m(σ̃)` for `σ` irreducible tempered on the Levi of a proper parabolic
and `σ̃` its `G̃`-factor.

Three cases: `F` `p`-adic; the archimedean case (`F = ℝ, ℂ`, SORRY) is
`mult_parInd_eq_mult_leviFactor_archimedean` and the three-case statement is
`mult_parInd_eq_mult_leviFactor`. -/
theorem mult_parInd_eq_mult_leviFactor_padic (ψ : NontrivialAddChar F) (d : GGPData F)
    {η : CentralCharOn d} {D : d.ParIndData} (hD : d.IsTempIndData η D) {d' : GGPData F}
    {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ') (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    mult ψ d (d.parInd D) = mult ψ d' σ' := by
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  obtain ⟨IW'⟩ := d'.exists_iwasawaDatum
  obtain ⟨h1, h2⟩ :=
    D.mult_parInd_le_one_and_LpiNeZero_iff hD.tempered ψ IW hD.hasCentralChar_parInd
  have hCC := centralCharOf_spec d' σ' hσ' (GGPData.IsLeviFactor.isTrivialOn_AGH d hD hf)
  have h3 := GGPData.LpiNeZero_parInd_iff_leviFactor hD hσ'.1 hCC.isTemperedChi hf ψ IW IW'
  have h4 := h2.symm.trans (h3.trans (GGPData.LpiNeZero_iff_mult_ne_zero ψ IW' hCC))
  have h5 : mult ψ d' σ' ≤ 1 := by
    rw [mult_eq_multiplicity]; exact emoryTakeda_mult_le_one d' ψ σ' hσ'
  rcases Order.le_one_iff.1 h1 with h | h <;> rcases Order.le_one_iff.1 h5 with h' | h' <;>
    simp_all

end PAdic

/-! ## Thesis Cor. 9.5.1(i) over every local field of characteristic zero -/

section LocalField

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-- **Thesis Cor. 9.5.1(i), archimedean case (`F = ℝ, ℂ`)**: `m(i_Q^G σ) = m(σ̃)` for `σ`
irreducible tempered on the Levi of a proper parabolic and `σ̃` its `G̃`-factor (`IsLeviFactor`),
the multiplicity of `σ̃` being taken for the GGP triple `(G̃, H̃, ξ̃)` of the Levi pair.

Both sides are `dim Hom_H(π^∞, ξ)` of continuous equivariant linear forms on the vectors with
smooth orbit map (`mult`).
* `F = ℝ`: this is the archimedean case of the dissertation's statement; Beuzart-Plessis,
  Astérisque 418, Cor. 7.6.1(i), pp. 183–184, is the same statement for unitary groups over `ℝ`.
* `F = ℂ`: not in the dissertation, which takes `F` `p`-adic or `ℝ`, and not in
  Beuzart-Plessis, who excludes `ℂ`; no printed source for general spin groups is known.  For
  special orthogonal groups over every local field of characteristic zero the statement is
  Z. Luo, arXiv:2009.13947, Cor. 3.0.7(1).  It is included here as the same statement, to be
  proved by the same argument.

Proof sketch (thesis, own: the unitary-group argument of BP Ch. 7 redone for `GSpin`):
`m(π) ≠ 0 ⇔ 𝓛_π ≠ 0` (Thesis Thm 9.2.1, for `π` and for `σ̃`), `𝓛_π ≠ 0 ⇔ 𝓛_σ̃ ≠ 0` (Thesis
Prop 9.3.7, by induction in stages and the codimension-one computation), `m(σ̃) ≤ 1`, and
`m(π) ≤ 1` (Thesis Lemma 9.2.3(ii)).

Three cases: `F = ℝ, ℂ` (`¬ IsUltrametricDist F`); the `p`-adic case is proved as
`mult_parInd_eq_mult_leviFactor_padic`, and the three-case statement is
`mult_parInd_eq_mult_leviFactor`.
Status: SORRY. -/
theorem mult_parInd_eq_mult_leviFactor_archimedean (h : ¬ IsUltrametricDist F)
    {η : CentralCharOn d} {D : d.ParIndData} (hD : d.IsTempIndData η D)
    {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    mult ψ d (d.parInd D) = mult ψ d' σ' := by
  sorry

/-- **Thesis Cor. 9.5.1(i)**: `m(i_Q^G σ) = m(σ̃)` for `σ` irreducible tempered on the Levi of a
proper parabolic and `σ̃` its `G̃`-factor (`IsLeviFactor`), the multiplicity of `σ̃` being taken for
the GGP triple `(G̃, H̃, ξ̃)` of the Levi pair.

One statement for every local field of characteristic zero.  Both sides are
`dim Hom_H(π^∞, ξ)`: all equivariant linear forms on the vectors with open stabilizer if `F` is
`p`-adic, and the continuous ones on the vectors with smooth orbit map if `F = ℝ, ℂ` (`mult`).
* `F` `p`-adic: proved (`mult_parInd_eq_mult_leviFactor_padic`), following Thesis Ch. 9
  (Beuzart-Plessis, Astérisque 418, Cor. 7.6.1(i), pp. 183–184; for special orthogonal groups,
  Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2e partie*,
  arXiv:0904.0314, §7.7, Lemme).  Differs from the dissertation in one degenerate case: a
  hyperbolic-plane factor with a one-line flag is treated as `GL₁ × GSpin(0)` (`W̃ = 0`), where
  the thesis may keep `W̃ = W`; both give the same answer.
* `F = ℝ`: open (`mult_parInd_eq_mult_leviFactor_archimedean`, SORRY); printed in the dissertation
  and (for unitary groups) in Beuzart-Plessis, Astérisque 418, Cor. 7.6.1(i).
* `F = ℂ`: open (`mult_parInd_eq_mult_leviFactor_archimedean`, SORRY); not in the dissertation or
  Beuzart-Plessis, with no printed source known for general spin groups (for special orthogonal
  groups: Z. Luo, arXiv:2009.13947, Cor. 3.0.7(1)).

By cases on the field: `mult_parInd_eq_mult_leviFactor_padic` (`F` non-archimedean, proved) and
`mult_parInd_eq_mult_leviFactor_archimedean` (`F = ℝ, ℂ`, SORRY). -/
theorem mult_parInd_eq_mult_leviFactor {η : CentralCharOn d} {D : d.ParIndData}
    (hD : d.IsTempIndData η D) {d' : GGPData F} {σ' : UnitaryRep ↥d'.G} (hσ' : IsTempered σ')
    (hf : d.IsLeviFactor D.FW D.FV d' D.σ σ') :
    mult ψ d (d.parInd D) = mult ψ d' σ' := by
  by_cases h : IsUltrametricDist F
  · exact mult_parInd_eq_mult_leviFactor_padic ψ d hD hσ' hf
  · exact mult_parInd_eq_mult_leviFactor_archimedean ψ d h hD hσ' hf

end LocalField

end GSpinGGP
