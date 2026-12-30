/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.WavePacket
import GSpinGGP.Sanity.AxiomRedTeam.SquareIntegrableInduction

/-!
# Checks of `bp_thm_2_6_1_orbit` (wave packets on one orbit)

What was tried, and the outcome:

* **The invariance under intertwining operators cannot be dropped.**  Whatever `f` is, if its
  coefficients `∫ f(g) ⟨w, π_ν(g) v⟩ dg` are those of `T_ν` for all `ν`, then `T` is
  intertwining-invariant (`isIntertwiningInvariant_of_coeff`).  So for a `T` that is not invariant,
  for instance not periodic, the conclusion is false whatever `μ` is, and the axiom without this
  hypothesis would be inconsistent.
* **Periodicity.**  The integrand is read off at representatives of the classes in `i a*_{M,F}`.
  The hypotheses make `T` periodic (`IsIntertwiningInvariant.map_add`), and `i a*_{M,F}` is a
  compact Hausdorff group, so its Haar measure is finite and not a junk value.
* **Bi-invariance.**  `f_T` is bi-invariant under `K'` when `T` is (`isBiInvariant_wavePacket`,
  without the axiom), as the source's `𝒞(G(F))` requires.
* **The operators.**  The conclusion is about the integrals `∫ f(g) ⟨w, π(g) v⟩ dg` for smooth `v`,
  `w`.  With `OpIntegrable` and `opOf` it would be too strong: `OpIntegrable π f` for `π ≠ 0`
  amounts to `f ∈ L¹(G)` (`integrable_of_opIntegrable`), which fails for general Schwartz functions.
* **Degenerate instances.**  For `T = 0`, `f_T = 0` (`wavePacket_zero`) and the conclusion holds
  without the axiom, for every `μ` (`conclusion_zero`).  At `toyD`, `P = G`, `σ = 1`, the hypothesis
  on `σ` holds (`toyD_hypotheses`), and the axiom applies (`toyD_wavePacket`).
* **Hidden existence.**  The only object produced is `μ`; `μ = 0` is excluded as soon as some
  admissible `T` is nonzero, since then `f_T ≠ 0`.
* **Automation.**  `simp_all` on `False`, with the instance at `toyD` in context, finds nothing
  (`toyD_wavePacket_probe`).

Not covered: a verification of the conclusion for a nonzero `T` (at `toyD` it is Fourier inversion
on `F^× × F^×` modulo a compact subgroup, not formalized), and a proper parabolic subgroup.
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData
open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP.AxiomRedTeam

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {L : d.ReducedLeviDatum} {D : d.ParIndData} {hL : d.IsLevi D.FW D.FV L.M}

/-- The adjoint of an intertwining operator of unitary representations takes smooth vectors to
smooth vectors. -/
theorem adjoint_mem_smoothVectors {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {π π' : UnitaryRep G} {A : π.H →L[ℂ] π'.H} (hA : ∀ g v, A (π.ρ g v) = π'.ρ g (A v)) {w : π'.H}
    (hw : w ∈ smoothVectors π') : ContinuousLinearMap.adjoint A w ∈ smoothVectors π := by
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff _).1 hw
  refine (mem_smoothVectors_iff _).2 ⟨U, hUo, fun k hk => ext_inner_right ℂ fun x => ?_⟩
  have h1 : ⟪π.ρ k (ContinuousLinearMap.adjoint A w), x⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint A w, π.ρ k⁻¹ x⟫_ℂ := by
    have h := π.isUnitary k (ContinuousLinearMap.adjoint A w) (π.ρ k⁻¹ x)
    have hx : π.ρ k (π.ρ k⁻¹ x) = x := by
      change (π.ρ k * π.ρ k⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← h]
    exact congrArg (inner ℂ _) hx.symm
  have h2 : ⟪w, π'.ρ k⁻¹ (A x)⟫_ℂ = ⟪w, A x⟫_ℂ := by
    have h := π'.isUnitary k⁻¹ w (A x)
    rw [← h]
    exact congrArg (fun y => ⟪y, π'.ρ k⁻¹ (A x)⟫_ℂ) (hU _ (U.inv_mem hk)).symm
  rw [h1, ContinuousLinearMap.adjoint_inner_left, hA, h2, ContinuousLinearMap.adjoint_inner_left]

/-- An intertwining operator takes smooth vectors to smooth vectors. -/
theorem map_mem_smoothVectors {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {π π' : UnitaryRep G} {A : π.H →L[ℂ] π'.H} (hA : ∀ g v, A (π.ρ g v) = π'.ρ g (A v)) {v : π.H}
    (hv : v ∈ smoothVectors π) : A v ∈ smoothVectors π' := by
  obtain ⟨U, hUo, hU⟩ := (mem_smoothVectors_iff _).1 hv
  exact (mem_smoothVectors_iff _).2 ⟨U, hUo, fun k hk => by rw [← hA, hU k hk]⟩

/-- **(C) The hypothesis of intertwining invariance is necessary**: if the operators `T_ν` have the
coefficients `∫ f(g) ⟨w, π_ν(g) v⟩ dg` of one function `f`, then `T` is intertwining-invariant. -/
theorem isIntertwiningInvariant_of_coeff {f : ↥d.G → ℂ}
    {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (h : ∀ ν, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∫ g, f g * ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ
        ∂(Measure.haar : Measure ↥d.G) = ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ) :
    D.IsIntertwiningInvariant L hL T := by
  intro ν ν' A hA
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hdense : ∀ π : UnitaryRep ↥d.G, Dense (smoothVectors π : Set π.H) := fun π =>
    π.dense_smoothVectors fun N hN => by
      obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) N hN
      exact ⟨K, hKo, hKN⟩
  refine DFunLike.coe_injective ((ContinuousLinearMap.continuous _).ext_on (hdense _)
    (ContinuousLinearMap.continuous _) fun v hv => ?_)
  refine (hdense (d.parInd (D.unramTwist L hL ν'))).eq_of_inner_right (𝕜 := ℂ) fun w hw => ?_
  change ⟪w, A (D.twistConj L hL ν (T ν) v)⟫_ℂ = ⟪w, D.twistConj L hL ν' (T ν') (A v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← h ν v hv _ (adjoint_mem_smoothVectors hA hw),
    ← h ν' _ (map_mem_smoothVectors hA hv) w hw]
  refine integral_congr_ae (.of_forall fun g => ?_)
  change f g * _ = f g * _
  rw [ContinuousLinearMap.adjoint_inner_left, hA]

/-- **(C) `OpIntegrable π f` for `π ≠ 0` forces `f` to be integrable**:
`‖f(g) π(g) v‖ = |f(g)| ‖v‖`.
(For `f` measurable, which Schwartz functions are.) -/
theorem integrable_of_opIntegrable {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {π : UnitaryRep G} [Nontrivial π.H] {f : G → ℂ}
    (hf : AEStronglyMeasurable f (Measure.haar : Measure G)) (h : OpIntegrable π f) :
    Integrable f (Measure.haar : Measure G) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : π.H)
  have h1 := ((h v).norm).mul_const ‖v‖⁻¹
  refine (integrable_norm_iff hf).1 (h1.congr (.of_forall fun g => ?_))
  change ‖f g • π.ρ g v‖ * ‖v‖⁻¹ = ‖f g‖
  rw [norm_smul, show ‖π.ρ g v‖ = ‖v‖ from π.isUnitary.norm_map g v,
    mul_inv_cancel_right₀ (norm_ne_zero_iff.2 hv)]

/-- **(V) `f_T` is bi-invariant under `K'` when `T` is**, without the axiom. -/
theorem isBiInvariant_wavePacket {μ : L.aMDual → ℝ} {K' : Subgroup ↥d.G}
    {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (hT : D.IsBiInvariantSection L hL K' T) : IsBiInvariant K' (D.wavePacket L hL μ T) := by
  intro k hk g
  let _ : MeasurableSpace L.iaMF := borel L.iaMF
  have _ : BorelSpace L.iaMF := ⟨rfl⟩
  constructor <;>
    refine integral_congr_ae (.of_forall fun q => ?_) <;>
    refine congrArg (((μ q.out : ℝ) : ℂ) * ·) ?_ <;>
    set π := d.parInd (D.unramTwist L hL q.out) <;>
    set S := D.twistConj L hL q.out (T q.out)
  · -- `π((k g)⁻¹) T = π(g⁻¹) π(k⁻¹) T = π(g⁻¹) T`
    have h : π.ρ k⁻¹ ∘L S = S := (hT q.out _ (K'.inv_mem hk)).1
    have h2 : π.ρ (k * g)⁻¹ ∘L S = π.ρ g⁻¹ ∘L (π.ρ k⁻¹ ∘L S) := by
      rw [mul_inv_rev, map_mul]; rfl
    rw [h2, h]
  · -- `Tr(π(k⁻¹) π(g⁻¹) T) = Tr(π(g⁻¹) T π(k⁻¹)) = Tr(π(g⁻¹) T)`
    have h : S ∘L π.ρ k⁻¹ = S := (hT q.out _ (K'.inv_mem hk)).2
    have h2 : π.ρ (g * k)⁻¹ ∘L S = π.ρ k⁻¹ ∘L (π.ρ g⁻¹ ∘L S) := by
      rw [mul_inv_rev, map_mul]; rfl
    rw [h2]
    by_cases hN : π.ρ g⁻¹ ∘L S ∈ TauCeti.nuclearOperators ℂ π.H π.H
    · rw [hilbertTrace_comp_comm _ hN, ContinuousLinearMap.comp_assoc, h]
    · have hN' : π.ρ k⁻¹ ∘L (π.ρ g⁻¹ ∘L S) ∉ TauCeti.nuclearOperators ℂ π.H π.H := fun h' => by
        refine hN ?_
        have h3 := TauCeti.comp_left_mem_nuclearOperators (π.ρ k) h'
        have h4 : π.ρ k ∘L (π.ρ k⁻¹ ∘L (π.ρ g⁻¹ ∘L S)) = π.ρ g⁻¹ ∘L S := by
          rw [← ContinuousLinearMap.comp_assoc]
          have : π.ρ k ∘L π.ρ k⁻¹ = 1 := by
            change π.ρ k * π.ρ k⁻¹ = 1
            rw [← map_mul, mul_inv_cancel, map_one]
          rw [this]; rfl
        rwa [h4] at h3
      rw [hilbertTrace_of_notMem hN, hilbertTrace_of_notMem hN']

/-- **(V) `f_0 = 0`.** -/
theorem wavePacket_zero (μ : L.aMDual → ℝ) : D.wavePacket L hL μ 0 = 0 := by
  funext g
  let _ : MeasurableSpace L.iaMF := borel L.iaMF
  have _ : BorelSpace L.iaMF := ⟨rfl⟩
  refine (integral_congr_ae (.of_forall fun q => ?_)).trans (integral_zero _ _)
  change ((μ q.out : ℝ) : ℂ) * hilbertTrace _ = 0
  have h : (d.parInd (D.unramTwist L hL q.out)).ρ g⁻¹ ∘L
      D.twistConj L hL q.out ((0 : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) q.out) = 0 := by
    ext v
    change (d.parInd (D.unramTwist L hL q.out)).ρ g⁻¹ (D.twistEquiv L hL q.out 0) = 0
    rw [map_zero, map_zero]
  rw [h, hilbertTrace_zero, mul_zero]

/-- **(V) The conclusion on the operators for `T = 0`**, without the axiom and for every `μ`. -/
theorem conclusion_zero (μ : L.aMDual → ℝ) (ν : L.aMDual)
    (v w : (d.parInd (D.unramTwist L hL ν)).H) :
    Integrable (fun g => D.wavePacket L hL μ 0 g *
      ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ) (Measure.haar : Measure ↥d.G) ∧
    ∫ g, D.wavePacket L hL μ 0 g * ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ
      ∂(Measure.haar : Measure ↥d.G) = ⟪w, D.twistConj L hL ν 0 v⟫_ℂ := by
  have h : D.twistConj L hL ν 0 v = 0 := map_zero (D.twistEquiv L hL ν)
  simp only [wavePacket_zero, Pi.zero_apply, zero_mul, h, inner_zero_right, integral_zero, and_true]
  exact integrable_zero _ _ _

section Toy

/-- The axiom at `toyD`, `P = G`, `σ = 1`. -/
theorem toyD_wavePacket : ∃ (L : (toyD (F := F)).ReducedLeviDatum)
    (hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M)
    (μ : L.aMDual → ℝ), ContDiff ℝ ∞ μ ∧ (∀ ν, 0 ≤ μ ν) ∧
      ∀ IW : (toyD (F := F)).IwasawaDatum, LocalIsSchwartz F IW.xiHC (toyD (F := F)).logNormG
        ((toyTrivData (F := F)).wavePacket L hL μ 0) := by
  obtain ⟨L, hL, hsq, -⟩ := toyD_hypotheses (F := F)
  obtain ⟨μ, h1, h2, -, h4⟩ := bp_thm_2_6_1_orbit L (toyTrivData (F := F)) hL hsq
  have hc (ν : L.aMDual) : (toyTrivData (F := F)).twistConj L hL ν 0 = 0 :=
    ContinuousLinearMap.ext fun v => map_zero ((toyTrivData (F := F)).twistEquiv L hL ν)
  refine ⟨L, hL, μ, h1, h2, (h4 0 contDiff_const ⟨⊤, isOpen_univ, fun ν k _ => ?_⟩
    fun ν ν' A _ => ?_).1⟩
  · simp only [Pi.zero_apply, hc, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
      and_self]
  · simp only [Pi.zero_apply, hc, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]

/-- Automation probe on `False`. -/
theorem toyD_wavePacket_probe (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  have _h1 := toyD_wavePacket (F := F)
  obtain ⟨L, hL, hsq, -⟩ := toyD_hypotheses (F := F)
  have _h2 := bp_thm_2_6_1_orbit L _ hL hsq
  fail_if_success (exfalso; simp_all; done)
  trivial

end Toy

end GSpinGGP.AxiomRedTeam
