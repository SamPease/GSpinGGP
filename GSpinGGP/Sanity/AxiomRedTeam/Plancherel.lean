/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.WavePacket
import GSpinGGP.Sanity.WavePacketChiAudit

/-!
# Checks of `waldspurger2003_plancherel` (the Plancherel formula on `𝒞(G(F))`)

What was tried, and the outcome:

* **Part 3 for an orbit and itself** would be contradictory on every datum: with parts 1 and 4 every
  Schwartz function would be `0` (`false_of_vanishing_on_same_orbit`), while the indicator function
  of a compact open subgroup is one (`exists_localIsSchwartz_ne_zero`).  So `X ≠ Y` is needed.
* **Part 4 without `f ∈ 𝒞(G(F))`** would be contradictory on every datum: every function on `G(F)`
  would be continuous (`false_of_all_functions`).
* **The sections in part 4.**  They are not free: `T_ν = π_ν(f)` on the orbits that occur, and
  `π(f) = 0` on the other orbits in `Θ` (`hasWeakOp_of_eq_sum`).  So this need not be assumed.
* **The set `Θ`.**  Two distinct elements of `Θ` have no nonzero representation in common
  (`eq_of_isEquivalent`), so that `Θ` contains exactly one orbit for each class of associated
  orbits, as in the source.  By part 2 it is not empty at `toyD` and `gl2Data`.
* **Instances.**  The orbit of `σ = 1` at `toyD`, with `P = G` (`nonempty_orbitDatum_toyD`), and the
  orbit of `σ = 1` on the split torus at `gl2Data`, where `P` is proper (`gl2Orbit`).
* **The invariance under intertwining operators** in part 1 is needed
  (`isIntertwiningInvariant_of_coeff`, `AxiomRedTeam/WavePacket.lean`).
* **Automation.**  `simp_all` on `False`, with the parts of the axiom at `toyD` and `gl2Data` and a
  related axiom in context, finds nothing (`plancherel_probe`).

Not covered: a verification of parts 1 and 4 without the axiom (at `toyD` they are Fourier inversion
on `F^× × F^×` modulo compact subgroups, not formalized).
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData
open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP.AxiomRedTeam

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. Operators in the weak sense -/

/-- `π(f)` is determined by the coefficients of smooth vectors. -/
theorem hasWeakOp_unique {π : UnitaryRep ↥d.G} {f : ↥d.G → ℂ} {S S' : π.H →L[ℂ] π.H}
    (h : HasWeakOp π f S) (h' : HasWeakOp π f S') : S = S' := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hdense : Dense (smoothVectors π : Set π.H) := π.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) N hN
    exact ⟨K, hKo, hKN⟩
  refine DFunLike.coe_injective (S.continuous.ext_on hdense S'.continuous fun v hv => ?_)
  exact hdense.eq_of_inner_right (𝕜 := ℂ) fun w hw =>
    (h v hv w hw).2.symm.trans (h' v hv w hw).2

/-- `π(∑ f_i) = ∑ π(f_i)`; the sum `R` of the operators is given by its values. -/
theorem hasWeakOp_sum {ι : Type*} {π : UnitaryRep ↥d.G} (s : Finset ι) {f : ι → ↥d.G → ℂ}
    {S : ι → π.H →L[ℂ] π.H} (h : ∀ i ∈ s, HasWeakOp π (f i) (S i)) {R : π.H →L[ℂ] π.H}
    (hR : ∀ v, R v = ∑ i ∈ s, S i v) : HasWeakOp π (fun g => ∑ i ∈ s, f i g) R := by
  intro v hv w hw
  let φ : ι → ↥d.G → ℂ := fun i g => f i g * ⟪w, π.ρ g v⟫_ℂ
  have h1 : ∀ i ∈ s, Integrable (φ i) (Measure.haar : Measure ↥d.G) :=
    fun i hi => (h i hi v hv w hw).1
  have h2 : (fun g => (∑ i ∈ s, f i g) * ⟪w, π.ρ g v⟫_ℂ) = fun g => ∑ i ∈ s, φ i g :=
    funext fun g => Finset.sum_mul _ _ _
  rw [h2, hR, inner_sum, integral_finsetSum s h1]
  exact ⟨integrable_finsetSum s h1, Finset.sum_congr rfl fun i hi => (h i hi v hv w hw).2⟩

/-- `π(f) = 0` depends only on the class of `π`. -/
theorem hasWeakOp_zero_of_isEquivalent {π π' : UnitaryRep ↥d.G} (hU : π.IsEquivalent π')
    {f : ↥d.G → ℂ} (h : HasWeakOp π' f 0) : HasWeakOp π f 0 := by
  obtain ⟨U, hU⟩ := hU
  have hs : ∀ v ∈ smoothVectors π, U v ∈ smoothVectors π' := fun v hv =>
    map_mem_smoothVectors (A := U.toContinuousLinearEquiv.toContinuousLinearMap)
      (fun g v => hU g v) hv
  intro v hv w hw
  have h1 := h (U v) (hs v hv) (U w) (hs w hw)
  simp only [← hU, LinearIsometryEquiv.inner_map_map, zero_apply, inner_zero_right] at h1 ⊢
  exact h1

/-! ## 2. A nonzero Schwartz function, and a function that is not Schwartz -/

/-- The indicator function of a compact open subgroup is a nonzero element of `𝒞(G(F))`. -/
theorem exists_localIsSchwartz_ne_zero (IW : d.IwasawaDatum) :
    ∃ f : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f ∧ f ≠ 0 := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K, hKo, hKc, -⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) Set.univ
    Filter.univ_mem
  refine ⟨(K : Set ↥d.G).indicator 1, localIsSchwartz_iff.2 ⟨⟨K, hKo, hKc, fun k hk g => ?_⟩,
    fun n => ?_⟩, fun h => ?_⟩
  · classical
    simp only [Set.indicator_apply, SetLike.mem_coe, K.mul_mem_cancel_left hk,
      K.mul_mem_cancel_right hk, Pi.one_apply, and_self]
  · obtain ⟨B, hB0, hB⟩ := IW.exists_xiHC_inv_le K hKc
    obtain ⟨M, -, hM⟩ := d.isLogNorm_logNormG.exists_le_of_isCompact hKc
    refine ⟨1 * B * (max M 0) ^ n, Set.forall_mem_range.2 fun g => ?_⟩
    have hσ := d.isLogNorm_logNormG.nonneg g
    by_cases hg : g ∈ (K : Set ↥d.G)
    · rw [Set.indicator_of_mem hg, Pi.one_apply, norm_one]
      have h1 := hB g ⟨1, d.AG.one_mem, g, hg, one_mul g⟩
      have h2 := (hM g hg).trans (le_max_left M 0)
      gcongr
    · rw [Set.indicator_of_notMem hg, norm_zero, zero_mul, zero_mul]
      positivity
  · have h1 := congrFun h 1
    rw [Set.indicator_of_mem K.one_mem] at h1
    exact one_ne_zero h1

/-- The indicator function of `{1}` is not continuous: `G(F)` is not discrete. -/
theorem not_continuous_indicator_one :
    ¬ Continuous (({1} : Set ↥d.G).indicator (1 : ↥d.G → ℂ)) := by
  intro h
  have hc : Continuous fun c : Fˣ => d.scalarPair c 1 :=
    d.continuous_scalarPair.comp (continuous_id.prodMk continuous_const)
  have hinj : ∀ c : Fˣ, d.scalarPair c 1 = 1 → c = 1 := fun c hc1 => by
    have h1 : scalarGSpin d.QW c = 1 := (congrArg d.fst hc1).trans (map_one _)
    exact scalarGSpin_injective d.QW (h1.trans (map_one _).symm)
  have ho : IsOpen ({1} : Set Fˣ) := by
    have h1 := (isOpen_ne (x := (0 : ℂ))).preimage (h.comp hc)
    convert h1 using 1
    ext c
    by_cases hc1 : c = 1
    · subst hc1
      simp
    · simpa [hc1] using fun h => hc1 (hinj c h)
  have h2 := Units.isOpenEmbedding_val.isOpenMap _ ho
  rw [Set.image_singleton, Units.val_one] at h2
  exact not_isOpen_singleton (1 : F) h2

/-! ## 3. Stronger and weaker variants -/

section Variants

variable {μ : ∀ X : d.OrbitDatum, X.L.aMDual → ℝ} {Θ : Set d.OrbitDatum}

/-- A section whose operators are `0` has wave packet `0`. -/
theorem wavePacket_eq_zero_of_op {X : d.OrbitDatum} {T : X.Section} (h : ∀ ν, X.op T ν = 0)
    (m : X.L.aMDual → ℝ) : X.wavePacket m T = 0 := by
  have hT : T = 0 := by
    funext ν
    ext v
    have h1 := congrArg (fun S => (X.D.twistEquiv X.L X.hL ν).symm
      (S (X.D.twistEquiv X.L X.hL ν v))) (h ν)
    simpa [ParIndData.twistConj_apply] using h1
  rw [hT]
  exact wavePacket_zero m

/-- **(N) `X ≠ Y` cannot be dropped in part 3**: with part 1 and part 4 it would give `𝒞(G(F)) = 0`,
on every datum. -/
theorem false_of_vanishing_on_same_orbit (IW : d.IwasawaDatum)
    (h1 : ∀ X ∈ Θ, ∀ T : X.Section, X.IsSmoothSection T →
      ∀ ν, HasWeakOp (X.rep ν) (X.wavePacket (μ X) T) (X.op T ν))
    (h3 : ∀ X ∈ Θ, ∀ Y ∈ Θ, ∀ T : X.Section, X.IsSmoothSection T →
      ∀ ν, HasWeakOp (Y.rep ν) (X.wavePacket (μ X) T) 0)
    (h4 : ∀ f : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f →
      ∃ (S : Finset d.OrbitDatum) (T : ∀ X : d.OrbitDatum, X.Section), ↑S ⊆ Θ ∧
        (∀ X ∈ S, X.IsSmoothSection (T X)) ∧ ∀ g, f g = ∑ X ∈ S, X.wavePacket (μ X) (T X) g) :
    False := by
  obtain ⟨f, hf, hf0⟩ := exists_localIsSchwartz_ne_zero IW
  obtain ⟨S, T, hS, hT, hfS⟩ := h4 f hf
  refine hf0 (funext fun g => (hfS g).trans (Finset.sum_eq_zero fun X hX => ?_))
  rw [wavePacket_eq_zero_of_op fun ν => hasWeakOp_unique (h1 X (hS hX) _ (hT X hX) ν)
    (h3 X (hS hX) X (hS hX) _ (hT X hX) ν), Pi.zero_apply]

/-- **(N) `f ∈ 𝒞(G(F))` cannot be dropped in part 4**: with part 1 it would make every function on
`G(F)` continuous. -/
theorem false_of_all_functions (IW : d.IwasawaDatum)
    (h1 : ∀ X ∈ Θ, ∀ T : X.Section, X.IsSmoothSection T →
      LocalIsSchwartz F IW.xiHC d.logNormG (X.wavePacket (μ X) T))
    (h4 : ∀ f : ↥d.G → ℂ,
      ∃ (S : Finset d.OrbitDatum) (T : ∀ X : d.OrbitDatum, X.Section), ↑S ⊆ Θ ∧
        (∀ X ∈ S, X.IsSmoothSection (T X)) ∧ ∀ g, f g = ∑ X ∈ S, X.wavePacket (μ X) (T X) g) :
    False := by
  obtain ⟨S, T, hS, hT, hfS⟩ := h4 (({1} : Set ↥d.G).indicator 1)
  refine not_continuous_indicator_one (d := d) ?_
  rw [funext hfS]
  refine continuous_finsetSum _ fun X hX => ?_
  obtain ⟨⟨K', hK'o, -, hK'⟩, -⟩ := localIsSchwartz_iff.1 (h1 X (hS hX) _ (hT X hX))
  exact (isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hK' k hk g).2).continuous

end Variants

/-! ## 4. Consequences of the axiom -/

/-- The conclusion of the axiom. -/
def IsPlancherel (d : GGPData F) (μ : ∀ X : d.OrbitDatum, X.L.aMDual → ℝ)
    (Θ : Set d.OrbitDatum) : Prop :=
  (∀ X, ContDiff ℝ ∞ (μ X) ∧ (∀ ν, 0 ≤ μ X ν) ∧
    ∀ ν, ∀ γ ∈ X.L.dualLattice, μ X (ν + γ) = μ X ν) ∧
  (∀ (X : d.OrbitDatum) (T : X.Section), X.IsSmoothSection T →
    (∀ IW : d.IwasawaDatum, LocalIsSchwartz F IW.xiHC d.logNormG (X.wavePacket (μ X) T)) ∧
    ∀ ν, HasWeakOp (X.rep ν) (X.wavePacket (μ X) T) (X.op T ν)) ∧
  (∀ X : d.OrbitDatum, ∃ Y ∈ Θ, ∃ ν, (d.parInd X.D).IsEquivalent (Y.rep ν)) ∧
  (∀ X ∈ Θ, ∀ Y ∈ Θ, X ≠ Y → ∀ T : X.Section, X.IsSmoothSection T →
    ∀ ν, HasWeakOp (Y.rep ν) (X.wavePacket (μ X) T) 0) ∧
  ∀ (IW : d.IwasawaDatum) (f : ↥d.G → ℂ), LocalIsSchwartz F IW.xiHC d.logNormG f →
    ∃ (S : Finset d.OrbitDatum) (T : ∀ X : d.OrbitDatum, X.Section), ↑S ⊆ Θ ∧
      (∀ X ∈ S, X.IsSmoothSection (T X)) ∧ ∀ g, f g = ∑ X ∈ S, X.wavePacket (μ X) (T X) g

theorem exists_isPlancherel (d : GGPData F) : ∃ μ Θ, IsPlancherel d μ Θ :=
  waldspurger2003_plancherel d

variable {μ : ∀ X : d.OrbitDatum, X.L.aMDual → ℝ} {Θ : Set d.OrbitDatum}

/-- **(C) The sections in part 4 are `T_ν = π_ν(f)`**, and `π(f) = 0` on the orbits of `Θ` that do
not occur, by parts 1 and 3. -/
theorem hasWeakOp_of_eq_sum (h : IsPlancherel d μ Θ) {f : ↥d.G → ℂ} {S : Finset d.OrbitDatum}
    {T : ∀ X : d.OrbitDatum, X.Section} (hS : ↑S ⊆ Θ) (hT : ∀ X ∈ S, X.IsSmoothSection (T X))
    (hf : ∀ g, f g = ∑ X ∈ S, X.wavePacket (μ X) (T X) g) :
    (∀ X ∈ S, ∀ ν, HasWeakOp (X.rep ν) f (X.op (T X) ν)) ∧
      ∀ Y ∈ Θ, Y ∉ S → ∀ ν, HasWeakOp (Y.rep ν) f 0 := by
  classical
  obtain ⟨-, h1, -, h3, -⟩ := h
  rw [funext hf]
  constructor
  · intro Y hY ν
    refine hasWeakOp_sum S (S := fun X => if X = Y then Y.op (T Y) ν else 0) (fun X hX => ?_)
      fun v => ?_
    · by_cases hXY : X = Y
      · subst hXY
        rw [ite_eq_left rfl]
        exact (h1 X _ (hT X hX)).2 ν
      · rw [ite_eq_right hXY]
        exact h3 X (hS hX) Y (hS hY) hXY _ (hT X hX) ν
    · rw [Finset.sum_eq_single_of_mem Y hY fun X _ hXY => by rw [ite_eq_right hXY, zero_apply],
        ite_eq_left rfl]
  · intro Y hY hYS ν
    exact hasWeakOp_sum S (S := fun _ => 0)
      (fun X hX => h3 X (hS hX) Y hY (fun hXY => hYS (hXY ▸ hX)) _ (hT X hX) ν)
      fun v => (Finset.sum_eq_zero fun _ _ => zero_apply v).symm

/-- **(C) The orbits in `Θ` are pairwise not associated**: a representation attached to two of them
is `0`. -/
theorem eq_of_isEquivalent (h : IsPlancherel d μ Θ) {X Y : d.OrbitDatum} (hX : X ∈ Θ) (hY : Y ∈ Θ)
    {ν : X.L.aMDual} {ν' : Y.L.aMDual} [Nontrivial (X.rep ν).H]
    (hXY : (X.rep ν).IsEquivalent (Y.rep ν')) : X = Y := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  by_contra hne
  -- a nonzero smooth vector of `π_ν`, and a test function that does not act on it by `0`
  have hdense : Dense (smoothVectors (X.rep ν) : Set (X.rep ν).H) :=
    (X.rep ν).dense_smoothVectors fun N hN => by
      obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) N hN
      exact ⟨K, hKo, hKN⟩
  obtain ⟨v, hv0, hv⟩ := hdense.inter_open_nonempty _ (isOpen_ne (x := (0 : (X.rep ν).H)))
    (exists_ne 0)
  obtain ⟨f₀, hf₀, hne0⟩ := WavePacketChiAudit.exists_testSection_ne_zero (hL := X.hL) ν hv hv0
  obtain ⟨K', hK', hKc, hbi⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf₀
  have hT : X.IsSmoothSection (X.D.testSection X.L X.hL f₀) :=
    ⟨X.D.contDiff_testSection X.L X.hL hf₀,
      ⟨K', hK', X.D.isBiInvariantSection_testSection X.L X.hL hf₀ hKc hbi⟩,
      X.D.isIntertwiningInvariant_testSection X.L X.hL hf₀⟩
  have h0 := hasWeakOp_unique ((h.2.1 X _ hT).2 ν)
    (hasWeakOp_zero_of_isEquivalent hXY (h.2.2.2.1 X hX Y hY hne _ hT ν'))
  refine hne0 (ContinuousLinearMap.ext fun w => ?_)
  have h2 := congrArg (fun S => (X.D.twistEquiv X.L X.hL ν).symm
    (S (X.D.twistEquiv X.L X.hL ν w))) h0
  simpa [ParIndData.twistConj_apply] using h2

/-! ## 5. Instances -/

/-- The orbit of `σ = 1` on `M = P = G`, at `toyD`. -/
theorem nonempty_orbitDatum_toyD : Nonempty (toyD (F := F)).OrbitDatum := by
  obtain ⟨L, hW, hV, -⟩ := exists_toyD_topLevi (F := F)
  have hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M := by
    have := L.isLevi; rwa [hW, hV] at this
  obtain ⟨K₀, hK₀⟩ := (toyD (F := F)).exists_specialK L
  exact ⟨⟨L, (toyTrivData (F := F)).changeK K₀.K K₀.isCompact (K₀.mul_eq _ ⟨_, _, rfl, hL⟩), hL,
    K₀, hK₀, rfl, toyD_isSquareIntegrable L⟩⟩

/-- The orbit of `σ = 1` on the split torus `M`, a Levi subgroup of a proper parabolic subgroup, at
`gl2Data`. -/
def gl2Orbit : (gl2Data (F := F)).OrbitDatum where
  L := gl2Levi
  D := InducedCharacterCheck.gl2ParIndData 1 continuous_one
  hL := gl2Levi.isLevi
  K₀ := gl2GoodK
  isSpecial := gl2GoodK_isSpecial
  K_eq := rfl
  isSquareIntegrable := gl2_hypotheses.1

/-- Automation probe on `False`: the parts of the axiom at the orbits above, at `toyD` and at
`gl2Data`, with an axiom on square-integrable induction. -/
theorem plancherel_probe (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  obtain ⟨X⟩ := nonempty_orbitDatum_toyD (F := F)
  obtain ⟨μ, Θ, h⟩ := exists_isPlancherel (toyD (F := F))
  obtain ⟨IW⟩ := (toyD (F := F)).exists_iwasawaDatum
  obtain ⟨f, hf, hf0⟩ := exists_localIsSchwartz_ne_zero IW
  obtain ⟨S, T, hS, hT, hfS⟩ := h.2.2.2.2 IW f hf
  obtain ⟨Y, hY, ν, hν⟩ := h.2.2.1 X
  have _h1 := h.1 X
  have _h2 := h.2.1 X
  have _h3 := h.2.2.2.1 Y hY
  clear h
  -- the orbit `gl2Orbit`, as a variable
  obtain ⟨X', -⟩ : ∃ X', X' = gl2Orbit (F := F) := ⟨_, rfl⟩
  obtain ⟨μ', Θ', h'⟩ := exists_isPlancherel (gl2Data (F := F))
  obtain ⟨Y', hY', ν', hν'⟩ := h'.2.2.1 X'
  have _h4 := h'.2.1 X'
  have _h5 := h'.2.2.2.1 Y' hY'
  clear h'
  have _h6 := waldspurger2003_prop_IV_2_2_i X.L X.D X.hL X.isSquareIntegrable
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam
