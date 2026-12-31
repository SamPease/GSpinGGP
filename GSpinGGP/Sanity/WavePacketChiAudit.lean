/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TestSection
import GSpinGGP.GGP.WavePacketChi
import GSpinGGP.Sanity.AxiomRedTeam.WavePacket
import GSpinGGP.Sanity.AxiomRedTeam.WholeSystem
import GSpinGGP.Sanity.ExplicitIntertwining
import GSpinGGP.TraceFormula.LpiTrace

/-!
# Checks of the wave packets with a fixed central character

* **The slice** `L.chiSlice` is neither `0` nor all of `a*_M` (`chiSlice_ne_bot_ne_top`), for every
  Levi subgroup of every GGP datum, and the lattice `L.centralLattice` is not `0`
  (`centralLattice_ne_bot`), so the slice has infinitely many components and the lattice sum in
  `extendSection` is not a single term.
* **The conclusion holds without the axiom for `T = π_ν(f₀)`**, `f₀ ∈ C_c^∞(G(F))`: with
  `f = c P_χ f₀` (`conclusion_testSection`).
* **The hypotheses hold for `T = π_ν(f₀)`** (`hypotheses_testSection`), and there are such `T ≠ 0`
  (`exists_testSection_ne_zero`).
* **Instances** with `σ = 1` and `χ = 1`: `toyD`, `P = G`, with a function `f ≠ 0`
  (`toyD_wavePacketChi`); and `gl2Data`, `M` the split torus, for all `T_ν = π_ν(f₀)`
  (`gl2_wavePacketChi`).
* **The invariance under intertwining operators cannot be dropped**
  (`isIntertwiningInvariantOn_of_coeff`).
* **Density.**  The commutation with the endomorphisms of `π` is also necessary
  (`exists_opOf_eq_iff`).
* **`𝓛_π(π(f)) ≠ 0`** at `toyD`, `π = 1` (`toyD_exists_sum_Lpi_ne_zero`).
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData GSpinGGP.AxiomRedTeam
open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP.WavePacketChiAudit

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. The slice -/

/-- The slice is neither `0` nor `a*_M`. -/
theorem chiSlice_ne_bot_ne_top (L : d.ReducedLeviDatum) : L.chiSlice ≠ ⊥ ∧ L.chiSlice ≠ ⊤ := by
  refine ⟨fun h => L.dualLattice_ne_bot (eq_bot_iff.2 (L.dualLattice_le_chiSlice.trans h.le)),
    fun h => ?_⟩
  -- otherwise every `ν` is orthogonal to `a_G`
  have hall (ν : L.aMDual) : ν ∈ L.aMGDual := by
    intro H hH
    have hle : L.aG ≤ LinearMap.ker (L.dualPairₗ ν) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨m, rfl⟩
      by_contra hne
      set x := L.dualPair ν (L.HM m.1) with hx
      have hx0 : x ≠ 0 := hne
      have h1 : (Real.pi / x) • ν ∈ L.chiSlice := h ▸ AddSubgroup.mem_top _
      have h2 := h1 ⟨m.1, m.2⟩
      have h3 : L.dualPair ((Real.pi / x) • ν) (L.HM m.1) = Real.pi := by
        have : L.dualPair ((Real.pi / x) • ν) (L.HM m.1) = Real.pi / x * x := by
          simp only [hx, ReducedLeviDatum.dualPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            mul_assoc]
        rw [this, div_mul_cancel₀ _ hx0]
      rw [L.unitaryUnramChar_apply] at h2
      change Circle.exp (L.dualPair ((Real.pi / x) • ν) (L.HM m.1)) = 1 at h2
      have h4 := congrArg (fun z : Circle => (z : ℂ)) h2
      simp only [h3, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h4
      norm_num at h4
    exact LinearMap.mem_ker.1 (hle hH)
  have h5 := L.mem_aMGDual_iff.1 (hall (Pi.single (Sum.inl (Sum.inr ())) 1))
    (Sum.inl (Sum.inr ())) trivial
  rw [Pi.single_eq_same] at h5
  exact one_ne_zero h5

/-- The lattice of the central elements of the slice is not `0`. -/
theorem centralLattice_ne_bot (L : d.ReducedLeviDatum) : L.centralLattice ≠ ⊥ := by
  obtain ⟨ℓ, hℓ, hZ⟩ := L.exists_HM_mem_zmultiples
  intro h
  have hmem := L.smul_single_mem_dualLattice hℓ hZ (Sum.inl (Sum.inr ()))
  have h1 : (2 * Real.pi / ℓ) • (Pi.single (Sum.inl (Sum.inr ())) 1 : L.aMDual) ∈
      L.centralLattice := by
    refine ⟨L.dualLattice_le_chiSlice hmem, fun c hc => ?_⟩
    rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h0 => hc (by rw [h0]; trivial)), smul_zero]
  rw [h, AddSubgroup.mem_bot] at h1
  have := congrFun h1 (Sum.inl (Sum.inr ()))
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at this
  exact (div_pos (by positivity) hℓ).ne' this

/-! ## 2. The sections `ν ↦ π_ν(f₀)` -/

variable {L : d.ReducedLeviDatum} {D : d.ParIndData} {hL : d.IsLevi D.FW D.FV L.M}
  {f₀ : ↥d.G → ℂ}

/-- The hypotheses of `exists_wavePacketChi` on `T` hold for `T_ν = π_ν(f₀)`. -/
theorem hypotheses_testSection (hf₀ : f₀ ∈ testFunctions ↥d.G) :
    (∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => D.testSection L hL f₀ (ν + x)) ∧
    (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      D.IsBiInvariantSectionOn L hL L.chiSlice K' (D.testSection L hL f₀)) ∧
    D.IsIntertwiningInvariantOn L hL L.chiSlice (D.testSection L hL f₀) := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K', hK', -, hbi⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf₀
  refine ⟨fun ν _ => (D.contDiff_testSection L hL hf₀).comp
      (contDiff_const.add L.aMGDual.subtypeL.contDiff), ⟨K', hK', fun ν _ =>
      D.isBiInvariantSection_testSection L hL hf₀ hbi ν⟩, fun ν _ ν' _ =>
      D.isIntertwiningInvariant_testSection L hL hf₀ ν ν'⟩

/-- For one constant `c`, the function `f = c P_χ f₀` has `π(f) = π(f₀)` for every representation
`π` with central character `χ` on `A_G(F)`. -/
theorem exists_chiProj_testFunction (χ : CentralCharOn d) (m : Measure d.GmodAG) [m.IsHaarMeasure]
    (hf₀ : f₀ ∈ testFunctions ↥d.G) : ∃ c : ℂ, ∀ π : UnitaryRep ↥d.G,
      HasCentralChar π d.AG (fun a => ((χ.toHom a : Circle) : ℂ)) → ∀ v w : π.H,
        Integrable (fun q : d.GmodAG => c * chiProj d χ f₀ (Quotient.out q) *
          ⟪w, π.ρ (Quotient.out q) v⟫_ℂ) m ∧
        ∫ q : d.GmodAG, c * chiProj d χ f₀ (Quotient.out q) *
          ⟪w, π.ρ (Quotient.out q) v⟫_ℂ ∂m = ⟪w, opOf π f₀ v⟫_ℂ := by
  obtain ⟨c, hc, hP⟩ := exists_integral_chiProj_mul_eq d χ m
  refine ⟨c, fun π hπ v w => ?_⟩
  have hint := opIntegrable_of_mem_testFunctions π hf₀
  have h1 : Integrable (fun g => f₀ g * ⟪w, π.ρ g v⟫_ℂ) (Measure.haar : Measure ↥d.G) :=
    ((hint v).const_inner w).congr (.of_forall fun g => inner_smul_right w _ (f₀ g))
  obtain ⟨h2, h3⟩ := hP π hπ f₀ v w h1
  have h4 : ∫ g, f₀ g * ⟪w, π.ρ g v⟫_ℂ ∂(Measure.haar : Measure ↥d.G) =
      ⟪w, opOf π f₀ v⟫_ℂ := by
    rw [opOf_apply π hint, ← integral_inner (hint v)]
    exact integral_congr_ae (.of_forall fun g => (inner_smul_right w _ (f₀ g)).symm)
  simp only [mul_assoc]
  refine ⟨h2.const_mul _, ?_⟩
  rw [integral_const_mul, ← h3, h4]

/-- **The conclusion of `exists_wavePacketChi` for `T_ν = π_ν(f₀)`, without the axiom**: take
`f = c P_χ f₀`. -/
theorem conclusion_testSection (χ : CentralCharOn d)
    (hχ : HasCentralChar (d.parInd D) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    (m : Measure d.GmodAG) [m.IsHaarMeasure] (hf₀ : f₀ ∈ testFunctions ↥d.G) :
    ∃ f : ↥d.G → ℂ, (∀ IW : d.IwasawaDatum, f ∈ d.HCSchwartzChi χ IW) ∧
      ∀ ν ∈ L.chiSlice, ∀ v w : (d.parInd (D.unramTwist L hL ν)).H,
        Integrable (fun q : d.GmodAG => f (Quotient.out q) *
          ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ) m ∧
        ∫ q : d.GmodAG, f (Quotient.out q) *
          ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
            ⟪w, D.twistConj L hL ν (D.testSection L hL f₀ ν) v⟫_ℂ := by
  obtain ⟨c, hc⟩ := exists_chiProj_testFunction χ m hf₀
  refine ⟨fun g => c * chiProj d χ f₀ g, fun IW => const_mul_mem_HCSchwartzChi d χ
    (d.mem_HCSchwartzChi_of_hasCompactSupportModAG χ IW (chiProj_isLocallyConstant d χ hf₀)
      (chiProj_isChiEquivariant d χ f₀) (chiProj_hasCompactSupportModAG d χ hf₀.2)) c,
    fun ν hν v w => ?_⟩
  rw [D.twistConj_testSection]
  exact hc _ (ParIndData.hasCentralChar_of_mem_chiSlice hχ hν) v w

/-- For `ν` with `π_ν ≠ 0` there is a test function with `π_ν(f₀) ≠ 0`. -/
theorem exists_testSection_ne_zero (ν : L.aMDual) {v : (d.parInd (D.unramTwist L hL ν)).H}
    (hv : v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν))) (hv0 : v ≠ 0) :
    ∃ f₀ ∈ testFunctions ↥d.G, D.testSection L hL f₀ ν ≠ 0 := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨U, hU, hvU⟩ := (mem_smoothVectors_iff _).1 hv
  obtain ⟨K, hKo, hKc, hK⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hU.mem_nhds U.one_mem)
  refine ⟨_, indicator_mem_testFunctions_of_isOpen hKo hKc, fun h0 => ?_⟩
  have h1 := D.twistConj_testSection L hL ((K : Set ↥d.G).indicator 1) ν
  have h2 : opOf (d.parInd (D.unramTwist L hL ν)) ((K : Set ↥d.G).indicator 1) v = _ • v :=
    apply_opOf_indicator hKo hKc (ContinuousLinearMap.id ℂ _) fun k hk => hvU k (hK hk)
  rw [← h1, h0] at h2
  have h3 : D.twistConj L hL ν 0 v = 0 := map_zero (D.twistEquiv L hL ν)
  rw [h3] at h2
  exact smul_ne_zero (integral_indicator_subgroup_ne_zero hKo hKc) hv0 h2.symm

/-! ## 3. Necessity of the invariance -/

/-- **The invariance is necessary**: if `T_ν`, `ν ∈ S`, have the coefficients
`∫_{A_G\G} f(g) ⟨w, π_ν(g) v⟩ dg` of one function `f`, then `T` is invariant under the intertwining
operators between the `π_ν`, `ν ∈ S`. -/
theorem isIntertwiningInvariantOn_of_coeff {S : Set L.aMDual} {m : Measure d.GmodAG}
    {f : ↥d.G → ℂ} {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (h : ∀ ν ∈ S, ∀ v w : (d.parInd (D.unramTwist L hL ν)).H,
      ∫ q : d.GmodAG, f (Quotient.out q) *
        ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
          ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ) :
    D.IsIntertwiningInvariantOn L hL S T := by
  intro ν hν ν' hν' A hA
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  change ⟪w, A (D.twistConj L hL ν (T ν) v)⟫_ℂ = ⟪w, D.twistConj L hL ν' (T ν') (A v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← h ν hν, ← h ν' hν']
  refine integral_congr_ae (.of_forall fun q => congrArg (f _ * ·) ?_)
  rw [ContinuousLinearMap.adjoint_inner_left, hA]

/-! ## 4. Density -/

/-- **The operators `π(f)`**, `f` bi-`K`-invariant, are exactly the bi-`K`-invariant operators that
commute with the endomorphisms of `π`. -/
theorem exists_opOf_eq_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [(Measure.haar : Measure G).IsMulRightInvariant] {π : UnitaryRep G} {K : Subgroup G}
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    [FiniteDimensional ℂ ↥(fixedSpace π K)] {A : π.H →L[ℂ] π.H} :
    (∃ f ∈ testFunctions G, IsBiInvariant K f ∧ opOf π f = A) ↔
      (∀ k ∈ K, π.ρ k ∘L A = A ∧ A ∘L π.ρ k = A) ∧
      ∀ B : π.H →L[ℂ] π.H, (∀ g, B ∘L π.ρ g = π.ρ g ∘L B) → B ∘L A = A ∘L B := by
  refine ⟨?_, fun h => exists_opOf_eq_of_commute hKo hKc h.1 h.2⟩
  rintro ⟨f, hf, hbi, rfl⟩
  exact ⟨fun k hk => ⟨ContinuousLinearMap.ext fun v =>
    rho_opOf_of_leftInvariant π (fun k hk g => (hbi k hk g).1) hk v,
    opOf_comp_rho_of_rightInvariant hf (fun k hk g => (hbi k hk g).2) hk⟩,
    fun B hB => comp_opOf_of_intertwines hf B fun g v => congrArg (fun S => S v) (hB g)⟩

/-! ## 5. Instances -/

/-- `i_P^G(σ)` has central character `1` when `σ` is a trivial action. -/
theorem hasCentralChar_parInd_of_trivial (hL : d.IsLevi D.FW D.FV L.M)
    (hσ : ∀ q (v : D.σ.H), D.σ.ρ q v = v) :
    HasCentralChar (d.parInd D) d.AG
      fun a => (((CentralCharOn.one d).toHom a : Circle) : ℂ) := by
  intro a
  have hc := Subgroup.mem_center_iff.1 (d.AG_le_center a.2)
  let p : ↥D.P := ⟨a, hL.le (L.AG_le_M a.2)⟩
  have hδ : D.toIwasawaDecomp.delta p = 1 :=
    D.toIwasawaDecomp.delta_eq_one_of_central p fun y => Subtype.ext (hc y)
  have h1 : (((CentralCharOn.one d).toHom a : Circle) : ℂ) = 1 := by
    rw [CentralCharOn.one_toHom]; rfl
  change D.rho a = (((CentralCharOn.one d).toHom a : Circle) : ℂ) • (1 : D.Hil →L[ℂ] D.Hil)
  rw [h1, one_smul]
  refine D.rho_ext fun f => (D.rho_coe a f).trans (congrArg _ (Subtype.ext (funext fun x => ?_)))
  change D.toFun f (x * a) = D.toFun f x
  rw [hc x]
  refine (D.apply_mul_of_mem (D.toFun_mem f) p x).trans ?_
  rw [hδ, Real.sqrt_one, Complex.ofReal_one, one_smul]
  exact hσ _ _

/-- **At `toyD`, `P = G`, `σ = 1`, `χ = 1`**: for the section `T = 1` the theorem gives a function
`f ≠ 0`. -/
theorem toyD_wavePacketChi (m : Measure (toyD (F := F)).GmodAG) [m.IsHaarMeasure] :
    ∃ (L : (toyD (F := F)).ReducedLeviDatum)
      (hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M)
      (f : ↥(toyD (F := F)).G → ℂ),
      (∀ IW : (toyD (F := F)).IwasawaDatum,
        f ∈ (toyD (F := F)).HCSchwartzChi (CentralCharOn.one _) IW) ∧ f ≠ 0 ∧
      ∀ ν ∈ L.chiSlice,
        ∀ v ∈ smoothVectors ((toyD (F := F)).parInd ((toyTrivData (F := F)).unramTwist L hL ν)),
        ∀ w ∈ smoothVectors ((toyD (F := F)).parInd ((toyTrivData (F := F)).unramTwist L hL ν)),
        ∫ q : (toyD (F := F)).GmodAG, f (Quotient.out q) *
          ⟪w, ((toyD (F := F)).parInd ((toyTrivData (F := F)).unramTwist L hL ν)).ρ
            (Quotient.out q) v⟫_ℂ ∂m = ⟪w, v⟫_ℂ := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  have hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M := by
    have := L.isLevi; rwa [hW, hV] at this
  have hσ : ∀ q (v : (toyTrivData (F := F)).σ.H), (toyTrivData (F := F)).σ.ρ q v = v :=
    fun q v => trivialRep_ρ_apply _ q v
  have hid (ν : L.aMDual) : (toyTrivData (F := F)).twistConj L hL ν (ContinuousLinearMap.id ℂ _) =
      ContinuousLinearMap.id ℂ _ := by
    ext v; simp [ParIndData.twistConj_apply]
  have hbi := toyD_isBiInvariant_id L hM (toyTrivData (F := F)) rfl rfl hL hσ
  obtain ⟨f, h1, h2⟩ := ParIndData.exists_wavePacketChi (hL := hL) (toyD_isSquareIntegrable L)
    (CentralCharOn.one _) (hasCentralChar_parInd_of_trivial hL hσ) m
    (T := fun _ => ContinuousLinearMap.id ℂ _) (fun _ _ => contDiff_const)
    ⟨toyKerHM L hM, isOpen_toyKerHM L hM, fun ν _ => hbi ν⟩ (fun ν _ ν' _ A _ => by
      rw [hid ν, hid ν', ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp])
  have h3 : ∀ ν ∈ L.chiSlice, ∀ v ∈ smoothVectors _, ∀ w ∈ smoothVectors _, _ :=
    fun ν hν v hv w hw => (h2 ν hν v hv w hw).2.trans (by rw [hid ν])
  refine ⟨L, hL, f, h1, ?_, h3⟩
  rintro rfl
  -- a nonzero vector of `π_0`, fixed by `toyKerHM`
  let E := (toyTrivData (F := F)).unramTwist L hL 0
  let f1 : E.Pre := ⟨fun _ => (1 : ℂ), ⟨fun p g => by
    change (1 : ℂ) = ((Real.sqrt (E.toIwasawaDecomp.delta p) : ℝ) : ℂ) •
      ((L.charQuot hL 0 (QuotientGroup.mk p) : Circle) : ℂ) •
        (toyTrivData (F := F)).σ.ρ (QuotientGroup.mk p) (1 : ℂ)
    have h0 : ((L.charQuot hL 0 (QuotientGroup.mk p) : Circle) : ℂ) = 1 := by
      let p' : ↥((toyD (F := F)).whittB (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV) := p
      change ((L.charQuot hL 0 (QuotientGroup.mk p') : Circle) : ℂ) = 1
      rw [L.charQuot_mk, L.unitaryUnramChar_zero]; rfl
    rw [toyD_delta, Real.sqrt_one, Complex.ofReal_one, one_smul, h0, one_smul]
    exact (hσ _ _).symm, continuous_const⟩⟩
  have hv0 : (f1 : E.Hil) ≠ 0 := fun h => by
    have hn : ‖f1‖ = 0 := by
      rw [← UniformSpace.Completion.norm_coe]; exact (congrArg norm h).trans norm_zero
    exact one_ne_zero (α := ℂ)
      (congrFun (congrArg Subtype.val (E.eq_zero_of_norm_eq_zero hn)) 1)
  have hv : (f1 : E.Hil) ∈ smoothVectors ((toyD (F := F)).parInd E) := by
    refine (mem_smoothVectors_iff _).2 ⟨toyKerHM L hM, isOpen_toyKerHM L hM, fun k hk => ?_⟩
    have h4 := (hbi 0 k hk).1
    rw [hid 0, ContinuousLinearMap.comp_id] at h4
    exact congrArg (fun S => S (f1 : E.Hil)) h4
  have h5 := h3 0 (zero_mem _) _ hv _ hv
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h5
  exact hv0 (inner_self_eq_zero.1 h5.symm)

/-- The conclusion of `exists_wavePacketChi` with `χ = 1` for all the sections `T_ν = π_ν(f₀)`. -/
def HasTestSectionWavePackets {d : GGPData F} (L : d.ReducedLeviDatum) (D : d.ParIndData)
    (hL : d.IsLevi D.FW D.FV L.M) : Prop :=
  ∀ (m : Measure d.GmodAG) [m.IsHaarMeasure], ∀ f₀ ∈ testFunctions ↥d.G,
    ∃ f : ↥d.G → ℂ, (∀ IW : d.IwasawaDatum, f ∈ d.HCSchwartzChi (CentralCharOn.one d) IW) ∧
      ∀ ν ∈ L.chiSlice, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
        ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
        ∫ q : d.GmodAG, f (Quotient.out q) *
          ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
            ⟪w, opOf (d.parInd (D.unramTwist L hL ν)) f₀ v⟫_ℂ

/-- All the hypotheses of `exists_wavePacketChi` hold for `σ` a trivial action, square-integrable
modulo the centre of `M`, `χ = 1` and `T_ν = π_ν(f₀)`. -/
theorem hasTestSectionWavePackets_of_trivial (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hσ : ∀ q (v : D.σ.H), D.σ.ρ q v = v) : HasTestSectionWavePackets L D hL := by
  intro m _ f₀ hf₀
  obtain ⟨h1, h2, h3⟩ := hypotheses_testSection (L := L) (D := D) (hL := hL) hf₀
  obtain ⟨f, h4, h5⟩ := ParIndData.exists_wavePacketChi (hL := hL) hsq
    (CentralCharOn.one _) (hasCentralChar_parInd_of_trivial hL hσ) m h1 h2 h3
  exact ⟨f, h4, fun ν hν v hv w hw => (h5 ν hν v hv w hw).2.trans
    (by rw [D.twistConj_testSection])⟩

/-- **At a proper parabolic subgroup**: `gl2Data`, `M` the split torus, `σ = 1`, `χ = 1`. -/
theorem gl2_wavePacketChi : HasTestSectionWavePackets (gl2Levi (F := F))
    (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one) (gl2Levi (F := F)).isLevi :=
  hasTestSectionWavePackets_of_trivial gl2_hypotheses.1 fun _ v => one_smul ℂ v

/-- **`𝓛_π(π(f)) ≠ 0` at `toyD`, `π = 1`**: the hypotheses of `exists_sum_Lpi_opOf_ne_zero` hold. -/
theorem toyD_exists_sum_Lpi_ne_zero (ψ : NontrivialAddChar F)
    (IW : (toyD (F := F)).IwasawaDatum) :
    ∃ f ∈ testFunctions ↥(toyD (F := F)).G, ∃ K' : Subgroup ↥(toyD (F := F)).G,
      IsOpen (K' : Set ↥(toyD (F := F)).G) ∧ IsCompact (K' : Set ↥(toyD (F := F)).G) ∧
      IsBiInvariant K' f ∧
      ∀ {ι : Type} [Fintype ι]
        (b : OrthonormalBasis ι ℂ ↥(fixedSpace (trivialRep ↥(toyD (F := F)).G) K')),
        ∑ i, (toyD (F := F)).Lpi (CentralCharOn.one _) ψ IW (trivialRep ↥(toyD (F := F)).G)
          (opOf (trivialRep ↥(toyD (F := F)).G) f (b i)) (b i) ≠ 0 := by
  have h1 : (1 : ℂ) ∈ localSmoothVectors F (trivialRep ↥(toyD (F := F)).G) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u _⟩
  refine exists_sum_Lpi_opOf_ne_zero ψ IW toyD_trivialRep_isTempCC.isTemperedChi
    (toyD_mult_trivialRep ψ).le h1 h1 ?_
  rw [toyD_Lpi_trivialRep ψ IW 1 1, map_one, mul_one]
  exact one_ne_zero

end GSpinGGP.WavePacketChiAudit
