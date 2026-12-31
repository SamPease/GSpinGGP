/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LinkedTwists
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
* **Instances** with `σ = 1` and `χ = 1`: `toyD`, `P = G`, where the function `f_T` given by the
  formula is not `0` for `T = 1` (`toyD_wavePacketChi`), and neither is `P_χ f_T̃ = C f_T`
  (`toyD_chiProj_wavePacket_eq`); and `gl2Data`, `M` the split torus, for all
  `T_ν = π_ν(f₀)` and for their restrictions to the twists linked to one `ν₀`, extended by `0`, with
  one function `μ` (`gl2_wavePacketChi`).
* **The invariance under intertwining operators cannot be dropped**
  (`isIntertwiningInvariantOn_of_coeff`).
* **`𝓛_π(π(f)) ≠ 0`** at `toyD`, `π = 1`, with the rank-one identity checked directly
  (`toyD_exists_sum_Lpi_ne_zero`).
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
  obtain ⟨K', hK', hKc, hbi⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf₀
  refine ⟨fun ν _ => (D.contDiff_testSection L hL hf₀).comp
      (contDiff_const.add L.aMGDual.subtypeL.contDiff), ⟨K', hK', fun ν _ =>
      D.isBiInvariantSection_testSection L hL hf₀ hKc hbi ν⟩, fun ν _ ν' _ =>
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
  exact smul_ne_zero (integral_indicator_one_ne_zero hKo hKc ⟨1, K.one_mem⟩) hv0 h2.symm

/-! ## 3. Necessity of the invariance -/

/-- **The invariance is necessary**: if `T_ν`, `ν ∈ S`, have the coefficients
`∫_{A_G\G} f(g) ⟨w, π_ν(g) v⟩ dg` of one function `f`, for smooth `v` and `w`, then `T` is invariant
under the intertwining operators between the `π_ν`, `ν ∈ S`. -/
theorem isIntertwiningInvariantOn_of_coeff {S : Set L.aMDual} {m : Measure d.GmodAG}
    {f : ↥d.G → ℂ} {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (h : ∀ ν ∈ S, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∫ q : d.GmodAG, f (Quotient.out q) *
        ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
          ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ) :
    D.IsIntertwiningInvariantOn L hL S T := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hdense (π : UnitaryRep ↥d.G) : Dense (smoothVectors π : Set π.H) :=
    dense_smoothVectors_of_compactOpen (fun _ hU => exists_compactOpenSubgroup_subset _ hU) π
  intro ν hν ν' hν' A hA
  -- `A` and its adjoint preserve smooth vectors
  have hA' (g : ↥d.G) (w) : ContinuousLinearMap.adjoint A
      ((d.parInd (D.unramTwist L hL ν')).ρ g w) =
        (d.parInd (D.unramTwist L hL ν)).ρ g (ContinuousLinearMap.adjoint A w) := by
    refine ext_inner_right ℂ fun x => ?_
    have h1 := (d.parInd (D.unramTwist L hL ν')).isUnitary.inner_map_left g w (A x)
    have h2 := (d.parInd (D.unramTwist L hL ν)).isUnitary.inner_map_left g
      (ContinuousLinearMap.adjoint A w) x
    rw [ContinuousLinearMap.adjoint_inner_left]
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun y => ⟪w, y⟫_ℂ) (hA g⁻¹ x).symm
  have hsm {π π' : UnitaryRep ↥d.G} {B : π.H →L[ℂ] π'.H} (hB : ∀ g v, B (π.ρ g v) = π'.ρ g (B v))
      {v : π.H} (hv : v ∈ smoothVectors π) : B v ∈ smoothVectors π' := by
    obtain ⟨U, hU, hvU⟩ := (mem_smoothVectors_iff π).1 hv
    exact (mem_smoothVectors_iff π').2 ⟨U, hU, fun u hu => by rw [← hB, hvU u hu]⟩
  refine DFunLike.coe_injective ((ContinuousLinearMap.continuous _).ext_on (hdense _)
    (ContinuousLinearMap.continuous _) fun v hv => ?_)
  refine (hdense _).eq_of_inner_right ℂ fun w hw => ?_
  change ⟪w, A (D.twistConj L hL ν (T ν) v)⟫_ℂ = ⟪w, D.twistConj L hL ν' (T ν') (A v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← h ν hν v hv _ (hsm hA' hw),
    ← h ν' hν' _ (hsm hA hv) w hw]
  refine integral_congr_ae (.of_forall fun q => congrArg (f _ * ·) ?_)
  rw [ContinuousLinearMap.adjoint_inner_left, hA]

/-! ## 4. Instances -/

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

/-- The conclusion of `exists_wavePacketChi` with `χ = 1`, for a function `μ` and the sections `T`
in a set `𝒯`: the function `wavePacketChi μ T` is in `𝒞(A_G(F)\G(F))` and acts on `π_ν` by `T_ν`. -/
def HasWavePacketsChi {d : GGPData F} (L : d.ReducedLeviDatum) (D : d.ParIndData)
    (hL : d.IsLevi D.FW D.FV L.M) (m : Measure d.GmodAG) (μ : L.aMDual → ℝ)
    (𝒯 : Set (L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)) : Prop :=
  ∀ T ∈ 𝒯, (∀ IW : d.IwasawaDatum,
      D.wavePacketChi L hL μ T ∈ d.HCSchwartzChi (CentralCharOn.one d) IW) ∧
    ∀ ν ∈ L.chiSlice, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∫ q : d.GmodAG, D.wavePacketChi L hL μ T (Quotient.out q) *
        ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ (Quotient.out q) v⟫_ℂ ∂m =
          ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ

/-- The section `T = 1` at `toyD`, `P = G`, `σ = 1`: the data and hypotheses shared by the next two
theorems, and a nonzero smooth vector of `π_0`. -/
private theorem toyD_idSection : ∃ (L : (toyD (F := F)).ReducedLeviDatum)
    (hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M),
    L.IsSquareIntegrable ((toyTrivData (F := F)).leviRep hL) ∧
    HasCentralChar ((toyD (F := F)).parInd (toyTrivData (F := F))) (toyD (F := F)).AG
      (fun a => (((CentralCharOn.one (toyD (F := F))).toHom a : Circle) : ℂ)) ∧
    (∀ ν, (toyTrivData (F := F)).twistConj L hL ν (ContinuousLinearMap.id ℂ _) =
      ContinuousLinearMap.id ℂ _) ∧
    (∃ K' : Subgroup ↥(toyD (F := F)).G, IsOpen (K' : Set ↥(toyD (F := F)).G) ∧
      (toyTrivData (F := F)).IsBiInvariantSection L hL K' fun _ => ContinuousLinearMap.id ℂ _) ∧
    ∃ v ∈ smoothVectors ((toyD (F := F)).parInd ((toyTrivData (F := F)).unramTwist L hL 0)),
      v ≠ 0 := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  have hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M := by
    have := L.isLevi; rwa [hW, hV] at this
  have hσ : ∀ q (v : (toyTrivData (F := F)).σ.H), (toyTrivData (F := F)).σ.ρ q v = v :=
    fun q v => trivialRep_ρ_apply _ q v
  exact ⟨L, hL, toyD_isSquareIntegrable L, hasCentralChar_parInd_of_trivial hL hσ,
    fun ν => by ext v; simp [ParIndData.twistConj_apply],
    ⟨toyKerHM L hM, isOpen_toyKerHM L hM,
      toyD_isBiInvariant_id L hM (toyTrivData (F := F)) rfl rfl hL hσ⟩,
    toyD_exists_ne_zero_smoothVector L hM (toyTrivData (F := F)) rfl rfl hL hσ (1 : ℂ)
      (one_ne_zero (α := ℂ))⟩

/-- **At `toyD`, `P = G`, `σ = 1`, `χ = 1`**: the hypotheses hold for the section `T = 1`, and the
function `f_T(g) = ∫_{chiTorus} μ(ν) Trace(π_ν(g⁻¹)) dν` given by the theorem is not `0`.  In
particular `μ ≠ 0`. -/
theorem toyD_wavePacketChi (m : Measure (toyD (F := F)).GmodAG) [m.IsHaarMeasure] :
    ∃ (L : (toyD (F := F)).ReducedLeviDatum)
      (hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M)
      (μ : L.aMDual → ℝ),
      HasWavePacketsChi L toyTrivData hL m μ {fun _ => ContinuousLinearMap.id ℂ _} ∧
      (toyTrivData (F := F)).wavePacketChi L hL μ (fun _ => ContinuousLinearMap.id ℂ _) ≠ 0 ∧
      μ ≠ 0 := by
  obtain ⟨L, hL, hsq, hχ, hid, ⟨K', hK', hbi⟩, v, hv, hv0⟩ := toyD_idSection (F := F)
  obtain ⟨μ, -, -, -, h⟩ :=
    ParIndData.exists_wavePacketChi (hL := hL) hsq (CentralCharOn.one _) hχ m
  obtain ⟨h1, h2⟩ := h (fun _ => ContinuousLinearMap.id ℂ _) (fun _ _ => contDiff_const)
    ⟨K', hK', fun ν _ => hbi ν⟩ (fun ν _ ν' _ A _ => by
      rw [hid ν, hid ν', ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp])
  simp only [localSmoothVectors_of_isUltrametricDist] at h2
  have hf : (toyTrivData (F := F)).wavePacketChi L hL μ
      (fun _ => ContinuousLinearMap.id ℂ _) ≠ 0 := by
    intro h0
    have h5 := (h2 0 (zero_mem _) v hv v hv).2
    simp only [h0, Pi.zero_apply, zero_mul, integral_zero] at h5
    rw [hid 0] at h5
    exact hv0 (inner_self_eq_zero.1 h5.symm)
  refine ⟨L, hL, μ, ?_, hf, ?_⟩
  · rintro T rfl
    exact ⟨h1, fun ν hν v hv w hw => (h2 ν hν v hv w hw).2⟩
  · rintro rfl
    refine hf (funext fun g => ?_)
    let _ : MeasurableSpace L.iaMF := borel L.iaMF
    have _ : BorelSpace L.iaMF := ⟨rfl⟩
    simp [ParIndData.wavePacketChi]

/-- **`P_χ f_T̃ = C f_T` at `toyD`, `P = G`, `σ = 1`, `χ = 1`, `T̃ = 1`**, for the `μ` of
`exists_wavePacket`: the hypotheses of `exists_chiProj_wavePacket_eq` hold, and neither side
is `0`. -/
theorem toyD_chiProj_wavePacket_eq :
    ∃ (L : (toyD (F := F)).ReducedLeviDatum)
      (hL : (toyD (F := F)).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M)
      (μ : L.aMDual → ℝ) (C : ℝ), 0 < C ∧
      (∀ g, chiProj _ (CentralCharOn.one _)
          ((toyTrivData (F := F)).wavePacket L hL μ fun _ => ContinuousLinearMap.id ℂ _) g =
        C * (toyTrivData (F := F)).wavePacketChi L hL μ (fun _ => ContinuousLinearMap.id ℂ _) g) ∧
      chiProj _ (CentralCharOn.one _)
        ((toyTrivData (F := F)).wavePacket L hL μ fun _ => ContinuousLinearMap.id ℂ _) ≠ 0 ∧
      (toyTrivData (F := F)).wavePacketChi L hL μ (fun _ => ContinuousLinearMap.id ℂ _) ≠ 0 := by
  obtain ⟨L, hL, hsq, hχ, hid, hK, v, hv, hv0⟩ := toyD_idSection (F := F)
  have hinv : (toyTrivData (F := F)).IsIntertwiningInvariant L hL
      fun _ => ContinuousLinearMap.id ℂ _ := fun ν ν' A _ => by
    rw [hid ν, hid ν', ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  obtain ⟨μ, hμ, -, hμL, h⟩ := ParIndData.exists_wavePacket _ L hL hsq
  obtain ⟨h1, h2⟩ := h (fun _ => ContinuousLinearMap.id ℂ _) contDiff_const hK hinv
  obtain ⟨C, hC, hCP⟩ := ParIndData.exists_chiProj_wavePacket_eq (L := L) (hL := hL)
    (ParIndData.isAdmissible_parInd_of_isSquareIntegrable hsq) (CentralCharOn.one _) hχ
  obtain ⟨IW⟩ := exists_iwasawaDatum (d := toyD (F := F))
  have key := hCP μ hμ.continuous hμL _ _ continuous_const hK hinv (fun _ _ => rfl)
    (integrable_chiProj _ (CentralCharOn.one _) IW (h1 IW))
  have hne : chiProj _ (CentralCharOn.one _)
      ((toyTrivData (F := F)).wavePacket L hL μ fun _ => ContinuousLinearMap.id ℂ _) ≠ 0 := by
    intro h0
    obtain ⟨c, -, hP⟩ := exists_integral_chiProj_mul_eq (toyD (F := F)) (CentralCharOn.one _)
      Measure.haar
    obtain ⟨h3, h4⟩ := h2 0 v hv v hv
    have h5 := (hP _ (ParIndData.hasCentralChar_of_mem_chiSlice hχ (zero_mem _)) _ v v h3).2
    simp only [h0, Pi.zero_apply, zero_mul, integral_zero, mul_zero] at h5
    rw [h4, hid 0] at h5
    exact hv0 (inner_self_eq_zero.1 h5)
  refine ⟨L, hL, μ, C, hC, key, hne, fun h0 => hne (funext fun g => ?_)⟩
  rw [key, h0, Pi.zero_apply, mul_zero]

/-- All the hypotheses of `exists_wavePacketChi` hold for `σ` a trivial action, square-integrable
modulo the centre of `M`, `χ = 1` and `T_ν = π_ν(f₀)`, `f₀ ∈ C_c^∞(G(F))`; and for the sections
equal to `π_ν(f₀)` on the twists linked to a `ν₀` and `0` elsewhere.  One `μ` serves for all of
them. -/
theorem exists_hasWavePacketsChi_of_trivial (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hσ : ∀ q (v : D.σ.H), D.σ.ρ q v = v) (m : Measure d.GmodAG) [m.IsHaarMeasure] :
    ∃ μ, HasWavePacketsChi L D hL m μ
      ({T | ∃ f₀ ∈ testFunctions ↥d.G, T = D.testSection L hL f₀} ∪
        {T | ∃ f₀ ∈ testFunctions ↥d.G, ∃ ν₀,
          T = (D.linkedTwists L hL ν₀).indicator (D.testSection L hL f₀)}) := by
  obtain ⟨μ, -, -, -, h⟩ := ParIndData.exists_wavePacketChi (hL := hL) hsq
    (CentralCharOn.one _) (hasCentralChar_parInd_of_trivial hL hσ) m
  simp only [localSmoothVectors_of_isUltrametricDist] at h
  refine ⟨μ, ?_⟩
  rintro T (⟨f₀, hf₀, rfl⟩ | ⟨f₀, hf₀, ν₀, rfl⟩) <;>
    obtain ⟨h1, ⟨K', hK', h2⟩, h3⟩ := hypotheses_testSection (L := L) (D := D) (hL := hL) hf₀
  · obtain ⟨h4, h5⟩ := h _ h1 ⟨K', hK', h2⟩ h3
    exact ⟨h4, fun ν hν v hv w hw => (h5 ν hν v hv w hw).2⟩
  · obtain ⟨h1, h2, h3⟩ := ParIndData.indicator_linkedTwists ν₀ h1 h2 h3
    obtain ⟨h4, h5⟩ := h _ h1 ⟨K', hK', h2⟩ h3
    exact ⟨h4, fun ν hν v hv w hw => (h5 ν hν v hv w hw).2⟩

/-- The conclusion of `exists_hasWavePacketsChi_of_trivial` for a datum. -/
def HasTestSectionWavePackets {d : GGPData F} (L : d.ReducedLeviDatum) (D : d.ParIndData)
    (hL : d.IsLevi D.FW D.FV L.M) : Prop :=
  ∀ (m : Measure d.GmodAG) [m.IsHaarMeasure], ∃ μ, HasWavePacketsChi L D hL m μ
    ({T | ∃ f₀ ∈ testFunctions ↥d.G, T = D.testSection L hL f₀} ∪
      {T | ∃ f₀ ∈ testFunctions ↥d.G, ∃ ν₀,
        T = (D.linkedTwists L hL ν₀).indicator (D.testSection L hL f₀)})

theorem hasTestSectionWavePackets_of_trivial (hsq : L.IsSquareIntegrable (D.leviRep hL))
    (hσ : ∀ q (v : D.σ.H), D.σ.ρ q v = v) : HasTestSectionWavePackets L D hL :=
  fun m _ => exists_hasWavePacketsChi_of_trivial hsq hσ m

/-- **At a proper parabolic subgroup**: `gl2Data`, `M` the split torus, `σ = 1`, `χ = 1`. -/
theorem gl2_wavePacketChi : HasTestSectionWavePackets (gl2Levi (F := F))
    (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one) (gl2Levi (F := F)).isLevi :=
  hasTestSectionWavePackets_of_trivial gl2_hypotheses.1 fun _ v => one_smul ℂ v

/-- **`𝓛_π(π(f)) ≠ 0` at `toyD`, `π = 1`**: the hypotheses of `exists_sum_Lpi_opOf_ne_zero` hold.
The rank-one identity is read off from `𝓛_1(a, b) = a conj b`, without `m(π) ≤ 1`. -/
theorem toyD_exists_sum_Lpi_ne_zero (ψ : NontrivialAddChar F)
    (IW : (toyD (F := F)).IwasawaDatum) :
    ∃ f ∈ testFunctions ↥(toyD (F := F)).G, ∃ K' : Subgroup ↥(toyD (F := F)).G,
      IsOpen (K' : Set ↥(toyD (F := F)).G) ∧ IsCompact (K' : Set ↥(toyD (F := F)).G) ∧
      IsBiInvariant K' f ∧
      ∀ {ι : Type*} [Fintype ι]
        (b : OrthonormalBasis ι ℂ ↥(fixedSpace (trivialRep ↥(toyD (F := F)).G) K')),
        ∑ i, (toyD (F := F)).Lpi (CentralCharOn.one _) ψ IW (trivialRep ↥(toyD (F := F)).G)
          (opOf (trivialRep ↥(toyD (F := F)).G) f (b i)) (b i) ≠ 0 := by
  have h1 : (1 : ℂ) ∈ localSmoothVectors F (trivialRep ↥(toyD (F := F)).G) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact (mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun u _ => trivialRep_ρ_apply _ u _⟩
  refine exists_sum_Lpi_opOf_ne_zero ψ IW toyD_trivialRep_isTempCC.isTemperedChi
    (fun a _ b _ c _ e _ => ?_) h1 h1 ?_
  · have hL (x y : ℂ) := toyD_Lpi_trivialRep ψ IW x y
    have hr (x y z t : ℂ) : x * starRingEnd ℂ y * (z * starRingEnd ℂ t) =
        x * starRingEnd ℂ t * (z * starRingEnd ℂ y) := by ring
    exact (congrArg₂ (· * ·) (hL a b) (hL c e)).trans ((hr a b c e).trans
      (congrArg₂ (· * ·) (hL a e) (hL c b)).symm)
  · rw [toyD_Lpi_trivialRep ψ IW 1 1, map_one, mul_one]
    exact one_ne_zero

end GSpinGGP.WavePacketChiAudit
