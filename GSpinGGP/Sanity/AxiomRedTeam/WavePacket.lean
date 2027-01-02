/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.WavePacket
import GSpinGGP.Sanity.AxiomRedTeam.SquareIntegrableInduction
import GSpinGGP.Sanity.GL2SpecialK

/-!
# Checks of `waldspurger2003_prop_VII_2_1` (wave packets on one orbit)

The statement is part 1 of the axiom `waldspurger2003_plancherel`; "the axiom" below is this part.

What was tried, and the outcome:

* **The invariance under intertwining operators cannot be dropped.**  Whatever `f` is, if its
  coefficients `∫ f(g) ⟨w, π_ν(g) v⟩ dg` are those of `T_ν` for all `ν`, then `T` is
  intertwining-invariant (`isIntertwiningInvariant_of_coeff`).  So for a `T` that is not invariant
  the conclusion is false whatever `μ` is, and the axiom without this hypothesis would be
  inconsistent.  Smooth sections that are not invariant exist, because they are not periodic
  (`not_isIntertwiningInvariant_nonperiodic`).
* **Periodicity.**  The integrand is read off at representatives of the classes in `i a*_{M,F}`.
  The hypotheses make `T` periodic (`IsIntertwiningInvariant.map_add`), and `i a*_{M,F}` is a
  compact Hausdorff group, so its Haar measure is finite and not a junk value.
* **Bi-invariance.**  `f_T` is bi-invariant under `K'` when `T` is
  (`ParIndData.isBiInvariant_wavePacket`, without the axiom), as the source's `𝒞(G)` requires.
* **The operators.**  The conclusion is about the integrals `∫ f(g) ⟨w, π(g) v⟩ dg` for smooth `v`,
  `w`.  With `OpIntegrable` and `opOf` it would be too strong: `OpIntegrable π f` for `π ≠ 0`
  amounts to `f ∈ L¹(G)` (`integrable_of_opIntegrable`), which fails for general Schwartz functions.
* **Degenerate instances.**  For `T = 0`, `f_T = 0` (`wavePacket_zero`), and the clauses on the
  operators hold without the axiom, for every `μ` (`conclusion_zero`); the Schwartz clause is not
  part of `conclusion_zero`.
* **Hidden existence.**  The only object produced is `μ`.  At `toyD`, `P = G`, `σ = 1`, the section
  `T = 1` is admissible (`toyD_isBiInvariant_id`), and excludes `μ = 0` (`toyD_density_ne_zero`):
  for the axiom (`toyD_wavePacket`), and for the theorem on an arbitrary compact `K`, there with
  `K = ⊥` (`toyD_wavePacket_bot`).
* **A proper parabolic subgroup.**  At `gl2Data`, with `M` the split torus, `K = gl2K` and `σ = 1`,
  the hypotheses hold (`gl2_wavePacket`), although `σ` is not `G`-regular (`gl2_hypotheses`).
* **Automation.**  `simp_all` on `False`, with the instances at `toyD` and `gl2Data` and five
  related axioms in context, finds nothing (`wavePacket_probe`).

Not covered: a verification of the conclusion for a nonzero `T` without the axiom (at `toyD` it is
Fourier inversion on `F^× × F^×` modulo a compact subgroup, not formalized).
-/

open MeasureTheory Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.GGPData
open scoped InnerProductSpace ContDiff

noncomputable section

namespace GSpinGGP.AxiomRedTeam

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {L : d.ReducedLeviDatum} {D : d.ParIndData} {hL : d.IsLevi D.FW D.FV L.M}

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

/-- A non-periodic section `T(ν) = (ν c : ℂ) • id` is not intertwining-invariant, on
every datum with `i_P^G(σ) ≠ 0`; so the axiom says nothing about it. -/
theorem not_isIntertwiningInvariant_nonperiodic (d : GGPData F)
    (L : d.ReducedLeviDatum) (D : d.ParIndData) (hL : d.IsLevi D.FW D.FV L.M)
    [Nontrivial (d.parInd D).H] :
    ∃ T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H,
      ContDiff ℝ ∞ T ∧ ¬ D.IsIntertwiningInvariant L hL T := by
  have hne : L.dualLattice ≠ ⊥ := L.dualLattice_ne_bot
  obtain ⟨γ, hγ, hγ0⟩ : ∃ γ ∈ L.dualLattice, γ ≠ 0 := by
    by_contra! h
    exact hne (eq_bot_iff.2 fun x hx => h x hx)
  obtain ⟨c, hc⟩ : ∃ c : L.Coord, γ c ≠ 0 := by
    by_contra! h
    exact hγ0 (funext h)
  let T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H :=
    fun ν => ((ν c : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _
  refine ⟨T, ?_, fun hinv => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : L.Coord => ℝ) c)).smul
      contDiff_const
  · have h := hinv.map_add hγ 0
    obtain ⟨v, hv⟩ := exists_ne (0 : (d.parInd D).H)
    have h1 := congrArg (fun S => S v) h
    have h2 : ((γ c : ℝ) : ℂ) • v = 0 := by
      simpa [T] using h1
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hc (Complex.ofReal_eq_zero.1 h3)
    · exact hv h3

/-- The last clause of the axiom, on the integrals: `μ` is a density for which `π_ν(f_T) = T_ν` for
all admissible `T`. -/
def HasWavePacketCoeffs {d : GGPData F} (L : d.ReducedLeviDatum) (D : d.ParIndData)
    (hL : d.IsLevi D.FW D.FV L.M) (μ : L.aMDual → ℝ) : Prop :=
  ∀ T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H, ContDiff ℝ ∞ T →
    (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T) →
    D.IsIntertwiningInvariant L hL T →
    ∀ ν, ∀ v ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∀ w ∈ smoothVectors (d.parInd (D.unramTwist L hL ν)),
      ∫ g, D.wavePacket L hL μ T g * ⟪w, (d.parInd (D.unramTwist L hL ν)).ρ g v⟫_ℂ
        ∂(Measure.haar : Measure ↥d.G) = ⟪w, D.twistConj L hL ν (T ν) v⟫_ℂ

section Toy

local notation "𝕋" => (toyD (F := F))

/-- `ker(L.HM)` as a subgroup of `↥L.M` is open because `L.HM` is continuous and takes values in
`(ℤ ℓ)^Coord`. -/
theorem isOpen_ker_HM (d : GGPData F) (L : d.ReducedLeviDatum) :
    IsOpen ({m : ↥L.M | L.HM m = 0} : Set ↥L.M) := by
  obtain ⟨ℓ, hℓ, hZ⟩ := L.exists_HM_mem_zmultiples
  have heq : {m : ↥L.M | L.HM m = 0} = L.HM ⁻¹' Metric.ball (0 : L.aM) ℓ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h; rw [h, norm_zero]; exact hℓ
    · intro hlt
      funext c
      have hc : ‖L.HM m c‖ < ℓ := lt_of_le_of_lt (norm_le_pi_norm (L.HM m) c) hlt
      obtain ⟨n, hn⟩ := hZ m c
      have hnc : L.HM m c = n • ℓ := hn.symm
      rw [hnc, zsmul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hℓ] at hc
      have hna : |(n : ℝ)| < 1 := by nlinarith
      have hn0 : n = 0 := by
        have h1 : (n : ℝ) < 1 := (abs_lt.1 hna).2
        have h2 : (-1 : ℝ) < (n : ℝ) := (abs_lt.1 hna).1
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [hnc, hn0, zero_zsmul]; rfl
  rw [heq]
  exact Metric.isOpen_ball.preimage L.continuous_HM

/-- On `toyD` (`M = G`), the kernel of `H_M` is an open subgroup of `G(F)`. -/
def toyKerHM (L : (𝕋).ReducedLeviDatum) (hM : L.M = ⊤) : Subgroup ↥(𝕋).G where
  carrier := {g : ↥(𝕋).G | L.HM ⟨g, hM ▸ trivial⟩ = 0}
  one_mem' := L.HM_one
  mul_mem' := fun {a b} ha hb => by
    change L.HM (⟨a, hM ▸ trivial⟩ * ⟨b, hM ▸ trivial⟩) = 0
    rw [L.HM_mul, ha, hb, add_zero]
  inv_mem' := fun {a} ha => by
    change L.HM (⟨a, hM ▸ trivial⟩⁻¹) = 0
    rw [L.HM_inv, ha, neg_zero]

theorem isOpen_toyKerHM (L : (𝕋).ReducedLeviDatum) (hM : L.M = ⊤) :
    IsOpen ((toyKerHM L hM : Subgroup ↥(𝕋).G) : Set ↥(𝕋).G) := by
  let e : ↥(𝕋).G ≃ₜ ↥L.M :=
    { toFun := fun g => ⟨g, hM ▸ trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtypeVal }
  exact (isOpen_ker_HM (𝕋) L).preimage e.continuous

/-- On `toyD`, `T = fun _ => id` is bi-invariant under `toyKerHM L hM` (for any compact `D.K`,
open or not). -/
theorem toyD_isBiInvariant_id (L : (𝕋).ReducedLeviDatum) (hM : L.M = ⊤)
    (D : (𝕋).ParIndData) (hW : D.FW = emptyFlag _) (hV : D.FV = emptyFlag _)
    (hL : (𝕋).IsLevi D.FW D.FV L.M)
    (hσ : ∀ q (v : D.σ.H), D.σ.ρ q v = v) :
    D.IsBiInvariantSection L hL (toyKerHM L hM) (fun _ => ContinuousLinearMap.id ℂ _) := by
  intro ν k hk
  have hρk : ((𝕋).parInd (D.unramTwist L hL ν)).ρ k = ContinuousLinearMap.id ℂ _ := by
    have hpre : ∀ f : (D.unramTwist L hL ν).Pre,
        (D.unramTwist L hL ν).rightTransLin k f = f := by
      intro f
      refine Subtype.ext (funext fun g => ?_)
      have hkP : k ∈ D.P := by
        change k ∈ (𝕋).whittB D.FW D.FV
        rw [hW, hV, whittB_emptyFlag]; trivial
      change (D.unramTwist L hL ν).toFun f (g * k) = (D.unramTwist L hL ν).toFun f g
      rw [toyD_G_comm g k]
      have heq := (D.unramTwist L hL ν).apply_mul_of_mem ((D.unramTwist L hL ν).toFun_mem f)
        ⟨k, hkP⟩ g
      rw [heq]
      have hδ : (D.unramTwist L hL ν).toIwasawaDecomp.delta ⟨k, hkP⟩ = 1 :=
        toyD_delta (D.unramTwist L hL ν) ⟨k, hkP⟩
      have hproj : hL.proj ⟨k, hkP⟩ = ⟨k, hM ▸ trivial⟩ := by
        have h1 := hL.proj_mul ⟨k, hM ▸ trivial⟩ ((𝕋).whittU D.FW D.FV).one_mem
        simpa using h1
      have hchar : L.charQuot hL ν (QuotientGroup.mk ⟨k, hkP⟩) = 1 := by
        rw [L.charQuot_mk, hproj, L.unitaryUnramChar_apply]
        have hk0 : L.HM ⟨k, hM ▸ trivial⟩ = 0 := hk
        rw [hk0, L.dualPair_zero_right, Circle.exp_zero]
      have hcharC : ((L.charQuot hL ν (QuotientGroup.mk ⟨k, hkP⟩) : Circle) : ℂ) = 1 := by
        rw [hchar, Circle.coe_one]
      change ((Real.sqrt ((D.unramTwist L hL ν).toIwasawaDecomp.delta ⟨k, hkP⟩) : ℝ) : ℂ) •
        ((L.charQuot hL ν (QuotientGroup.mk ⟨k, hkP⟩) : Circle) : ℂ) •
          D.σ.ρ (QuotientGroup.mk ⟨k, hkP⟩) ((D.unramTwist L hL ν).toFun f g) =
        (D.unramTwist L hL ν).toFun f g
      rw [hδ, hcharC, Real.sqrt_one, Complex.ofReal_one, one_smul, one_smul]
      exact hσ _ _
    ext v
    change (D.unramTwist L hL ν).rho k v = v
    induction v using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq ((D.unramTwist L hL ν).rho k).continuous continuous_id
    | ih f =>
      rw [(D.unramTwist L hL ν).rho_coe, hpre f]
  have hid : D.twistConj L hL ν (ContinuousLinearMap.id ℂ _) = ContinuousLinearMap.id ℂ _ := by
    ext v
    simp [ParIndData.twistConj_apply]
  rw [hρk, hid]
  exact ⟨ContinuousLinearMap.comp_id _, ContinuousLinearMap.id_comp _⟩

/-- On `toyD`, `P = G`, `σ` trivial, `π_0` has a nonzero smooth vector: the constant function
`e0`. -/
theorem toyD_exists_ne_zero_smoothVector (L : (𝕋).ReducedLeviDatum) (hM : L.M = ⊤)
    (D : (𝕋).ParIndData) (hW : D.FW = emptyFlag _) (hV : D.FV = emptyFlag _)
    (hL : (𝕋).IsLevi D.FW D.FV L.M)
    (hσ : ∀ q (v : D.σ.H), D.σ.ρ q v = v) (e0 : D.σ.H) (he0 : e0 ≠ 0) :
    ∃ v ∈ smoothVectors ((𝕋).parInd (D.unramTwist L hL 0)), v ≠ 0 := by
  let f1 : (D.unramTwist L hL 0).Pre :=
    ⟨fun _ => e0, ⟨fun p g => by
      let p' : ↥((𝕋).whittB D.FW D.FV) := p
      have hchar0 : ((L.charQuot hL 0 (QuotientGroup.mk p') : Circle) : ℂ) = 1 := by
        rw [L.charQuot_mk, L.unitaryUnramChar_zero]
        rfl
      have hδ : (D.unramTwist L hL 0).toIwasawaDecomp.delta p = 1 :=
        toyD_delta (D.unramTwist L hL 0) p
      change e0 = ((Real.sqrt ((D.unramTwist L hL 0).toIwasawaDecomp.delta p) : ℝ) : ℂ) •
        (((L.charQuot hL 0 (QuotientGroup.mk p') : Circle) : ℂ) •
          D.σ.ρ (QuotientGroup.mk p') e0)
      rw [hδ, Real.sqrt_one, Complex.ofReal_one, one_smul, hchar0, one_smul, hσ],
      continuous_const⟩⟩
  let v : ((𝕋).parInd (D.unramTwist L hL 0)).H := (f1 : (D.unramTwist L hL 0).Hil)
  refine ⟨v, ?_, fun hv0 => ?_⟩
  · rw [mem_smoothVectors_iff]
    refine ⟨toyKerHM L hM, isOpen_toyKerHM L hM, fun k hk => ?_⟩
    have hbi := (toyD_isBiInvariant_id L hM D hW hV hL hσ 0 k hk).1
    have hid : D.twistConj L hL 0 (ContinuousLinearMap.id ℂ _) = ContinuousLinearMap.id ℂ _ := by
      ext w; simp [ParIndData.twistConj_apply]
    rw [hid, ContinuousLinearMap.comp_id] at hbi
    exact congrArg (fun S => S v) hbi
  · have hnorm : ‖f1‖ = 0 := by
      rw [← UniformSpace.Completion.norm_coe]
      exact (congrArg norm hv0).trans norm_zero
    have hf0 : f1 = 0 := (D.unramTwist L hL 0).eq_zero_of_norm_eq_zero hnorm
    exact he0 (congrFun (congrArg Subtype.val hf0) 1)

/-- **(V) `μ = 0` is excluded at `toyD`, `P = G`, `σ` trivial, for every compact `D.K`**, by the
nonzero section `T = 1`: `f_T = 0` would give `0 = ‖v‖²` for a nonzero smooth vector `v`. -/
theorem toyD_density_ne_zero (L : (𝕋).ReducedLeviDatum) (hM : L.M = ⊤)
    (D : (𝕋).ParIndData) (hW : D.FW = emptyFlag _) (hV : D.FV = emptyFlag _)
    (hL : (𝕋).IsLevi D.FW D.FV L.M)
    (hσ : ∀ q (v : D.σ.H), D.σ.ρ q v = v) (e0 : D.σ.H) (he0 : e0 ≠ 0)
    (μ : L.aMDual → ℝ)
    (hμ : HasWavePacketCoeffs L D hL μ) :
    μ ≠ 0 := by
  intro hμ0
  set T : L.aMDual → ((𝕋).parInd D).H →L[ℂ] ((𝕋).parInd D).H := fun _ => ContinuousLinearMap.id ℂ _
  have hT_bi : ∃ K' : Subgroup ↥(𝕋).G,
      IsOpen (K' : Set ↥(𝕋).G) ∧ D.IsBiInvariantSection L hL K' T :=
    ⟨toyKerHM L hM, isOpen_toyKerHM L hM, toyD_isBiInvariant_id L hM D hW hV hL hσ⟩
  have hT_inv : D.IsIntertwiningInvariant L hL T := by
    intro ν ν' A _
    have hc (x : L.aMDual) : D.twistConj L hL x (T x) = ContinuousLinearMap.id ℂ _ := by
      ext v; simp [T, ParIndData.twistConj_apply]
    rw [hc ν, hc ν', ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  obtain ⟨v, hv_sm, hv_ne⟩ := toyD_exists_ne_zero_smoothVector L hM D hW hV hL hσ e0 he0
  have heq := hμ T contDiff_const hT_bi hT_inv 0 v hv_sm v hv_sm
  have hwp0 : D.wavePacket L hL μ T = 0 := by
    funext g
    rw [hμ0]
    let _ : MeasurableSpace L.iaMF := borel L.iaMF
    have _ : BorelSpace L.iaMF := ⟨rfl⟩
    simp [ParIndData.wavePacket]
  rw [hwp0] at heq
  simp only [Pi.zero_apply, zero_mul, integral_zero] at heq
  have hid : D.twistConj L hL 0 (T 0) v = v := by simp [T, ParIndData.twistConj_apply]
  rw [hid] at heq
  exact hv_ne (inner_self_eq_zero.1 heq.symm)

/-- The axiom at `toyD`, `P = G`, `σ = 1`, for a special `K`, gives a nonzero `μ`. -/
theorem toyD_wavePacket : ∃ (L : (𝕋).ReducedLeviDatum) (D : (𝕋).ParIndData)
    (hL : (𝕋).IsLevi D.FW D.FV L.M) (K₀ : (𝕋).GoodK L.toFlagLeviDatum) (μ : L.aMDual → ℝ),
    K₀.IsSpecial ∧ D.K = K₀.K ∧ HasWavePacketCoeffs L D hL μ ∧ μ ≠ 0 := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  have hL : (𝕋).IsLevi (toyTrivData (F := F)).FW (toyTrivData (F := F)).FV L.M := by
    have := L.isLevi; rwa [hW, hV] at this
  obtain ⟨K₀, hK₀⟩ := (𝕋).exists_specialK L
  let D := (toyTrivData (F := F)).changeK K₀.K K₀.isCompact (K₀.mul_eq _ ⟨_, _, rfl, hL⟩)
  obtain ⟨μ, -, -, -, h⟩ :=
    waldspurger2003_prop_VII_2_1 L D hL K₀ hK₀ rfl (toyD_isSquareIntegrable L)
  have hμ : HasWavePacketCoeffs L D hL μ := fun T h1 h2 h3 ν v hv w hw =>
    ((h T h1 h2 h3).2 ν v hv w hw).2
  exact ⟨L, D, hL, K₀, μ, hK₀, rfl, hμ, toyD_density_ne_zero L hM D rfl rfl hL
    (fun q v => trivialRep_ρ_apply _ q v) (show D.σ.H from (1 : ℂ)) (one_ne_zero (α := ℂ)) μ hμ⟩

/-- The theorem for an arbitrary compact `K` at `toyD`, with `K = ⊥`, which is not open; `μ ≠ 0`
there too. -/
theorem toyD_wavePacket_bot : ∃ (L : (𝕋).ReducedLeviDatum) (D : (𝕋).ParIndData)
    (hL : (𝕋).IsLevi D.FW D.FV L.M) (μ : L.aMDual → ℝ),
    ¬ IsOpen (D.K : Set ↥(𝕋).G) ∧ HasWavePacketCoeffs L D hL μ ∧ μ ≠ 0 := by
  obtain ⟨L, hW, hV, hM⟩ := exists_toyD_topLevi (F := F)
  let D := emptyFlagBotData (𝕋) (trivialRep ((𝕋).LeviQuot (emptyFlag _) (emptyFlag _)))
  have hL : (𝕋).IsLevi D.FW D.FV L.M := by
    have := L.isLevi; rwa [hW, hV] at this
  obtain ⟨μ, -, -, -, h⟩ := D.exists_wavePacket L hL (toyD_isSquareIntegrable L)
  have hμ : HasWavePacketCoeffs L D hL μ := fun T h1 h2 h3 ν v hv w hw =>
    ((h T h1 h2 h3).2 ν v hv w hw).2
  exact ⟨L, D, hL, μ, not_isOpen_bot_G _, hμ, toyD_density_ne_zero L hM D rfl rfl hL
    (fun q v => trivialRep_ρ_apply _ q v) (show D.σ.H from (1 : ℂ)) (one_ne_zero (α := ℂ)) μ hμ⟩

end Toy

/-- **The axiom on a proper parabolic subgroup**: at `gl2Data`, `M` the split torus `gl2Levi`,
`K = gl2K` (special, `gl2GoodK_isSpecial`) and `σ = 1`, all the hypotheses hold. -/
theorem gl2_wavePacket :
    ∃ μ : (gl2Levi (F := F)).aMDual → ℝ, HasWavePacketCoeffs (gl2Levi (F := F))
      (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one) (gl2Levi (F := F)).isLevi
        μ := by
  obtain ⟨μ, -, -, -, h⟩ := waldspurger2003_prop_VII_2_1 (gl2Levi (F := F))
    (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one) (gl2Levi (F := F)).isLevi
    gl2GoodK gl2GoodK_isSpecial rfl gl2_hypotheses.1
  exact ⟨μ, fun T h1 h2 h3 ν v hv w hw => ((h T h1 h2 h3).2 ν v hv w hw).2⟩

/-- Automation probe on `False`: the three axioms on square-integrable induction and wave packets,
at `toyD` and at `gl2Data`, together with those on admissibility and finite length. -/
theorem wavePacket_probe (F : Type) [NontriviallyNormedField F] [PAdicField F] : True := by
  obtain ⟨L, hL, hsq, hreg⟩ := toyD_hypotheses (F := F)
  obtain ⟨L₁, D₁, hL₁, hW₁, hV₁, hsq₁, f₁, hf₁⟩ :=
    waldspurger2003_prop_III_4_1_i (toyD (F := F)) _ _ _ (toyD_conclusion_III_4_1_i (F := F)).1
  have _h2 := waldspurger2003_prop_IV_2_2_i L _ hL hsq hreg
  have _h3 := toyD_wavePacket (F := F)
  have _h4 := waldspurger2003_prop_VII_2_1 (gl2Levi (F := F))
    (InducedCharacterCheck.gl2ParIndData (F := F) 1 continuous_one) (gl2Levi (F := F)).isLevi
    gl2GoodK gl2GoodK_isSpecial rfl gl2_hypotheses.1
  have _h5 := cartier_smoothVectors_dense_admissible (toyD (F := F)) _ (trivialRep_isIrreducible _)
  have _h6 := cartier_admissible_leviQuot (toyD (F := F)) (emptyFlag _) (emptyFlag _)
    (trivialRep _) (trivialRep_isIrreducible _)
  have _h7 := casselman_isFiniteLength_smoothInd (toyTrivData (F := F))
    toyD_hypotheses_check.1 toyD_hypotheses_check.2
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam
