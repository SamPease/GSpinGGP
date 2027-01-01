/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.LpiComparison
import GSpinGGP.Sanity.WeightAudit
import GSpinGGP.TraceFormula.MirabolicInduction

/-!
# Checks of the comparison for the mirabolic triple

The theorem is `GGPData.mirabolicComparison`.

* `toyD_comparison_hypotheses`: the hypotheses of `GGPData.MirabolicComparison.lpiNeZero_iff` hold
  together, and there both `𝓛_π ≠ 0` and `𝓛_{i(μ ⊠ π)} ≠ 0`, at `W̃ = 0`, `dim Ṽ = 1`, `μ = 1`,
  `π = 1`.  This is proved without `GGPData.mirabolicComparison`.  Here `V₁` is a hyperbolic plane,
  `Q̄` is the whole group and `H` is the group of scalars.
  The Iwasawa data in the statement exist (`GGPData.exists_iwasawaDatum`).
* `exists_mirabolicIntegral_matCoeff_ne_zero`: for every datum, `𝒫²` is not always zero on the
  coefficients of `π` if `𝓛_π ≠ 0`.  This uses the convergence
  `GGPData.integrable_mirabolicIntegral_matCoeff`.
* `not_isOuterTensor_zero`: the zero map is not an outer tensor product, unless a factor is zero.

The hypothesis that `H Q̄` is open cannot be dropped in the step from `𝓛_{i(σ)}` to `𝓛_σ`:
`GGPData.exists_hypW_Lpi_ne_zero_and_Lsigma_eq_zero` in `GSpinGGP/Sanity/CodimOneInduction.lean`.

Not covered: a datum with `r ≥ 1` at which all hypotheses are checked, and an infinite-dimensional
`π`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix Topology GSpinGGP.AxiomRedTeam

open scoped InnerProductSpace Pointwise

namespace GSpinGGP.Sanity

open GGPData

/-- The zero map is not an outer tensor product, unless a factor is zero. -/
theorem not_isOuterTensor_zero {A C L : Type} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] [Group L] [TopologicalSpace L] (j : A × C →* L) (μ : UnitaryRep A)
    (π : UnitaryRep C) (σ : UnitaryRep L) [Nontrivial μ.H] [Nontrivial π.H] :
    ¬ IsOuterTensor j μ π σ 0 := by
  intro h
  obtain ⟨w, hw⟩ := exists_ne (0 : μ.H)
  obtain ⟨v, hv⟩ := exists_ne (0 : π.H)
  have := h.norm_map w v
  simp [hw, hv] at this

/-- `1 ⊠ 1 = 1`, with `w ⊗ v = w v`. -/
private theorem isOuterTensor_trivialRep {A C L : Type} [Group A] [TopologicalSpace A] [Group C]
    [TopologicalSpace C] [Group L] [TopologicalSpace L] (j : A × C →* L) :
    IsOuterTensor j (trivialRep A) (trivialRep C) (trivialRep L) (LinearMap.mul ℂ ℂ) := by
  refine ⟨fun (w w' v v' : ℂ) => ?_, ?_, fun a c (w v : ℂ) => rfl⟩
  · change ⟪w * v, w' * v'⟫_ℂ = ⟪w, w'⟫_ℂ * ⟪v, v'⟫_ℂ
    simp only [RCLike.inner_apply, map_mul]
    ring
  · refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun (x : ℂ) => subset_closure ?_)
    exact Submodule.subset_span ⟨x, (1 : ℂ), (mul_one x).symm⟩

variable {F : Type} [NontriviallyNormedField F]

section Toy

variable [PAdicField F]

/-- If `r = 0` and `H = A_{G,H}`, then `𝓛_σ` is the scalar product up to a positive constant, and
`𝓛_{i(σ)} ≠ 0`. -/
private theorem lpiNeZero_parInd_of_H_le_AGH {d : GGPData F} (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) (hH : d.H ≤ d.AGH)
    {χ : CentralCharOn d} (hχ : D.AGActsBy χ) (hA : TrivialOnAGH D) {v : D.σ.H}
    (hv : v ∈ smoothVectors D.σ) (hv0 : v ≠ 0) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) := by
  obtain ⟨c, hc, h⟩ := exists_Lsigma_eq_of_HQ_le_AGH D (fun s hs => hH hs.1) hA
  refine (LpiNeZero_parInd_iff_Lsigma hr D hopen hσ hχ ψ IW).2 ⟨v, hv, v, hv, ?_⟩
  rw [h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (inner_self_ne_zero.2 hv0)

local notation "𝕋" => (toyD (F := F))

/-- `V₁` is a hyperbolic plane, and `GSpin(V₁)` stabilizes its isotropic line `Z'`. -/
private theorem toyD_whittB_eq_top :
    (𝕋).auxData.whittB (.bot _) (𝕋).isHypFrame_aux.stepFlag = ⊤ := by
  have hF := (𝕋).isHypFrame_aux
  have hdim : Module.finrank F (𝕋).auxData.V = 2 := by
    change Module.finrank F ((Fin (0 + (2 * 0 + 1)) → F) × (Fin (2 * 0 + 1) → F)) = 2
    simp
  refine eq_top_iff.2 fun g _ => ⟨?_, ?_⟩
  · change _ ∈ flagStab _
    rw [flagStab_eq_top_of_len_eq_zero _ rfl]
    trivial
  · refine (mem_flagStab_iff_of_len_le_one hF.stepFlag_len hF.stepFlag_top).2 fun i => ?_
    obtain ⟨t, ht, -⟩ := exists_smul_of_isometry_det_one hdim (hF.apply_e_eq_zero i)
      (hF.apply_f_eq_zero i) (hF.polar_ef_self i)
      (specP (𝕋).auxData.QV ((𝕋).auxData.snd g) : (𝕋).auxData.V →ₗ[F] (𝕋).auxData.V)
      (specP_isometry _) (det_specP _)
    rw [LinearEquiv.coe_toLinearMap] at ht
    exact ht ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `GSpin(Ṽ)` is the group of scalars, as `dim Ṽ = 1`.  So `H = A_{G,H}` for `(Ṽ, V₁)`. -/
private theorem toyD_auxData_H_le_AGH : (𝕋).auxData.H ≤ (𝕋).auxData.AGH := fun h hh => by
  obtain ⟨y, hy⟩ := (GSpin.mapEquiv (𝕋).nondeg_QV (𝕋).auxData.nondeg (𝕋).auxIso).surjective
    ((𝕋).auxData.fst h)
  obtain ⟨c, rfl⟩ : y ∈ (scalarGSpin (𝕋).QV).range := by
    rw [← ker_specP (𝕋).nondeg_QV, MonoidHom.mem_ker]
    have h1 := toyD_specP_snd ((𝕋).pair (1, y))
    rwa [snd_pair] at h1
  refine ⟨c, ?_⟩
  rw [(𝕋).auxData.eq_diag_fst_of_r_eq_zero rfl hh, ← hy]
  exact congrArg (𝕋).auxData.diag (map_scalarGSpin (𝕋).auxIso.toIsometry (𝕋).nondeg_QV c).symm

/-- The trivial representation of `GL₁(F)` is tempered. -/
private theorem isTempered_trivialRep_GL {n : ℕ} (hn : n = 1) [MeasurableSpace (GL (Fin n) F)]
    [BorelSpace (GL (Fin n) F)] : IsTempered (trivialRep (GL (Fin n) F)) := by
  subst hn
  exact ⟨trivialRep_isIrreducible _, weaklyContainedIn_leftRegular_of_comm
    (fun a b => Units.ext (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]))
    (integralGL F 1) (isCompact_integralGL F 1) (isOpen_integralGL F 1) _ fun _ _ => rfl⟩

/-- The stabilizer of `Z'`, with `K = 1` since it is the whole group, and `σ = 1`. -/
private def toyD_auxParIndData : (𝕋).auxData.ParIndData where
  FW := .bot _
  FV := (𝕋).isHypFrame_aux.stepFlag
  K := ⊥
  isCompact_K := isCompact_singleton
  mul_eq := fun g => ⟨g, toyD_whittB_eq_top (F := F) ▸ Subgroup.mem_top g, 1,
    Subgroup.one_mem _, (mul_one g).symm⟩
  σ := trivialRep _

local notation "𝔻" => (toyD_auxParIndData (F := F))

private theorem toyD_isOpen :
    IsOpen (((𝕋).auxData.H : Set ↥(𝕋).auxData.G) * ((𝔻).P : Set ↥(𝕋).auxData.G)) := by
  have hP : (𝔻).P = ⊤ := toyD_whittB_eq_top
  rw [hP, Subgroup.coe_top, Set.mul_univ_of_one_mem (Subgroup.one_mem _)]
  exact isOpen_univ

private theorem toyD_agActsBy : (𝔻).AGActsBy (.one (𝕋).auxData) := fun _ =>
  ContinuousLinearMap.ext fun v => (one_smul ℂ v).symm

/-- **The hypotheses of `GGPData.MirabolicComparison` hold together, and both sides are nonzero**,
at `W̃ = 0`, `dim Ṽ = 1`, `μ = 1`, `π = 1`.  Proved without `GGPData.mirabolicComparison`. -/
theorem toyD_comparison_hypotheses [mG : MeasurableSpace (GL (Fin ((𝕋).r + 1)) F)]
    [bG : BorelSpace (GL (Fin ((𝕋).r + 1)) F)] :
    ∃ (D : (𝕋).auxData.ParIndData) (μ : UnitaryRep (GL (Fin ((𝕋).r + 1)) F))
      (π : UnitaryRep ↥(𝕋).G)
      (j : GL (Fin ((𝕋).r + 1)) F × ↥(𝕋).G →* (𝕋).auxData.LeviQuot D.FW D.FV)
      (B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H),
      D.FW.top = ⊥ ∧ D.FV.len ≤ 1 ∧ D.FV.top = Submodule.span F (Set.range (𝕋).auxE) ∧
      IsOpen (((𝕋).auxData.H : Set ↥(𝕋).auxData.G) * (D.P : Set ↥(𝕋).auxData.G)) ∧
      WeaklyContainedIn D.σ (leftRegular ((𝕋).auxData.LeviQuot D.FW D.FV)) ∧
      D.AGActsBy (.one (𝕋).auxData) ∧ IsTempered μ ∧ (𝕋).IsTemperedChi (.one (𝕋)) π ∧
      IsMirabolicLeviMap j ∧ IsOuterTensor j μ π D.σ B ∧
      (∀ (ψ : NontrivialAddChar F) (IW : (𝕋).IwasawaDatum), (𝕋).LpiNeZero (.one (𝕋)) ψ IW π) ∧
      ∀ (ψ : NontrivialAddChar F) (IW : (𝕋).auxData.IwasawaDatum),
        (𝕋).auxData.LpiNeZero (.one (𝕋).auxData) ψ IW ((𝕋).auxData.parInd D) := by
  have hlen := (𝕋).isHypFrame_aux.stepFlag_len
  have hV := (𝕋).isHypFrame_aux.stepFlag_top
  obtain ⟨j, hj⟩ := exists_isMirabolicLeviMap (d := 𝕋) (FW := .bot _) rfl hlen hV
  have hμ : IsTempered (trivialRep (GL (Fin ((𝕋).r + 1)) F)) :=
    @isTempered_trivialRep_GL F _ _ ((𝕋).r + 1) rfl mG bG
  have hπ := (toyD_trivialRep_isTempCC (F := F)).isTemperedChi
  have hσ : WeaklyContainedIn (𝔻).σ (leftRegular ((𝕋).auxData.LeviQuot (𝔻).FW (𝔻).FV)) := by
    have := secondCountableTopology_GL F (Fin ((𝕋).r + 1))
    exact (weaklyContainedIn_comapCME_iff j _).1
      ((isOuterTensor_trivialRep _).weaklyContainedIn hμ.2 hπ.weaklyContainedIn)
  have hB := isOuterTensor_trivialRep j.toMulEquiv.toMonoidHom
  have hne := @lpiNeZero_parInd_of_H_le_AGH F _ _ (𝕋).auxData rfl 𝔻 toyD_isOpen hσ
    toyD_auxData_H_le_AGH _ toyD_agActsBy (fun _ _ _ => rfl) (1 : ℂ)
    ((mem_smoothVectors_iff _).2 ⟨⊤, isOpen_univ, fun _ _ => rfl⟩) (one_ne_zero (α := ℂ))
  exact ⟨𝔻, trivialRep _, trivialRep _, j.toMulEquiv.toMonoidHom, _, rfl, hlen, hV, toyD_isOpen,
    hσ, toyD_agActsBy, hμ, hπ, hj, hB, toyD_lpiNeZero, hne⟩

end Toy

/-- **`𝒫²` is not always zero on the coefficients of `π`, if `𝓛_π ≠ 0`**, for every datum. -/
theorem exists_mirabolicIntegral_matCoeff_ne_zero [iP : PAdicField F] {d : GGPData F}
    (D : d.auxData.ParIndData) (hW : D.FW.top = ⊥) (hlen : D.FV.len ≤ 1)
    (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hopen : IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (D.P : Set ↥d.auxData.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.auxData.LeviQuot D.FW D.FV)))
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π)
    {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot D.FW D.FV}
    (hj : IsMirabolicLeviMap j)
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H} (hB : IsOuterTensor j μ π D.σ B)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) (hne : d.LpiNeZero χ ψ IW π) :
    ∃ w ∈ smoothVectors μ, ∃ w' ∈ smoothVectors μ, ∃ v ∈ smoothVectors π, ∃ v' ∈ smoothVectors π,
      d.mirabolicIntegral μ w w' (d.matCoeff π v v') ≠ 0 := by
  have hs : localSmoothVectors F π = smoothVectors π := localSmoothVectors_of_isUltrametricDist _
  have h₁ := exists_mirabolicIntegral_ne_zero_iff hμ ψ IW (χ := χ) (π := π) hπ
  have h₂ := @integrable_mirabolicIntegral_matCoeff F _ iP d D μ π j B hW hlen hV hopen hσ hj hB
    fun _ => hπ.rho_eq_one
  rw [LpiNeZero, hs] at hne
  rw [hs] at h₁
  exact (h₁ fun w hw w' hw' v hv v' hv' => h₂ hw hw' hv hv').2 hne

end GSpinGGP.Sanity
