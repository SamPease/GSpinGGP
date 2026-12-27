/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.XiIntegral
import GSpinGGP.Sanity.RealEmbeddingAudit
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Sanity checks for the Schwartz spaces by case on the field

* Over a `p`-adic field, `𝒞(A_G(F)\G(F), χ⁻¹)` and `𝒞^w(A_G(F)\G(F), χ⁻¹)` are the sets of functions
  that are bi-invariant under a compact open subgroup, `χ⁻¹`-equivariant, and bounded by multiples
  of `Ξ σ⁻ⁿ` for all `n`, resp. of `Ξ σⁿ` for some `n`.
* Over `ℝ`, for `G = ℝˣ` with `Ξ = 1` and the log-norm `σ(x) = 1 + |log |x||`: there is a Schwartz
  function that is not zero; the constant `1` is weak Schwartz but not Schwartz; the indicator
  function of `{1}`, which is bounded with compact support, is not weak Schwartz (it is not smooth);
  `x ↦ e^{ix}`, which is smooth and bounded, is not weak Schwartz (a derivative grows too fast).
* Over `ℂ`, for `G = ℂˣ` regarded as a real Lie group: there is a Schwartz function that is not
  zero, and the constant `1` is weak Schwartz but not Schwartz.
* On the non-abelian group `GL₂(ℝ)` the left and right derivatives differ, and a smooth bounded
  function is excluded by a left derivative alone.
* Over `ℝ` there is a linear form on the weak Schwartz functions that is not continuous in the sense
  of `LocalIsWeakContinuous`.
* For every `F`, evaluation at a point is continuous on the space of weak Schwartz functions in the
  sense of `LocalIsWeakContinuous`.
-/

open Manifold
open scoped ContDiff Manifold

namespace GSpinGGP.Sanity.LocalSchwartzAudit

open GSpinGGP GSpinGGP.Sanity.RealEmbeddingAudit

/-! ### The `p`-adic definitions -/

section PAdic

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F) (χ : CentralCharOn d)
  (IW : d.IwasawaDatum)

example : d.HCSchwartzChi χ IW =
    {f | (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ IsCompact (K' : Set ↥d.G) ∧
        ∀ k ∈ K', ∀ k' ∈ K', ∀ g : ↥d.G, f (k * g * k') = f g) ∧ IsChiEquivariant d χ f ∧
      ∀ n : ℕ, BddAbove (Set.range fun g : ↥d.G =>
        ‖f g‖ * (IW.xiHC g)⁻¹ * d.logNormModAG g ^ n)} :=
  Set.ext fun _ => by simp only [d.mem_HCSchwartzChi_iff, isBiInvariant_iff_mul_mul]; rfl

example : (d.WeakSchwartzChi χ IW : Set (↥d.G → ℂ)) =
    {f | (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ IsCompact (K' : Set ↥d.G) ∧
        ∀ k ∈ K', ∀ k' ∈ K', ∀ g : ↥d.G, f (k * g * k') = f g) ∧ IsChiEquivariant d χ f ∧
      ∃ n : ℕ, BddAbove (Set.range fun g : ↥d.G =>
        ‖f g‖ * (IW.xiHC g)⁻¹ * (d.logNormModAG g ^ n)⁻¹)} :=
  Set.ext fun _ => by
    simp only [SetLike.mem_coe, GGPData.mem_weakSchwartzChi_iff, isBiInvariant_iff_mul_mul]; rfl

end PAdic

/-! ### Evaluation at a point is continuous on `𝒞^w` -/

section Evaluation

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]
  {G : Subgroup Aˣ}

theorem norm_apply_le {G : Type*} {Ξ σ : G → ℝ} (hΞ : ∀ g, 0 < Ξ g) (hσ : ∀ g, 0 < σ g) {n : ℕ}
    {f : G → ℂ} (hf : HasGrowth Ξ σ n f) (g : G) :
    ‖f g‖ ≤ Ξ g * σ g ^ n * growthSeminorm Ξ σ n f := by
  have h : ‖f g‖ * (Ξ g)⁻¹ * (σ g ^ n)⁻¹ ≤ growthSeminorm Ξ σ n f := le_ciSup hf g
  have h1 := hΞ g
  have h2 := pow_pos (hσ g) n
  rwa [mul_assoc, ← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (mul_pos h1 h2), mul_comm] at h

theorem localIsWeakContinuous_eval (hG : IsClosed (G : Set Aˣ)) {Ξ σ : ↥G → ℝ}
    (hΞ : ∀ g, 0 < Ξ g) (hσ : ∀ g, 0 < σ g) (W : Submodule ℂ (↥G → ℂ)) (g : ↥G) :
    LocalIsWeakContinuous F Ξ σ W (LinearMap.proj g ∘ₗ W.subtype) := by
  by_cases h : IsUltrametricDist F
  · exact localIsWeakContinuous_iff.2 fun _ _ _ n =>
      ⟨Ξ g * σ g ^ n, fun f _ hf => norm_apply_le hΞ hσ hf g⟩
  · refine (localIsWeakContinuous_iff_of_not_isUltrametricDist h hG).2 fun n =>
      ⟨{([], [])}, Ξ g * σ g ^ n, fun f hf => ?_⟩
    rw [Finset.sum_singleton]
    exact norm_apply_le hΞ hσ (hf.2 [] []) g

end Evaluation

/-! ### `F = ℝ`, `G = ℝˣ`, `Ξ = 1`, `σ(x) = 1 + |log |x||` -/

section Real

attribute [local instance] RealLieStructure.normedAddCommGroup RealLieStructure.normedSpace
  RealLieStructure.finiteDimensional RealLieStructure.chartedSpace RealLieStructure.lieGroup

/-- The log-norm `σ(x) = 1 + |log |x||` of `ℝˣ`. -/
noncomputable def sigma (x : ↥(⊤ : Subgroup ℝˣ)) : ℝ := 1 + |Real.log ((x : ℝˣ) : ℝ)|

theorem one_le_sigma (x : ↥(⊤ : Subgroup ℝˣ)) : 1 ≤ sigma x :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem continuous_sigma : Continuous sigma :=
  continuous_const.add ((Units.continuous_val.comp continuous_subtypeVal).log
    fun x => (x : ℝˣ).ne_zero).abs

/-- There is a Schwartz function on `ℝˣ` that is not zero. -/
example : ∃ f : ↥(⊤ : Subgroup ℝˣ) → ℂ, LocalIsSchwartz ℝ (fun _ => 1) sigma f ∧ f 1 ≠ 0 := by
  let L := realId.realLieStructure (⊤ : Subgroup ℝˣ) isClosed_univ
  have := L.t2Space
  let b : SmoothBumpFunction 𝓘(ℝ, L.E) (1 : ↥(⊤ : Subgroup ℝˣ)) := Classical.arbitrary _
  have hb : (fun x => (b x : ℂ)) ∈ LieRep.testFunctions L :=
    (LieRep.mem_testFunctions L).2 ⟨Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff,
      b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  exact ⟨fun x => b x, (localIsSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_real
    isClosed_univ realId).2 (.of_mem_testFunctions continuous_const (fun _ => one_ne_zero)
      continuous_sigma hb), by simp⟩

/-- Iterated derivatives of a constant function are constant functions. -/
theorem exists_derivWord_const {G : Type*} [Group G] [TopologicalSpace G] (L : RealLieStructure G)
    {ι : Type*} (V : ι → ∀ g : G, TangentSpace 𝓘(ℝ, L.E) g) (Xs : List ι) (c : ℂ) :
    ∃ c' : ℂ, LieRep.derivWord L V Xs (fun _ => c) = fun _ => c' := by
  induction Xs with
  | nil => exact ⟨c, rfl⟩
  | cons X Xs ih =>
    obtain ⟨c', hc'⟩ := ih
    refine ⟨0, funext fun g => ?_⟩
    simp only [LieRep.derivWord, hc', mvfderiv_const]
    rfl

/-- The constant `1` is a weak Schwartz function on `ℝˣ`: all its derivatives vanish. -/
example : LocalIsWeakSchwartz ℝ (fun _ => 1) sigma (fun _ => 1) := by
  refine (localIsWeakSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_real
    isClosed_univ realId).2 ⟨0, contMDiff_const, fun Xs Ys => ?_⟩
  obtain ⟨c, hc⟩ := exists_derivWord_const (realId.realLieStructure (⊤ : Subgroup ℝˣ) isClosed_univ)
    mulRightInvariantVectorField Ys 1
  obtain ⟨c', hc'⟩ := exists_derivWord_const
    (realId.realLieStructure (⊤ : Subgroup ℝˣ) isClosed_univ) mulInvariantVectorField Xs c
  rw [LieRep.leftDerivWord, hc, LieRep.rightDerivWord, hc']
  exact ⟨‖c'‖, by rintro _ ⟨g, rfl⟩; simp⟩

/-- The constant `1` is not a Schwartz function on `ℝˣ`: `σ` is unbounded. -/
example : ¬ LocalIsSchwartz ℝ (fun _ => 1) sigma (fun _ => 1) := by
  rw [localIsSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_real isClosed_univ realId]
  rintro ⟨-, h⟩
  obtain ⟨C, hC⟩ := h [] [] 1
  have := hC ⟨⟨Units.mk0 (Real.exp |C|) (Real.exp_pos _).ne', trivial⟩, rfl⟩
  simp only [LieRep.rightDerivWord_nil, LieRep.leftDerivWord_nil, norm_one, inv_one, one_mul,
    pow_one, sigma, Units.val_mk0, Real.log_exp, abs_abs] at this
  linarith [le_abs_self C]

/-- The indicator function of `{1}` is bounded with compact support, but it is not a weak Schwartz
function on `ℝˣ`: it is not continuous. -/
example : ¬ LocalIsWeakSchwartz ℝ (fun _ => 1) sigma
    (({1} : Set ↥(⊤ : Subgroup ℝˣ)).indicator 1) := by
  rw [localIsWeakSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_real isClosed_univ
    realId]
  rintro ⟨n, h, -⟩
  let e : ℝ → ↥(⊤ : Subgroup ℝˣ) := fun t => ⟨Units.mk0 (Real.exp t) (Real.exp_pos t).ne', trivial⟩
  have he : Continuous e := Continuous.subtype_mk
    (Units.isEmbedding_val₀.continuous_iff.2 (by exact Real.continuous_exp)) _
  refine not_isOpen_singleton (0 : ℝ) ?_
  convert isOpen_compl_singleton.preimage (h.continuous.comp he) (t := {(0 : ℂ)}ᶜ) using 1
  ext t
  simp [e, Subtype.ext_iff, Units.ext_iff]

/-- For `f(x) = e^{ix}` and a suitable `X ∈ Lie(ℝˣ)`, `|(R(X) f)(g)| = |g|`. -/
theorem exists_norm_rightDerivWord_exp (L : RealLieStructure ↥(⊤ : Subgroup ℝˣ)) :
    ∃ X, ∀ g, ‖LieRep.rightDerivWord L [X] (fun x => Complex.exp (((x : ℝˣ) : ℝ) * Complex.I)) g‖ =
      |((g : ℝˣ) : ℝ)| := by
  set f : ↥(⊤ : Subgroup ℝˣ) → ℂ := fun x => Complex.exp (((x : ℝˣ) : ℝ) * Complex.I)
  -- the inclusion `ℝˣ → ℝ` and the identification `γ : ℝˣ → G` are smooth (Cartan)
  let γ : ℝˣ →* ↥(⊤ : Subgroup ℝˣ) := (Subgroup.topEquiv (G := ℝˣ)).symm.toMonoidHom
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, L.E) ∞ γ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom γ (continuous_id.subtype_mk _)
  have hι : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℝ) ∞ (fun x : ↥(⊤ : Subgroup ℝˣ) => ((x : ℝˣ) : ℝ)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (⊤ : Subgroup ℝˣ).subtype continuous_subtypeVal)
  have hF : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hf : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f := hF.contMDiff.comp hι
  refine ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, L.E) γ 1 (1 : ℝ), fun g => ?_⟩
  -- `u ↦ f(g γ(u))` is `u ↦ exp(i g u)`
  have hmul : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) ∞ (g * ·) := contMDiff_mul_left
  have hG : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((g : ℝˣ) : ℝ) * t * Complex.I) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  have h1 : f ∘ (g * ·) ∘ γ =
      (fun t : ℝ => Complex.exp (((g : ℝˣ) : ℝ) * t * Complex.I)) ∘ Units.val := by
    funext u
    simp [f, γ]
  have h2 := mvfderiv_comp_apply_of_eq (y := g) (1 : ℝˣ) (hf.mdifferentiable (by simp) g)
    ((hmul.comp hγ).mdifferentiable (by simp) 1) (by simp) (1 : ℝ)
  have h3 := mfderiv_comp_apply_of_eq (y := 1) (1 : ℝˣ) (hmul.mdifferentiable (by simp) 1)
    (hγ.mdifferentiable (by simp) 1) (map_one γ) (1 : ℝ)
  have h4 := mvfderiv_comp_apply (1 : ℝˣ) (hG.contMDiff.mdifferentiable (by simp) _)
    (Units.contMDiff_val.mdifferentiable (n := ∞) (by simp) 1) (1 : ℝ)
  have h5 : HasDerivAt (fun t : ℝ => Complex.exp (((g : ℝˣ) : ℝ) * t * Complex.I))
      (Complex.exp (((g : ℝˣ) : ℝ) * (1 : ℝ) * Complex.I) * (((g : ℝˣ) : ℝ) * 1 * Complex.I)) 1 :=
    (((Complex.ofRealCLM.hasDerivAt (x := 1)).const_mul _).mul_const _).cexp
  rw [(Units.hasMFDerivAt_val 1).mfderiv, mvfderiv_eq_fderiv] at h4
  change ‖mvfderiv 𝓘(ℝ, L.E) f g (mfderiv 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) (g * ·) 1
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, L.E) γ 1 (1 : ℝ)))‖ = _
  erw [← h3, ← h2, h1, h4]
  change ‖fderiv ℝ (fun t : ℝ => Complex.exp (((g : ℝˣ) : ℝ) * t * Complex.I)) 1 1‖ = _
  rw [fderiv_apply_one_eq_deriv, h5.deriv]
  simp [Complex.norm_exp]

/-- `f(x) = e^{ix}` is smooth and bounded on `ℝˣ`, but it is not a weak Schwartz function: its
derivative `R(X) f` grows like `|x|`, faster than every power of `σ(x) = 1 + |log |x||`. So the
derivatives in the archimedean definition matter. -/
example : ¬ LocalIsWeakSchwartz ℝ (fun _ => 1) sigma
    (fun x => Complex.exp (((x : ℝˣ) : ℝ) * Complex.I)) := by
  rw [localIsWeakSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_real isClosed_univ
    realId]
  rintro ⟨n, -, h⟩
  obtain ⟨X, hX⟩ := exists_norm_rightDerivWord_exp
    (realId.realLieStructure (⊤ : Subgroup ℝˣ) isClosed_univ)
  obtain ⟨C, hC⟩ := h [X] []
  -- at `x = exp s`: `exp s ≤ C (1 + s) ^ n` for all `s ≥ 0`
  have key : ∀ s : ℝ, 0 ≤ s → Real.exp s ≤ C * (1 + s) ^ n := fun s hs => by
    have := hC ⟨⟨Units.mk0 (Real.exp s) (Real.exp_pos s).ne', trivial⟩, rfl⟩
    simp only [LieRep.leftDerivWord_nil, hX, sigma, Units.val_mk0, Real.log_exp, abs_of_nonneg hs,
      abs_of_pos (Real.exp_pos s), inv_one, mul_one] at this
    rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (C * Real.exp 1)
  rw [mul_zero] at hlim
  obtain ⟨t, ht1, ht⟩ := ((Filter.eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds one_pos))).exists
  have h2 := key (t - 1) (by linarith)
  rw [add_sub_cancel, Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)] at h2
  have h3 : C * Real.exp 1 * (t ^ n * Real.exp (-t)) = C * t ^ n * Real.exp 1 / Real.exp t := by
    rw [Real.exp_neg]; ring
  rw [h3, div_lt_one (Real.exp_pos t)] at ht
  exact absurd h2 (not_le.2 ht)

end Real

/-! ### Complex case: `F = ℂ`, `G = ℂˣ` -/

section ComplexCase

attribute [local instance] RealLieStructure.normedAddCommGroup RealLieStructure.normedSpace
  RealLieStructure.finiteDimensional RealLieStructure.chartedSpace RealLieStructure.lieGroup

/-- The log-norm `σ(z) = 1 + |log ‖z‖|` on `ℂˣ`. -/
noncomputable def sigmaC (z : ↥(⊤ : Subgroup ℂˣ)) : ℝ := 1 + |Real.log ‖((z : ℂˣ) : ℂ)‖|

theorem continuous_sigmaC : Continuous sigmaC :=
  continuous_const.add (((continuous_norm.comp Units.continuous_val).comp continuous_subtypeVal).log
    fun z => by simp [Units.ne_zero]).abs

/-- Over `ℂ`, there is a nonzero Schwartz function on `ℂˣ` (treated as a real Lie group). -/
example : ∃ f : ↥(⊤ : Subgroup ℂˣ) → ℂ, LocalIsSchwartz ℂ (fun _ => 1) sigmaC f ∧ f 1 ≠ 0 := by
  let L := complexOfReal.realLieStructure (⊤ : Subgroup ℂˣ) isClosed_univ
  have := L.t2Space
  let b : SmoothBumpFunction 𝓘(ℝ, L.E) (1 : ↥(⊤ : Subgroup ℂˣ)) := Classical.arbitrary _
  have hb : (fun z => (b z : ℂ)) ∈ LieRep.testFunctions L :=
    (LieRep.mem_testFunctions L).2 ⟨Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff,
      b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  exact ⟨fun z => b z, (localIsSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_complex
    isClosed_univ complexOfReal).2 (.of_mem_testFunctions continuous_const (fun _ => one_ne_zero)
      continuous_sigmaC hb), by simp⟩

/-- Over `ℂ`, the constant `1` is weak Schwartz on `ℂˣ` and not Schwartz. -/
example : LocalIsWeakSchwartz ℂ (fun _ => 1) sigmaC (fun _ => 1) ∧
    ¬ LocalIsSchwartz ℂ (fun _ => 1) sigmaC (fun _ => 1) := by
  refine ⟨?_, ?_⟩
  · refine (localIsWeakSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_complex
      isClosed_univ complexOfReal).2 ⟨0, contMDiff_const, fun Xs Ys => ?_⟩
    obtain ⟨c, hc⟩ := exists_derivWord_const
      (complexOfReal.realLieStructure (⊤ : Subgroup ℂˣ) isClosed_univ)
      mulRightInvariantVectorField Ys 1
    obtain ⟨c', hc'⟩ := exists_derivWord_const
      (complexOfReal.realLieStructure (⊤ : Subgroup ℂˣ) isClosed_univ)
      mulInvariantVectorField Xs c
    rw [LieRep.leftDerivWord, hc, LieRep.rightDerivWord, hc']
    exact ⟨‖c'‖, by rintro _ ⟨g, rfl⟩; simp⟩
  · rw [localIsSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_complex isClosed_univ
      complexOfReal]
    rintro ⟨-, h⟩
    obtain ⟨C, hC⟩ := h [] [] 1
    have hpos : (Real.exp |C| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have := hC ⟨⟨Units.mk0 (Real.exp |C| : ℂ) hpos, trivial⟩, rfl⟩
    simp only [LieRep.rightDerivWord_nil, LieRep.leftDerivWord_nil, norm_one, inv_one, one_mul,
      pow_one, sigmaC, Units.val_mk0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp, abs_abs] at this
    linarith [le_abs_self C]

end ComplexCase

/-! ### Non-abelian real Lie group: `GL₂(ℝ)` (`leftDerivWord` vs `rightDerivWord`) -/

section NonAbelian

attribute [local instance] RealLieStructure.normedAddCommGroup RealLieStructure.normedSpace
  RealLieStructure.finiteDimensional RealLieStructure.chartedSpace RealLieStructure.lieGroup

abbrev End2 := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)
abbrev GL2 := ↥(⊤ : Subgroup End2ˣ)

local instance : IsModuleTopology ℝ End2 := isModuleTopologyOfFiniteDimensional

/-- A log-norm on `GL₂(ℝ)`. -/
noncomputable def sigmaGL2 (g : GL2) : ℝ :=
  1 + Real.log (1 + ‖((g : End2ˣ) : End2)‖ + ‖(((g : End2ˣ)⁻¹ : End2ˣ) : End2)‖)

/-- The standard basis vector `e₁ = (0, 1)` of `ℝ²`. -/
def e1 : Fin 2 → ℝ := ![0, 1]

/-- The matrix unit `E₀₁ : (x, y) ↦ (y, 0)` in `End(ℝ²)`. -/
def E01 : End2 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 |>.smulRight ![1, 0]

/-- The diagonal invertible map `diag(a, b)` in `GL₂(ℝ)`. -/
noncomputable def diagGL2 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : GL2 :=
  let d (x y : ℝ) : End2 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight ![x, 0] +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight ![0, y]
  ⟨⟨d a b, d a⁻¹ b⁻¹,
    by
      ext v i
      fin_cases i <;> simp [d, ha, hb],
    by
      ext v i
      fin_cases i <;> simp [d, ha, hb]⟩, trivial⟩

/-- The smooth bounded function `g ↦ exp(i g_{0,1})` on `GL₂(ℝ)`. -/
noncomputable def fGL2 (g : GL2) : ℂ :=
  Complex.exp ((((g : End2ˣ) : End2) e1 0 : ℝ) * Complex.I)

/-- On `GL₂(ℝ)`, for `f(g) = exp(i g_{0,1})` and `X` corresponding to `E₀₁`:
`‖(R(X) f)(g)‖ = |g_{0,0}|` while `‖(L(X) f)(g)‖ = |g_{1,1}|`. -/
theorem exists_derivs_fGL2 (L : RealLieStructure GL2) :
    ∃ X, ∀ g : GL2,
      ‖LieRep.rightDerivWord L [X] fGL2 g‖ = |((g : End2ˣ) : End2) ![1, 0] 0| ∧
      ‖LieRep.leftDerivWord L [X] fGL2 g‖ = |((g : End2ˣ) : End2) e1 1| := by
  let γ : End2ˣ →* GL2 := (Subgroup.topEquiv (G := End2ˣ)).symm.toMonoidHom
  have hγ : ContMDiff 𝓘(ℝ, End2) 𝓘(ℝ, L.E) ∞ γ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom γ (continuous_id.subtype_mk _)
  have hι : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, End2) ∞ (fun x : GL2 => ((x : End2ˣ) : End2)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (⊤ : Subgroup End2ˣ).subtype continuous_subtypeVal)
  let c01 : End2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e1)
  have hF : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hf : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ fGL2 :=
    (hF.contMDiff.comp c01.contDiff.contMDiff).comp hι
  refine ⟨mfderiv 𝓘(ℝ, End2) 𝓘(ℝ, L.E) γ 1 E01, fun g => ⟨?_, ?_⟩⟩
  · -- `R(X) f(g)`: differentiate `u ↦ f(g * γ(u))` at `1` along `E01`
    have hmul : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) ∞ (g * ·) := contMDiff_mul_left
    let ψ : End2 →L[ℝ] ℝ := c01.comp (ContinuousLinearMap.mul ℝ End2 ((g : End2ˣ) : End2))
    have h1 : fGL2 ∘ (g * ·) ∘ γ = (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ ψ ∘ Units.val := by
      funext u; rfl
    have h2 := mvfderiv_comp_apply_of_eq (y := g) (1 : End2ˣ) (hf.mdifferentiable (by simp) g)
      ((hmul.comp hγ).mdifferentiable (by simp) 1) (by simp) E01
    have h3 := mfderiv_comp_apply_of_eq (y := 1) (1 : End2ˣ) (hmul.mdifferentiable (by simp) 1)
      (hγ.mdifferentiable (by simp) 1) (map_one γ) E01
    have h4 := mvfderiv_comp_apply (1 : End2ˣ)
      ((hF.contMDiff.comp ψ.contDiff.contMDiff).mdifferentiable (by simp) _)
      (Units.contMDiff_val.mdifferentiable (n := ∞) (by simp) 1) E01
    rw [(Units.hasMFDerivAt_val 1).mfderiv, mvfderiv_eq_fderiv] at h4
    change ‖mvfderiv 𝓘(ℝ, L.E) fGL2 g (mfderiv 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) (g * ·) 1
      (mfderiv 𝓘(ℝ, End2) 𝓘(ℝ, L.E) γ 1 E01))‖ = _
    erw [← h3, ← h2, h1, h4]
    have h5 : HasFDerivAt ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ ψ)
        (((Complex.exp (ψ 1 * Complex.I) * Complex.I) • Complex.ofRealCLM).comp ψ) 1 := by
      have hd : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
          (Complex.exp (ψ 1 * Complex.I) * Complex.I) (ψ 1) := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := ψ 1)).mul_const Complex.I).cexp
      have hf' : HasFDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
          ((Complex.exp (ψ 1 * Complex.I) * Complex.I) • Complex.ofRealCLM) (ψ 1) := by
        convert hd.hasFDerivAt using 1
        ext; simp
      exact hf'.comp 1 ψ.hasFDerivAt
    change ‖fderiv ℝ ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ ψ) 1 E01‖ = _
    rw [h5.fderiv]
    simp [ψ, c01, E01, e1, Complex.norm_exp]
  · -- `L(X) f(g)`: differentiate `u ↦ f(γ(u) * g)` at `1` along `E01`
    have hmul : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) ∞ (· * g) := contMDiff_mul_right
    let ψ : End2 →L[ℝ] ℝ := c01.comp ((ContinuousLinearMap.mul ℝ End2).flip ((g : End2ˣ) : End2))
    have h1 : fGL2 ∘ (· * g) ∘ γ = (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ ψ ∘ Units.val := by
      funext u; rfl
    have h2 := mvfderiv_comp_apply_of_eq (y := g) (1 : End2ˣ) (hf.mdifferentiable (by simp) g)
      ((hmul.comp hγ).mdifferentiable (by simp) 1) (by simp) E01
    have h3 := mfderiv_comp_apply_of_eq (y := 1) (1 : End2ˣ) (hmul.mdifferentiable (by simp) 1)
      (hγ.mdifferentiable (by simp) 1) (map_one γ) E01
    have h4 := mvfderiv_comp_apply (1 : End2ˣ)
      ((hF.contMDiff.comp ψ.contDiff.contMDiff).mdifferentiable (by simp) _)
      (Units.contMDiff_val.mdifferentiable (n := ∞) (by simp) 1) E01
    rw [(Units.hasMFDerivAt_val 1).mfderiv, mvfderiv_eq_fderiv] at h4
    change ‖mvfderiv 𝓘(ℝ, L.E) fGL2 g (mfderiv 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) (· * g) 1
      (mfderiv 𝓘(ℝ, End2) 𝓘(ℝ, L.E) γ 1 E01))‖ = _
    erw [← h3, ← h2, h1, h4]
    have h5 : HasFDerivAt ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ ψ)
        (((Complex.exp (ψ 1 * Complex.I) * Complex.I) • Complex.ofRealCLM).comp ψ) 1 := by
      have hd : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
          (Complex.exp (ψ 1 * Complex.I) * Complex.I) (ψ 1) := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := ψ 1)).mul_const Complex.I).cexp
      have hf' : HasFDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
          ((Complex.exp (ψ 1 * Complex.I) * Complex.I) • Complex.ofRealCLM) (ψ 1) := by
        convert hd.hasFDerivAt using 1
        ext; simp
      exact hf'.comp 1 ψ.hasFDerivAt
    change ‖fderiv ℝ ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ ψ) 1 E01‖ = _
    rw [h5.fderiv]
    simp [ψ, c01, E01, e1, Complex.norm_exp]

/-- On `GL₂(ℝ)`, `rightDerivWord` and `leftDerivWord` genuinely differ. -/
example : let L := realId.realLieStructure (⊤ : Subgroup End2ˣ) isClosed_univ
    ∃ X, LieRep.rightDerivWord L [X] fGL2 ≠ LieRep.leftDerivWord L [X] fGL2 := by
  intro L
  obtain ⟨X, hX⟩ := exists_derivs_fGL2 L
  refine ⟨X, fun h => ?_⟩
  have h1 := hX (diagGL2 2 1 two_ne_zero one_ne_zero)
  have h2 := congrFun h (diagGL2 2 1 two_ne_zero one_ne_zero)
  rw [h2] at h1
  have hnorm : |((diagGL2 2 1 two_ne_zero one_ne_zero : End2ˣ) : End2) ![1, 0] 0| =
      |((diagGL2 2 1 two_ne_zero one_ne_zero : End2ˣ) : End2) e1 1| := h1.1.symm.trans h1.2
  simp [diagGL2, e1] at hnorm

/-- On `GL₂(ℝ)`, `fGL2` is excluded from `LocalIsWeakSchwartz` by `leftDerivWord` alone. -/
example : ¬ LocalIsWeakSchwartz ℝ (fun _ => 1) sigmaGL2 fGL2 := by
  rw [localIsWeakSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_real isClosed_univ
    realId]
  rintro ⟨n, -, h⟩
  obtain ⟨X, hX⟩ := exists_derivs_fGL2 (realId.realLieStructure (⊤ : Subgroup End2ˣ) isClosed_univ)
  obtain ⟨C, hC⟩ := h [] [X]
  have hdiag_norm : ∀ (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0),
      ‖((diagGL2 a b ha hb : End2ˣ) : End2)‖ ≤ max |a| |b| := by
    intro a b ha hb
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg a)) fun v => ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left (abs_nonneg a)) (norm_nonneg v))]
    intro i
    fin_cases i
    · calc ‖((diagGL2 a b ha hb : End2ˣ) : End2) v 0‖ = |a| * ‖v 0‖ := by
            simp [diagGL2, mul_comm]
        _ ≤ max |a| |b| * ‖v‖ := mul_le_mul (le_max_left _ _) (norm_le_pi_norm v 0)
            (norm_nonneg _) (le_max_of_le_left (abs_nonneg _))
    · calc ‖((diagGL2 a b ha hb : End2ˣ) : End2) v 1‖ = |b| * ‖v 1‖ := by
            simp [diagGL2, mul_comm]
        _ ≤ max |a| |b| * ‖v‖ := mul_le_mul (le_max_right _ _) (norm_le_pi_norm v 1)
            (norm_nonneg _) (le_max_of_le_left (abs_nonneg _))
  have hσ_le : ∀ s : ℝ, 0 ≤ s →
      sigmaGL2 (diagGL2 1 (Real.exp s) one_ne_zero (Real.exp_pos s).ne') ≤ 3 + s := by
    intro s hs
    let g := diagGL2 1 (Real.exp s) one_ne_zero (Real.exp_pos s).ne'
    have he : 1 ≤ Real.exp s := Real.one_le_exp hs
    have h1 : ‖((g : End2ˣ) : End2)‖ ≤ Real.exp s := by
      refine (hdiag_norm 1 (Real.exp s) _ _).trans ?_
      simp [abs_of_pos (Real.exp_pos s), he]
    have h2 : ‖(((g : End2ˣ)⁻¹ : End2ˣ) : End2)‖ ≤ 1 := by
      have hinv : (((g : End2ˣ)⁻¹ : End2ˣ) : End2) =
          ((diagGL2 1 (Real.exp s)⁻¹ one_ne_zero (inv_ne_zero (Real.exp_pos s).ne') : End2ˣ) :
            End2) :=
        by ext v i; fin_cases i <;> simp [g, diagGL2]
      rw [hinv]
      refine (hdiag_norm 1 (Real.exp s)⁻¹ _ _).trans ?_
      simp [abs_of_pos (Real.exp_pos s), inv_le_one_of_one_le₀ he]
    have hsum : 1 + ‖((g : End2ˣ) : End2)‖ + ‖(((g : End2ˣ)⁻¹ : End2ˣ) : End2)‖ ≤
        Real.exp (2 + s) := by
      calc 1 + ‖((g : End2ˣ) : End2)‖ + ‖(((g : End2ˣ)⁻¹ : End2ˣ) : End2)‖
          ≤ 1 + Real.exp s + 1 := by linarith
        _ ≤ 3 * Real.exp s := by linarith
        _ ≤ Real.exp 2 * Real.exp s := by
            have : (3 : ℝ) ≤ Real.exp 2 := by
              have h1 := Real.add_one_le_exp (2 : ℝ)
              linarith
            exact mul_le_mul_of_nonneg_right this (Real.exp_pos s).le
        _ = Real.exp (2 + s) := (Real.exp_add 2 s).symm
    have hlog : Real.log (1 + ‖((g : End2ˣ) : End2)‖ + ‖(((g : End2ˣ)⁻¹ : End2ˣ) : End2)‖) ≤
        2 + s := by
      calc Real.log _ ≤ Real.log (Real.exp (2 + s)) :=
            Real.log_le_log (by positivity) hsum
        _ = 2 + s := Real.log_exp _
    change 1 + Real.log (1 + ‖((g : End2ˣ) : End2)‖ + ‖(((g : End2ˣ)⁻¹ : End2ˣ) : End2)‖) ≤ 3 + s
    linarith
  have key : ∀ s : ℝ, 0 ≤ s → Real.exp s ≤ max C 0 * (3 + s) ^ n := fun s hs => by
    let g := diagGL2 1 (Real.exp s) one_ne_zero (Real.exp_pos s).ne'
    have hpt := hC ⟨g, rfl⟩
    simp only [LieRep.rightDerivWord_nil, (hX g).2, inv_one, mul_one] at hpt
    have hg : |((g : End2ˣ) : End2) e1 1| = Real.exp s := by
      simp [g, diagGL2, e1, abs_of_pos (Real.exp_pos s)]
    rw [hg] at hpt
    have hσ_pos : 0 < sigmaGL2 g := by
      unfold sigmaGL2
      have : 0 ≤ Real.log (1 + ‖((g : End2ˣ) : End2)‖ + ‖(((g : End2ˣ)⁻¹ : End2ˣ) : End2)‖) :=
        Real.log_nonneg (by
          linarith [norm_nonneg ((g : End2ˣ) : End2), norm_nonneg (((g : End2ˣ)⁻¹ : End2ˣ) : End2)])
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hσ_pos n)] at hpt
    calc Real.exp s ≤ C * sigmaGL2 g ^ n := hpt
      _ ≤ max C 0 * sigmaGL2 g ^ n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hσ_pos.le n)
      _ ≤ max C 0 * (3 + s) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ_pos.le (hσ_le s hs) n) (le_max_right _ _)
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (max C 0 * Real.exp 3)
  rw [mul_zero] at hlim
  obtain ⟨t, ht3, ht⟩ := ((Filter.eventually_ge_atTop 3).and
    (hlim.eventually (gt_mem_nhds one_pos))).exists
  have h2 := key (t - 3) (by linarith)
  rw [add_sub_cancel, Real.exp_sub, div_le_iff₀ (Real.exp_pos 3)] at h2
  have h3 : max C 0 * Real.exp 3 * (t ^ n * Real.exp (-t)) =
      max C 0 * t ^ n * Real.exp 3 / Real.exp t := by
    rw [Real.exp_neg]; ring
  rw [h3, div_lt_one (Real.exp_pos t)] at ht
  exact absurd h2 (not_le.2 ht)

end NonAbelian

/-! ### Discontinuous linear form failing `LocalIsWeakContinuous` (over `ℝ`) -/

section Discontinuous

attribute [local instance] RealLieStructure.normedAddCommGroup RealLieStructure.normedSpace
  RealLieStructure.finiteDimensional RealLieStructure.chartedSpace RealLieStructure.lieGroup

/-- Left translation commutes with `derivWord` for any left-invariant vector field family. -/
private lemma derivWord_comp_mul_left {G : Type*} [Group G] [TopologicalSpace G]
    (L : RealLieStructure G) {ι : Type*} (V : ι → ∀ g : G, TangentSpace 𝓘(ℝ, L.E) g)
    (hV : ∀ X g x, mfderiv 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) (g * ·) x (V X x) = V X (g * x))
    (hVs : ∀ X, ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, L.E).tangent ∞
      (fun g => (V X g : TangentBundle 𝓘(ℝ, L.E) G)))
    {f : G → ℂ} (hf : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ f) (a : G) (Xs : List ι) :
    LieRep.derivWord L V Xs (fun x => f (a * x)) =
      fun x => LieRep.derivWord L V Xs f (a * x) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    funext x
    simp only [LieRep.derivWord, ih]
    have hd : MDifferentiableAt 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) (LieRep.derivWord L V Xs f) (a * x) :=
      (LieRep.contMDiff_derivWord L hVs hf Xs).mdifferentiable (by simp) (a * x)
    have hm : MDifferentiableAt 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) (a * ·) x :=
      (contMDiff_mul_left (n := ∞)).mdifferentiable (by simp) x
    have hc := mvfderiv_comp_apply x hd hm (V X x)
    rw [hV X a x] at hc
    exact hc

/-- On `ℝˣ`, there is a linear form on the space of weak Schwartz functions that fails
`LocalIsWeakContinuous`. -/
example : ∃ (W : Submodule ℂ (↥(⊤ : Subgroup ℝˣ) → ℂ)) (ℓ : ↥W →ₗ[ℂ] ℂ),
    (∀ f ∈ W, LocalIsWeakSchwartz ℝ (fun _ => 1) sigma f) ∧
    ¬ LocalIsWeakContinuous ℝ (fun _ => 1) sigma W ℓ := by
  let G := ↥(⊤ : Subgroup ℝˣ)
  set L := realId.realLieStructure (⊤ : Subgroup ℝˣ) isClosed_univ
  have := L.t2Space
  let W_all : Submodule ℂ (G → ℂ) :=
    { carrier := {f | LocalIsWeakSchwartz ℝ (fun _ => 1) sigma f}
      zero_mem' := LocalIsWeakSchwartz.zero ℝ _ _ isClosed_univ
      add_mem' := fun ha hb => ha.add (fun _ => zero_le_one) one_le_sigma hb
      smul_mem' := fun a _ hf => hf.smul a }
  let b : SmoothBumpFunction 𝓘(ℝ, L.E) (1 : G) := Classical.arbitrary _
  let φ : G → ℂ := fun x => (b x : ℂ)
  have hφ_test : φ ∈ LieRep.testFunctions L :=
    (LieRep.mem_testFunctions L).2 ⟨Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff,
      b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hφ_sm : ContMDiff 𝓘(ℝ, L.E) 𝓘(ℝ, ℂ) ∞ φ := ((LieRep.mem_testFunctions L).1 hφ_test).1
  have hφ_deg0 : LieRep.IsWeakSchwartzOfDegree L (fun _ => 1) sigma 0 φ :=
    (LieRep.IsSchwartz.of_mem_testFunctions continuous_const (fun _ => one_ne_zero)
      continuous_sigma hφ_test).isWeakSchwartzOfDegree_zero
  have hbdd : BddAbove ((fun x : G => |Real.log ((x : ℝˣ) : ℝ)|) '' tsupport b) :=
    (b.hasCompactSupport.image (((Units.continuous_val.comp continuous_subtypeVal).log
      fun x => (x : ℝˣ).ne_zero).abs)).bddAbove
  obtain ⟨R, hR⟩ := hbdd
  set S : ℝ := max R 0 + 1
  have hS : 0 < S := by positivity
  let a : ℕ → G := fun k => ⟨Units.mk0 (Real.exp ((k : ℝ) * (2 * S))) (Real.exp_pos _).ne', trivial⟩
  let f : ℕ → G → ℂ := fun k x => φ ((a k)⁻¹ * x)
  have hR_inv : ∀ X (g x : G), mfderiv 𝓘(ℝ, L.E) 𝓘(ℝ, L.E) (g * ·) x
      (mulRightInvariantVectorField (I := 𝓘(ℝ, L.E)) X x) =
      mulRightInvariantVectorField (I := 𝓘(ℝ, L.E)) X (g * x) := by
    intro X g x
    have heq : ∀ y : G, mulRightInvariantVectorField (I := 𝓘(ℝ, L.E)) X y =
        mulInvariantVectorField (I := 𝓘(ℝ, L.E)) X y := fun y => by
      simp only [mulRightInvariantVectorField, mulInvariantVectorField]
      have hfn : (fun z : G => z * y) = (fun z : G => y * z) := funext fun z => mul_comm z y
      rw [hfn]
      rfl
    rw [heq x, heq (g * x)]
    exact mfderiv_mul_left_mulInvariantVectorField g x X
  have hf_deriv : ∀ (k : ℕ) Xs Ys,
      LieRep.rightDerivWord L Xs (LieRep.leftDerivWord L Ys (f k)) =
        fun x => LieRep.rightDerivWord L Xs (LieRep.leftDerivWord L Ys φ) ((a k)⁻¹ * x) := by
    intro k Xs Ys
    have h1 := derivWord_comp_mul_left L mulRightInvariantVectorField hR_inv
      contMDiff_mulRightInvariantVectorField_infty hφ_sm (a k)⁻¹ Ys
    have h2 := derivWord_comp_mul_left L mulInvariantVectorField
      (fun X g x => mfderiv_mul_left_mulInvariantVectorField g x X)
      contMDiff_mulInvariantVectorField_infty
      (LieRep.contMDiff_derivWord L contMDiff_mulRightInvariantVectorField_infty hφ_sm Ys)
      (a k)⁻¹ Xs
    rw [LieRep.leftDerivWord, LieRep.rightDerivWord, h1]
    exact h2
  have hf_deg0 : ∀ k, LieRep.IsWeakSchwartzOfDegree L (fun _ => 1) sigma 0 (f k) := by
    intro k
    refine ⟨hφ_sm.comp contMDiff_mul_left, fun Xs Ys => ?_⟩
    rw [hf_deriv]
    obtain ⟨C, hC⟩ := hφ_deg0.2 Xs Ys
    exact ⟨C, by rintro _ ⟨x, rfl⟩; simpa using hC ⟨(a k)⁻¹ * x, rfl⟩⟩
  have hf_mem : ∀ k, f k ∈ W_all := fun k =>
    (localIsWeakSchwartz_iff_of_not_isUltrametricDist not_isUltrametricDist_real isClosed_univ
      realId).2 ⟨0, hf_deg0 k⟩
  have hf_sem : ∀ k Xs Ys,
      growthSeminorm (fun _ => 1) sigma 0
          (LieRep.rightDerivWord L Xs (LieRep.leftDerivWord L Ys (f k))) =
        growthSeminorm (fun _ => 1) sigma 0
          (LieRep.rightDerivWord L Xs (LieRep.leftDerivWord L Ys φ)) := by
    intro k Xs Ys
    rw [hf_deriv]
    unfold growthSeminorm
    simp only [inv_one, pow_zero, mul_one]
    exact (Equiv.mulLeft (a k)⁻¹).iSup_comp
      (g := fun y => ‖LieRep.rightDerivWord L Xs (LieRep.leftDerivWord L Ys φ) y‖)
  have hf_eval : ∀ k j, f k (a j) = if k = j then 1 else 0 := by
    intro k j
    by_cases hkj : k = j
    · subst hkj; simp [f, φ]
    · simp only [hkj, ↓reduceIte, f, φ]
      have hnot : (a k)⁻¹ * a j ∉ tsupport b := fun hmem => by
        have hle : |Real.log ((((a k)⁻¹ * a j : G) : ℝˣ) : ℝ)| ≤ R := hR ⟨_, hmem, rfl⟩
        have hval : ((((a k)⁻¹ * a j : G) : ℝˣ) : ℝ) =
            Real.exp (((j : ℝ) - (k : ℝ)) * (2 * S)) := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
          simp only [a, Units.val_mk0, sub_mul, Real.exp_sub, div_eq_inv_mul, mul_comm]
        rw [hval, Real.log_exp, abs_mul, abs_of_pos (by linarith : 0 < 2 * S)] at hle
        have h2 : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast Ne.symm hkj))
        have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by exact_mod_cast h2
        nlinarith [le_max_left R 0]
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
  have hli : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro t c hc k hk
    have h0 := congrFun hc (a k)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hf_eval] at h0
    simpa [hk] using h0
  let W : Submodule ℂ (G → ℂ) := Submodule.span ℂ (Set.range f)
  have hW : W ≤ W_all := Submodule.span_le.2 (Set.range_subset_iff.2 hf_mem)
  let bW : Module.Basis ℕ ℂ ↥W := Module.Basis.span hli
  let ℓ : ↥W →ₗ[ℂ] ℂ := bW.constr ℂ (fun k : ℕ => (k : ℂ))
  refine ⟨W, ℓ, fun g hg => hW hg, ?_⟩
  rw [localIsWeakContinuous_iff_of_not_isUltrametricDist not_isUltrametricDist_real isClosed_univ
    realId]
  intro hcont
  obtain ⟨s, C, hC⟩ := hcont 0
  set B := C * ∑ w ∈ s, growthSeminorm (fun _ => 1) sigma 0
    (LieRep.rightDerivWord L w.1 (LieRep.leftDerivWord L w.2 φ))
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hbWk : (bW k : G → ℂ) = f k := congrArg Subtype.val (Module.Basis.span_apply hli k)
  have hle := hC (bW k) (by rw [hbWk]; exact hf_deg0 k)
  have hℓk : ℓ (bW k) = (k : ℂ) := bW.constr_basis ℂ (fun k : ℕ => (k : ℂ)) k
  rw [hℓk, Complex.norm_natCast, hbWk] at hle
  change (k : ℝ) ≤ C * ∑ w ∈ s, growthSeminorm (fun _ => 1) sigma 0
    (LieRep.rightDerivWord L w.1 (LieRep.leftDerivWord L w.2 (f k))) at hle
  simp_rw [hf_sem] at hle
  linarith

end Discontinuous

end GSpinGGP.Sanity.LocalSchwartzAudit
