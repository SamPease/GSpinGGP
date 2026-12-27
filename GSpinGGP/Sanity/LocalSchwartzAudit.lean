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

end GSpinGGP.Sanity.LocalSchwartzAudit
